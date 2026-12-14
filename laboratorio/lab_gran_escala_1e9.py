#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
lab_gran_escala_1e9.py
======================
Laboratorio a gran escala (Proth-Gilbreath · 14/12/2026)

Compila y ejecuta un motor C (criba segmentada + tramos solapados con OpenMP,
costura exacta en fronteras mediante cortes en entradas iguales a 1) para medir:
  1. Checkpoints de H_s, B_s (fila, columna 1-indexada, d, #d/#0), fila de colapso D_s,
     T_s = B_s*(H_s - 1) y B_s / ln(s) desde X = 10^4 hasta X = LIMIT (por defecto 10^9;
     admite 2e9, 10^10, etc.).
  2. Distribución exacta por fila i de los bloques maximales {0, d} (d >= 2)
     de largo >= 16, >= 20 y >= 24 (separando d par e impar) en 10^8, 10^9 y 10^10.
  3. Conteo exacto N_s(k) de ventanas bivaluadas de largo k (d >= 2, alcanzando d)
     en s = 10^5, 5*10^5, 10^7 y 5*10^7 (desactivable con --no-density para modo turbo).

Uso:
  python lab_gran_escala_1e9.py                                 # 10^9 completo con N_s(k)
  python lab_gran_escala_1e9.py --limit 100000000               # chequeo rápido hasta 10^8 (~5 s)
  python lab_gran_escala_1e9.py --limit 2000000000 --no-density # hasta 2*10^9 modo turbo (~70 s)
  python lab_gran_escala_1e9.py --limit 10000000000 --no-density # hasta 10^10 en máquina local

Requisitos: gcc con soporte OpenMP (-fopenmp), Python 3.9+.
"""

from __future__ import annotations

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

C_SOURCE = r"""#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

#define MAX_ROWS 500
#define MAX_K 35
#define MAX_CPS 40
#define SEG_BYTES (1 << 18)
#define CHUNK_LEN 1000000
#define BATCH_SIZE 8
#define STRIP_CAP 256

typedef struct {
    int32_t cur_d;
    int64_t block_start;
    int64_t zeros_since_nz;
    int32_t num_d;
    int32_t open_z_sub[MAX_K + 1];
} RowState;

static inline void add_zero_gap(int32_t *arr, int64_t z) {
    if (z <= 0) return;
    int64_t lim = z < MAX_K ? z : MAX_K;
    for (int k = 1; k <= lim; k++) arr[k] += (int32_t)(z - k + 1);
}

typedef struct {
    int64_t target_X;
    int64_t target_s;
    int32_t H;
    int32_t B;
    int32_t B_row;
    int32_t B_d;
    int64_t B_col; /* 1-based */
    int32_t B_nd;
    int32_t B_n0;
    int32_t D;
    int track_N;
    int64_t N_k[MAX_K + 1];
    int track_dist;
    int64_t dist_ge16[MAX_ROWS];
    int64_t dist_ge20[MAX_ROWS];
    int64_t dist_ge24[MAX_ROWS];
    int64_t dist_ge16_even[MAX_ROWS];
    int64_t dist_ge16_odd[MAX_ROWS];
    int64_t dist_ge20_even[MAX_ROWS];
    int64_t dist_ge20_odd[MAX_ROWS];
    int64_t dist_ge24_even[MAX_ROWS];
    int64_t dist_ge24_odd[MAX_ROWS];
} Checkpoint;

static inline void record_block(
    Checkpoint *cp, int row, int32_t d, int64_t bstart, int64_t bend_excl,
    int32_t num_d, const int32_t *open_z_sub, int64_t right_z)
{
    int64_t L = bend_excl - bstart;
    if (L > cp->B || (L == cp->B && bstart + 1 < cp->B_col)) {
        cp->B = (int32_t)L;
        cp->B_row = row;
        cp->B_d = d;
        cp->B_col = bstart + 1;
        cp->B_nd = num_d;
        cp->B_n0 = (int32_t)(L - num_d);
    }
    if (cp->track_dist && L >= 16) {
        cp->dist_ge16[row]++;
        if (d & 1) cp->dist_ge16_odd[row]++; else cp->dist_ge16_even[row]++;
        if (L >= 20) {
            cp->dist_ge20[row]++;
            if (d & 1) cp->dist_ge20_odd[row]++; else cp->dist_ge20_even[row]++;
        }
        if (L >= 24) {
            cp->dist_ge24[row]++;
            if (d & 1) cp->dist_ge24_odd[row]++; else cp->dist_ge24_even[row]++;
        }
    }
    if (cp->track_N && open_z_sub != NULL) {
        int64_t lim = L < MAX_K ? L : MAX_K;
        for (int k = 1; k <= lim; k++) {
            int64_t tot = L - k + 1;
            int64_t zsub = open_z_sub[k];
            if (right_z >= k) zsub += (right_z - k + 1);
            cp->N_k[k] += (tot - zsub);
        }
    }
}

static void merge_checkpoint(Checkpoint *dst, const Checkpoint *src, int max_rows) {
    if (src->B > dst->B || (src->B == dst->B && src->B > 0 && src->B_col < dst->B_col)) {
        dst->B = src->B;
        dst->B_row = src->B_row;
        dst->B_d = src->B_d;
        dst->B_col = src->B_col;
        dst->B_nd = src->B_nd;
        dst->B_n0 = src->B_n0;
    }
    if (dst->track_N) {
        for (int k = 1; k <= MAX_K; k++) dst->N_k[k] += src->N_k[k];
    }
    if (dst->track_dist) {
        for (int r = 0; r < max_rows; r++) {
            dst->dist_ge16[r] += src->dist_ge16[r];
            dst->dist_ge20[r] += src->dist_ge20[r];
            dst->dist_ge24[r] += src->dist_ge24[r];
            dst->dist_ge16_even[r] += src->dist_ge16_even[r];
            dst->dist_ge16_odd[r]  += src->dist_ge16_odd[r];
            dst->dist_ge20_even[r] += src->dist_ge20_even[r];
            dst->dist_ge20_odd[r]  += src->dist_ge20_odd[r];
            dst->dist_ge24_even[r] += src->dist_ge24_even[r];
            dst->dist_ge24_odd[r]  += src->dist_ge24_odd[r];
        }
    }
}

static void scan_segment(
    int row_idx, const int16_t * __restrict__ data, int64_t col_base, int64_t len,
    RowState *rs, int64_t *first_gt1, Checkpoint *cps, int n_cps)
{
    int active_idx[MAX_CPS], n_act = 0;
    int close_idx[MAX_CPS], n_close = 0;
    int any_N = 0;
    for (int c = 0; c < n_cps; c++) {
        int64_t end_c = cps[c].target_s - row_idx;
        if (end_c > col_base) {
            active_idx[n_act++] = c;
            if (cps[c].track_N) any_N = 1;
            if (end_c <= col_base + len) close_idx[n_close++] = c;
        }
    }
    if (n_act == 0) return;

    if (n_close == 0 && !any_N) {
        int32_t cur_d = rs->cur_d;
        int64_t bstart = rs->block_start;
        int64_t zcnt = rs->zeros_since_nz;
        int32_t num_d = rs->num_d;
        int64_t fg1 = *first_gt1;

        int32_t loc_B = 0, loc_d = 0, loc_nd = 0;
        int64_t loc_bstart = INT64_MAX;
        int64_t g16e = 0, g16o = 0, g20e = 0, g20o = 0, g24e = 0, g24o = 0;

        for (int64_t t = 0; t < len; t++) {
            int32_t v = data[t];
            if (v == 0) {
                zcnt++;
            } else {
                if (v > 1 && fg1 == INT64_MAX) fg1 = col_base + t;
                if (v == cur_d) {
                    if (cur_d >= 2) num_d++;
                    zcnt = 0;
                } else {
                    if (cur_d >= 2) {
                        int64_t L = (col_base + t) - bstart;
                        if (L > loc_B || (L == loc_B && bstart < loc_bstart)) {
                            loc_B = (int32_t)L; loc_d = cur_d; loc_bstart = bstart; loc_nd = num_d;
                        }
                        if (L >= 16) {
                            if (cur_d & 1) {
                                g16o++; if (L >= 20) { g20o++; if (L >= 24) g24o++; }
                            } else {
                                g16e++; if (L >= 20) { g20e++; if (L >= 24) g24e++; }
                            }
                        }
                    }
                    cur_d = v;
                    if (v >= 2) { bstart = (col_base + t) - zcnt; num_d = 1; }
                    zcnt = 0;
                }
            }
        }
        rs->cur_d = cur_d; rs->block_start = bstart; rs->zeros_since_nz = zcnt; rs->num_d = num_d;
        *first_gt1 = fg1;
        for (int a = 0; a < n_act; a++) {
            Checkpoint *cp = &cps[active_idx[a]];
            if (loc_B > cp->B || (loc_B == cp->B && loc_B > 0 && loc_bstart + 1 < cp->B_col)) {
                cp->B = loc_B; cp->B_row = row_idx; cp->B_d = loc_d;
                cp->B_col = loc_bstart + 1; cp->B_nd = loc_nd; cp->B_n0 = loc_B - loc_nd;
            }
            if (cp->track_dist && (g16e | g16o)) {
                cp->dist_ge16_even[row_idx] += g16e; cp->dist_ge16_odd[row_idx] += g16o;
                cp->dist_ge16[row_idx] += (g16e + g16o);
                cp->dist_ge20_even[row_idx] += g20e; cp->dist_ge20_odd[row_idx] += g20o;
                cp->dist_ge20[row_idx] += (g20e + g20o);
                cp->dist_ge24_even[row_idx] += g24e; cp->dist_ge24_odd[row_idx] += g24o;
                cp->dist_ge24[row_idx] += (g24e + g24o);
            }
        }
        return;
    }

    int64_t pos = 0;
    int next_close = 0;
    while (pos < len) {
        int64_t seg_end = len;
        while (next_close < n_close) {
            int c = close_idx[next_close];
            int64_t rel_end = (cps[c].target_s - row_idx) - col_base;
            if (rel_end <= pos) {
                if (rs->cur_d >= 2) {
                    record_block(&cps[c], row_idx, rs->cur_d, rs->block_start,
                                 col_base + pos, rs->num_d, rs->open_z_sub, rs->zeros_since_nz);
                }
                next_close++;
            } else { seg_end = rel_end; break; }
        }
        int cur_act[MAX_CPS], n_cur = 0;
        for (int a = 0; a < n_act; a++) {
            int c = active_idx[a];
            if (cps[c].target_s - row_idx > col_base + pos) cur_act[n_cur++] = c;
        }
        if (n_cur == 0) break;

        int32_t cur_d = rs->cur_d;
        int64_t bstart = rs->block_start;
        int64_t zcnt = rs->zeros_since_nz;
        int32_t num_d = rs->num_d;
        int64_t fg1 = *first_gt1;

        for (int64_t t = pos; t < seg_end; t++) {
            int32_t v = data[t];
            if (v == 0) {
                zcnt++;
            } else {
                if (v > 1 && fg1 == INT64_MAX) fg1 = col_base + t;
                if (v == cur_d) {
                    if (cur_d >= 2) {
                        num_d++;
                        if (any_N && zcnt > 0) add_zero_gap(rs->open_z_sub, zcnt);
                    }
                    zcnt = 0;
                } else {
                    if (cur_d >= 2) {
                        int64_t bend = col_base + t;
                        for (int a = 0; a < n_cur; a++) {
                            record_block(&cps[cur_act[a]], row_idx, cur_d, bstart,
                                         bend, num_d, any_N ? rs->open_z_sub : NULL, zcnt);
                        }
                    }
                    cur_d = v;
                    if (v >= 2) {
                        bstart = (col_base + t) - zcnt;
                        num_d = 1;
                        if (any_N) {
                            memset(rs->open_z_sub, 0, sizeof(rs->open_z_sub));
                            if (zcnt > 0) add_zero_gap(rs->open_z_sub, zcnt);
                        }
                    }
                    zcnt = 0;
                }
            }
        }
        rs->cur_d = cur_d; rs->block_start = bstart; rs->zeros_since_nz = zcnt; rs->num_d = num_d;
        *first_gt1 = fg1;
        pos = seg_end;

        while (next_close < n_close) {
            int c = close_idx[next_close];
            int64_t rel_end = (cps[c].target_s - row_idx) - col_base;
            if (rel_end <= pos) {
                if (rs->cur_d >= 2) {
                    record_block(&cps[c], row_idx, rs->cur_d, rs->block_start,
                                 col_base + pos, rs->num_d, rs->open_z_sub, rs->zeros_since_nz);
                }
                next_close++;
            } else break;
        }
    }
}

typedef struct {
    int64_t col_base;
    int64_t plen;
    int64_t buf_len;
    int is_final;
    int16_t *in_buf;
    int16_t *work_a;
    int16_t *work_b;
    int left_len[MAX_ROWS];
    int right_len[MAX_ROWS];
    int64_t right_col_base[MAX_ROWS];
    int16_t left_strip[MAX_ROWS][STRIP_CAP];
    int16_t right_strip[MAX_ROWS][STRIP_CAP];
    int needs_seq_fallback;
    int64_t local_first_gt1[MAX_ROWS];
    Checkpoint local_cps[MAX_CPS];
} ChunkJob;

static void execute_chunk_parallel(ChunkJob *job, const Checkpoint *global_cps, int n_cps, int max_rows) {
    memset(job->local_cps, 0, sizeof(Checkpoint) * n_cps);
    for (int c = 0; c < n_cps; c++) {
        job->local_cps[c].target_X = global_cps[c].target_X;
        job->local_cps[c].target_s = global_cps[c].target_s;
        job->local_cps[c].track_N = global_cps[c].track_N;
        job->local_cps[c].track_dist = global_cps[c].track_dist;
    }
    for (int r = 0; r < max_rows; r++) {
        job->local_first_gt1[r] = INT64_MAX;
        job->left_len[r] = 0;
        job->right_len[r] = 0;
    }
    job->needs_seq_fallback = 0;
    if (job->is_final || job->plen < 2 * STRIP_CAP) {
        job->needs_seq_fallback = 1;
        return;
    }

    int64_t plen = job->plen;
    int64_t cur_len = job->buf_len;
    memcpy(job->work_a, job->in_buf, (size_t)cur_len * sizeof(int16_t));

    int collapsed_at = -1;
    int16_t head_a[MAX_ROWS + STRIP_CAP + 8], head_b[MAX_ROWS + STRIP_CAP + 8];
    int16_t tail_a[MAX_ROWS + STRIP_CAP + 8], tail_b[MAX_ROWS + STRIP_CAP + 8];
    int head_len = 0, tail_len = 0;
    int64_t tail_base_offset = 0;

    for (int r = 0; r < max_rows; r++) {
        if (collapsed_at < 0) {
            int sL = -1, sR = -1;
            for (int t = 0; t < STRIP_CAP; t++) if (job->work_a[t] == 1) { sL = t; break; }
            int startR = (int)(plen - STRIP_CAP);
            for (int t = (int)plen - 1; t >= startR; t--) if (job->work_a[t] == 1) { sR = t; break; }
            if (sL < 0 || sR < 0 || sL >= sR) { job->needs_seq_fallback = 1; return; }

            job->left_len[r] = sL + 1;
            memcpy(job->left_strip[r], job->work_a, (size_t)(sL + 1) * sizeof(int16_t));
            int rlen = (int)(plen - (sR + 1));
            job->right_len[r] = rlen;
            job->right_col_base[r] = job->col_base + (sR + 1);
            if (rlen > 0) memcpy(job->right_strip[r], job->work_a + (sR + 1), (size_t)rlen * sizeof(int16_t));

            RowState clean_rs;
            memset(&clean_rs, 0, sizeof(clean_rs));
            clean_rs.cur_d = 1;
            scan_segment(r, job->work_a + (sL + 1), job->col_base + (sL + 1), (int64_t)(sR - sL),
                         &clean_rs, &job->local_first_gt1[r], job->local_cps, n_cps);

            if (r + 1 < max_rows) {
                int64_t nlen = cur_len - 1;
                int16_t rmax = 0;
                const int16_t * __restrict__ src = job->work_a;
                int16_t * __restrict__ dst = job->work_b;
                for (int64_t j = 0; j < nlen; j++) {
                    int16_t a = src[j], b = src[j + 1];
                    int16_t ad = (a >= b) ? (int16_t)(a - b) : (int16_t)(b - a);
                    dst[j] = ad;
                    if (ad > rmax) rmax = ad;
                }
                int16_t *tmp = job->work_a; job->work_a = job->work_b; job->work_b = tmp;
                cur_len = nlen;
                if (rmax <= 1) {
                    collapsed_at = r + 1;
                    int rem_rows = max_rows - collapsed_at;
                    head_len = STRIP_CAP + rem_rows;
                    if (head_len > (int)cur_len) head_len = (int)cur_len;
                    memcpy(head_a, job->work_a, (size_t)head_len * sizeof(int16_t));
                    tail_base_offset = plen - STRIP_CAP;
                    tail_len = (int)(cur_len - tail_base_offset);
                    if (tail_len > STRIP_CAP + rem_rows + 4) tail_len = STRIP_CAP + rem_rows + 4;
                    memcpy(tail_a, job->work_a + tail_base_offset, (size_t)tail_len * sizeof(int16_t));
                }
            }
        } else {
            int sL = -1;
            int limL = STRIP_CAP < head_len ? STRIP_CAP : head_len;
            for (int t = 0; t < limL; t++) if (head_a[t] == 1) { sL = t; break; }
            int rel_plen = (int)(plen - tail_base_offset);
            int sR_rel = -1;
            for (int t = rel_plen - 1; t >= 0; t--) if (tail_a[t] == 1) { sR_rel = t; break; }
            if (sL < 0 || sR_rel < 0) { job->needs_seq_fallback = 1; return; }
            job->left_len[r] = sL + 1;
            memcpy(job->left_strip[r], head_a, (size_t)(sL + 1) * sizeof(int16_t));
            int rlen = rel_plen - (sR_rel + 1);
            job->right_len[r] = rlen;
            job->right_col_base[r] = job->col_base + tail_base_offset + (sR_rel + 1);
            if (rlen > 0) memcpy(job->right_strip[r], tail_a + (sR_rel + 1), (size_t)rlen * sizeof(int16_t));
            if (r + 1 < max_rows) {
                for (int t = 0; t < head_len - 1; t++) head_b[t] = (int16_t)(head_a[t] ^ head_a[t + 1]);
                head_len--;
                memcpy(head_a, head_b, (size_t)head_len * sizeof(int16_t));
                for (int t = 0; t < tail_len - 1; t++) tail_b[t] = (int16_t)(tail_a[t] ^ tail_a[t + 1]);
                tail_len--;
                memcpy(tail_a, tail_b, (size_t)tail_len * sizeof(int16_t));
            }
        }
    }
}

static uint32_t *get_base_primes(uint64_t limit_sqrt, size_t *out_count) {
    uint8_t *is_comp = (uint8_t *)calloc(limit_sqrt + 1, 1);
    size_t cap = (size_t)(limit_sqrt / log((double)limit_sqrt + 2.0) * 1.3) + 100;
    uint32_t *primes = (uint32_t *)malloc(cap * sizeof(uint32_t));
    size_t cnt = 0;
    for (uint64_t i = 3; i <= limit_sqrt; i += 2) {
        if (!is_comp[i]) {
            primes[cnt++] = (uint32_t)i;
            if (i <= limit_sqrt / i)
                for (uint64_t j = i * i; j <= limit_sqrt; j += 2 * i) is_comp[j] = 1;
        }
    }
    free(is_comp);
    *out_count = cnt;
    return primes;
}

int main(int argc, char **argv) {
    uint64_t LIMIT = 1000000000ULL;
    int max_rows_cfg = 350;
    int with_density = 1;
    if (argc >= 2) LIMIT = strtoull(argv[1], NULL, 10);
    if (argc >= 3) max_rows_cfg = atoi(argv[2]);
    if (argc >= 4) with_density = atoi(argv[3]);
    if (max_rows_cfg > MAX_ROWS) max_rows_cfg = MAX_ROWS;

    double t_start = omp_get_wtime();

    Checkpoint cps[MAX_CPS];
    memset(cps, 0, sizeof(cps));
    int n_cps = 0;
    #define ADD_S_CP(SVAL, TRK_N, TRK_D) do { \
        cps[n_cps].target_X = 0; cps[n_cps].target_s = (SVAL); \
        cps[n_cps].track_N = (TRK_N); cps[n_cps].track_dist = (TRK_D); n_cps++; } while(0)
    #define ADD_X_CP(XVAL, TRK_D) do { \
        if ((uint64_t)(XVAL) <= LIMIT) { \
            cps[n_cps].target_X = (int64_t)(XVAL); cps[n_cps].target_s = INT64_MAX; \
            cps[n_cps].track_N = 0; cps[n_cps].track_dist = (TRK_D); n_cps++; } } while(0)

    ADD_X_CP(10000ULL, 0);
    ADD_X_CP(30000ULL, 0);
    ADD_X_CP(100000ULL, 0);
    ADD_X_CP(300000ULL, 0);
    ADD_X_CP(1000000ULL, 0);
    if (with_density && LIMIT >= 2000000ULL) ADD_S_CP(100000, 1, 0);
    ADD_X_CP(3000000ULL, 0);
    if (with_density && LIMIT >= 10000000ULL) ADD_S_CP(500000, 1, 0);
    ADD_X_CP(10000000ULL, 0);
    ADD_X_CP(30000000ULL, 0);
    ADD_X_CP(100000000ULL, 1);
    if (with_density && LIMIT >= 200000000ULL) ADD_S_CP(10000000, 1, 0);
    ADD_X_CP(200000000ULL, 0);
    ADD_X_CP(500000000ULL, 0);
    if (with_density && LIMIT >= 1000000000ULL) ADD_S_CP(50000000, 1, 0);
    ADD_X_CP(1000000000ULL, 1);
    ADD_X_CP(2000000000ULL, 0);
    ADD_X_CP(5000000000ULL, 0);
    ADD_X_CP(10000000000ULL, 1);

    uint64_t limit_sqrt = (uint64_t)sqrt((double)LIMIT) + 10;
    size_t n_base = 0;
    uint32_t *base_primes = get_base_primes(limit_sqrt, &n_base);

    const int64_t OVL = max_rows_cfg + 16;
    const int64_t BUF_CAP = CHUNK_LEN + OVL + 64;

    ChunkJob *jobs = (ChunkJob *)calloc(BATCH_SIZE, sizeof(ChunkJob));
    for (int b = 0; b < BATCH_SIZE; b++) {
        jobs[b].in_buf = (int16_t *)malloc(BUF_CAP * sizeof(int16_t));
        jobs[b].work_a = (int16_t *)malloc(BUF_CAP * sizeof(int16_t));
        jobs[b].work_b = (int16_t *)malloc(BUF_CAP * sizeof(int16_t));
    }
    int16_t *cur_hg = (int16_t *)malloc(BUF_CAP * sizeof(int16_t));

    RowState rstates[MAX_ROWS];
    int64_t first_gt1[MAX_ROWS];
    memset(rstates, 0, sizeof(rstates));
    for (int i = 0; i < MAX_ROWS; i++) first_gt1[i] = INT64_MAX;

    int64_t buf_len = 0, col_base = 0, total_hg = 0;
    int32_t global_H = 0;
    uint64_t prev_prime = 0;
    int next_x_cp = 0;
    while (next_x_cp < n_cps && cps[next_x_cp].target_X == 0) next_x_cp++;
    int next_s_H_cp = 0;
    int batch_cnt = 0;
    int64_t total_chunks = 0, seq_fallbacks = 0;

    #define FLUSH_BATCH() do { \
        if (batch_cnt > 0) { \
            int nb = batch_cnt; \
            _Pragma("omp parallel for schedule(dynamic, 1)") \
            for (int b = 0; b < nb; b++) execute_chunk_parallel(&jobs[b], cps, n_cps, max_rows_cfg); \
            for (int b = 0; b < nb; b++) { \
                ChunkJob *jb = &jobs[b]; \
                if (jb->needs_seq_fallback) { \
                    seq_fallbacks++; \
                    memcpy(jb->work_a, jb->in_buf, (size_t)jb->buf_len * sizeof(int16_t)); \
                    int64_t cl = jb->buf_len; \
                    for (int r = 0; r < max_rows_cfg; r++) { \
                        int64_t rlen = jb->is_final ? cl : jb->plen; \
                        if (rlen <= 0) break; \
                        scan_segment(r, jb->work_a, jb->col_base, rlen, &rstates[r], &first_gt1[r], cps, n_cps); \
                        if (r + 1 < max_rows_cfg && cl >= 2) { \
                            for (int64_t j = 0; j < cl - 1; j++) { \
                                int16_t a = jb->work_a[j], b2 = jb->work_a[j + 1]; \
                                jb->work_b[j] = (a >= b2) ? (int16_t)(a - b2) : (int16_t)(b2 - a); \
                            } \
                            int16_t *tmp = jb->work_a; jb->work_a = jb->work_b; jb->work_b = tmp; \
                            cl--; \
                        } else break; \
                    } \
                } else { \
                    for (int r = 0; r < max_rows_cfg; r++) { \
                        scan_segment(r, jb->left_strip[r], jb->col_base, jb->left_len[r], \
                                     &rstates[r], &first_gt1[r], cps, n_cps); \
                        if (jb->local_first_gt1[r] < first_gt1[r]) first_gt1[r] = jb->local_first_gt1[r]; \
                        if (jb->right_len[r] > 0) { \
                            scan_segment(r, jb->right_strip[r], jb->right_col_base[r], jb->right_len[r], \
                                         &rstates[r], &first_gt1[r], cps, n_cps); \
                        } \
                    } \
                    for (int c = 0; c < n_cps; c++) merge_checkpoint(&cps[c], &jb->local_cps[c], max_rows_cfg); \
                } \
                total_chunks++; \
            } \
            batch_cnt = 0; \
        } \
    } while(0)

    uint8_t *seg = (uint8_t *)malloc(SEG_BYTES);
    uint64_t seg_odds = (uint64_t)SEG_BYTES * 8;
    uint64_t seg_span = seg_odds * 2;
    uint64_t *next_mult = (uint64_t *)malloc(n_base * sizeof(uint64_t));
    for (size_t k = 0; k < n_base; k++) {
        uint64_t p = base_primes[k];
        next_mult[k] = p * p;
    }

    for (uint64_t low = 3; low < LIMIT; low += seg_span) {
        uint64_t high = low + seg_span;
        if (high > LIMIT) high = LIMIT;
        uint64_t count_odds = (high - low + 1) / 2;
        memset(seg, 0, (size_t)((count_odds + 7) / 8));

        for (size_t k = 0; k < n_base; k++) {
            uint64_t p = base_primes[k], m = next_mult[k];
            if (m >= high) { if (p * p >= high) break; continue; }
            uint64_t idx = (m - low) >> 1;
            for (; idx < count_odds; idx += p) seg[idx >> 3] |= (uint8_t)(1u << (idx & 7));
            next_mult[k] = low + (idx << 1);
        }

        for (uint64_t idx = 0; idx < count_odds; idx++) {
            if (!(seg[idx >> 3] & (1u << (idx & 7)))) {
                uint64_t p = low + (idx << 1);
                while (next_x_cp < n_cps && (uint64_t)cps[next_x_cp].target_X <= p) {
                    cps[next_x_cp].target_s = total_hg;
                    cps[next_x_cp].H = global_H;
                    next_x_cp++;
                    while (next_x_cp < n_cps && cps[next_x_cp].target_X == 0) next_x_cp++;
                }
                if (prev_prime != 0) {
                    int16_t g = (int16_t)((p - prev_prime) >> 1);
                    cur_hg[buf_len++] = g;
                    total_hg++;
                    if (g > global_H) global_H = g;
                    while (next_s_H_cp < n_cps) {
                        if (cps[next_s_H_cp].target_X == 0) {
                            if (total_hg == cps[next_s_H_cp].target_s) {
                                cps[next_s_H_cp].H = global_H;
                                next_s_H_cp++;
                            } else break;
                        } else {
                            if (cps[next_s_H_cp].target_s <= total_hg) next_s_H_cp++;
                            else break;
                        }
                    }
                    if (buf_len >= CHUNK_LEN + OVL) {
                        ChunkJob *jb = &jobs[batch_cnt++];
                        jb->col_base = col_base; jb->plen = CHUNK_LEN; jb->buf_len = buf_len; jb->is_final = 0;
                        memcpy(jb->in_buf, cur_hg, (size_t)buf_len * sizeof(int16_t));
                        int64_t rem = buf_len - CHUNK_LEN;
                        memmove(cur_hg, cur_hg + CHUNK_LEN, (size_t)rem * sizeof(int16_t));
                        buf_len = rem; col_base += CHUNK_LEN;
                        if (batch_cnt == BATCH_SIZE) FLUSH_BATCH();
                    }
                }
                prev_prime = p;
            }
        }
    }

    while (next_x_cp < n_cps) {
        if (cps[next_x_cp].target_X > 0 && cps[next_x_cp].target_s == INT64_MAX) {
            cps[next_x_cp].target_s = total_hg;
            cps[next_x_cp].H = global_H;
        }
        next_x_cp++;
    }
    if (buf_len > 0) {
        ChunkJob *jb = &jobs[batch_cnt++];
        jb->col_base = col_base; jb->plen = buf_len; jb->buf_len = buf_len; jb->is_final = 1;
        memcpy(jb->in_buf, cur_hg, (size_t)buf_len * sizeof(int16_t));
    }
    FLUSH_BATCH();

    for (int c = 0; c < n_cps; c++) {
        int D = 0;
        for (int r = 0; r < max_rows_cfg; r++) {
            if (first_gt1[r] < cps[c].target_s - r) D = r + 1;
        }
        cps[c].D = D;
    }

    double elapsed = omp_get_wtime() - t_start;
    printf("=== FINISHED LIMIT=%llu (total_hg=%lld, chunks=%lld, fallbacks=%lld, threads=%d) in %.2f s ===\n",
           (unsigned long long)LIMIT, (long long)total_hg, (long long)total_chunks,
           (long long)seq_fallbacks, omp_get_max_threads(), elapsed);

    printf("\nCHECKPOINTS:\n");
    printf("%12s | %11s | %4s | %4s | %4s | %4s | %11s | %3s/%3s | %4s | %8s | %7s\n",
           "X", "s", "H_s", "B_s", "row", "d", "col(1-idx)", "#d", "#0", "D_s", "T_s", "B/ln(s)");
    for (int c = 0; c < n_cps; c++) {
        Checkpoint *cp = &cps[c];
        int64_t Ts = (int64_t)cp->B * (cp->H - 1);
        double ratio = (double)cp->B / log((double)cp->target_s);
        printf("%12lld | %11lld | %4d | %4d | %4d | %4d | %11lld | %3d/%3d | %4d | %8lld | %7.4f\n",
               (long long)cp->target_X, (long long)cp->target_s, cp->H, cp->B, cp->B_row, cp->B_d,
               (long long)cp->B_col, cp->B_nd, cp->B_n0, cp->D, (long long)Ts, ratio);
    }

    if (with_density) {
        printf("\nDENSITY N_s(k):\n");
        for (int c = 0; c < n_cps; c++) {
            if (!cps[c].track_N) continue;
            printf("N_s(k) for s=%lld (D=%d, H=%d, B=%d):\n",
                   (long long)cps[c].target_s, cps[c].D, cps[c].H, cps[c].B);
            for (int k = 1; k <= MAX_K; k++) {
                if (cps[c].N_k[k] > 0) printf("  k=%2d: %lld\n", k, (long long)cps[c].N_k[k]);
            }
        }
    }

    printf("\nROW DIST:\n");
    for (int c = 0; c < n_cps; c++) {
        if (!cps[c].track_dist) continue;
        printf("DIST X=%lld s=%lld D=%d:\n", (long long)cps[c].target_X, (long long)cps[c].target_s, cps[c].D);
        for (int r = 0; r < max_rows_cfg; r++) {
            if (cps[c].dist_ge16[r] > 0) {
                printf("  row=%3d ge16=%lld (e=%lld,o=%lld) ge20=%lld (e=%lld,o=%lld) ge24=%lld (e=%lld,o=%lld)\n",
                       r,
                       (long long)cps[c].dist_ge16[r], (long long)cps[c].dist_ge16_even[r], (long long)cps[c].dist_ge16_odd[r],
                       (long long)cps[c].dist_ge20[r], (long long)cps[c].dist_ge20_even[r], (long long)cps[c].dist_ge20_odd[r],
                       (long long)cps[c].dist_ge24[r], (long long)cps[c].dist_ge24_even[r], (long long)cps[c].dist_ge24_odd[r]);
            }
        }
    }

    for (int b = 0; b < BATCH_SIZE; b++) {
        free(jobs[b].in_buf); free(jobs[b].work_a); free(jobs[b].work_b);
    }
    free(jobs); free(cur_hg); free(base_primes); free(next_mult); free(seg);
    return 0;
}
"""


def main() -> None:
    parser = argparse.ArgumentParser(description="Laboratorio Proth-Gilbreath a gran escala (10^8..10^10)")
    parser.add_argument("--limit", type=int, default=1_000_000_000, help="Límite de primos X (default: 10^9)")
    parser.add_argument("--max-rows", type=int, default=350, help="Filas máximas a propagar (default: 350)")
    parser.add_argument("--no-density", action="store_true", help="Desactiva conteo exacto N_s(k) para modo turbo")
    args = parser.parse_args()

    cc = shutil.which("gcc") or shutil.which("cc")
    if not cc:
        sys.exit("Error: se requiere gcc/cc con soporte OpenMP para ejecutar el motor C.")

    with tempfile.TemporaryDirectory(prefix="gilbreath_large_") as tmp:
        c_path = Path(tmp) / "engine.c"
        bin_path = Path(tmp) / ("engine.exe" if os.name == "nt" else "engine")
        c_path.write_text(C_SOURCE.lstrip("\n"), encoding="utf-8")
        cmd_cc = [cc, "-O3", "-march=native", "-fopenmp", str(c_path), "-lm", "-o", str(bin_path)]
        subprocess.run(cmd_cc, check=True)
        with_dens = "0" if args.no_density else "1"
        subprocess.run([str(bin_path), str(args.limit), str(args.max_rows), with_dens], check=True)


if __name__ == "__main__":
    main()
