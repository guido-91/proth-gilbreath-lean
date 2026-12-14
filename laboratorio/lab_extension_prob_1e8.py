#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
lab_extension_prob_1e8.py
=========================
Laboratorio C (Proth-Gilbreath · 14/12/2026)

Mide, hasta primos < 10^8 (5 761 453 semihuecos) y fila por fila:
  1. Probabilidad condicional p_i(L) de que un bloque {0, d} (d >= 2, alcanzando d)
     de largo L en la fila i se extienda a L + 1, separando d par y d impar,
     mostrando dependencia en L y el presupuesto de criba 1 / p_i.
  2. Probabilidad condicional de extensión de rachas de ceros en Pascal mod 2
     de b_n = [p_n ≡ 3 (mod 4)] (supercota exacta de la rama par), comparada
     con el modelo de Markov con sesgo de Lemke Oliver-Soundararajan
     (p_stay = 0.443480, medido en < 10^8) y con Bernoulli(0.5).

Uso:
  python lab_extension_prob_1e8.py            # corrida completa hasta 10^8
  python lab_extension_prob_1e8.py --fast     # prueba rápida hasta 10^6
"""

from __future__ import annotations

import argparse
import gc
import time
import numpy as np


def sieve_odd_primes(limit: int) -> np.ndarray:
    """Criba de Eratóstenes vectorizada sobre impares < limit."""
    sieve = np.ones(limit // 2, dtype=bool)
    sieve[0] = False
    r = int(limit ** 0.5)
    for i in range(1, r // 2 + 1):
        if sieve[i]:
            p = 2 * i + 1
            sieve[(p * p) // 2 :: p] = False
    return (2 * np.flatnonzero(sieve) + 1).astype(np.int64)


def sum_subintervals(arr_len: np.ndarray, max_L: int) -> np.ndarray:
    """Devuelve S[L] = sum_{x in arr_len} max(0, x - L + 1) para L = 0..max_L."""
    if arr_len.size == 0:
        return np.zeros(max_L + 1, dtype=np.int64)
    big = arr_len > max_L
    tail_cnt = int(big.sum())
    tail_sum = int(arr_len[big].sum()) if tail_cnt > 0 else 0
    small = arr_len[~big]
    hist = np.bincount(small, minlength=max_L + 1)
    c0 = np.cumsum(hist[::-1])[::-1] + tail_cnt
    c1 = np.cumsum((hist * np.arange(max_L + 1, dtype=np.int64))[::-1])[::-1] + tail_sum
    Ls = np.arange(max_L + 1, dtype=np.int64)
    out = c1 - (Ls - 1) * c0
    out[0] = 0
    return out


def range_cover_count(lo_excl: np.ndarray, hi_incl: np.ndarray, max_L: int) -> np.ndarray:
    """Cuenta #{k : lo_excl[k] < L <= hi_incl[k]} para L = 0..max_L."""
    diff = np.zeros(max_L + 3, dtype=np.int64)
    starts_L = np.minimum(lo_excl + 1, max_L + 1)
    ends_L = np.minimum(hi_incl + 1, max_L + 2)
    np.add.at(diff, starts_L, 1)
    np.add.at(diff, ends_L, -1)
    out = np.cumsum(diff)[: max_L + 1]
    out[0] = 0
    return out


def row_extension_counts(row: np.ndarray, max_L: int = 25):
    """
    Conteo vectorizado exacto en O(n) para bloques {0, d} (d >= 2, alcanzando d),
    separando d par y d impar, para L = 1..max_L:
      N_tot[L] = #{(j, d): j+L < n, [j..j+L-1] es {0,d}-valuado y alcanza d}
      N_ext[L] = #{(j, d): idem y row[j+L] in {0, d}}
    Devuelve (even_tot, even_ext, odd_tot, odd_ext).
    """
    n = row.size
    res = []
    nz_idx = np.flatnonzero(row != 0)
    m = nz_idx.size
    if m == 0:
        z = np.zeros(max_L + 1, dtype=np.int64)
        return z, z.copy(), z.copy(), z.copy()
    nz_val = row[nz_idx]
    if m == 1:
        starts = np.array([0], dtype=np.int64)
        ends = np.array([0], dtype=np.int64)
    else:
        changes = np.flatnonzero(nz_val[1:] != nz_val[:-1]) + 1
        starts = np.empty(changes.size + 1, dtype=np.int64)
        ends = np.empty(changes.size + 1, dtype=np.int64)
        starts[0] = 0
        starts[1:] = changes
        ends[:-1] = changes - 1
        ends[-1] = m - 1

    run_vals = nz_val[starts]
    if m > 1:
        same_next = nz_val[:-1] == nz_val[1:]
        mid_gaps_all = nz_idx[1:] - nz_idx[:-1] - 1
        mid_val_all = nz_val[:-1]
    else:
        same_next = np.zeros(0, dtype=bool)
        mid_gaps_all = np.zeros(0, dtype=np.int64)
        mid_val_all = np.zeros(0, dtype=np.int32)

    for parity in (0, 1):
        mask = (run_vals >= 2) & ((run_vals & 1) == parity)
        if not mask.any():
            z = np.zeros(max_L + 1, dtype=np.int64)
            res.extend([z, z.copy()])
            continue
        s_f = starts[mask]
        e_f = ends[mask]
        left_pos = np.where(s_f == 0, 0, nz_idx[np.maximum(s_f - 1, 0)] + 1)
        right_pos = np.where(e_f == m - 1, n - 1, nz_idx[np.minimum(e_f + 1, m - 1)] - 1)
        M = right_pos - left_pos + 1
        z_left = nz_idx[s_f] - left_pos
        z_right = right_pos - nz_idx[e_f]

        if m > 1:
            mmask = same_next & (mid_val_all >= 2) & ((mid_val_all & 1) == parity) & (mid_gaps_all > 0)
            z_mid = mid_gaps_all[mmask]
        else:
            z_mid = np.zeros(0, dtype=np.int64)

        tot_all = (
            sum_subintervals(M, max_L)
            - sum_subintervals(z_left[z_left > 0], max_L)
            - sum_subintervals(z_right[z_right > 0], max_L)
            - sum_subintervals(z_mid, max_L)
        )
        non_ext_all = range_cover_count(z_right, M, max_L)
        at_end = right_pos == n - 1
        if at_end.any():
            end_excl = range_cover_count(z_right[at_end], M[at_end], max_L)
        else:
            end_excl = np.zeros(max_L + 1, dtype=np.int64)
        res.extend([tot_all - end_excl, tot_all - non_ext_all])
    return tuple(res)


def binary_zero_run_ext_counts(bits: np.ndarray, max_L: int = 22):
    """Conteo exacto de rachas de ceros de largo L (con j+L < n) y extensiones a 0."""
    n = bits.size
    nz_idx = np.flatnonzero(bits != 0)
    if nz_idx.size == 0:
        Ls = np.arange(max_L + 1, dtype=np.int64)
        tot = np.maximum(0, n - Ls)
        tot[0] = 0
        return tot, tot.copy()
    runs_mid = np.diff(nz_idx) - 1 if nz_idx.size > 1 else np.zeros(0, dtype=np.int64)
    runs_mid = runs_mid[runs_mid > 0]
    end_run = int(n - 1 - nz_idx[-1])
    parts = [runs_mid]
    if nz_idx[0] > 0:
        parts.append(np.array([nz_idx[0]], dtype=np.int64))
    if end_run > 0:
        parts.append(np.array([end_run], dtype=np.int64))
    all_runs = np.concatenate(parts) if any(p.size > 0 for p in parts) else np.zeros(0, dtype=np.int64)
    tot_all = sum_subintervals(all_runs, max_L)
    non_ext = range_cover_count(np.zeros_like(all_runs), all_runs, max_L)
    if end_run > 0:
        end_excl = range_cover_count(np.array([0], dtype=np.int64), np.array([end_run], dtype=np.int64), max_L)
    else:
        end_excl = np.zeros(max_L + 1, dtype=np.int64)
    return tot_all - end_excl, tot_all - non_ext


def main() -> None:
    parser = argparse.ArgumentParser(description="Laboratorio C: probabilidad condicional de extensión de bloques {0, d}")
    parser.add_argument("--fast", action="store_true", help="Prueba rápida con primos < 10^6")
    parser.add_argument("--seed", type=int, default=20261214, help="Semilla para Markov LOS y Bernoulli(0.5)")
    parser.add_argument("--trials", type=int, default=3, help="Corridas en Markov LOS y Bernoulli(0.5)")
    args = parser.parse_args()

    limit = 1_000_000 if args.fast else 100_000_000
    max_L = 22
    n_bin_rows = 40 if args.fast else 135

    t0 = time.perf_counter()
    odd_p = sieve_odd_primes(limit)
    b_primes = ((odd_p % 4) == 3).astype(np.uint8)
    hg = ((odd_p[1:] - odd_p[:-1]) // 2).astype(np.int32)
    n_hg = hg.size
    del odd_p
    gc.collect()

    row1_b = b_primes[1:] ^ b_primes[:-1]
    p_stay = float((row1_b == 0).mean())
    del b_primes
    gc.collect()

    print(f"Primos impares < {limit:,}: n_hg = {n_hg:,}, p_stay(mod 4) = {p_stay:.6f}")

    # Parte 1: bloques {0, d} en halfGaps reales
    max_rows = 200
    even_tot = np.zeros((max_rows, max_L + 1), dtype=np.int64)
    even_ext = np.zeros((max_rows, max_L + 1), dtype=np.int64)
    odd_tot = np.zeros((max_rows, max_L + 1), dtype=np.int64)
    odd_ext = np.zeros((max_rows, max_L + 1), dtype=np.int64)
    frac_zero = np.zeros(max_rows, dtype=np.float64)

    cur = hg
    collapse_row = max_rows
    for i in range(max_rows):
        frac_zero[i] = float((cur == 0).mean())
        if int(cur.max()) <= 1:
            collapse_row = i
            break
        even_tot[i], even_ext[i], odd_tot[i], odd_ext[i] = row_extension_counts(cur, max_L=max_L)
        cur = np.abs(cur[1:] - cur[:-1])
    del cur, hg
    gc.collect()

    print(f"Colapso a {{0,1}} en fila {collapse_row} (parte entera en {time.perf_counter()-t0:.2f} s)")
    print("\n--- PARTE 1: p_i(L >= 4) y presupuesto 1/p_i por fila (d par vs d impar) ---")
    print(f"{'i':>3} | {'%zero':>6} | {'p_par':>7} {'1/p_p':>6} | {'p_imp':>7} {'1/p_i':>6} | {'p_all':>7} {'1/p_a':>6}")
    for i in range(min(collapse_row, 41)):
        if i <= 15 or i % 5 == 0:
            te, ee = even_tot[i, 4:].sum(), even_ext[i, 4:].sum()
            to, eo = odd_tot[i, 4:].sum(), odd_ext[i, 4:].sum()
            ta, ea = te + to, ee + eo
            pe = ee / te if te >= 20 else float("nan")
            po = eo / to if to >= 20 else float("nan")
            pa = ea / ta if ta >= 20 else float("nan")
            print(f"{i:3d} | {100*frac_zero[i]:5.2f}% | {pe:7.4f} {1/pe:6.3f} | {po:7.4f} {1/po:6.3f} | {pa:7.4f} {1/pa:6.3f}")

    # Parte 2: Pascal mod 2 de b_n vs Markov LOS vs Bernoulli(0.5)
    pr_tot = np.zeros((n_bin_rows, max_L + 1), dtype=np.int64)
    pr_ext = np.zeros((n_bin_rows, max_L + 1), dtype=np.int64)
    cur = row1_b.copy()
    for i in range(n_bin_rows):
        pr_tot[i], pr_ext[i] = binary_zero_run_ext_counts(cur, max_L)
        if i < n_bin_rows - 1:
            cur = cur[1:] ^ cur[:-1]
    del cur, row1_b
    gc.collect()

    rng = np.random.default_rng(args.seed)
    mk_tot = np.zeros((n_bin_rows, max_L + 1), dtype=np.int64)
    mk_ext = np.zeros((n_bin_rows, max_L + 1), dtype=np.int64)
    bn_tot = np.zeros((n_bin_rows, max_L + 1), dtype=np.int64)
    bn_ext = np.zeros((n_bin_rows, max_L + 1), dtype=np.int64)

    for _ in range(args.trials):
        cur = (rng.random(n_hg) >= p_stay).astype(np.uint8)
        for i in range(n_bin_rows):
            tc, ec = binary_zero_run_ext_counts(cur, max_L)
            mk_tot[i] += tc
            mk_ext[i] += ec
            if i < n_bin_rows - 1:
                cur = cur[1:] ^ cur[:-1]
        del cur

    for _ in range(args.trials):
        cur = (rng.random(n_hg) >= 0.5).astype(np.uint8)
        for i in range(n_bin_rows):
            tc, ec = binary_zero_run_ext_counts(cur, max_L)
            bn_tot[i] += tc
            bn_ext[i] += ec
            if i < n_bin_rows - 1:
                cur = cur[1:] ^ cur[:-1]
        del cur

    print("\n--- PARTE 2: Pascal mod 2 (rachas de ceros, L >= 4) Primos vs Markov LOS vs Bernoulli(0.5) ---")
    print(f"{'i':>3} | {'Pr(>=4)':>7} {'1/p_Pr':>6} | {'Mk(>=4)':>7} {'1/p_Mk':>6} | {'Bn(>=4)':>7}")
    for i in [0, 1, 2, 3, 4, 8, 16, 32, 64, 128]:
        if i < n_bin_rows:
            pp = pr_ext[i, 4:].sum() / pr_tot[i, 4:].sum()
            pm = mk_ext[i, 4:].sum() / mk_tot[i, 4:].sum()
            pb = bn_ext[i, 4:].sum() / bn_tot[i, 4:].sum()
            print(f"{i:3d} | {pp:7.4f} {1/pp:6.3f} | {pm:7.4f} {1/pm:6.3f} | {pb:7.4f}")

    print(f"\nFinalizado en {time.perf_counter()-t0:.2f} s")


if __name__ == "__main__":
    main()
