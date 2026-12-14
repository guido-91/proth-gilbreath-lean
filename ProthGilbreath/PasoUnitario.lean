import ProthGilbreath.Absorcion

/-! # Parte 14: paso unitario y separación (Lema 3.11 de CHT)

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 14. Paso unitario y separación (Lema 3.11 de CHT)
    ═══════════════════════════════════════════════════════════════════════

    Propuesta de Gemini (14/12/2026), integrada por Claude. Es la versión
    determinista del Lema 3.11 (Separación) de Chase–Hunter–Tao: fijados
    `a_j, …, a_{j+i−1}`, la celda `(i, j)` cambia exactamente en 1 cuando el
    extremo derecho `a_{j+i}` cambia en 1. Por lo tanto, para todo `d ≥ 2`, los
    valores del extremo derecho que hacen `{0, d}`-valuada la celda forman un
    conjunto sin enteros consecutivos (2-separado).

    Uso: en modelos aleatorios con la hipótesis (ii) del Teorema 1.3 de CHT,
    esto da `B_s = O(log s)` casi seguramente; con `linear_absorption` (Parte 13)
    se recupera el Teorema 1.2 de CHT. Para los primos, la hipótesis análoga
    (no conspiración condicional) sigue abierta.
-/

/-- Un paso de `absDiff`: si `u` y `v` difieren en 1, `|c − u|` y `|c − v|`
    también difieren en 1 (no hay enteros estrictamente entre `u` y `v`). -/
theorem absDiff_unit_step_right (c u v : Nat) (h : absDiff u v = 1) :
    absDiff (absDiff c u) (absDiff c v) = 1 := by
  unfold absDiff at h ⊢
  split at h <;> (repeat' split) <;> omega

/-- Paso unitario iterado: si dos listas de igual longitud coinciden en
    `t, …, t + i − 1` y difieren en 1 en `t + i`, sus `i`-ésimas iteraciones
    difieren en exactamente 1 en la posición `t`. -/
theorem diffIter_unit_step_right : ∀ (i : Nat) (u v : List Nat) (t : Nat),
    u.length = v.length →
    t + i < u.length →
    (∀ k, k < i → u.getD (t + k) 0 = v.getD (t + k) 0) →
    absDiff (u.getD (t + i) 0) (v.getD (t + i) 0) = 1 →
    absDiff ((diffIter i u).getD t 0) ((diffIter i v).getD t 0) = 1
  | 0, u, v, t, _, _, _, hstep => by
      simp only [diffIter, Nat.add_zero] at hstep ⊢
      exact hstep
  | i + 1, u, v, t, huv, hbound, heq, hstep => by
      simp only [diffIter]
      apply diffIter_unit_step_right i (diffList u) (diffList v) t
      · rw [diffList_length, diffList_length, huv]
      · rw [diffList_length]; omega
      · intro k hk
        rw [diffList_getD u (t + k) (by omega), diffList_getD v (t + k) (by omega)]
        rw [heq k (by omega)]
        rw [show t + k + 1 = t + (k + 1) by omega, heq (k + 1) (by omega)]
      · rw [diffList_getD u (t + i) (by omega), diffList_getD v (t + i) (by omega)]
        rw [heq i (by omega)]
        rw [show t + i + 1 = t + (i + 1) by omega]
        exact absDiff_unit_step_right _ _ _ hstep

/-- Versión con `arr` (columna `j` indexada desde 1). -/
theorem arr_unit_step_right {u v : List Nat} {i j : Nat}
    (huv : u.length = v.length) (hbound : j - 1 + i < u.length)
    (heq : ∀ k, k < i → u.getD (j - 1 + k) 0 = v.getD (j - 1 + k) 0)
    (hstep : absDiff (u.getD (j - 1 + i) 0) (v.getD (j - 1 + i) 0) = 1) :
    absDiff (arr u i j) (arr v i j) = 1 :=
  diffIter_unit_step_right i u v (j - 1) huv hbound heq hstep

/-- **Separación (Lema 3.11 de CHT, caso `{0, d}`).** Con el mismo contexto a la
    izquierda y extremos derechos que difieren en 1, la celda `(i, j)` no puede
    ser `{0, d}`-valuada en ambas listas, para ningún `d ≥ 2` ni profundidad `i`. -/
theorem not_both_in_twoValued_of_unit_step {u v : List Nat} {i j d : Nat}
    (hd : 2 ≤ d) (huv : u.length = v.length) (hbound : j - 1 + i < u.length)
    (heq : ∀ k, k < i → u.getD (j - 1 + k) 0 = v.getD (j - 1 + k) 0)
    (hstep : absDiff (u.getD (j - 1 + i) 0) (v.getD (j - 1 + i) 0) = 1)
    (hu : arr u i j = 0 ∨ arr u i j = d)
    (hv : arr v i j = 0 ∨ arr v i j = d) : False := by
  have h1 := arr_unit_step_right huv hbound heq hstep
  unfold absDiff at h1
  rcases hu with h | h <;> rcases hv with h' | h' <;>
    rw [h, h'] at h1 <;> split at h1 <;> omega

end ProthGilbreath
