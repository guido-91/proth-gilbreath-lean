import ProthGilbreath.FilaUno

/-! # Parte 10: diagonales de ceros y erosión del borde de un pico

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 10. Diagonales de ceros y erosión del borde de un pico

    1. `diag_zero_row`: si hay `L` ceros a lo largo de una diagonal hacia
       abajo-izquierda, la fila donde empieza la diagonal tiene `L` ceros
       seguidos. Vale para valores naturales cualesquiera.
    2. Con el axioma (ii), los vecinos izquierdos del borde del cono de un pico
       no pueden ser todos `0` durante `L` filas seguidas
       (`left_neighbor_nonzero`).
    3. Si a la izquierda del pico los datos son `≤ D`, el exceso del borde
       izquierdo sobre `D` baja al menos `1` cada `L` filas
       (`spike_left_edge_erosion`), y el borde cae a `≤ D` en a lo sumo
       `L·(H − D)` filas (`spike_left_edge_absorbed`), con `H` la altura del
       pico. El borde derecho es simétrico. El interior del cono no está
       cubierto por esta parte.
    ═══════════════════════════════════════════════════════════════════════ -/

/-- **Diagonal de ceros ⇒ bloque de ceros.** Si `a(i+t, c+L−t) = 0` para `t < L`, entonces
    `a(i, c+1), …, a(i, c+L)` son todos `0`. -/
theorem diag_zero_row (a : List Nat) (i : Nat) :
    ∀ (L c : Nat), c + L + i ≤ a.length →
      (∀ t, t < L → arr a (i + t) (c + L - t) = 0) →
      ∀ t, t < L → arr a i (c + 1 + t) = 0
  | 0, _, _, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | L + 1, c, hlen, hd, t, ht => by
      -- La diagonal un lugar a la izquierda, un elemento más corta, también es de ceros.
      have hnew : ∀ s, s < L → arr a (i + s) (c + L - s) = 0 := by
        intro s hs
        have h1 := hd (s + 1) (by omega)
        have h0 := hd s (by omega)
        have hrec := arr_succ a (i + s) (c + L - s) (by omega) (by omega)
        rw [show c + (L + 1) - (s + 1) = c + L - s by omega,
          show i + (s + 1) = i + s + 1 by omega] at h1
        rw [show c + (L + 1) - s = c + L - s + 1 by omega] at h0
        rw [h1, h0] at hrec
        unfold absDiff at hrec
        split at hrec <;> omega
      by_cases htL : t = L
      · have h := hd 0 (by omega)
        rw [Nat.add_zero, Nat.sub_zero, show c + (L + 1) = c + 1 + L by omega] at h
        rw [htL]
        exact h
      · exact diag_zero_row a i L c (by omega) hnew t (by omega)

/-- Exceso del borde izquierdo del cono del pico en la columna `j`, en la fila `i`, sobre `D`. -/
def edgeExcess (a : List Nat) (j D i : Nat) : Nat := arr a i (j - i) - D

/-- Un paso: el exceso del borde no crece si el vecino izquierdo es `≤ D`. -/
theorem edge_step_mono {a : List Nat} {j D i : Nat} (hlen : j ≤ a.length) (hi : i + 1 < j)
    (hb : arr a i (j - i - 1) ≤ D) :
    edgeExcess a j D (i + 1) ≤ edgeExcess a j D i := by
  unfold edgeExcess
  have h := arr_succ a i (j - i - 1) (by omega) (by omega)
  rw [show j - i - 1 + 1 = j - i by omega] at h
  rw [show j - (i + 1) = j - i - 1 by omega, h]
  unfold absDiff
  split <;> omega

/-- Un paso: si además el vecino izquierdo es `≥ 1`, el exceso baja al menos `1`. -/
theorem edge_step_hit {a : List Nat} {j D i : Nat} (hlen : j ≤ a.length) (hi : i + 1 < j)
    (hb : arr a i (j - i - 1) ≤ D) (h1 : 1 ≤ arr a i (j - i - 1)) :
    edgeExcess a j D (i + 1) ≤ edgeExcess a j D i - 1 := by
  unfold edgeExcess
  have h := arr_succ a i (j - i - 1) (by omega) (by omega)
  rw [show j - i - 1 + 1 = j - i by omega] at h
  rw [show j - (i + 1) = j - i - 1 by omega, h]
  unfold absDiff
  split <;> omega

/-- El exceso del borde no crece a lo largo de varias filas. -/
theorem edge_mono {a : List Nat} {j D : Nat} (hlen : j ≤ a.length)
    (hb : ∀ i, i + 1 < j → arr a i (j - i - 1) ≤ D) (x : Nat) :
    ∀ r, x + r < j → edgeExcess a j D (x + r) ≤ edgeExcess a j D x
  | 0, _ => Nat.le_refl _
  | r + 1, h => by
      have h1 := edge_step_mono hlen (i := x + r) (by omega) (hb (x + r) (by omega))
      have h2 := edge_mono hlen hb x r (by omega)
      rw [show x + (r + 1) = x + r + 1 by omega]
      omega

/-- Un bloque de `L` filas con algún vecino `≥ 1` baja el exceso al menos `1`. -/
theorem edge_block {a : List Nat} {j D L : Nat} (hlen : j ≤ a.length)
    (hb : ∀ i, i + 1 < j → arr a i (j - i - 1) ≤ D) (i : Nat) (hi : i + L + 1 ≤ j)
    (hit : ∃ t, t < L ∧ 1 ≤ arr a (i + t) (j - (i + t) - 1)) :
    edgeExcess a j D (i + L) ≤ edgeExcess a j D i - 1 := by
  obtain ⟨t, ht, h1⟩ := hit
  have hs := edge_step_hit hlen (i := i + t) (by omega) (hb (i + t) (by omega)) h1
  have hm1 := edge_mono hlen hb (i + t + 1) (L - t - 1) (by omega)
  have hm2 := edge_mono hlen hb i t (by omega)
  rw [show i + t + 1 + (L - t - 1) = i + L by omega] at hm1
  omega

/-- Con el axioma (ii), los vecinos izquierdos del borde no son todos `0` en `L` filas seguidas. -/
theorem left_neighbor_nonzero {a : List Nat} {N L j : Nat} (hN : a.length = N)
    (hZ : NoLongZeroBlock a N L) (hj : j ≤ N) (i : Nat) (hi : i + L + 1 ≤ j) :
    ∃ t, t < L ∧ 1 ≤ arr a (i + t) (j - (i + t) - 1) := by
  unfold NoLongZeroBlock at hZ
  refine Classical.byContradiction fun hno => hZ ?_
  have hzero : ∀ t, t < L → arr a (i + t) (j - i - 1 - L + L - t) = 0 := by
    intro t ht
    have hn : ¬ 1 ≤ arr a (i + t) (j - (i + t) - 1) := fun h => hno ⟨t, ht, h⟩
    rw [show j - i - 1 - L + L - t = j - (i + t) - 1 by omega]
    omega
  have hrow := diag_zero_row a i L (j - i - 1 - L) (by omega) hzero
  exact ⟨i, j - i - 1 - L + 1, by omega, by omega, by omega, fun t ht => hrow t ht⟩

/-- Si los datos a la izquierda de la columna `j` son `≤ D`, todo el triángulo a la izquierda
    del cono también lo es. -/
theorem arr_le_of_prefix {a : List Nat} {j D : Nat} (hlen : j ≤ a.length)
    (hpre : ∀ x, 1 ≤ x → x < j → arr a 0 x ≤ D) :
    ∀ i x, 1 ≤ x → x + i < j → arr a i x ≤ D
  | 0, x, hx, hxj => hpre x hx (by omega)
  | i + 1, x, hx, hxj => by
      rw [arr_succ a i x hx (by omega)]
      exact absDiff_le_of_le (arr_le_of_prefix hlen hpre i x hx (by omega))
        (arr_le_of_prefix hlen hpre i (x + 1) (by omega) (by omega))

/-- **Erosión del borde izquierdo.** Con el axioma (ii) y datos `≤ D` a la izquierda del pico,
    el exceso del borde sobre `D` baja al menos `1` cada `L` filas. -/
theorem spike_left_edge_erosion {a : List Nat} {N L D j : Nat} (hN : a.length = N)
    (hL : 1 ≤ L) (hZ : NoLongZeroBlock a N L) (hj : j ≤ N)
    (hpre : ∀ x, 1 ≤ x → x < j → arr a 0 x ≤ D) :
    ∀ n, n * L + 1 ≤ j → edgeExcess a j D (n * L) ≤ edgeExcess a j D 0 - n
  | 0, _ => by simp
  | n + 1, hn => by
      have hnL : (n + 1) * L = n * L + L := by rw [Nat.add_mul, Nat.one_mul]
      rw [hnL] at hn ⊢
      have ih := spike_left_edge_erosion hN hL hZ hj hpre n (by omega)
      have hb : ∀ i, i + 1 < j → arr a i (j - i - 1) ≤ D := fun i hi =>
        arr_le_of_prefix (by omega) hpre i (j - i - 1) (by omega) (by omega)
      have hblk := edge_block (by omega) hb (n * L) (by omega)
        (left_neighbor_nonzero hN hZ hj (n * L) (by omega))
      omega

/-- **El borde izquierdo de un pico se absorbe.** Si el pico tiene altura `H = a_j` y hay lugar
    (`(H − D)·L + 1 ≤ j`), después de `(H − D)·L` filas el borde izquierdo vale `≤ D`. -/
theorem spike_left_edge_absorbed {a : List Nat} {N L D j : Nat} (hN : a.length = N)
    (hL : 1 ≤ L) (hZ : NoLongZeroBlock a N L) (hj : j ≤ N)
    (hpre : ∀ x, 1 ≤ x → x < j → arr a 0 x ≤ D)
    (hroom : (arr a 0 j - D) * L + 1 ≤ j) :
    arr a ((arr a 0 j - D) * L) (j - (arr a 0 j - D) * L) ≤ D := by
  have h := spike_left_edge_erosion hN hL hZ hj hpre (arr a 0 j - D) hroom
  unfold edgeExcess at h
  rw [Nat.sub_zero] at h
  omega

end ProthGilbreath
