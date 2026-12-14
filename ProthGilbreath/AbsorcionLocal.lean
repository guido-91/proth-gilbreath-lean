import ProthGilbreath.Densidad

/-! # Parte 17: absorción lineal local, la hipótesis sólo en las filas de arriba

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 17. Absorción lineal local: la hipótesis sólo en las filas de arriba
    ═══════════════════════════════════════════════════════════════════════

    La absorción lineal (Parte 13) pide la cota de bloques bivaluados en TODO el
    array. Alcanza con pedirla en las filas `i ≤ T = B·(H − 1)`: cada celda de la
    fila `T` depende sólo de una ventana de `T + 1` datos, cuyo triángulo vive en
    esas filas, y debajo de la fila `T` el máximo no crece.

    Para los primos, con los tamaños reales (`H_s ≈ log² s`, `B_s ≈ 1,6·ln s`),
    `T` es del orden de `log³ s`: la hipótesis queda confinada a una franja
    poco profunda del triángulo (hasta `10⁸`, `T ≤ 2725` frente a `s ≈ 5,8·10⁶`).
-/

/-- **Cota de bloques bivaluados hasta la fila `T`.** Como `TwoValuedBlockBound`,
    pero sólo para las filas `i ≤ T`. -/
def TwoValuedBlockBoundBelow (a : List Nat) (B T : Nat) : Prop :=
  ∀ i α β j d, i ≤ T → 2 ≤ d → 1 ≤ α → α ≤ j → j ≤ β → β + i ≤ a.length →
    arr a i j = d → (∀ x, α ≤ x → x ≤ β → arr a i x = 0 ∨ arr a i x = d) →
    β + 1 - α ≤ B

/-- La cota global implica la local. -/
theorem twoValuedBlockBoundBelow_of_global {a : List Nat} {B : Nat} (h : TwoValuedBlockBound a B)
    (T : Nat) : TwoValuedBlockBoundBelow a B T :=
  fun i α β j d _ hd hα hαj hjβ hlen hv hrow => h i α β j d hd hα hαj hjβ hlen hv hrow

/-- Las iteraciones conmutan con `drop`. -/
theorem diffIter_drop : ∀ (m i : Nat) (l : List Nat), diffIter i (l.drop m) = (diffIter i l).drop m
  | 0, _, _ => rfl
  | m + 1, i, l => by
      rw [← List.tail_drop, ← diffIter_tail, diffIter_drop m i l, List.tail_drop]

/-- Correr el comienzo de la fila inicial corre todas las columnas. -/
theorem arr_drop (a : List Nat) (m i j : Nat) (hj : 1 ≤ j) :
    arr (a.drop m) i j = arr a i (j + m) := by
  unfold arr
  rw [diffIter_drop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show m + (j - 1) = j + m - 1 by omega]

/-- Recortar el final de la fila inicial no cambia las celdas que dependen sólo de lo que queda. -/
theorem arr_take (a : List Nat) (n i j : Nat) (hj : 1 ≤ j) (hji : j + i ≤ n) :
    arr (a.take n) i j = arr a i j := by
  unfold arr
  rw [show n = (n - i) + i by omega, diffIter_take, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_take]
  have : j - 1 < n - i := by omega
  simp [this]

/-- Si toda la fila `T` está acotada por `1`, también lo están las filas siguientes. -/
theorem rows_le_one_of_row {a : List Nat} {T : Nat} (h : ∀ x, arr a T x ≤ 1) :
    ∀ i x, T ≤ i → arr a i x ≤ 1 := by
  intro i x hi
  have hmem : ∀ y ∈ diffIter T a, y ≤ 1 := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hy
    have := h (t + 1)
    unfold arr at this
    rw [show t + 1 - 1 = t by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] at this
    simpa using this
  have e : arr a i x = arr (diffIter T a) (i - T) x := by
    unfold arr
    rw [← diffIter_add, show T + (i - T) = i by omega]
  rw [e]
  exact arr_le hmem _ _

/-- **Absorción lineal local.** Si los datos están acotados por `H` y los bloques
    bivaluados de las filas `i ≤ B·(H − 1)` miden `≤ B`, todas las filas
    `i ≥ B·(H − 1)` están en `{0, 1}`. -/
theorem linear_absorption_local {a : List Nat} {H B : Nat} (hH : ∀ x ∈ a, x ≤ H)
    (hB : TwoValuedBlockBoundBelow a B (B * (H - 1))) :
    ∀ i x, B * (H - 1) ≤ i → arr a i x ≤ 1 := by
  apply rows_le_one_of_row
  intro x
  -- La celda `(T, x)` sólo depende de la ventana `a[x−1 … x−1+T]`.
  have key : ∀ x, 1 ≤ x → arr a (B * (H - 1)) x ≤ 1 := by
    intro x hx
    generalize hT : B * (H - 1) = T at hB ⊢
    let w := (a.drop (x - 1)).take (T + 1)
    have hw : ∀ i y, 1 ≤ y → y + i ≤ T + 1 → arr w i y = arr a i (y + (x - 1)) := by
      intro i y hy hyi
      show arr ((a.drop (x - 1)).take (T + 1)) i y = _
      rw [arr_take _ _ _ _ hy hyi, arr_drop _ _ _ _ hy]
    have hwlen : w.length = min (T + 1) (a.length - (x - 1)) := by
      show ((a.drop (x - 1)).take (T + 1)).length = _
      rw [List.length_take, List.length_drop]
    have hHw : ∀ z ∈ w, z ≤ H := fun z hz =>
      hH z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
    have hBw : TwoValuedBlockBound w B := by
      intro i α β j d hd hα hαj hjβ hlen hv hrow
      rw [hwlen] at hlen
      have h1 := hB i (α + (x - 1)) (β + (x - 1)) (j + (x - 1)) d (by omega) hd (by omega)
        (by omega) (by omega) (by omega)
        (by rw [← hw i j (by omega) (by omega)]; exact hv)
        (by
          intro z hz1 hz2
          rw [show z = (z - (x - 1)) + (x - 1) by omega, ← hw i (z - (x - 1)) (by omega) (by omega)]
          exact hrow _ (by omega) (by omega))
      omega
    have habs := linear_absorption hHw hBw T 1 (by omega)
    rw [hw T 1 (Nat.le_refl _) (by omega), show 1 + (x - 1) = x by omega] at habs
    exact habs
  cases x with
  | zero => rw [arr_zero_col]; exact key 1 (Nat.le_refl _)
  | succ x => exact key (x + 1) (by omega)

/-- **Hipótesis local para los primos.** A partir de `K₀`, las primeras `s`
    semibrechas cumplen la cota de bloques sólo en las filas `≤ B·(H − 1)`, con
    `B·(H − 1) ≤ s − 1`. -/
def HalfGapsLocalAbsorption (K₀ : Nat) : Prop :=
  ∀ s, K₀ < s → ∃ H B, (∀ x ∈ halfGaps s, x ≤ H) ∧
    TwoValuedBlockBoundBelow (halfGaps s) B (B * (H - 1)) ∧ B * (H - 1) ≤ s - 1

/-- La hipótesis global de la Parte 13 implica la local. -/
theorem halfGapsLocalAbsorption_of_linear {K₀ : Nat} (h : HalfGapsLinearAbsorption K₀) :
    HalfGapsLocalAbsorption K₀ := by
  intro s hs
  obtain ⟨H, B, hH, hB, hHB⟩ := h s hs
  exact ⟨H, B, hH, twoValuedBlockBoundBelow_of_global hB _, hHB⟩

/-- **Reducción local, sin `sorry`.** Basta la cota de bloques en las filas de arriba. -/
theorem gilbreath_of_local_absorption (h : HalfGapsLocalAbsorption 40) : GilbreathConjecture := by
  apply gilbreath_of_halfGaps
  intro s hs
  by_cases hle : s ≤ 40
  · exact halfGapsUpTo_40 s (by omega) hs
  · obtain ⟨H, B, hH, hB, hHB⟩ := h s (by omega)
    exact linear_absorption_local hH hB (s - 1) 1 hHB

end ProthGilbreath
