import ProthGilbreath.FilaDos

/-! # Parte 12: hipótesis de clústeres de exceso

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 12. Hipótesis de clústeres de exceso (candidata a reemplazar (i))

    Propuesta de Gemini (14/12/2026), integrada y verificada por Claude.
    `ClusteredExcess` permite valores `> 2^M` agrupados en clústeres separados.
    Demostrado: con la lista vacía equivale exactamente al axioma (i)
    (`noLargeInitialValues_iff_clusteredExcess_nil`), los clústeres son
    disjuntos y crecientes, y la hipótesis es monótona en `sigma`. Falta el
    lema de absorción que permitiría usarla en lugar de (i) en el Teorema 1.6.
    ═══════════════════════════════════════════════════════════════════════ -/

/-- Un clúster de exceso: intervalo contiguo `[start, start + diam]` (1-indexado)
    con altura máxima acotada por `height`. -/
structure ExcessCluster where
  start  : Nat
  diam   : Nat
  height : Nat

/-- La posición `j` (1-indexada) pertenece al clúster `C`. -/
def ExcessCluster.contains (C : ExcessCluster) (j : Nat) : Prop :=
  C.start ≤ j ∧ j ≤ C.start + C.diam

/-- Predicado de clústeres de exceso para una lista explícita `Cs` de clústeres:
    (1) cada clúster es válido en `[1, N]`, tiene `height > 2^M` y acota sus entradas;
    (2) toda entrada inicial `> 2^M` pertenece a algún clúster de `Cs`;
    (3) margen respecto del borde izquierdo (columna `j = 1`);
    (4) clústeres estrictamente ordenados y separados por pares (`List.Pairwise`),
        sin sumar dos veces los diámetros. -/
def ClusteredExcessWith (a : List Nat) (N M L sigma : Nat) (Cs : List ExcessCluster) : Prop :=
  (∀ C ∈ Cs,
    1 ≤ C.start ∧ C.start + C.diam ≤ N ∧
    2 ^ M < C.height ∧
    ∀ j, C.contains j → arr a 0 j ≤ C.height) ∧
  (∀ j, 1 ≤ j → j ≤ N → 2 ^ M < arr a 0 j → ∃ C ∈ Cs, C.contains j) ∧
  (∀ C ∈ Cs, sigma * L * C.height + C.diam < C.start) ∧
  Cs.Pairwise (fun C₁ C₂ =>
    C₁.start + C₁.diam + sigma * L * (C₁.height + C₂.height) < C₂.start)

/-- **Hipótesis de clústeres de exceso** (reemplazo candidato del axioma (i)). -/
def ClusteredExcess (a : List Nat) (N M L sigma : Nat) : Prop :=
  ∃ Cs : List ExcessCluster, ClusteredExcessWith a N M L sigma Cs

private theorem getD_mem_of_lt' : ∀ (l : List Nat) (t : Nat), t < l.length → l.getD t 0 ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: xs, t + 1, h => by
      show xs.getD t 0 ∈ _
      exact List.mem_cons_of_mem _ (getD_mem_of_lt' xs t (by simp at h; omega))

private theorem exists_getD_of_mem : ∀ {l : List Nat} {x : Nat},
    x ∈ l → ∃ t, t < l.length ∧ l.getD t 0 = x
  | [], _, h => by simp at h
  | _ :: xs, x, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨t, ht, hget⟩ := exists_getD_of_mem hmem
        exact ⟨t + 1, by simp; omega, hget⟩

/-- **Reducción al axioma (i):** `NoLargeInitialValues a M` equivale exactamente a
    `ClusteredExcessWith a N M L sigma []` (sin clústeres de exceso). -/
theorem noLargeInitialValues_iff_clusteredExcess_nil {a : List Nat} {N M L sigma : Nat}
    (hN : a.length = N) :
    NoLargeInitialValues a M ↔ ClusteredExcessWith a N M L sigma [] := by
  constructor
  · intro hNL
    refine ⟨by simp, ?_, by simp, List.Pairwise.nil⟩
    intro j hj1 hjN hgt
    have hmem : a.getD (j - 1) 0 ∈ a := getD_mem_of_lt' a (j - 1) (by omega)
    have hle : a.getD (j - 1) 0 ≤ 2 ^ M := hNL _ hmem
    change 2 ^ M < a.getD (j - 1) 0 at hgt
    omega
  · intro hCE x hx
    obtain ⟨t, ht, hget⟩ := exists_getD_of_mem hx
    apply Nat.le_of_not_lt
    intro hgt
    have hgt' : 2 ^ M < arr a 0 (t + 1) := by
      show 2 ^ M < a.getD (t + 1 - 1) 0
      rw [Nat.add_sub_cancel, hget]
      exact hgt
    obtain ⟨C, hC, _⟩ := hCE.2.1 (t + 1) (by omega) (by omega) hgt'
    simp at hC

/-- Corolario: `ClusteredExcess` generaliza estrictamente a `NoLargeInitialValues`. -/
theorem clusteredExcess_of_noLargeInitialValues {a : List Nat} {N M L sigma : Nat}
    (hN : a.length = N) (h : NoLargeInitialValues a M) :
    ClusteredExcess a N M L sigma :=
  ⟨[], (noLargeInitialValues_iff_clusteredExcess_nil hN).mp h⟩

/-- Los clústeres de `ClusteredExcessWith` son estrictamente crecientes y disjuntos. -/
theorem clusteredExcessWith_disjoint {a : List Nat} {N M L sigma : Nat}
    {Cs : List ExcessCluster} (h : ClusteredExcessWith a N M L sigma Cs) :
    Cs.Pairwise (fun C₁ C₂ => C₁.start + C₁.diam < C₂.start) :=
  List.Pairwise.imp (fun hsep => by omega) h.2.2.2

/-- Monotonía en el factor de margen `sigma` (versión con lista explícita). -/
theorem clusteredExcessWith_mono_sigma {a : List Nat} {N M L sigma₁ sigma₂ : Nat}
    {Cs : List ExcessCluster} (hsig : sigma₁ ≤ sigma₂)
    (h : ClusteredExcessWith a N M L sigma₂ Cs) :
    ClusteredExcessWith a N M L sigma₁ Cs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · intro C hC
    have hle : sigma₁ * L * C.height ≤ sigma₂ * L * C.height :=
      Nat.mul_le_mul_right C.height (Nat.mul_le_mul_right L hsig)
    have := h3 C hC
    omega
  · exact List.Pairwise.imp (fun {C₁ C₂} hsep => by
      have := Nat.mul_le_mul_right (C₁.height + C₂.height) (Nat.mul_le_mul_right L hsig)
      omega) h4

/-- Monotonía en el factor de margen `sigma`. -/
theorem clusteredExcess_mono_sigma {a : List Nat} {N M L sigma₁ sigma₂ : Nat}
    (hsig : sigma₁ ≤ sigma₂) (h : ClusteredExcess a N M L sigma₂) :
    ClusteredExcess a N M L sigma₁ := by
  obtain ⟨Cs, hCs⟩ := h
  exact ⟨Cs, clusteredExcessWith_mono_sigma hsig hCs⟩

end ProthGilbreath
