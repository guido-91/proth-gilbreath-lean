import ProthGilbreath.ConjeturaX

/-! # Parte 16: el teorema que falta, densidad de bloques bivaluados

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 16. El teorema que falta: densidad de bloques bivaluados
    ═══════════════════════════════════════════════════════════════════════

    Meta 1 de la etapa «criba» (14/12/2026). La conjetura X se reescribe como
    una cota de CONTEO, que es el tipo de enunciado que da una criba:

      `blockCount a k` = cantidad de ventanas de largo `k` (fila `i`, columnas
      `j … j+k−1`) cuyas entradas no nulas son todas iguales a un `d ≥ 2`.

    Hipótesis de densidad: `blockCount · R^k ≤ C · s^e · Q^k`, es decir, las
    ventanas de largo `k` decaen como `(Q/R)^k`. Si el lado derecho es `< R^K`,
    no hay ninguna ventana de largo `K` y los bloques miden `≤ K − 1`.

    Instancia numérica (laboratorio, `dens3.py`): con `C = 1`, `e = 2`, `Q = 1`,
    `R = 2`, la cota `blockCount · 2^k ≤ s²` vale para todo `41 ≤ s ≤ 3000` y en
    muestras hasta `s = 10⁶`, con margen ≥ 2,6. La condición de tamaño, con
    `K = 2·⌊log₂ s⌋ + 2`, vale para `288 < s ≤ 1,27·10⁶`.

    Barrera de paridad: una cota de criba estándar para cada primo de un patrón
    pierde un factor ≥ 2 (ejemplo de Selberg). Como cada casilla de un bloque
    aporta un factor ≈ 1/2, una criba estándar da `Q/R ≈ 1`: inservible. El
    teorema que falta es una cota de densidad con `Q/R < 1` (en la práctica,
    `≈ 1/2`) que supere esa barrera.
-/

/-- Ventana bivaluada de largo `k` en la fila `i`, desde la columna `j`: dentro de
    la fila, alguna entrada `≥ 2` y todas las entradas no nulas iguales. -/
def TVWindow (a : List Nat) (i j k : Nat) : Prop :=
  1 ≤ j ∧ j + k + i ≤ a.length + 1 ∧
  (∃ t, t < k ∧ 2 ≤ arr a i (j + t)) ∧
  ∀ t₁, t₁ < k → ∀ t₂, t₂ < k →
    arr a i (j + t₁) = 0 ∨ arr a i (j + t₂) = 0 ∨ arr a i (j + t₁) = arr a i (j + t₂)

/-- Los pares `(i, j)` con `i < n` y `j ≤ n`. -/
def gridPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => (List.range (n + 1)).map (fun j => (i, j)))

theorem mem_gridPairs {n i j : Nat} (hi : i < n) (hj : j ≤ n) : (i, j) ∈ gridPairs n := by
  unfold gridPairs
  rw [List.mem_flatMap]
  exact ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩⟩

open Classical in
/-- Cantidad de ventanas bivaluadas de largo `k` en todo el array de `a`. -/
noncomputable def blockCount (a : List Nat) (k : Nat) : Nat :=
  (gridPairs a.length).countP (fun p => decide (TVWindow a p.1 p.2 k))

/-- Si no hay ventanas de largo `k`, ningún par `(i, j)` es una. -/
theorem not_tvWindow_of_blockCount_zero {a : List Nat} {k : Nat} (h : blockCount a k = 0)
    {i j : Nat} (hi : i < a.length) (hj : j ≤ a.length) : ¬ TVWindow a i j k := by
  intro hw
  have hmem := mem_gridPairs hi hj
  unfold blockCount at h
  have h0 := List.countP_eq_zero.1 h (i, j) hmem
  apply h0
  simp only [decide_eq_true_eq]
  exact hw

/-- Un bloque `{0, d}` (con algún `d`) de largo `≥ K` contiene una ventana de largo
    `K` que pasa por la casilla donde vale `d`. -/
theorem tvWindow_of_block {a : List Nat} {i α β j d K : Nat} (hd : 2 ≤ d) (hα : 1 ≤ α)
    (hαj : α ≤ j) (hjβ : j ≤ β) (hlen : β + i ≤ a.length) (hv : arr a i j = d)
    (hrow : ∀ x, α ≤ x → x ≤ β → arr a i x = 0 ∨ arr a i x = d)
    (hK : 1 ≤ K) (hKl : K ≤ β + 1 - α) :
    TVWindow a i (max α (j + 1 - K)) K := by
  have h1 : α ≤ max α (j + 1 - K) := Nat.le_max_left _ _
  have h2 : max α (j + 1 - K) ≤ j := by
    rcases Nat.le_total α (j + 1 - K) with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; exact hαj
  have h3 : j ≤ max α (j + 1 - K) + K - 1 := by
    rcases Nat.le_total α (j + 1 - K) with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega
  have h4 : max α (j + 1 - K) + K - 1 ≤ β := by
    rcases Nat.le_total α (j + 1 - K) with h | h
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left h]; omega
  generalize max α (j + 1 - K) = j' at h1 h2 h3 h4 ⊢
  refine ⟨by omega, by omega, ⟨j - j', by omega, ?_⟩, ?_⟩
  · rw [show j' + (j - j') = j by omega, hv]; exact hd
  · intro t₁ ht₁ t₂ ht₂
    rcases hrow (j' + t₁) (by omega) (by omega) with e1 | e1
    · exact Or.inl e1
    · rcases hrow (j' + t₂) (by omega) (by omega) with e2 | e2
      · exact Or.inr (Or.inl e2)
      · exact Or.inr (Or.inr (by rw [e1, e2]))

/-- **Conteo nulo ⇒ cota de bloques.** Si no hay ventanas bivaluadas de largo `K`,
    todo bloque bivaluado mide `≤ K − 1`. -/
theorem twoValuedBlockBound_of_count_zero {a : List Nat} {K : Nat} (hK : 1 ≤ K)
    (h : blockCount a K = 0) : TwoValuedBlockBound a (K - 1) := by
  intro i α β j d hd hα hαj hjβ hlen hv hrow
  apply Nat.le_of_not_lt
  intro hlt
  have hw := tvWindow_of_block hd hα hαj hjβ hlen hv hrow hK (by omega)
  exact not_tvWindow_of_blockCount_zero h (by omega)
    (Nat.le_trans (Nat.max_le.2 ⟨by omega, by omega⟩) (Nat.le_refl a.length)) hw

/-- **Densidad ⇒ cota de bloques.** Si `blockCount · R^K ≤ C · n^e · Q^K` y el lado
    derecho es `< R^K` (con `n` el largo de la fila inicial), los bloques bivaluados
    miden `≤ K − 1`. -/
theorem twoValuedBlockBound_of_density {a : List Nat} {C e Q R K : Nat} (hK : 1 ≤ K)
    (hd : blockCount a K * R ^ K ≤ C * a.length ^ e * Q ^ K)
    (hs : C * a.length ^ e * Q ^ K < R ^ K) : TwoValuedBlockBound a (K - 1) := by
  apply twoValuedBlockBound_of_count_zero hK
  rcases Nat.eq_zero_or_pos (blockCount a K) with h | h
  · exact h
  · exfalso
    have := Nat.le_mul_of_pos_left (R ^ K) h
    omega

/-- **Hipótesis de densidad para los primos** (la forma «de criba» de la conjetura X). -/
def HalfGapsBlockDensity (C e Q R K₀ : Nat) : Prop :=
  ∀ s, K₀ < s → ∀ k, blockCount (halfGaps s) k * R ^ k ≤ C * s ^ e * Q ^ k

/-- **El teorema que falta, en forma verificada.** Una cota de densidad de bloques
    bivaluados, una condición de tamaño (consecuencia de cotas de tipo Dusart) y el
    tramo finito `40 < s ≤ K₀` implican la conjetura. -/
theorem gilbreath_of_block_density (C e Q R K₀ : Nat)
    (hmid : ∀ s, 40 < s → s ≤ K₀ → ∃ H B, (∀ x ∈ halfGaps s, x ≤ H) ∧
      TwoValuedBlockBound (halfGaps s) B ∧ B * (H - 1) ≤ s - 1)
    (hdens : HalfGapsBlockDensity C e Q R K₀)
    (hsize : ∀ s, K₀ < s → ∃ H K, 1 ≤ K ∧ (∀ x ∈ halfGaps s, x ≤ H) ∧
      C * s ^ e * Q ^ K < R ^ K ∧ (K - 1) * (H - 1) ≤ s - 1) :
    GilbreathConjecture := by
  apply gilbreath_of_linear_absorption
  intro s hs
  by_cases h : s ≤ K₀
  · exact hmid s hs h
  · obtain ⟨H, K, hK, hH, hsm, hHK⟩ := hsize s (by omega)
    have hlen := halfGaps_length s
    refine ⟨H, K - 1, hH, ?_, hHK⟩
    apply twoValuedBlockBound_of_density hK
    · rw [hlen]; exact hdens s (by omega) K
    · rw [hlen]; exact hsm

end ProthGilbreath
