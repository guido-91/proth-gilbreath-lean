import ProthGilbreath.PasoUnitario

/-! # Parte 15: conjetura X, puente, fila 0 y paridad módulo 4

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 15. Conjetura X: puente, fila 0 y paridad módulo 4
    ═══════════════════════════════════════════════════════════════════════

    Tres piezas acordadas el 14/12/2026 (propuesta de Gemini, revisión de Claude):

    15.1 Puente. Una cota de tamaño relativo `H_s ≤ (s−1)/(C·log₂ s) + 1` (de
         tipo Teorema de los Números Primos / Dusart) y la conjetura X
         `B_s ≤ C·log₂ s` implican `HalfGapsLinearAbsorption`, y con ella la
         conjetura. El umbral `K₀` es un parámetro: con `C = 2`, la cota de
         tamaño sólo vale para `s > 256` (laboratorio, `k0.py`).
    15.2 Fila 0, incondicional. Los semihuecos son `≥ 1`, así que un bloque
         `{0, d}` de la fila 0 es una racha de semihuecos iguales: primos
         consecutivos en progresión aritmética. Todo primo `q ≤ L + 1` divide a
         `2d`, y (con Mathlib) `L = O(log H)`.
    15.3 Paridad. La paridad de la fila `i` del triángulo de semihuecos es la
         fila `i + 1` del triángulo de Pascal módulo 2 de la sucesión
         `b_n = [p_n ≡ 3 (mod 4)]`. Por lo tanto, la rama par de la conjetura X
         (bloques `{0, d}` con `d` par) es una afirmación sobre los primos
         consecutivos módulo 4.
-/

/-! ### 15.1 Puente: tamaño relativo + conjetura X ⇒ conjetura de Gilbreath -/

/-- Cota de tamaño relativo para los semihuecos (consecuencia esperable de
    cotas explícitas de tipo Dusart; no formalizada aquí). -/
def HalfGapsRelativeSizeBound (C K₀ : Nat) : Prop :=
  ∀ s, K₀ < s → ∀ x ∈ halfGaps s, x ≤ (s - 1) / (C * Nat.log2 s) + 1

/-- **Conjetura X** (forma directa): los bloques bivaluados miden `≤ C · log₂ s`. -/
def ConjectureX (C K₀ : Nat) : Prop :=
  ∀ s, K₀ < s → TwoValuedBlockBound (halfGaps s) (C * Nat.log2 s)

/-- Las dos cotas implican la hipótesis de absorción lineal. -/
theorem linearAbsorption_of_size_and_X {C K₀ : Nat}
    (hsize : HalfGapsRelativeSizeBound C K₀) (hX : ConjectureX C K₀) :
    HalfGapsLinearAbsorption K₀ := by
  intro s hs
  refine ⟨(s - 1) / (C * Nat.log2 s) + 1, C * Nat.log2 s, hsize s hs, hX s hs, ?_⟩
  rw [Nat.add_sub_cancel]
  exact Nat.mul_div_le (s - 1) (C * Nat.log2 s)

/-- **Teorema puente.** El tramo `40 < s ≤ K₀` queda como hipótesis finita
    (verificada numéricamente); desde `K₀` bastan tamaño relativo y conjetura X. -/
theorem gilbreath_of_size_and_X (C K₀ : Nat)
    (hmid : ∀ s, 40 < s → s ≤ K₀ → ∃ H B, (∀ x ∈ halfGaps s, x ≤ H) ∧
      TwoValuedBlockBound (halfGaps s) B ∧ B * (H - 1) ≤ s - 1)
    (hsize : HalfGapsRelativeSizeBound C K₀) (hX : ConjectureX C K₀) :
    GilbreathConjecture := by
  apply gilbreath_of_linear_absorption
  intro s hs
  by_cases h : s ≤ K₀
  · exact hmid s hs h
  · exact linearAbsorption_of_size_and_X hsize hX s (by omega)

/-! ### 15.2 Fila 0: bloques bivaluados = primos consecutivos en progresión aritmética -/

/-- En la fila 0 de `halfGaps s` no hay ceros: un bloque `{0, d}` es constante. -/
theorem halfGaps_row0_twoValued_const {s α β d : Nat} (hα : 1 ≤ α) (hβ : β ≤ s)
    (hrow : ∀ x, α ≤ x → x ≤ β → arr (halfGaps s) 0 x = 0 ∨ arr (halfGaps s) 0 x = d) :
    ∀ x, α ≤ x → x ≤ β → arr (halfGaps s) 0 x = d := by
  intro x h1 h2
  have hpos : 1 ≤ (halfGaps s).getD (x - 1) 0 := halfGaps_getD_pos (by omega)
  have hx : arr (halfGaps s) 0 x = (halfGaps s).getD (x - 1) 0 := rfl
  rcases hrow x h1 h2 with h | h
  · omega
  · exact h

/-- Un bloque `{0, d}` de la fila 0 en las columnas `α … β` produce `β − α` ceros
    seguidos en la fila 1. -/
theorem halfGaps_row0_twoValued_row1_zero {s α β d : Nat} (hα : 1 ≤ α) (hβ : β ≤ s)
    (hrow : ∀ x, α ≤ x → x ≤ β → arr (halfGaps s) 0 x = 0 ∨ arr (halfGaps s) 0 x = d) :
    ∀ t, t < β - α → arr (halfGaps s) 1 (α + t) = 0 := by
  intro t ht
  have hc := halfGaps_row0_twoValued_const hα hβ hrow
  have hlen := halfGaps_length s
  rw [arr_succ (halfGaps s) 0 (α + t) (by omega) (by omega),
    hc (α + t) (by omega) (by omega), hc (α + t + 1) (by omega) (by omega)]
  unfold absDiff
  simp

/-- **Fila 0, divisibilidad (incondicional).** Si las columnas `α … β` de la fila 0
    son `{0, d}`-valuadas y el primer primo del bloque supera `β − α + 2`, todo
    primo `q ≤ β − α + 2` (es decir, `≤` largo del bloque `+ 1`) divide a `2d`. -/
theorem halfGaps_row0_twoValued_dvd {s α β d : Nat} (hα : 1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ s)
    (hrow : ∀ x, α ≤ x → x ≤ β → arr (halfGaps s) 0 x = 0 ∨ arr (halfGaps s) 0 x = d)
    (hbig : β - α + 2 < ((firstNPrimes (s + 2)).tail).getD (α - 1) 0) :
    ∀ q, Nat.Prime q → q ≤ β - α + 2 → q ∣ 2 * d := by
  intro q hq hqL
  have hz := halfGaps_row0_twoValued_row1_zero hα hβ hrow
  have h := halfGaps_row1_zero_run (s := s) (j := α) (L := β - α) hα (by omega) hz hbig q hq hqL
  have hd : (halfGaps s).getD (α - 1) 0 = d :=
    halfGaps_row0_twoValued_const hα hβ hrow α (Nat.le_refl _) hαβ
  rwa [hd] at h

/-- **Fila 0, cota logarítmica (incondicional).** Con semihuecos `≤ H`, un bloque
    `{0, d}` de largo `L = β − α + 1` en la fila 0 cumple
    `4^⌊(L+1)/2⌋ ≤ (L + 1)^(√(L+1) + 2) · 2H`, es decir `L ≤ (1 + o(1))·log₂ H`. -/
theorem halfGaps_row0_twoValued_bound_log {s α β d H : Nat} (hα : 1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ s)
    (hrow : ∀ x, α ≤ x → x ≤ β → arr (halfGaps s) 0 x = 0 ∨ arr (halfGaps s) 0 x = d)
    (hbig : β - α + 2 < ((firstNPrimes (s + 2)).tail).getD (α - 1) 0)
    (hH : ∀ x ∈ halfGaps s, x ≤ H) :
    4 ^ ((β - α + 2) / 2) ≤ (β - α + 2) ^ (Nat.sqrt (β - α + 2) + 2) * (2 * H) := by
  have hz := halfGaps_row0_twoValued_row1_zero hα hβ hrow
  have hB : (halfGaps s).getD (α - 1) 0 ≤ H := arr_le hH 0 α
  exact row1_zero_run_bound_log (s := s) (j := α) (L := β - α) hα (by omega) hz hbig hB

/-! ### 15.3 Paridad: Pascal módulo 2 de los primos consecutivos módulo 4 -/

/-- `b(p) = 1` si `p ≡ 3 (mod 4)`, `0` si no. -/
def mod4Bit (p : Nat) : Nat := if p % 4 = 3 then 1 else 0

/-- La sucesión `b_n` de los primos impares `3, 5, 7, …` (largo `s + 1`). -/
def mod4Bits (s : Nat) : List Nat := ((firstNPrimes (s + 2)).tail).map mod4Bit

theorem getD_map_mod4Bit : ∀ (l : List Nat) (t : Nat),
    (l.map mod4Bit).getD t 0 = mod4Bit (l.getD t 0)
  | [], _ => by simp [mod4Bit]
  | _ :: _, 0 => by simp
  | _ :: xs, t + 1 => by
      show (xs.map mod4Bit).getD t 0 = mod4Bit (xs.getD t 0)
      exact getD_map_mod4Bit xs t

/-- Si dos listas del mismo largo coinciden punto a punto módulo 2, también
    coinciden módulo 2 todas sus iteraciones de diferencias absolutas. -/
theorem diffIter_mod_two_congr : ∀ (i : Nat) (u v : List Nat),
    u.length = v.length →
    (∀ t, t < u.length → u.getD t 0 % 2 = v.getD t 0 % 2) →
    ∀ t, t + i < u.length → (diffIter i u).getD t 0 % 2 = (diffIter i v).getD t 0 % 2
  | 0, _, _, _, h, t, ht => h t (by omega)
  | i + 1, u, v, huv, h, t, ht => by
      simp only [diffIter]
      apply diffIter_mod_two_congr i (diffList u) (diffList v)
      · rw [diffList_length, diffList_length, huv]
      · intro r hr
        rw [diffList_length] at hr
        rw [diffList_getD u r (by omega), diffList_getD v r (by omega),
          absDiff_mod_two, absDiff_mod_two, Nat.add_mod, h r (by omega),
          h (r + 1) (by omega), ← Nat.add_mod]
      · rw [diffList_length]; omega

/-- Paridad de los semihuecos: `g_t` es impar si y sólo si `p_t` y `p_{t+1}`
    están en clases distintas módulo 4. -/
theorem halfGaps_mod_two_eq {s t : Nat} (ht : t < s) :
    (halfGaps s).getD t 0 % 2 = (diffList (mod4Bits s)).getD t 0 % 2 := by
  obtain ⟨hlen, hpo, _⟩ := oddPrimes_facts s
  obtain ⟨h2, hlt⟩ := halfGaps_getD_double (s := s) (t := t) ht
  have ho1 := (hpo _ (getD_mem_of_lt _ t (by omega))).2
  have ho2 := (hpo _ (getD_mem_of_lt _ (t + 1) (by omega))).2
  have hml : (mod4Bits s).length = s + 1 := by unfold mod4Bits; rw [List.length_map]; exact hlen
  rw [diffList_getD _ t (by omega)]
  unfold mod4Bits
  rw [getD_map_mod4Bit, getD_map_mod4Bit]
  generalize (halfGaps s).getD t 0 = g at h2
  generalize ((firstNPrimes (s + 2)).tail).getD t 0 = p at h2 hlt ho1
  generalize ((firstNPrimes (s + 2)).tail).getD (t + 1) 0 = q at h2 hlt ho2
  unfold mod4Bit absDiff
  split <;> split <;> split <;> omega

/-- **Identidad de paridad.** Para `1 ≤ j` y `j + i ≤ s`, la entrada `(i, j)` del
    triángulo de semihuecos tiene la paridad de la entrada `(i + 1, j)` del
    triángulo de Pascal módulo 2 de `b_n = [p_n ≡ 3 (mod 4)]`. -/
theorem arr_halfGaps_mod_two {s i j : Nat} (hj : 1 ≤ j) (hji : j + i ≤ s) :
    arr (halfGaps s) i j % 2 = arr (mod4Bits s) (i + 1) j := by
  have hlen := halfGaps_length s
  have hml : (mod4Bits s).length = s + 1 := by
    unfold mod4Bits; rw [List.length_map]; exact (oddPrimes_facts s).1
  have hbit : ∀ x ∈ mod4Bits s, x ≤ 1 := by
    intro x hx
    simp only [mod4Bits, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    unfold mod4Bit; split <;> omega
  have hle := arr_le hbit (i + 1) j
  have key := diffIter_mod_two_congr i (halfGaps s) (diffList (mod4Bits s))
    (by rw [diffList_length, hlen, hml]; omega)
    (fun t ht => halfGaps_mod_two_eq (by omega)) (j - 1) (by omega)
  have k2 : arr (halfGaps s) i j % 2 = arr (mod4Bits s) (i + 1) j % 2 := key
  rw [k2]
  exact Nat.mod_eq_of_lt (by omega)

/-- **Rama par de la conjetura X.** Un bloque `{0, d}` con `d` par en la fila `i`
    es una racha de ceros en la fila `i + 1` del Pascal módulo 2 de `b_n`. -/
theorem even_twoValued_block_parity {s i α β d : Nat} (hα : 1 ≤ α) (hβ : β + i ≤ s)
    (hd : d % 2 = 0)
    (hrow : ∀ x, α ≤ x → x ≤ β → arr (halfGaps s) i x = 0 ∨ arr (halfGaps s) i x = d) :
    ∀ x, α ≤ x → x ≤ β → arr (mod4Bits s) (i + 1) x = 0 := by
  intro x h1 h2
  rw [← arr_halfGaps_mod_two (by omega) (by omega)]
  rcases hrow x h1 h2 with h | h <;> omega

end ProthGilbreath
