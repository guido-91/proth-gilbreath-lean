import ProthGilbreath.Basico

/-! # Parte 2: primos computables, conjetura de Gilbreath y caso base

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 2. Primos computables, conjetura y caso base
    ═══════════════════════════════════════════════════════════════════════ -/

/-- Primer primo `≥ m`, con `fuel` intentos (Bertrand: `m + 2` bastan).
    Usa la instancia `Nat.decidablePrime`, diseñada para reducir en el núcleo. -/
def nextPrimeAux : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m => if Nat.Prime m then m else nextPrimeAux fuel (m + 1)

def nextPrimeFrom (m : Nat) : Nat := nextPrimeAux (m + 2) m

def firstNPrimesAux : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, m =>
      let p := nextPrimeFrom m
      p :: firstNPrimesAux n (p + 1)

/-- Los primeros `n` primos: `[]`, `[2]`, `[2, 3]`, … -/
def firstNPrimes (n : Nat) : List Nat := firstNPrimesAux n 2

theorem firstNPrimesAux_length : ∀ (n m : Nat), (firstNPrimesAux n m).length = n
  | 0, _ => rfl
  | n + 1, m => by
      simp [firstNPrimesAux, firstNPrimesAux_length n]

theorem firstNPrimes_length (n : Nat) : (firstNPrimes n).length = n :=
  firstNPrimesAux_length n 2

/-- La búsqueda nunca devuelve algo menor que su punto de partida. -/
theorem nextPrimeAux_ge : ∀ (fuel m : Nat), m ≤ nextPrimeAux fuel m
  | 0, m => by simp [nextPrimeAux]
  | fuel + 1, m => by
      unfold nextPrimeAux
      split
      · exact Nat.le_refl _
      · have := nextPrimeAux_ge fuel (m + 1)
        omega

/-- Si hay un primo dentro de la ventana de búsqueda, la búsqueda devuelve un primo. -/
theorem nextPrimeAux_prime : ∀ (fuel m : Nat),
    (∃ p, Nat.Prime p ∧ m ≤ p ∧ p < m + fuel) → Nat.Prime (nextPrimeAux fuel m)
  | 0, _, ⟨_, _, h1, h2⟩ => by omega
  | fuel + 1, m, ⟨p, hp, h1, h2⟩ => by
      unfold nextPrimeAux
      split
      · assumption
      · rename_i hm
        apply nextPrimeAux_prime fuel (m + 1)
        refine ⟨p, hp, ?_, by omega⟩
        rcases Nat.lt_or_ge m p with h | h
        · omega
        · have hpm : p = m := by omega
          subst hpm
          exact absurd hp hm

/-- **Postulado de Bertrand** (Mathlib): hay un primo en `[m, 2m + 2)`. -/
theorem exists_prime_window {m : Nat} (hm : 1 ≤ m) :
    ∃ p, Nat.Prime p ∧ m ≤ p ∧ p < m + (m + 2) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/-- El combustible `m + 2` siempre alcanza: `nextPrimeFrom m` es primo. -/
theorem nextPrimeFrom_prime {m : Nat} (hm : 1 ≤ m) : Nat.Prime (nextPrimeFrom m) :=
  nextPrimeAux_prime _ _ (exists_prime_window hm)

/-- Un primo `≥ 3` es impar. -/
theorem prime_mod_two {p : Nat} (hp : Nat.Prime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
    omega
  · exact h

/-- A partir de 3, todos los elementos generados son impares. -/
theorem firstNPrimesAux_odd : ∀ (j m : Nat), 3 ≤ m → ∀ x ∈ firstNPrimesAux j m, x % 2 = 1
  | 0, _, _ => by simp [firstNPrimesAux]
  | j + 1, m, hm => by
      intro x hx
      simp only [firstNPrimesAux, List.mem_cons] at hx
      have hge : m ≤ nextPrimeFrom m := nextPrimeAux_ge _ _
      rcases hx with rfl | hx
      · exact prime_mod_two (nextPrimeFrom_prime (by omega)) (by omega)
      · exact firstNPrimesAux_odd j _ (by omega) x hx

/-- Forma de la lista de primos: `2` seguido de al menos un impar, y solo impares. -/
theorem firstNPrimes_shape {n : Nat} (hn : 2 ≤ n) :
    ∃ r₀ rest, firstNPrimes n = 2 :: r₀ :: rest ∧ ∀ x ∈ r₀ :: rest, x % 2 = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
  have h2 : nextPrimeFrom 2 = 2 := by decide
  have hstep : firstNPrimesAux (j + 1) 3 =
      nextPrimeFrom 3 :: firstNPrimesAux j (nextPrimeFrom 3 + 1) := by
    simp only [firstNPrimesAux]
  refine ⟨nextPrimeFrom 3, firstNPrimesAux j (nextPrimeFrom 3 + 1), ?_, ?_⟩
  · show firstNPrimesAux (j + 1 + 1) 2 = _
    simp only [firstNPrimesAux, h2]
  · intro x hx
    rw [← hstep] at hx
    exact firstNPrimesAux_odd (j + 1) 3 (by omega) x hx

/-- Fila `k` del triángulo de Gilbreath para los primeros `n` primos. -/
abbrev gilbreathRow (n k : Nat) : List Nat := diffIter k (firstNPrimes n)

theorem gilbreathRow_length (n k : Nat) : (gilbreathRow n k).length = n - k := by
  show (diffIter k (firstNPrimes n)).length = n - k
  rw [diffIter_length, firstNPrimes_length]

/-- **Conjetura de Gilbreath** (problema abierto: NO se demuestra). -/
def GilbreathConjecture : Prop :=
  ∀ n k : Nat, 2 ≤ n → 1 ≤ k → k < n → (gilbreathRow n k).head? = some 1

#eval firstNPrimes 10                   -- [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
#eval diffIter 8 (firstNPrimes 10)      -- [1, 2]

set_option maxRecDepth 10000 in
example : firstNPrimes 10 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] := by decide

set_option maxRecDepth 10000 in
/-- **Caso base**: `n = 10`, `k = 8`. -/
theorem gilbreath_base_case_10 :
    (diffIter 8 (firstNPrimes 10)).head? = some 1 := by decide

end ProthGilbreath
