import ProthGilbreath.Erosion

/-! # Parte 11: fila 2 del axioma (ii), resultados parciales

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 11. Fila 2 del axioma (ii): resultados parciales

    Propuesta de Gemini (14/12/2026), integrada y verificada por Claude.
    (a) `halfGaps_row2_zero_run_dvd`: en una racha de `L` ceros de la fila 2,
        con fila 1 constante igual a `c`, todo primo impar `q ≤ L + 3` que
        divide a `c` (y es menor que el primer primo) divide a todos los
        semihuecos de la racha.
    (b) Caso `2c ≥ B`: la caminata alterna entre dos valores, los primos de
        índice par forman una progresión aritmética y `L ≤ (2 + o(1))·log₂ B`
        (`row2_large_step_bound_log`).
    El caso general `c = 1` sigue abierto.
    ═══════════════════════════════════════════════════════════════════════ -/

/-! ### 11.1 Lemas auxiliares sobre la fila 2 de `halfGaps` -/

/-- Si `q ∣ |x - y|`, entonces `x ≡ y (mod q)`. -/
theorem mod_eq_of_dvd_absDiff {x y q : Nat} (h : q ∣ absDiff x y) : x % q = y % q := by
  obtain ⟨k, hk⟩ := h
  have hcomm : q * k = k * q := Nat.mul_comm q k
  unfold absDiff at hk
  split at hk
  · have hxy : x = y + k * q := by omega
    rw [hxy, Nat.add_mul_mod_self_right]
  · have hxy : y = x + k * q := by omega
    rw [hxy, Nat.add_mul_mod_self_right]

/-- Todo semihueco de `halfGaps s` es `≥ 1` (los primos crecen estrictamente). -/
theorem halfGaps_getD_pos {s t : Nat} (ht : t < s) : 1 ≤ (halfGaps s).getD t 0 := by
  obtain ⟨h1, h2⟩ := halfGaps_getD_double (s := s) (t := t) ht
  omega

/-- Si la fila 2 de `halfGaps s` tiene `L` ceros consecutivos desde la columna `j`,
    entonces la fila 1 es constante en los `L + 1` términos `j, …, j + L`. -/
theorem halfGaps_row2_zero_run_row1_eq {s j L : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0) :
    ∀ i, i ≤ L → arr (halfGaps s) 1 (j + i) = arr (halfGaps s) 1 j := by
  intro i hi
  have hlen1 : (diffList (halfGaps s)).length = s - 1 := by
    rw [diffList_length, halfGaps_length]
  induction i with
  | zero => rfl
  | succ i ih =>
      have h0 := hz i (by omega)
      have h1 := ih (by omega)
      unfold arr at h0 h1 ⊢
      change (diffList (diffList (halfGaps s))).getD (j + i - 1) 0 = 0 at h0
      rw [diffList_getD (diffList (halfGaps s)) (j + i - 1) (by omega)] at h0
      rw [show j + i - 1 + 1 = j + (i + 1) - 1 by omega] at h0
      change (diffList (halfGaps s)).getD (j + i - 1) 0 =
        (diffList (halfGaps s)).getD (j - 1) 0 at h1
      change (diffList (halfGaps s)).getD (j + (i + 1) - 1) 0 =
        (diffList (halfGaps s)).getD (j - 1) 0
      unfold absDiff at h0
      split at h0 <;> omega

/-- En una racha de `L` ceros de la fila 2, dos semihuecos consecutivos cualesquiera
    de la racha distan exactamente `c = arr (halfGaps s) 1 j`. -/
theorem halfGaps_row2_zero_run_step {s j L : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0) :
    ∀ r, r ≤ L →
      absDiff ((halfGaps s).getD (j - 1 + r) 0) ((halfGaps s).getD (j - 1 + (r + 1)) 0) =
        arr (halfGaps s) 1 j := by
  intro r hr
  have hlen := halfGaps_length s
  have h1 := halfGaps_row2_zero_run_row1_eq hj hjL hz r hr
  change (diffList (halfGaps s)).getD (j + r - 1) 0 = arr (halfGaps s) 1 j at h1
  rw [diffList_getD (halfGaps s) (j + r - 1) (by omega)] at h1
  rw [show j + r - 1 = j - 1 + r by omega] at h1
  rw [show j - 1 + r + 1 = j - 1 + (r + 1) by omega] at h1
  exact h1

/-! ### 11.2 Parte (a): Lema de divisores de `c` -/

/-- **Lema de divisores de `c` (fila 2).** Si la fila 2 de `halfGaps s` tiene `L` ceros
    consecutivos desde la columna `j`, `q` es un primo impar con `q ≤ L + 3`,
    `q ∣ arr (halfGaps s) 1 j` y el primer primo de la racha supera `q`, entonces `q`
    divide a los `L + 2` semihuecos de la racha.
    (La prueba no requiere `0 < c`: si `c = 0`, se reduce al caso de la fila 1.) -/
theorem halfGaps_row2_zero_run_dvd {s j L q : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hq : Nat.Prime q) (hq_odd : q % 2 = 1) (hqL : q ≤ L + 3)
    (hqc : q ∣ arr (halfGaps s) 1 j)
    (hbig : q < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    ∀ r, r ≤ L + 1 → q ∣ (halfGaps s).getD (j - 1 + r) 0 := by
  obtain ⟨hlen, hpo, _⟩ := oddPrimes_facts s
  -- Paso 1: todos los semihuecos de la racha son congruentes módulo `q`.
  have hmodg : ∀ r, r ≤ L + 1 →
      (halfGaps s).getD (j - 1 + r) 0 % q = (halfGaps s).getD (j - 1) 0 % q := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
        have hstep := halfGaps_row2_zero_run_step hj hjL hz r (by omega)
        have hdvd : q ∣ absDiff ((halfGaps s).getD (j - 1 + r) 0)
            ((halfGaps s).getD (j - 1 + (r + 1)) 0) := by
          rw [hstep]
          exact hqc
        rw [← mod_eq_of_dvd_absDiff hdvd, ih (by omega)]
  -- Paso 2: los `L + 3` primos de la racha forman una progresión aritmética módulo `q`.
  have hmodP : ∀ i, i ≤ L + 2 →
      ((firstNPrimes (s + 2)).tail).getD (j - 1 + i) 0 % q =
        (((firstNPrimes (s + 2)).tail).getD (j - 1) 0 +
          i * (2 * (halfGaps s).getD (j - 1) 0)) % q := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        have h1 := ih (by omega)
        obtain ⟨h2, h3⟩ := halfGaps_getD_double (s := s) (t := j - 1 + i) (by omega)
        have hstep : ((firstNPrimes (s + 2)).tail).getD (j - 1 + (i + 1)) 0 =
            ((firstNPrimes (s + 2)).tail).getD (j - 1 + i) 0 +
              2 * (halfGaps s).getD (j - 1 + i) 0 := by
          rw [show j - 1 + (i + 1) = j - 1 + i + 1 by omega]
          omega
        have h2g : (2 * (halfGaps s).getD (j - 1 + i) 0) % q =
            (2 * (halfGaps s).getD (j - 1) 0) % q := by
          rw [Nat.mul_mod, hmodg i (by omega), ← Nat.mul_mod]
        rw [hstep, Nat.add_mod, h1, h2g, ← Nat.add_mod]
        congr 1
        rw [Nat.add_mul, Nat.one_mul]
        omega
  -- Monotonía de los primos de la racha.
  have hPmono : ∀ i, i ≤ L + 2 →
      ((firstNPrimes (s + 2)).tail).getD (j - 1) 0 ≤
        ((firstNPrimes (s + 2)).tail).getD (j - 1 + i) 0 := by
    intro i hi
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
        have h1 := ih (by omega)
        have h2 := (halfGaps_getD_double (s := s) (t := j - 1 + i) (by omega)).2
        rw [show j - 1 + (i + 1) = j - 1 + i + 1 by omega]
        omega
  -- Paso 3: `q ∣ 2 * g₀`, porque de lo contrario uno de los `q` primeros primos sería múltiplo de `q`.
  have hq2g0 : q ∣ 2 * (halfGaps s).getD (j - 1) 0 := by
    refine Classical.byContradiction fun hndvd => ?_
    obtain ⟨i, hiq, hdv⟩ := exists_dvd_ap (trivialDivisors_of_prime hq) hndvd
      (((firstNPrimes (s + 2)).tail).getD (j - 1) 0)
    have hmod0 : ((firstNPrimes (s + 2)).tail).getD (j - 1 + i) 0 % q = 0 := by
      rw [hmodP i (by omega), Nat.mod_eq_zero_of_dvd hdv]
    have hqPi : q ∣ ((firstNPrimes (s + 2)).tail).getD (j - 1 + i) 0 :=
      Nat.dvd_of_mod_eq_zero hmod0
    have hPi_prime := (hpo (((firstNPrimes (s + 2)).tail).getD (j - 1 + i) 0)
      (getD_mem_of_lt _ _ (by omega))).1
    have hge := hPmono i (by omega)
    rcases (trivialDivisors_of_prime hPi_prime).2 q hqPi with h1 | h2
    · have := (trivialDivisors_of_prime hq).1
      omega
    · omega
  -- Paso 4: como `q` es primo impar, `q ∣ g₀`, y por congruencia `q ∣ g_r`.
  have hqg0 : q ∣ (halfGaps s).getD (j - 1) 0 := by
    rcases trivialDivisors_dvd_mul (trivialDivisors_of_prime hq) hq2g0 with h2 | hg
    · have hle := Nat.le_of_dvd (by decide) h2
      have h2le := (trivialDivisors_of_prime hq).1
      omega
    · exact hg
  intro r hr
  have hmodr : (halfGaps s).getD (j - 1 + r) 0 % q = 0 := by
    rw [hmodg r hr, Nat.mod_eq_zero_of_dvd hqg0]
  exact Nat.dvd_of_mod_eq_zero hmodr

/-! ### 11.3 Parte (b): El caso `2 * c ≥ B` (caminata 2-valuada y cota logarítmica) -/

/-- Si todos los semihuecos de la racha están en `[1, B]` y `2 * c ≥ B`,
    la caminata es periódica de período 2 (`g_{r+2} = g_r`). -/
theorem halfGaps_row2_large_step_period2 {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j) :
    ∀ r, r + 2 ≤ L + 1 →
      (halfGaps s).getD (j - 1 + (r + 2)) 0 = (halfGaps s).getD (j - 1 + r) 0 := by
  intro r hr
  have h1 := halfGaps_row2_zero_run_step hj hjL hz r (by omega)
  have h2 := halfGaps_row2_zero_run_step hj hjL hz (r + 1) (by omega)
  rw [show r + 1 + 1 = r + 2 by omega] at h2
  have hp0 : 1 ≤ (halfGaps s).getD (j - 1 + r) 0 := halfGaps_getD_pos (by omega)
  have hp2 : 1 ≤ (halfGaps s).getD (j - 1 + (r + 2)) 0 := halfGaps_getD_pos (by omega)
  have hB0 : (halfGaps s).getD (j - 1 + r) 0 ≤ B := hB r (by omega)
  have hB2 : (halfGaps s).getD (j - 1 + (r + 2)) 0 ≤ B := hB (r + 2) (by omega)
  unfold absDiff at h1 h2
  split at h1 <;> split at h2 <;> omega

/-- Consecuencia: los índices pares valen `g₀` y los impares valen `g₁`. -/
theorem halfGaps_row2_large_step_alternates {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j) :
    (∀ k, 2 * k ≤ L + 1 →
      (halfGaps s).getD (j - 1 + 2 * k) 0 = (halfGaps s).getD (j - 1) 0) ∧
    (∀ k, 2 * k + 1 ≤ L + 1 →
      (halfGaps s).getD (j - 1 + (2 * k + 1)) 0 = (halfGaps s).getD (j - 1 + 1) 0) := by
  have hper := halfGaps_row2_large_step_period2 hj hjL hz hB h2c
  constructor
  · intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hper (2 * k) (by omega)
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, h2, h1]
  · intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hper (2 * k + 1) (by omega)
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, h2, h1]

/-- Los primos de índice par de la racha forman una progresión aritmética de
    `⌊(L + 4) / 2⌋` términos y diferencia común `2 * (g₀ + g₁)`. -/
theorem halfGaps_row2_large_step_even_ap {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j) :
    ∀ k, k < (L + 4) / 2 →
      ((firstNPrimes (s + 2)).tail).getD (j - 1 + 2 * k) 0 =
        ((firstNPrimes (s + 2)).tail).getD (j - 1) 0 +
          k * (2 * ((halfGaps s).getD (j - 1) 0 + (halfGaps s).getD (j - 1 + 1) 0)) := by
  have halt := halfGaps_row2_large_step_alternates hj hjL hz hB h2c
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 := ih (by omega)
      have he := halt.1 k (by omega)
      have ho := halt.2 k (by omega)
      obtain ⟨hd1, hlt1⟩ := halfGaps_getD_double (s := s) (t := j - 1 + 2 * k) (by omega)
      obtain ⟨hd2, hlt2⟩ := halfGaps_getD_double (s := s) (t := j - 1 + (2 * k + 1)) (by omega)
      rw [he] at hd1
      rw [ho] at hd2
      rw [show j - 1 + 2 * (k + 1) = j - 1 + (2 * k + 1) + 1 by omega]
      rw [show j - 1 + (2 * k + 1) = j - 1 + 2 * k + 1 by omega] at hd2 hlt2 ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Todo primo `q ≤ ⌊(L + 4) / 2⌋` divide a `2 * (g₀ + g₁)` (por `ap_dvd_diff`). -/
theorem halfGaps_row2_large_step_dvd {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j)
    (hbig : (L + 4) / 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    ∀ q, Nat.Prime q → q ≤ (L + 4) / 2 →
      q ∣ 2 * ((halfGaps s).getD (j - 1) 0 + (halfGaps s).getD (j - 1 + 1) 0) := by
  intro q hq hqm
  obtain ⟨hlen, hpo, _⟩ := oddPrimes_facts s
  have hap := halfGaps_row2_large_step_even_ap hj hjL hz hB h2c
  apply ap_dvd_diff (p := ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) (m := (L + 4) / 2) _
    (trivialDivisors_of_prime hq) hqm (by omega)
  intro i hi
  rw [← hap i hi]
  exact trivialDivisors_of_prime (hpo _ (getD_mem_of_lt _ _ (by omega))).1

/-- El primorial de `⌊(L + 4) / 2⌋` divide a `2 * (g₀ + g₁)`. -/
theorem primorial_dvd_of_row2_large_step {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j)
    (hbig : (L + 4) / 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    primorial ((L + 4) / 2) ∣
      2 * ((halfGaps s).getD (j - 1) 0 + (halfGaps s).getD (j - 1 + 1) 0) := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Finset.mem_filter.mp hq).2.prime
  · intro q hq
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hq
    have := Finset.mem_range.mp hr
    exact halfGaps_row2_large_step_dvd hj hjL hz hB h2c hbig q hp (by omega)

/-- Con semihuecos `≤ B` y `2 * c ≥ B`, el primorial de `⌊(L + 4) / 2⌋` es `≤ 4 * B`. -/
theorem primorial_le_of_row2_large_step {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j)
    (hbig : (L + 4) / 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    primorial ((L + 4) / 2) ≤ 4 * B := by
  have hpos0 : 1 ≤ (halfGaps s).getD (j - 1) 0 := halfGaps_getD_pos (by omega)
  have hB0 : (halfGaps s).getD (j - 1) 0 ≤ B := hB 0 (by omega)
  have hB1 : (halfGaps s).getD (j - 1 + 1) 0 ≤ B := hB 1 (by omega)
  have hdvd := primorial_dvd_of_row2_large_step hj hjL hz hB h2c hbig
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Cota simple para la fila 2 con `2 * c ≥ B`.**
    `4^⌊(L+4)/4⌋ ≤ ⌊(L+4)/2⌋^(log₂(4B) + 1)`. -/
theorem row2_large_step_bound {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j)
    (hbig : (L + 4) / 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    4 ^ ((L + 4) / 4) ≤ ((L + 4) / 2) ^ (Nat.log 2 (4 * B) + 1) := by
  have hprim := primorial_le_of_row2_large_step hj hjL hz hB h2c hbig
  set m := (L + 4) / 2 with hm
  have hpi : primeCount m ≤ Nat.log 2 (4 * B) :=
    Nat.le_log_of_pow_le (by decide) ((two_pow_primeCount_le_primorial _).trans hprim)
  set n := (L + 4) / 4 with hn
  have hn0 : 0 < n := by omega
  have h2n : 2 * n ≤ m := by omega
  have hpimono : primeCount (2 * n) ≤ primeCount m := by
    unfold primeCount
    exact Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega)))
  calc 4 ^ n ≤ 2 * n * Nat.centralBinom n := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn0
    _ ≤ 2 * n * (2 * n) ^ primeCount (2 * n) :=
        Nat.mul_le_mul_left _ (centralBinom_le_pow_primeCount n hn0)
    _ = (2 * n) ^ (primeCount (2 * n) + 1) := by ring
    _ ≤ m ^ (primeCount (2 * n) + 1) := Nat.pow_le_pow_left h2n _
    _ ≤ m ^ (Nat.log 2 (4 * B) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)

/-- **Cota `O(log B)` para la fila 2 con `2 * c ≥ B`.**
    `4^⌊(L+4)/4⌋ ≤ ⌊(L+4)/2⌋^(√⌊(L+4)/2⌋ + 2) · 4B`; tomando logaritmos en base 2,
    `L ≤ (2 + o(1)) · log₂ B`. -/
theorem row2_large_step_bound_log {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L + 1 ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 2 (j + t) = 0)
    (hB : ∀ r, r ≤ L + 1 → (halfGaps s).getD (j - 1 + r) 0 ≤ B)
    (h2c : B ≤ 2 * arr (halfGaps s) 1 j)
    (hbig : (L + 4) / 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    4 ^ ((L + 4) / 4) ≤ ((L + 4) / 2) ^ (Nat.sqrt ((L + 4) / 2) + 2) * (4 * B) := by
  have hprim := primorial_le_of_row2_large_step hj hjL hz hB h2c hbig
  set m := (L + 4) / 2 with hm
  set n := (L + 4) / 4 with hn
  have hn0 : 0 < n := by omega
  have h2n : 2 * n ≤ m := by omega
  have hmono : primorial (2 * n) ≤ primorial m := by
    apply Nat.le_of_dvd (primorial_pos _)
    unfold primorial
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega)))
  calc 4 ^ n ≤ 2 * n * Nat.centralBinom n := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn0
    _ ≤ 2 * n * ((2 * n) ^ (Nat.sqrt (2 * n) + 1) * primorial (2 * n)) :=
        Nat.mul_le_mul_left _ (centralBinom_le_sqrt_mul_primorial n hn0)
    _ = (2 * n) ^ (Nat.sqrt (2 * n) + 2) * primorial (2 * n) := by ring
    _ ≤ m ^ (Nat.sqrt m + 2) * (4 * B) := by
        apply Nat.mul_le_mul
        · calc (2 * n) ^ (Nat.sqrt (2 * n) + 2) ≤ m ^ (Nat.sqrt (2 * n) + 2) :=
                Nat.pow_le_pow_left h2n _
            _ ≤ m ^ (Nat.sqrt m + 2) :=
                Nat.pow_le_pow_right (by omega) (by have := Nat.sqrt_le_sqrt h2n; omega)
        · exact hmono.trans hprim

end ProthGilbreath
