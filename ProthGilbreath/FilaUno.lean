import ProthGilbreath.Ejemplo

/-! # Parte 9: fila 1 del axioma (ii) y el lema del primorial

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 9. Fila 1 del axioma (ii): el lema del primorial

    Una racha de `L` ceros en la fila 1 de `halfGaps` significa `L + 1`
    semihuecos iguales, o sea `L + 2` primos consecutivos en progresión
    aritmética con diferencia `2g`. Si un primo `q ≤ L + 2` no divide a `2g`,
    los términos recorren todas las clases módulo `q` y alguno es múltiplo de
    `q`; como es primo y mayor que `q`, es imposible. Entonces todo primo
    `q ≤ L + 2` divide a `2g`, y el primorial de `L + 2` también.

    Con una cota `B` para los semihuecos, el primorial de `L + 2` es `≤ 2B`, y
    la cota de Chebyshev elemental (vía el coeficiente binomial central) da
    `4^⌊(L+2)/2⌋ ≤ (L + 2)^(log₂(2B) + 1)`, es decir `L = O(log B · log log B)`.
    No usa ninguna hipótesis abierta.
    ═══════════════════════════════════════════════════════════════════════ -/

/-! ### 9.1 Primos en progresión aritmética -/

/-- La propiedad de los primos que usa el argumento: sus únicos divisores son `1` y él mismo. -/
def TrivialDivisors (x : Nat) : Prop := 2 ≤ x ∧ ∀ e, e ∣ x → e = 1 ∨ e = x

/-- Lema de Euclides para `TrivialDivisors`. -/
theorem trivialDivisors_dvd_mul {q a b : Nat} (hq : TrivialDivisors q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  rcases hq.2 (Nat.gcd q a) (Nat.gcd_dvd_left q a) with hg | hg
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hg h)
  · left
    rw [← hg]
    exact Nat.gcd_dvd_right q a

/-- Palomar: una función inyectiva de `[0, n)` en `[0, n)` es sobreyectiva. -/
theorem inj_surj : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n → f i < n) →
    (∀ i, i < n → ∀ j, j < n → f i = f j → i = j) → ∀ y, y < n → ∃ i, i < n ∧ f i = y
  | 0, _, _, _, y, hy => absurd hy (Nat.not_lt_zero y)
  | n + 1, f, hmap, hinj, y, hy => by
      -- `g` repara el único valor `n` usando `f n`.
      let g : Nat → Nat := fun i => if f i = n then f n else f i
      have hfn : ∀ i, i < n → f i = n → f n < n := by
        intro i hi hfi
        have hne : f n ≠ f i := fun h => by
          have := hinj n (by omega) i (by omega) h
          omega
        have := hmap n (by omega)
        omega
      have hgmap : ∀ i, i < n → g i < n := by
        intro i hi
        show (if f i = n then f n else f i) < n
        by_cases hfi : f i = n
        · rw [if_pos hfi]
          exact hfn i hi hfi
        · rw [if_neg hfi]
          have := hmap i (by omega)
          omega
      have hginj : ∀ i, i < n → ∀ j, j < n → g i = g j → i = j := by
        intro i hi j hj h
        change (if f i = n then f n else f i) = (if f j = n then f n else f j) at h
        by_cases hfi : f i = n <;> by_cases hfj : f j = n
        · exact hinj i (by omega) j (by omega) (by rw [hfi, hfj])
        · rw [if_pos hfi, if_neg hfj] at h
          have := hinj n (by omega) j (by omega) h
          omega
        · rw [if_neg hfi, if_pos hfj] at h
          have := hinj i (by omega) n (by omega) h
          omega
        · rw [if_neg hfi, if_neg hfj] at h
          exact hinj i (by omega) j (by omega) h
      have ih := inj_surj n g hgmap hginj
      by_cases hyn : y = n
      · rw [hyn]
        by_cases han : f n = n
        · exact ⟨n, by omega, han⟩
        · have hlt : f n < n := by
            have := hmap n (by omega)
            omega
          obtain ⟨i, hi, hgi⟩ := ih (f n) hlt
          change (if f i = n then f n else f i) = f n at hgi
          by_cases hfi : f i = n
          · exact ⟨i, by omega, hfi⟩
          · rw [if_neg hfi] at hgi
            have := hinj i (by omega) n (by omega) hgi
            omega
      · obtain ⟨i, hi, hgi⟩ := ih y (by omega)
        change (if f i = n then f n else f i) = y at hgi
        by_cases hfi : f i = n
        · rw [if_pos hfi] at hgi
          exact ⟨n, by omega, hgi⟩
        · rw [if_neg hfi] at hgi
          exact ⟨i, by omega, hgi⟩

/-- Si `q ∤ d`, alguno de los `q` primeros términos de `p, p + d, p + 2d, …` es múltiplo de `q`. -/
theorem exists_dvd_ap {q d : Nat} (hq : TrivialDivisors q) (hd : ¬ q ∣ d) (p : Nat) :
    ∃ i, i < q ∧ q ∣ p + i * d := by
  have hq0 : 0 < q := by
    have := hq.1
    omega
  have hlt : ∀ i, i < q → ∀ j, j < q → i < j → (p + i * d) % q ≠ (p + j * d) % q := by
    intro i hi j hj hij h
    have h1 : q ∣ (p + j * d) - (p + i * d) :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    rw [Nat.add_sub_add_left, ← Nat.sub_mul] at h1
    rcases trivialDivisors_dvd_mul hq h1 with h2 | h2
    · have := Nat.le_of_dvd (by omega) h2
      omega
    · exact hd h2
  obtain ⟨i, hi, hfi⟩ := inj_surj q (fun i => (p + i * d) % q)
    (fun i _ => Nat.mod_lt _ hq0)
    (fun i hi j hj h => by
      rcases Nat.lt_trichotomy i j with hij | hij | hij
      · exact absurd h (hlt i hi j hj hij)
      · exact hij
      · exact absurd h.symm (hlt j hj i hi hij))
    0 hq0
  exact ⟨i, hi, Nat.dvd_of_mod_eq_zero hfi⟩

/-- **Primos en progresión aritmética.** Si `p, p + d, …, p + (m − 1)d` tienen divisores
    triviales, todo `q ≤ m` con divisores triviales y `q < p` divide a `d`. -/
theorem ap_dvd_diff {p d m q : Nat} (hap : ∀ i, i < m → TrivialDivisors (p + i * d))
    (hq : TrivialDivisors q) (hqm : q ≤ m) (hqp : q < p) : q ∣ d := by
  refine Classical.byContradiction fun hd => ?_
  obtain ⟨i, hi, hdv⟩ := exists_dvd_ap hq hd p
  rcases (hap i (by omega)).2 q hdv with h | h
  · have := hq.1
    omega
  · have : p ≤ p + i * d := Nat.le_add_right _ _
    omega

/-! ### 9.2 La lista de primos -/

/-- Un primo tiene divisores triviales. -/
theorem trivialDivisors_of_prime {x : Nat} (hx : Nat.Prime x) : TrivialDivisors x :=
  ⟨hx.two_le, fun e he => hx.eq_one_or_self_of_dvd e he⟩

/-- Los primos generados a partir de `m` son `≥ m`. -/
theorem firstNPrimesAux_ge : ∀ (n m : Nat), ∀ x ∈ firstNPrimesAux n m, m ≤ x
  | 0, _, x, h => by simp [firstNPrimesAux] at h
  | n + 1, m, x, h => by
      simp only [firstNPrimesAux, List.mem_cons] at h
      have hge : m ≤ nextPrimeFrom m := nextPrimeAux_ge _ _
      rcases h with h | h
      · omega
      · have := firstNPrimesAux_ge n _ x h
        omega

/-- Todos los elementos generados son primos. -/
theorem firstNPrimesAux_prime : ∀ (n m : Nat), 1 ≤ m → ∀ x ∈ firstNPrimesAux n m, Nat.Prime x
  | 0, _, _, x, h => by simp [firstNPrimesAux] at h
  | n + 1, m, hm, x, h => by
      simp only [firstNPrimesAux, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        exact nextPrimeFrom_prime hm
      · exact firstNPrimesAux_prime n _ (by omega) x h

/-- La lista generada es estrictamente creciente. -/
theorem firstNPrimesAux_sorted : ∀ (n m : Nat), (firstNPrimesAux n m).Pairwise (· < ·)
  | 0, _ => List.Pairwise.nil
  | n + 1, m => by
      simp only [firstNPrimesAux]
      refine List.Pairwise.cons ?_ (firstNPrimesAux_sorted n _)
      intro x hx
      have := firstNPrimesAux_ge n _ x hx
      omega

theorem getD_mem_of_lt : ∀ (l : List Nat) (t : Nat), t < l.length → l.getD t 0 ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => by simp
  | _ :: xs, t + 1, h => by
      show xs.getD t 0 ∈ _
      exact List.mem_cons_of_mem _ (getD_mem_of_lt xs t (by simp at h; omega))

theorem getD_lt_succ_of_pairwise : ∀ (l : List Nat), l.Pairwise (· < ·) →
    ∀ t, t + 1 < l.length → l.getD t 0 < l.getD (t + 1) 0
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | x :: y :: rest, hp, 0, _ => by
      show x < y
      exact List.rel_of_pairwise_cons hp (by simp)
  | _ :: y :: rest, hp, t + 1, h => by
      show (y :: rest).getD t 0 < (y :: rest).getD (t + 1) 0
      exact getD_lt_succ_of_pairwise (y :: rest) (List.Pairwise.of_cons hp) t
        (by simp at h ⊢; omega)

theorem getD_map_half : ∀ (l : List Nat) (t : Nat), (l.map (· / 2)).getD t 0 = l.getD t 0 / 2
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: xs, t + 1 => by
      show (xs.map (· / 2)).getD t 0 = xs.getD t 0 / 2
      exact getD_map_half xs t

/-- Los primos impares `3, 5, 7, …` de los que salen los semihuecos. -/
theorem oddPrimes_facts (s : Nat) :
    ((firstNPrimes (s + 2)).tail).length = s + 1 ∧
    (∀ x ∈ (firstNPrimes (s + 2)).tail, Nat.Prime x ∧ x % 2 = 1) ∧
    ((firstNPrimes (s + 2)).tail).Pairwise (· < ·) := by
  obtain ⟨r₀, rest, hfp, hodd⟩ := firstNPrimes_shape (n := s + 2) (by omega)
  have hlen := firstNPrimes_length (s + 2)
  have hsort : (firstNPrimes (s + 2)).Pairwise (· < ·) := firstNPrimesAux_sorted _ _
  have hpr : ∀ x ∈ firstNPrimes (s + 2), Nat.Prime x := firstNPrimesAux_prime _ _ (by decide)
  rw [hfp] at hlen hsort hpr ⊢
  simp only [List.tail_cons]
  refine ⟨by simp at hlen ⊢; omega, fun x hx => ⟨hpr x (List.mem_cons_of_mem _ hx), hodd x hx⟩,
    List.Pairwise.of_cons hsort⟩

/-- Cada semihueco, por dos, es la diferencia de dos primos impares consecutivos. -/
theorem halfGaps_getD_double {s t : Nat} (ht : t < s) :
    2 * (halfGaps s).getD t 0 =
      ((firstNPrimes (s + 2)).tail).getD (t + 1) 0 - ((firstNPrimes (s + 2)).tail).getD t 0 ∧
    ((firstNPrimes (s + 2)).tail).getD t 0 < ((firstNPrimes (s + 2)).tail).getD (t + 1) 0 := by
  obtain ⟨hlen, hpo, hsort⟩ := oddPrimes_facts s
  have hlt := getD_lt_succ_of_pairwise _ hsort t (by omega)
  have ho1 := (hpo _ (getD_mem_of_lt _ t (by omega))).2
  have ho2 := (hpo _ (getD_mem_of_lt _ (t + 1) (by omega))).2
  refine ⟨?_, hlt⟩
  unfold halfGaps
  rw [getD_map_half, diffList_getD ((firstNPrimes (s + 2)).tail) t (by omega)]
  unfold absDiff
  split <;> omega

/-! ### 9.3 Rachas de ceros en la fila 1 -/

/-- **Lema del primorial (fila 1).** Si la fila 1 de `halfGaps s` tiene `L` ceros seguidos desde
    la columna `j` y el primer primo de la racha, `p_(j+1)`, supera `L + 2`, entonces todo primo
    `q ≤ L + 2` divide al doble del semihueco común. (Sin la última hipótesis falla: `3, 5, 7`.) -/
theorem halfGaps_row1_zero_run {s j L : Nat} (hj : 1 ≤ j) (hjL : j + L ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 1 (j + t) = 0)
    (hbig : L + 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    ∀ q, Nat.Prime q → q ≤ L + 2 → q ∣ 2 * (halfGaps s).getD (j - 1) 0 := by
  intro q hq hqL
  obtain ⟨hlen, hpo, _⟩ := oddPrimes_facts s
  have hlenh := halfGaps_length s
  -- Los semihuecos de la racha son todos iguales al primero.
  have heq : ∀ i, i ≤ L → (halfGaps s).getD (j - 1 + i) 0 = (halfGaps s).getD (j - 1) 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
        have h0 := hz i (by omega)
        unfold arr at h0
        rw [show diffIter 1 (halfGaps s) = diffList (halfGaps s) from rfl,
          diffList_getD (halfGaps s) (j + i - 1) (by omega)] at h0
        rw [show j + i - 1 = j - 1 + i by omega, show j - 1 + i + 1 = j - 1 + (i + 1) by omega] at h0
        have h1 := ih (by omega)
        unfold absDiff at h0
        split at h0 <;> omega
  -- Los primos de la racha forman una progresión aritmética de `L + 2` términos.
  generalize hg : (halfGaps s).getD (j - 1) 0 = g at heq ⊢
  have hap : ∀ i, i ≤ L + 1 → ((firstNPrimes (s + 2)).tail).getD (j - 1 + i) 0 =
      ((firstNPrimes (s + 2)).tail).getD (j - 1) 0 + i * (2 * g) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        have h1 := ih (by omega)
        obtain ⟨h2, h3⟩ := halfGaps_getD_double (s := s) (t := j - 1 + i) (by omega)
        rw [heq i (by omega)] at h2
        rw [show j - 1 + (i + 1) = j - 1 + i + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
  apply ap_dvd_diff (p := ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) (m := L + 2) _
    (trivialDivisors_of_prime hq) hqL (by omega)
  intro i hi
  rw [← hap i (by omega)]
  exact trivialDivisors_of_prime (hpo _ (getD_mem_of_lt _ _ (by omega))).1

/-! ### 9.4 Cota con el primorial y Chebyshev elemental -/

/-- El primorial de `L + 2` divide al doble del semihueco común. -/
theorem primorial_dvd_of_row1_zero_run {s j L : Nat} (hj : 1 ≤ j) (hjL : j + L ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 1 (j + t) = 0)
    (hbig : L + 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0) :
    primorial (L + 2) ∣ 2 * (halfGaps s).getD (j - 1) 0 := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Finset.mem_filter.mp hq).2.prime
  · intro q hq
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hq
    have := Finset.mem_range.mp hr
    exact halfGaps_row1_zero_run hj hjL hz hbig q hp (by omega)

/-- Cantidad de primos `≤ n`. -/
def primeCount (n : Nat) : Nat := ((Finset.range (n + 1)).filter Nat.Prime).card

/-- `2^π(n) ≤ n#`. -/
theorem two_pow_primeCount_le_primorial (n : Nat) : 2 ^ primeCount n ≤ primorial n := by
  unfold primeCount primorial
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => (Finset.mem_filter.mp hp).2.two_le)

/-- Chebyshev elemental: el binomial central es `≤ (2n)^π(2n)`. -/
theorem centralBinom_le_pow_primeCount (n : Nat) (hn : 0 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ primeCount (2 * n) := by
  calc Nat.centralBinom n
      = ∏ p ∈ Finset.range (2 * n + 1), p ^ (Nat.centralBinom n).factorization p :=
        (Nat.prod_pow_factorization_centralBinom n).symm
    _ ≤ ∏ p ∈ Finset.range (2 * n + 1), (if p.Prime then 2 * n else 1) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p _
        split_ifs with hp
        · rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.pow_factorization_choose_le (by omega)
        · simp [Nat.factorization_eq_zero_of_non_prime _ hp]
    _ = (2 * n) ^ primeCount (2 * n) := by
        rw [← Finset.prod_filter, Finset.prod_const, primeCount]

/-- Con semihuecos `≤ B`, el primorial de `L + 2` es `≤ 2B`. -/
theorem primorial_le_of_row1_zero_run {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 1 (j + t) = 0)
    (hbig : L + 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0)
    (hB : (halfGaps s).getD (j - 1) 0 ≤ B) :
    primorial (L + 2) ≤ 2 * B := by
  -- El semihueco común es positivo: los primos crecen.
  have hpos : 0 < (halfGaps s).getD (j - 1) 0 := by
    obtain ⟨h1, h2⟩ := halfGaps_getD_double (s := s) (t := j - 1) (by omega)
    omega
  have := Nat.le_of_dvd (by omega) (primorial_dvd_of_row1_zero_run hj hjL hz hbig)
  omega

/-- **Cota para las rachas de ceros en la fila 1 (versión simple).** Con semihuecos `≤ B`,
    `4^⌊(L+2)/2⌋ ≤ (L + 2)^(log₂(2B) + 1)`; en particular `L = O(log B · log log B)`. -/
theorem row1_zero_run_bound {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 1 (j + t) = 0)
    (hbig : L + 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0)
    (hB : (halfGaps s).getD (j - 1) 0 ≤ B) :
    4 ^ ((L + 2) / 2) ≤ (L + 2) ^ (Nat.log 2 (2 * B) + 1) := by
  have hprim := primorial_le_of_row1_zero_run hj hjL hz hbig hB
  -- `π(L + 2) ≤ log₂(2B)`.
  have hpi : primeCount (L + 2) ≤ Nat.log 2 (2 * B) :=
    Nat.le_log_of_pow_le (by decide) ((two_pow_primeCount_le_primorial _).trans hprim)
  -- Chebyshev con `n = ⌊(L+2)/2⌋`.
  set n := (L + 2) / 2 with hn
  have hn0 : 0 < n := by omega
  have h2n : 2 * n ≤ L + 2 := by omega
  have hpimono : primeCount (2 * n) ≤ primeCount (L + 2) := by
    unfold primeCount
    exact Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega)))
  calc 4 ^ n ≤ 2 * n * Nat.centralBinom n := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn0
    _ ≤ 2 * n * (2 * n) ^ primeCount (2 * n) :=
        Nat.mul_le_mul_left _ (centralBinom_le_pow_primeCount n hn0)
    _ = (2 * n) ^ (primeCount (2 * n) + 1) := by ring
    _ ≤ (L + 2) ^ (primeCount (2 * n) + 1) := Nat.pow_le_pow_left h2n _
    _ ≤ (L + 2) ^ (Nat.log 2 (2 * B) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)

/-! ### 9.5 Cota O(log B): los primos grandes aparecen a lo sumo una vez -/

/-- Chebyshev afinado: en el binomial central, los primos `p` con `p² > 2n` aparecen con
    exponente `≤ 1`, así que `centralBinom n ≤ (2n)^(√(2n) + 1) · (2n)#`. -/
theorem centralBinom_le_sqrt_mul_primorial (n : Nat) (hn : 0 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ (Nat.sqrt (2 * n) + 1) * primorial (2 * n) := by
  calc Nat.centralBinom n
      = ∏ p ∈ Finset.range (2 * n + 1), p ^ (Nat.centralBinom n).factorization p :=
        (Nat.prod_pow_factorization_centralBinom n).symm
    _ = ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime,
          p ^ (Nat.centralBinom n).factorization p := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro p _
        split_ifs with hp
        · rfl
        · simp [Nat.factorization_eq_zero_of_non_prime _ hp]
    _ ≤ ∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime,
          ((if p * p ≤ 2 * n then 2 * n else 1) * p) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpp := (Finset.mem_filter.mp hp).2
        rw [Nat.centralBinom_eq_two_mul_choose]
        split_ifs with hsq
        · calc p ^ (Nat.choose (2 * n) n).factorization p ≤ 2 * n :=
                Nat.pow_factorization_choose_le (by omega)
            _ ≤ 2 * n * p := Nat.le_mul_of_pos_right _ hpp.pos
        · have h1 : (Nat.choose (2 * n) n).factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (by rw [Nat.pow_two]; omega)
          calc p ^ (Nat.choose (2 * n) n).factorization p ≤ p ^ 1 :=
                Nat.pow_le_pow_right hpp.pos h1
            _ = 1 * p := by ring
    _ = (∏ p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime,
          (if p * p ≤ 2 * n then 2 * n else 1)) * primorial (2 * n) := by
        rw [Finset.prod_mul_distrib, primorial]
    _ ≤ (2 * n) ^ (Nat.sqrt (2 * n) + 1) * primorial (2 * n) := by
        apply Nat.mul_le_mul_right
        rw [← Finset.prod_filter, Finset.prod_const]
        refine Nat.pow_le_pow_right (by omega) ?_
        calc ((Finset.range (2 * n + 1)).filter Nat.Prime |>.filter (fun p => p * p ≤ 2 * n)).card
            ≤ (Finset.range (Nat.sqrt (2 * n) + 1)).card := by
              apply Finset.card_le_card
              intro p hp
              have h := (Finset.mem_filter.mp hp).2
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr h))
          _ = Nat.sqrt (2 * n) + 1 := Finset.card_range _

/-- **Cota O(log B) para las rachas de ceros en la fila 1.** Con semihuecos `≤ B`,
    `4^⌊(L+2)/2⌋ ≤ (L + 2)^(√(L+2) + 2) · 2B`. Tomando logaritmos,
    `L + 2 ≤ log₂(2B) + 1 + (√(L+2) + 2) · log₂(L + 2)`, es decir `L ≤ (1 + o(1)) · log₂ B`. -/
theorem row1_zero_run_bound_log {s j L B : Nat} (hj : 1 ≤ j) (hjL : j + L ≤ s)
    (hz : ∀ t, t < L → arr (halfGaps s) 1 (j + t) = 0)
    (hbig : L + 2 < ((firstNPrimes (s + 2)).tail).getD (j - 1) 0)
    (hB : (halfGaps s).getD (j - 1) 0 ≤ B) :
    4 ^ ((L + 2) / 2) ≤ (L + 2) ^ (Nat.sqrt (L + 2) + 2) * (2 * B) := by
  have hprim := primorial_le_of_row1_zero_run hj hjL hz hbig hB
  set n := (L + 2) / 2 with hn
  have hn0 : 0 < n := by omega
  have h2n : 2 * n ≤ L + 2 := by omega
  have hmono : primorial (2 * n) ≤ primorial (L + 2) := by
    apply Nat.le_of_dvd (primorial_pos _)
    unfold primorial
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.filter_subset_filter _ (Finset.range_subset_range.mpr (by omega)))
  calc 4 ^ n ≤ 2 * n * Nat.centralBinom n := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn0
    _ ≤ 2 * n * ((2 * n) ^ (Nat.sqrt (2 * n) + 1) * primorial (2 * n)) :=
        Nat.mul_le_mul_left _ (centralBinom_le_sqrt_mul_primorial n hn0)
    _ = (2 * n) ^ (Nat.sqrt (2 * n) + 2) * primorial (2 * n) := by ring
    _ ≤ (L + 2) ^ (Nat.sqrt (L + 2) + 2) * (2 * B) := by
        apply Nat.mul_le_mul
        · calc (2 * n) ^ (Nat.sqrt (2 * n) + 2) ≤ (L + 2) ^ (Nat.sqrt (2 * n) + 2) :=
                Nat.pow_le_pow_left h2n _
            _ ≤ (L + 2) ^ (Nat.sqrt (L + 2) + 2) :=
                Nat.pow_le_pow_right (by omega) (by have := Nat.sqrt_le_sqrt h2n; omega)
        · exact hmono.trans hprim

end ProthGilbreath
