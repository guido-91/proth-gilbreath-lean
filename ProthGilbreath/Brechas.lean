import ProthGilbreath.Primos

/-! # Partes 3 y 4: lema de las brechas y el lema soñado

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 3. Lema de las brechas
    ═══════════════════════════════════════════════════════════════════════ -/

/-- Caracterización exacta, válida para cualquier par de naturales. -/
theorem absDiff_zeroOrTwo_iff (a b : Nat) :
    ZeroOrTwo (absDiff a b) ↔ (a = b ∨ b = a + 2 ∨ a = b + 2) := by
  unfold ZeroOrTwo absDiff
  split <;> omega

/-- Caracterización en forma de cota: aquí la paridad SÍ es imprescindible. -/
theorem absDiff_zeroOrTwo_iff_of_even {a b : Nat} (ha : Even a) (hb : Even b) :
    ZeroOrTwo (absDiff a b) ↔ (a ≤ b + 2 ∧ b ≤ a + 2) := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  unfold ZeroOrTwo absDiff
  split <;> omega

/-- Testigo de que la paridad no se puede eliminar del lema anterior. -/
theorem absDiff_le_two_not_iff :
    ¬ (ZeroOrTwo (absDiff 1 2) ↔ (1 ≤ 2 + 2 ∧ 2 ≤ 1 + 2)) := by
  decide

/-- Versión contextualizada para tres primos consecutivos impares.
    Observación: las hipótesis de primalidad y orden NO se usan; la
    caracterización vale para cualquier par de brechas. -/
theorem gilbreath_gap_step {p q r : Nat}
    (_hp : p.Prime) (_hq : q.Prime) (_hr : r.Prime)
    (_h2 : 2 < p) (_hpq : p < q) (_hqr : q < r) :
    ZeroOrTwo (absDiff (q - p) (r - q)) ↔
      (q - p = r - q ∨ r - q = (q - p) + 2 ∨ q - p = (r - q) + 2) :=
  absDiff_zeroOrTwo_iff (q - p) (r - q)

/-- Las brechas entre primos impares son pares. -/
theorem even_gap {p q : Nat} (hp : p.Prime) (hq : q.Prime) (h2 : 2 < p) (hpq : p < q) :
    Even (q - p) :=
  Nat.Odd.sub_odd (hq.odd_of_ne_two (by omega)) (hp.odd_of_ne_two (by omega))

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 4. El "lema soñado" y su refutación
    ═══════════════════════════════════════════════════════════════════════ -/

/-- Hipótesis literal: ninguna entrada de ninguna fila supera 2. (FALSA.) -/
def BoundedPrimeGaps : Prop :=
  ∀ n k : Nat, 2 ≤ n → 1 ≤ k → k < n → ∀ x ∈ gilbreathRow n k, x ≤ 2

set_option maxRecDepth 10000 in
/-- `BoundedPrimeGaps` es falsa: con `n = 5` la fila 1 es `[1, 2, 2, 4]`. -/
theorem not_boundedPrimeGaps : ¬ BoundedPrimeGaps := by
  intro h
  have h4 : (4 : Nat) ≤ 2 :=
    h 5 1 (by decide) (by decide) (by decide) 4 (by decide)
  exact absurd h4 (by decide)

/-- Lema soñado (versión literal). Se demuestra, pero por vacuidad. -/
theorem gilbreath_from_bounded_gaps (h : BoundedPrimeGaps) : GilbreathConjecture :=
  absurd h not_boundedPrimeGaps

/-- Por tanto el lema soñado literal es vacío. -/
theorem gilbreath_from_bounded_gaps_is_vacuous (h : BoundedPrimeGaps) :
    GilbreathConjecture :=
  absurd h not_boundedPrimeGaps

/-- Cabeza impar y cola par, expresado con restos módulo 2. -/
def ParityShape (l : List Nat) : Prop :=
  (∀ h, l.head? = some h → h % 2 = 1) ∧ ∀ x ∈ l.tail, x % 2 = 0

/-- Si todos los elementos tienen la misma paridad, sus diferencias son pares. -/
theorem diffList_even_of_same_parity : ∀ (l : List Nat) (r : Nat),
    (∀ x ∈ l, x % 2 = r) → ∀ z ∈ diffList l, z % 2 = 0
  | [], _, _ => by simp [diffList]
  | [_], _, _ => by simp [diffList]
  | x :: y :: rest, r, h => by
      intro z hz
      rw [diffList] at hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst hz
        have hx := h x (by simp)
        have hy := h y (by simp)
        rw [absDiff_mod_two]
        omega
      · exact diffList_even_of_same_parity (y :: rest) r
          (fun a ha => h a (by simp [ha])) z hz

/-- `diffList` preserva "cabeza impar, cola par". -/
theorem parityShape_diffList : ∀ l : List Nat, ParityShape l → ParityShape (diffList l)
  | [], _ => by simp [ParityShape, diffList]
  | [_], _ => by simp [ParityShape, diffList]
  | x :: y :: rest, ⟨hh, ht⟩ => by
      rw [diffList]
      have hx : x % 2 = 1 := hh x rfl
      have htail : ∀ z ∈ y :: rest, z % 2 = 0 := ht
      have hy := htail y (by simp)
      refine ⟨fun h hh' => ?_, diffList_even_of_same_parity (y :: rest) 0 htail⟩
      simp only [List.head?_cons, Option.some.injEq] at hh'
      subst hh'
      rw [absDiff_mod_two]
      omega

theorem parityShape_diffIter : ∀ (n : Nat) (l : List Nat),
    ParityShape l → ParityShape (diffIter n l)
  | 0, _, h => by simpa [diffIter] using h
  | n + 1, l, h => by
      rw [diffIter]
      exact parityShape_diffIter n (diffList l) (parityShape_diffList l h)

/-- La fila 1 de `2 :: impares` tiene cabeza impar y cola par. -/
theorem parityShape_row_one (r₀ : Nat) (rest : List Nat)
    (h : ∀ x ∈ r₀ :: rest, x % 2 = 1) : ParityShape (diffList (2 :: r₀ :: rest)) := by
  rw [diffList]
  have hr := h r₀ (by simp)
  refine ⟨fun a ha => ?_, diffList_even_of_same_parity (r₀ :: rest) 1 h⟩
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  rw [absDiff_mod_two]
  omega

/-- Paridad de las filas del triángulo de los primos (forma módulo 2). -/
theorem gilbreathRow_parityShape (n k : Nat) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    ParityShape (gilbreathRow n k) := by
  obtain ⟨r₀, rest, hfp, hodd⟩ := firstNPrimes_shape hn
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show ParityShape (diffIter (j + 1) (firstNPrimes n))
  rw [diffIter, hfp]
  exact parityShape_diffIter j _ (parityShape_row_one r₀ rest hodd)

/-- **Invariante de paridad**: toda fila `k ≥ 1` tiene cabeza impar y cola par. -/
theorem gilbreathRow_parity (n k : Nat) (hn : 2 ≤ n) (hk : 1 ≤ k) (_hkn : k < n) :
    (∀ h, (gilbreathRow n k).head? = some h → Odd h) ∧
    (∀ x ∈ (gilbreathRow n k).tail, Even x) := by
  obtain ⟨hh, ht⟩ := gilbreathRow_parityShape n k hn hk
  refine ⟨fun h hh' => ⟨h / 2, ?_⟩, fun x hx => ⟨x / 2, ?_⟩⟩
  · have := hh h hh'
    omega
  · have := ht x hx
    omega

/-- Hipótesis relativizada a un umbral `k₀ < n` (no vacía). -/
def BoundedPrimeGapsFrom : Prop :=
  ∀ n : Nat, 2 ≤ n → ∃ k₀ : Nat, 1 ≤ k₀ ∧ k₀ < n ∧
    (∀ k, 1 ≤ k → k ≤ k₀ → (gilbreathRow n k).head? = some 1) ∧
    (∀ x ∈ gilbreathRow n k₀, x ≤ 2)

/-- **Lema soñado (versión útil).** La fila `k₀` acotada por 2 ya tiene forma
de Gilbreath (por la paridad), y el lema de preservación la propaga. -/
theorem gilbreath_from_bounded_gaps' (h : BoundedPrimeGapsFrom) :
    GilbreathConjecture := by
  intro n k hn hk hkn
  obtain ⟨k₀, hk₀, hk₀n, hheads, hbound⟩ := h n hn
  by_cases hle : k ≤ k₀
  · exact hheads k hk hle
  · have hshape : Gilbreath (gilbreathRow n k₀) :=
      gilbreath_of_head_bound (hheads k₀ hk₀ (Nat.le_refl _)) hbound
        (gilbreathRow_parityShape n k₀ hn hk₀).2
    have hlen : (k - k₀) + 1 ≤ (gilbreathRow n k₀).length := by
      rw [gilbreathRow_length]
      omega
    have hG := gilbreath_iterate (k - k₀) _ hshape hlen
    have hrow : diffIter (k - k₀) (gilbreathRow n k₀) = gilbreathRow n k := by
      show diffIter (k - k₀) (diffIter k₀ (firstNPrimes n)) = diffIter k (firstNPrimes n)
      rw [← diffIter_add]
      congr 1
      omega
    rw [← hrow]
    exact gilbreath_head hG

end ProthGilbreath
