import ProthGilbreath.Clusters

/-! # Parte 13: absorción lineal, camino de ascenso y bloques bivaluados

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 13. Absorción lineal: camino de ascenso y bloques bivaluados
    ═══════════════════════════════════════════════════════════════════════

    Resultado principal (`linear_absorption`): si toda la fila inicial está
    acotada por `H` y ningún tramo de ninguna fila valuado en `{0, d}` con
    `d ≥ 2` (y que contenga algún `d`) mide más de `B`, entonces **todas** las
    filas `i ≥ B · (H − 1)` están en `{0, 1}`. El costo es lineal en `H`
    (el criterio de Chase–Hunter–Tao paga `L · 8^M`, del orden de `L · H³`).

    Idea de la prueba.
      * Camino de ascenso: si `v = |p − q| ≥ 1`, el padre mayor vale
        `v + (hermano)`. Subiendo por el padre mayor, el valor no decrece y
        aumenta en cada paso con hermano no nulo.
      * Etapa diádica: si las filas `≥ i₀` están acotadas por `U` y `2v > U`,
        un paso con hermano nulo hace crecer en 1 el tramo `{0, v}` alrededor
        del camino (`twoValued_lift`; aquí se usa que `2v` no cabe bajo `U`).
        Como los tramos miden `≤ B`, cada `B` pasos hay un hermano no nulo,
        y el valor baja de `U` a `⌊U/2⌋` en `B · ⌈U/2⌉` filas (`halving_stage`).
      * Las etapas suman `B · (H − 1)` filas (`absorption_from`).
-/

/-- **Cota de bloques bivaluados.** En todo el array, un tramo de una fila con
    valores en `{0, d}` (`d ≥ 2`) que contiene al menos un `d` mide `≤ B`. -/
def TwoValuedBlockBound (a : List Nat) (B : Nat) : Prop :=
  ∀ i α β j d, 2 ≤ d → 1 ≤ α → α ≤ j → j ≤ β → β + i ≤ a.length →
    arr a i j = d → (∀ x, α ≤ x → x ≤ β → arr a i x = 0 ∨ arr a i x = d) →
    β + 1 - α ≤ B

/-- La columna `0` repite la columna `1` (convención de `arr`). -/
theorem arr_zero_col (a : List Nat) (i : Nat) : arr a i 0 = arr a i 1 := rfl

/-- Fuera de la fila, `arr` vale `0`. -/
theorem arr_eq_zero_of_len {a : List Nat} {i x : Nat} (h : a.length < x + i) :
    arr a i x = 0 := by
  unfold arr
  have hl : (diffIter i a).length ≤ x - 1 := by rw [diffIter_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]; rfl

/-- **Propagación hacia arriba de un tramo `{0, u}`** (lema de la escalera
    generalizado). Si la fila `s+1` vale `{0, u}` en `[α, β]`, la fila `s` está
    acotada por `U < 2u` y tiene un `u` en `[α, β+1]`, entonces la fila `s`
    vale `{0, u}` en todo `[α, β+1]`. -/
theorem twoValued_lift {a : List Nat} {s α β x₀ u U : Nat}
    (hU : ∀ x, arr a s x ≤ U) (hu : U < 2 * u)
    (hα : 1 ≤ α) (hβ : β + 1 + s ≤ a.length)
    (hrow : ∀ x, α ≤ x → x ≤ β → arr a (s + 1) x = 0 ∨ arr a (s + 1) x = u)
    (hx₀ : α ≤ x₀) (hx₀' : x₀ ≤ β + 1) (hseed : arr a s x₀ = u) :
    ∀ x, α ≤ x → x ≤ β + 1 → arr a s x = 0 ∨ arr a s x = u := by
  have right : ∀ x, α ≤ x → x ≤ β → (arr a s x = 0 ∨ arr a s x = u) →
      (arr a s (x + 1) = 0 ∨ arr a s (x + 1) = u) := by
    intro x h1 h2 hg
    have hr := hrow x h1 h2
    rw [arr_succ a s x (by omega) (by omega)] at hr
    exact zero_or_of_absDiff_right hg hr (hU _) hu
  have left : ∀ x, α ≤ x → x ≤ β → (arr a s (x + 1) = 0 ∨ arr a s (x + 1) = u) →
      (arr a s x = 0 ∨ arr a s x = u) := by
    intro x h1 h2 hg
    have hr := hrow x h1 h2
    rw [arr_succ a s x (by omega) (by omega)] at hr
    exact zero_or_of_absDiff_left hg hr (hU _) hu
  have sweepR : ∀ k, x₀ + k ≤ β + 1 → arr a s (x₀ + k) = 0 ∨ arr a s (x₀ + k) = u := by
    intro k
    induction k with
    | zero => intro _; exact Or.inr hseed
    | succ k ih =>
      intro hk
      have := right (x₀ + k) (by omega) (by omega) (ih (by omega))
      rwa [Nat.add_succ]
  have sweepL : ∀ k, k ≤ x₀ - α → arr a s (x₀ - k) = 0 ∨ arr a s (x₀ - k) = u := by
    intro k
    induction k with
    | zero => intro _; exact Or.inr hseed
    | succ k ih =>
      intro hk
      have e : x₀ - (k + 1) + 1 = x₀ - k := by omega
      apply left (x₀ - (k + 1)) (by omega) (by omega)
      rw [e]; exact ih (by omega)
  intro x h1 h2
  by_cases hx : x₀ ≤ x
  · have := sweepR (x - x₀) (by omega)
    rwa [show x₀ + (x - x₀) = x by omega] at this
  · have := sweepL (x₀ - x) (by omega)
    rwa [show x₀ - (x₀ - x) = x by omega] at this

/-- **Camino de ascenso, forma cuantitativa.** En la etapa `U` (filas `≥ i₀`
    acotadas por `U`), una celda de la fila `i₀ + t` con valor `v`, `2v > U`,
    dentro de un tramo `{0, v}` de longitud `λ`, cumple `t + λ ≤ B·(U − v) + B`.
    Por inducción en `t`, subiendo por el padre mayor. -/
theorem ascent_bound {a : List Nat} {B U i₀ : Nat} (hB : TwoValuedBlockBound a B)
    (hU : ∀ i x, i₀ ≤ i → arr a i x ≤ U) (hU2 : 2 ≤ U) :
    ∀ t α β j v, arr a (i₀ + t) j = v → U < 2 * v → 1 ≤ α → α ≤ j → j ≤ β →
      β + (i₀ + t) ≤ a.length →
      (∀ x, α ≤ x → x ≤ β → arr a (i₀ + t) x = 0 ∨ arr a (i₀ + t) x = v) →
      t + (β + 1 - α) ≤ B * (U - v) + B := by
  intro t
  induction t with
  | zero =>
    intro α β j v hv hUv hα hαj hjβ hlen hrow
    have := hB (i₀ + 0) α β j v (by omega) hα hαj hjβ hlen hv hrow
    omega
  | succ t ih =>
    intro α β j v hv hUv hα hαj hjβ hlen hrow
    have e : i₀ + (t + 1) = (i₀ + t) + 1 := by omega
    rw [e] at hv hlen hrow
    have hblk := hB ((i₀ + t) + 1) α β j v (by omega) hα hαj hjβ hlen hv hrow
    have hrec := arr_succ a (i₀ + t) j (by omega) (by omega)
    rw [hv] at hrec
    have hp := hU (i₀ + t) j (by omega)
    have hq := hU (i₀ + t) (j + 1) (by omega)
    have hvU := hU ((i₀ + t) + 1) j (by omega)
    rw [hv] at hvU
    generalize hpdef : arr a (i₀ + t) j = p at hrec hp
    generalize hqdef : arr a (i₀ + t) (j + 1) = q at hrec hq
    by_cases hz : p = 0 ∨ q = 0
    · -- hermano nulo: el tramo {0, v} crece en una unidad
      have hseed : ∃ x₀, j ≤ x₀ ∧ x₀ ≤ j + 1 ∧ arr a (i₀ + t) x₀ = v := by
        unfold absDiff at hrec
        rcases hz with h0 | h0
        · refine ⟨j + 1, by omega, by omega, ?_⟩
          rw [hqdef]; subst h0; split at hrec <;> omega
        · refine ⟨j, by omega, by omega, ?_⟩
          rw [hpdef]; subst h0; split at hrec <;> omega
      obtain ⟨x₀, hx1, hx2, hx₀⟩ := hseed
      have hlift := twoValued_lift (a := a) (s := i₀ + t) (α := α) (β := β) (x₀ := x₀)
        (u := v) (U := U) (fun x => hU _ x (by omega)) hUv hα (by omega) hrow
        (by omega) (by omega) hx₀
      have := ih α (β + 1) x₀ v hx₀ hUv hα (by omega) (by omega) (by omega) hlift
      omega
    · -- hermano no nulo: el padre mayor vale al menos v + 1
      have hpar : ∃ x₀ w, j ≤ x₀ ∧ x₀ ≤ j + 1 ∧ arr a (i₀ + t) x₀ = w ∧ v + 1 ≤ w ∧ w ≤ U := by
        unfold absDiff at hrec
        by_cases hpq : p ≥ q
        · refine ⟨j, p, by omega, by omega, hpdef, ?_, hp⟩
          rw [if_pos hpq] at hrec; omega
        · refine ⟨j + 1, q, by omega, by omega, hqdef, ?_, hq⟩
          rw [if_neg hpq] at hrec; omega
      obtain ⟨x₀, w, hx1, hx2, hx₀, hvw, hwU⟩ := hpar
      have := ih x₀ x₀ x₀ w hx₀ (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
        (by omega) (fun x h1 h2 => Or.inr (by rw [show x = x₀ by omega]; exact hx₀))
      have hmul : B * (U - w) + B ≤ B * (U - v) := by
        have h1 : U - w + 1 ≤ U - v := by omega
        have h2 := Nat.mul_le_mul_left B h1
        rw [Nat.mul_succ] at h2
        exact h2
      omega

/-- **Etapa diádica.** Si las filas `≥ i₀` están acotadas por `U ≥ 2`, las filas
    `≥ i₀ + B · ⌈U/2⌉` están acotadas por `⌊U/2⌋`. -/
theorem halving_stage {a : List Nat} {B U i₀ : Nat} (hB : TwoValuedBlockBound a B)
    (hU : ∀ i x, i₀ ≤ i → arr a i x ≤ U) (hU2 : 2 ≤ U) :
    ∀ i x, i₀ + B * (U - U / 2) ≤ i → arr a i x ≤ U / 2 := by
  have core : ∀ i x, 1 ≤ x → i₀ + B * (U - U / 2) ≤ i → arr a i x ≤ U / 2 := by
    intro i x hx hi
    apply Nat.le_of_not_lt
    intro hlt
    have hv : U < 2 * arr a i x := by omega
    by_cases hlen : a.length < x + i
    · rw [arr_eq_zero_of_len hlen] at hv; omega
    · have hvU := hU i x (by omega)
      have e : i = i₀ + (i - i₀) := by omega
      have := ascent_bound hB hU hU2 (i - i₀) x x x (arr a i x) (by rw [← e])
        hv hx (Nat.le_refl _) (Nat.le_refl _) (by omega)
        (fun y h1 h2 => Or.inr (by rw [← e, show y = x by omega]))
      have hmul : B * (U - arr a i x) + B ≤ B * (U - U / 2) := by
        have h1 : U - arr a i x + 1 ≤ U - U / 2 := by omega
        have h2 := Nat.mul_le_mul_left B h1
        rw [Nat.mul_succ] at h2
        exact h2
      omega
  intro i x hi
  cases x with
  | zero => rw [arr_zero_col]; exact core i 1 (Nat.le_refl _) hi
  | succ x => exact core i (x + 1) (by omega) hi

/-- **Iteración de las etapas.** Si las filas `≥ i₀` están acotadas por `U`,
    las filas `≥ i₀ + B · (U − 1)` están en `{0, 1}`. -/
theorem absorption_from {a : List Nat} {B : Nat} (hB : TwoValuedBlockBound a B) :
    ∀ U i₀, (∀ i x, i₀ ≤ i → arr a i x ≤ U) →
      ∀ i x, i₀ + B * (U - 1) ≤ i → arr a i x ≤ 1 := by
  have main : ∀ n U i₀, U ≤ n → (∀ i x, i₀ ≤ i → arr a i x ≤ U) →
      ∀ i x, i₀ + B * (U - 1) ≤ i → arr a i x ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro U i₀ hUn hU i x hi
      have := hU i x (by omega); omega
    | succ n ih =>
      intro U i₀ hUn hU i x hi
      by_cases hU2 : 2 ≤ U
      · have hst := halving_stage hB hU hU2
        have e : (U - U / 2) + (U / 2 - 1) = U - 1 := by omega
        have hm := Nat.mul_add B (U - U / 2) (U / 2 - 1)
        rw [e] at hm
        exact ih (U / 2) (i₀ + B * (U - U / 2)) (by omega) hst i x (by omega)
      · have := hU i x (by omega); omega
  intro U i₀ hU
  exact main U U i₀ (Nat.le_refl _) hU

/-- **Teorema de absorción lineal.** Si la fila inicial está acotada por `H` y
    los bloques bivaluados miden `≤ B`, todas las filas `i ≥ B · (H − 1)` están
    en `{0, 1}`. -/
theorem linear_absorption {a : List Nat} {H B : Nat} (hH : ∀ x ∈ a, x ≤ H)
    (hB : TwoValuedBlockBound a B) : ∀ i x, B * (H - 1) ≤ i → arr a i x ≤ 1 :=
  fun i x hi => absorption_from hB H 0 (fun i x _ => arr_le hH i x) i x (by omega)

/-! ### Nueva reducción de la conjetura -/

/-- **Hipótesis aritmética de la Parte 13.** A partir de `K₀`, las primeras `s`
    semibrechas admiten cotas `H` (tamaño) y `B` (bloques bivaluados) con
    `B · (H − 1) ≤ s − 1`. Sustituye a las tres condiciones de CHT: el tamaño
    entra sólo relativo a `s`, y la no conspiración es una única condición. -/
def HalfGapsLinearAbsorption (K₀ : Nat) : Prop :=
  ∀ s, K₀ < s → ∃ H B, (∀ x ∈ halfGaps s, x ≤ H) ∧
    TwoValuedBlockBound (halfGaps s) B ∧ B * (H - 1) ≤ s - 1

/-- **Reducción, sin `sorry`**: verificación finita + absorción lineal ⇒ conjetura. -/
theorem gilbreath_from_linear_absorption (K₀ : Nat) (hlow : HalfGapsUpTo K₀)
    (hhigh : HalfGapsLinearAbsorption K₀) : GilbreathConjecture := by
  apply gilbreath_of_halfGaps
  intro s hs
  by_cases hle : s ≤ K₀
  · exact hlow s (by omega) hs
  · obtain ⟨H, B, hH, hB, hHB⟩ := hhigh s (by omega)
    exact linear_absorption hH hB (s - 1) 1 hHB

set_option maxRecDepth 100000 in
/-- La parte finita para `K₀ = 40` (primos hasta 179), por cálculo del núcleo. -/
theorem halfGapsUpTo_40 : HalfGapsUpTo 40 := by decide

/-- **Forma final de la reducción.** Basta la hipótesis de absorción lineal para
    `s > 40`. (Numéricamente vale para todo `37 ≤ s ≤ 20000`; ver laboratorio.) -/
theorem gilbreath_of_linear_absorption (h : HalfGapsLinearAbsorption 40) :
    GilbreathConjecture :=
  gilbreath_from_linear_absorption 40 halfGapsUpTo_40 h

end ProthGilbreath
