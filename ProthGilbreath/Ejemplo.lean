import ProthGilbreath.CHT.Cierre

/-! # Parte 8: ejemplo explícito que cumple todas las hipótesis

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 8. Las hipótesis se pueden cumplir: un ejemplo explícito

    Control de no vacuidad: una fila inicial concreta que satisface TODAS las
    hipótesis `CHTHypotheses 17`. Los datos son una m-secuencia de período 7
    (recurrencia `s_{n+3} = s_{n+1} + s_n` mód 2). Por la propiedad
    "desplazar y sumar", `|s_x − s_{x+1}| = s_{x+3}`, así que cada fila del
    triángulo es la misma sucesión desplazada en 3: la fila `i` es
    `x ↦ per (x + 3i)`. Una m-secuencia de período 7 nunca tiene tres ceros
    seguidos, y eso da el axioma (ii) con `L = 3`. El axioma (iii) se sigue
    de (ii): los datos valen 0 o 1, así que un bloque valuado en `{0, 2}` es
    todo ceros.

    Parámetros: `M = 1`, `L = 3`, `N' = 1`, `R 0 = 408`, `R 1 = 1632`,
    `N = 2·R 1 + 3 = 3267`. La condición (1.8) se cumple con igualdad:
    `17 · 3 · 8 = 408`.
    ═══════════════════════════════════════════════════════════════════════ -/

namespace Ejemplo

/-- Un período de la m-secuencia. -/
def mword : List Nat := [1, 0, 0, 1, 0, 1, 1]

/-- La extensión periódica de `mword`. -/
def per (x : Nat) : Nat := mword.getD (x % 7) 0

/-- Desplazar y sumar: la diferencia de dos vecinos es la sucesión desplazada en 3. -/
theorem per_step (x : Nat) : absDiff (per x) (per (x + 1)) = per (x + 3) := by
  have key : ∀ r : Fin 7, absDiff (mword.getD r.val 0) (mword.getD ((r.val + 1) % 7) 0)
      = mword.getD ((r.val + 3) % 7) 0 := by decide
  have h1 : (x + 1) % 7 = (x % 7 + 1) % 7 := by omega
  have h3 : (x + 3) % 7 = (x % 7 + 3) % 7 := by omega
  unfold per
  rw [h1, h3]
  exact key ⟨x % 7, Nat.mod_lt _ (by decide)⟩

/-- Los valores son 0 o 1. -/
theorem per_le_one (x : Nat) : per x ≤ 1 := by
  have key : ∀ r : Fin 7, mword.getD r.val 0 ≤ 1 := by decide
  exact key ⟨x % 7, Nat.mod_lt _ (by decide)⟩

/-- Nunca hay tres ceros seguidos. -/
theorem per_three (x : Nat) : ∃ t, t < 3 ∧ per (x + t) = 1 := by
  have key : ∀ r : Fin 7, mword.getD r.val 0 = 1 ∨ mword.getD ((r.val + 1) % 7) 0 = 1 ∨
      mword.getD ((r.val + 2) % 7) 0 = 1 := by decide
  have h1 : (x + 1) % 7 = (x % 7 + 1) % 7 := by omega
  have h2 : (x + 2) % 7 = (x % 7 + 2) % 7 := by omega
  rcases key ⟨x % 7, Nat.mod_lt _ (by decide)⟩ with h | h | h
  · exact ⟨0, by decide, h⟩
  · refine ⟨1, by decide, ?_⟩
    unfold per
    rw [h1]
    exact h
  · refine ⟨2, by decide, ?_⟩
    unfold per
    rw [h2]
    exact h

/-- El segmento `per s, per (s+1), …, per (s+n−1)`. -/
def seg (s : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => per s :: seg (s + 1) n

theorem seg_length : ∀ (n s : Nat), (seg s n).length = n
  | 0, _ => rfl
  | n + 1, s => by simp [seg, seg_length n (s + 1)]

theorem seg_le_one : ∀ (n s x : Nat), x ∈ seg s n → x ≤ 1
  | 0, _, _, h => by simp [seg] at h
  | n + 1, s, x, h => by
      rcases List.mem_cons.mp h with h | h
      · rw [h]
        exact per_le_one s
      · exact seg_le_one n (s + 1) x h

theorem getD_seg : ∀ (n s k : Nat), k < n → (seg s n).getD k 0 = per (s + k)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, 0, _ => by simp [seg]
  | n + 1, s, k + 1, h => by
      show (seg (s + 1) n).getD k 0 = per (s + (k + 1))
      rw [getD_seg n (s + 1) k (by omega), show s + 1 + k = s + (k + 1) by omega]

/-- Una fila de diferencias de un segmento es otro segmento, desplazado en 3. -/
theorem diffList_seg : ∀ (n s : Nat), diffList (seg s (n + 1)) = seg (s + 3) n
  | 0, _ => rfl
  | n + 1, s => by
      have ih := diffList_seg n (s + 1)
      have e : seg (s + 1) (n + 1) = per (s + 1) :: seg (s + 1 + 1) n := rfl
      show diffList (per s :: seg (s + 1) (n + 1)) = per (s + 3) :: seg (s + 3 + 1) n
      rw [e, diffList, ← e, ih, per_step, show s + 1 + 3 = s + 3 + 1 by omega]

/-- La fila `i` del triángulo de un segmento. -/
theorem diffIter_seg : ∀ (i n s : Nat), diffIter i (seg s (n + i)) = seg (s + 3 * i) n
  | 0, n, s => by simp [diffIter]
  | i + 1, n, s => by
      show diffIter i (diffList (seg s (n + i + 1))) = seg (s + 3 * (i + 1)) n
      rw [diffList_seg, diffIter_seg i n (s + 3), show s + 3 + 3 * i = s + 3 * (i + 1) by omega]

/-- La fila inicial del ejemplo. -/
def ex : List Nat := seg 0 3267

/-- Las escalas del ejemplo. -/
def Rex : Nat → Nat
  | 0 => 408
  | _ + 1 => 1632

/-- Cada entrada del triángulo del ejemplo es un valor de `per`. -/
theorem arr_ex {i j : Nat} (hj : 1 ≤ j) (hij : i + j ≤ 3267) :
    arr ex i j = per (3 * i + (j - 1)) := by
  unfold arr ex
  rw [show (3267 : Nat) = (3267 - i) + i by omega, diffIter_seg,
    getD_seg (3267 - i) (0 + 3 * i) (j - 1) (by omega), Nat.zero_add]

/-- **El ejemplo satisface todas las hipótesis del Teorema 1.6 con `C₁ = 17`.** -/
theorem ex_hypotheses : CHTHypotheses 17 ex 3267 1 1 3 Rex := by
  unfold CHTHypotheses CHTParameters NoLargeInitialValues NoLongZeroBlock
    NoShallowTwoValuedBlock
  refine ⟨seg_length 3267 0, ⟨by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, ?_, by decide⟩, ?_, ?_, ?_⟩
  · intro m hm
    have h0 : m = 0 := by omega
    subst h0
    decide
  · intro m h1 h2
    have h0 : m = 1 := by omega
    subst h0
    decide
  · -- (i): los datos valen 0 o 1.
    intro x hx
    exact Nat.le_trans (seg_le_one _ _ _ hx) (by decide)
  · -- (ii): no hay tres ceros seguidos en ninguna fila.
    rintro ⟨i, j, hi, hj1, hj2, hz⟩
    obtain ⟨t, ht, h1⟩ := per_three (3 * i + (j - 1))
    have h := hz t ht
    rw [arr_ex (i := i) (j := j + t) (by omega) (by omega),
      show 3 * i + (j + t - 1) = 3 * i + (j - 1) + t by omega] at h
    omega
  · -- (iii): un bloque valuado en {0, 2} sería todo ceros.
    rintro ⟨m, d, i, k, j, hm1, hm2, hd1, hd2, hi, hk, hj1, hj2, hv⟩
    have hm : m = 1 := by omega
    subst hm
    have r0 : Rex (1 - 1) = 408 := rfl
    have r1 : Rex 1 = 1632 := rfl
    have p0 : (2 : Nat) ^ (1 - 1) = 1 := rfl
    rw [r0] at hi hk
    rw [r1] at hk
    rw [p0] at hd1
    obtain ⟨t, ht, h1⟩ := per_three (3 * i + (j - 1))
    have h := hv t (by omega)
    rw [arr_ex (i := i) (j := j + t) (by omega) (by omega),
      show 3 * i + (j + t - 1) = 3 * i + (j - 1) + t by omega] at h
    omega

/-- Las hipótesis del Teorema 1.6 no son vacías. -/
theorem cht_hypotheses_satisfiable :
    ∃ (a : List Nat) (N N' M L : Nat) (R : Nat → Nat), CHTHypotheses 17 a N N' M L R :=
  ⟨ex, 3267, 1, 1, 3, Rex, ex_hypotheses⟩

/-- El criterio aplicado al ejemplo (y, como control, el cálculo directo). -/
example : arr ex (3267 - 1) 1 ≤ 1 := cht_criterion_17 _ _ _ _ _ _ ex_hypotheses
example : arr ex (3267 - 1) 1 ≤ 1 := by
  rw [arr_ex (by decide) (by decide)]
  exact per_le_one _

end Ejemplo

end ProthGilbreath
