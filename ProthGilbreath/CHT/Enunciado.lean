import ProthGilbreath.F2

/-! # Parte 6: enunciado del Teorema 1.6 y reducción a los primos

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 6. Criterio determinista de Chase–Hunter–Tao (arXiv:2607.08712)
    ═══════════════════════════════════════════════════════════════════════

    Enunciado fiel al Teorema 1.6 (Sección 1.4) del artículo, versión v1
    (9 de julio de 2026), contrastado con el PDF.

    Decisiones ante las ambigüedades del texto. En cada caso se elige la lectura
    que hace el enunciado MÁS DÉBIL, para no formalizar algo más fuerte de lo
    que el artículo demuestra:
      * (1.8) dice `R₀ ≥ 100 L · 8^M` "para una constante absoluta C₁
        suficientemente grande", pero `C₁` no aparece en la fórmula. Se
        formaliza: existe `C₁` tal que basta `R₀ ≥ C₁ · L · 8^M`. La lectura
        literal (`C₁ = 100`) es un caso particular más fuerte.
      * El axioma (i) recorre `n = 0, …, N`, pero los datos son `a₁, …, a_N`
        (`a₀` no está definido): se toma sobre `a₁, …, a_N`.
      * `R_M < (N − N')/2` se toma en la lectura entera más exigente,
        `2·R_M + 2 ≤ N − N'`.
-/

/-- Entrada `a_{(i,j)}` del array de Gilbreath de `a`, con `j` indexado desde 1
    como en el artículo: `a_{(0,j)} = a_j` y `a_{(i+1,j)} = |a_{(i,j)} − a_{(i,j+1)}|`. -/
def arr (a : List Nat) (i j : Nat) : Nat := (diffIter i a).getD (j - 1) 0

/-- Axioma (i): no hay valores iniciales grandes. -/
def NoLargeInitialValues (a : List Nat) (M : Nat) : Prop :=
  ∀ x ∈ a, x ≤ 2 ^ M

/-- Axioma (ii): ninguna fila contiene `L` ceros consecutivos. -/
def NoLongZeroBlock (a : List Nat) (N L : Nat) : Prop :=
  ¬ ∃ i j, i ≤ N - L ∧ 1 ≤ j ∧ j ≤ N - i - L + 1 ∧ ∀ t < L, arr a i (j + t) = 0

/-- Axioma (iii): no hay bloques largos y poco profundos valuados en `{0, d}`,
    con `d` en el rango diádico de la escala `m`, en la mitad derecha `j ≥ N'`. -/
def NoShallowTwoValuedBlock (a : List Nat) (N N' M : Nat) (R : Nat → Nat) : Prop :=
  ¬ ∃ m d i k j, 1 ≤ m ∧ m ≤ M ∧ 2 ^ (M - m) < d ∧ d ≤ 2 ^ (M - m + 1) ∧
      i ≤ 2 * R (m - 1) ∧ R m - 3 * R (m - 1) ≤ k ∧ N' ≤ j ∧ j ≤ N - i - k ∧
      ∀ t < k, (arr a i (j + t) = 0 ∨ arr a i (j + t) = d)

/-- Condiciones (1.6)–(1.8) sobre los parámetros, con la constante `C₁`. -/
def CHTParameters (C₁ N N' M L : Nat) (R : Nat → Nat) : Prop :=
  1 ≤ M ∧ 1 ≤ L ∧ 1 ≤ N' ∧ N' ≤ N ∧
  1 < R 0 ∧ (∀ m < M, R m < R (m + 1)) ∧ 2 * R M + 2 ≤ N - N' ∧   -- (1.6)
  (∀ m, 1 ≤ m → m ≤ M → 4 * R (m - 1) ≤ R m) ∧                    -- (1.7)
  C₁ * L * 8 ^ M ≤ R 0                                             -- (1.8)

/-- Todas las hipótesis del Teorema 1.6 para una fila inicial `a` de longitud `N`. -/
def CHTHypotheses (C₁ : Nat) (a : List Nat) (N N' M L : Nat) (R : Nat → Nat) : Prop :=
  a.length = N ∧ CHTParameters C₁ N N' M L R ∧
  NoLargeInitialValues a M ∧ NoLongZeroBlock a N L ∧ NoShallowTwoValuedBlock a N N' M R

/-- Enunciado del **Teorema 1.6 (Criterio determinista)** de Chase–Hunter–Tao:
    bajo los axiomas (i)–(iii), el vértice inferior del array está en `{0,1}`.
    La demostración formal es `cht_deterministic_criterion`, en la Parte 7.11. -/
def CHTCriterion : Prop :=
  ∃ C₁ : Nat, ∀ (a : List Nat) (N N' M L : Nat) (R : Nat → Nat),
    CHTHypotheses C₁ a N N' M L R → arr a (N - 1) 1 ≤ 1

/-! ### Del criterio a la conjetura (todo demostrado) -/

/-- Las diferencias de un prefijo son el prefijo de las diferencias. -/
theorem diffList_take : ∀ (j : Nat) (l : List Nat),
    diffList (l.take (j + 1)) = (diffList l).take j
  | _, [] => by simp [diffList]
  | _, [_] => by simp [diffList]
  | 0, _ :: _ :: _ => by simp [diffList]
  | j + 1, x :: y :: rest => by
      have ih := diffList_take j (y :: rest)
      simp only [List.take, diffList] at ih ⊢
      rw [ih]

/-- La fila `i` de un prefijo es el prefijo de la fila `i`. -/
theorem diffIter_take : ∀ (i j : Nat) (l : List Nat),
    diffIter i (l.take (j + i)) = (diffIter i l).take j
  | 0, j, l => by simp [diffIter]
  | i + 1, j, l => by
      show diffIter i (diffList (l.take ((j + i) + 1))) = (diffIter i (diffList l)).take j
      rw [diffList_take]
      exact diffIter_take i j (diffList l)

/-- La cabeza de la fila `i` solo depende de los primeros `i + 1` elementos. -/
theorem head_diffIter_take (i : Nat) (l : List Nat) :
    (diffIter i (l.take (i + 1))).head? = (diffIter i l).head? := by
  have h := diffIter_take i 1 l
  rw [Nat.add_comm 1 i] at h
  rw [h]
  cases diffIter i l <;> rfl

theorem firstNPrimesAux_take : ∀ (n m s : Nat), m ≤ n →
    (firstNPrimesAux n s).take m = firstNPrimesAux m s
  | _, 0, _, _ => by simp [firstNPrimesAux]
  | 0, _ + 1, _, h => by omega
  | n + 1, m + 1, s, h => by
      simp only [firstNPrimesAux, List.take]
      rw [firstNPrimesAux_take n m _ (by omega)]

/-- Los primeros `m` primos son un prefijo de los primeros `n`. -/
theorem firstNPrimes_take {m n : Nat} (h : m ≤ n) :
    (firstNPrimes n).take m = firstNPrimes m :=
  firstNPrimesAux_take n m 2 h

/-- Las primeras `k` brechas entre primos consecutivos: `p₂ − p₁, …, p_{k+1} − p_k`. -/
def primeGaps (k : Nat) : List Nat := diffList (firstNPrimes (k + 1))

theorem primeGaps_length (k : Nat) : (primeGaps k).length = k := by
  simp [primeGaps, diffList_length, firstNPrimes_length]

theorem head?_eq_getD_of_length_one {l : List Nat} (h : l.length = 1) :
    l.head? = some (l.getD 0 0) := by
  match l, h with
  | [_], _ => rfl

/-- La cabeza de la fila `k` del triángulo de los primos es el vértice inferior
    del array de Gilbreath de las primeras `k` brechas (con `N = k`). -/
theorem gilbreathRow_head_eq_arr {n k : Nat} (hk : 1 ≤ k) (hkn : k < n) :
    (gilbreathRow n k).head? = some (arr (primeGaps k) (k - 1) 1) := by
  have h1 : (gilbreathRow n k).head? = (diffIter k (firstNPrimes (k + 1))).head? := by
    show (diffIter k (firstNPrimes n)).head? = _
    rw [← head_diffIter_take, firstNPrimes_take (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [h1, diffIter]
  have hlen : (diffIter j (primeGaps (j + 1))).length = 1 := by
    rw [diffIter_length, primeGaps_length]
    omega
  exact head?_eq_getD_of_length_one hlen

/-! ### Normalización correcta: brechas divididas por 2

    CORRECCIÓN (alerta de Gemini, verificada). Aplicar el Teorema 1.6 directamente
    a las brechas `[1, 2, 2, 4, …]` hace que la hipótesis sobre los primos sea
    previsiblemente FALSA: el régimen estabilizado de esas filas es `{0, 2}`, y el
    axioma (iii) con `m = M` prohíbe justamente bloques largos `{0, d}` con
    `d = 2` a poca profundidad. La formulación correcta (la de Chase–Hunter–Tao,
    cuya conclusión es "primeras entradas en `{0,1}`") usa las brechas entre
    primos IMPARES divididas por 2, `B = ((p₃ − p₂)/2, (p₄ − p₃)/2, …)`. Como la
    fila 1 del triángulo de los primos es `1 :: 2·B`, la cabeza de cada fila es
    `h_{t+1} = |h_t − 2·b_t|` con `b_t` la cabeza de la fila `t` del array de `B`:
    si todos los `b_t ≤ 1`, todas las cabezas valen 1. -/

theorem diffList_getD : ∀ (l : List Nat) (n : Nat), n + 1 < l.length →
    (diffList l).getD n 0 = absDiff (l.getD n 0) (l.getD (n + 1) 0)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | _ :: _ :: _, 0, _ => by simp [diffList]
  | _ :: y :: rest, n + 1, h => by
      have ih := diffList_getD (y :: rest) n (by simp at h ⊢; omega)
      simpa [diffList] using ih

theorem diffIter_succ' (n : Nat) (l : List Nat) :
    diffIter (n + 1) l = diffList (diffIter n l) := by
  rw [diffIter_add n 1 l]
  rfl

theorem diffList_tail : ∀ l : List Nat, (diffList l).tail = diffList l.tail
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => by rw [diffList]; rfl

/-- Quitar la primera columna conmuta con iterar. -/
theorem diffIter_tail : ∀ (t : Nat) (l : List Nat), (diffIter t l).tail = diffIter t l.tail
  | 0, l => by simp [diffIter]
  | t + 1, l => by
      rw [diffIter, diffIter, diffIter_tail t, diffList_tail]

theorem absDiff_double (x y : Nat) : absDiff (2 * x) (2 * y) = 2 * absDiff x y := by
  unfold absDiff
  split <;> split <;> omega

theorem diffList_double : ∀ l : List Nat, diffList (l.map (2 * ·)) = (diffList l).map (2 * ·)
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      have ih := diffList_double (y :: rest)
      simp only [List.map_cons] at ih ⊢
      rw [diffList, diffList, ih, absDiff_double]
      rfl

/-- Duplicar todas las entradas duplica todo el array. -/
theorem diffIter_double : ∀ (t : Nat) (l : List Nat),
    diffIter t (l.map (2 * ·)) = (diffIter t l).map (2 * ·)
  | 0, _ => by simp [diffIter]
  | t + 1, l => by
      rw [diffIter, diffIter, diffList_double, diffIter_double t]

theorem getD_succ_tail : ∀ (l : List Nat) (n : Nat), l.getD (n + 1) 0 = l.tail.getD n 0
  | [], _ => by simp
  | _ :: _, _ => by simp

theorem getD_zero_map_double (l : List Nat) : (l.map (2 * ·)).getD 0 0 = 2 * l.getD 0 0 := by
  cases l <;> simp

/-- **Recursión de las cabezas.** Si la fila inicial es `x :: 2·B`, la cabeza de la
    fila `t + 1` es `|cabeza_t − 2·(cabeza de la fila t del array de B)|`. -/
theorem head_step (x : Nat) (B : List Nat) (t : Nat) (ht : t + 1 ≤ B.length) :
    (diffIter (t + 1) (x :: B.map (2 * ·))).getD 0 0 =
      absDiff ((diffIter t (x :: B.map (2 * ·))).getD 0 0) (2 * (diffIter t B).getD 0 0) := by
  rw [diffIter_succ', diffList_getD _ 0 (by rw [diffIter_length]; simp; omega)]
  rw [getD_succ_tail, diffIter_tail, List.tail_cons, diffIter_double, getD_zero_map_double]

theorem getD_zero_diffIter_take (t : Nat) (B : List Nat) :
    (diffIter t (B.take (t + 1))).getD 0 0 = (diffIter t B).getD 0 0 := by
  have h := diffIter_take t 1 B
  rw [Nat.add_comm 1 t] at h
  rw [h]
  cases diffIter t B <;> rfl

/-- Las primeras `m` brechas entre primos impares consecutivos, divididas por 2:
    `(p₃ − p₂)/2, …, (p_{m+2} − p_{m+1})/2`. -/
def halfGaps (m : Nat) : List Nat := (diffList (firstNPrimes (m + 2)).tail).map (· / 2)

theorem halfGaps_length (m : Nat) : (halfGaps m).length = m := by
  simp only [halfGaps, List.length_map, diffList_length, List.length_tail, firstNPrimes_length]
  omega

theorem tail_take_succ : ∀ (l : List Nat) (n : Nat), (l.take (n + 1)).tail = l.tail.take n
  | [], _ => by simp
  | _ :: _, _ => rfl

theorem take_map_div_two : ∀ (l : List Nat) (s : Nat),
    (l.map (· / 2)).take s = (l.take s).map (· / 2)
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | x :: xs, s + 1 => by
      simp only [List.map_cons, List.take]
      rw [take_map_div_two xs s]

theorem halfGaps_take {s m : Nat} (h : s ≤ m) : (halfGaps m).take s = halfGaps s := by
  unfold halfGaps
  rw [take_map_div_two, ← diffList_take, ← tail_take_succ, firstNPrimes_take (by omega)]

theorem map_double_half : ∀ {l : List Nat}, (∀ x ∈ l, x % 2 = 0) →
    (l.map (· / 2)).map (2 * ·) = l
  | [], _ => rfl
  | x :: xs, h => by
      have hx := h x (by simp)
      have ih := map_double_half (l := xs) (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons] at ih ⊢
      rw [ih]
      congr 1
      omega

/-- La fila 1 del triángulo de los primos es `1 :: 2·B`. -/
theorem primeGaps_eq {k : Nat} (hk : 1 ≤ k) :
    primeGaps k = 1 :: (halfGaps (k - 1)).map (2 * ·) := by
  obtain ⟨r₀, rest, hfp, hodd⟩ := firstNPrimes_shape (n := k + 1) (by omega)
  have hr₀ : r₀ = 3 := by
    have h2 := firstNPrimes_take (m := 2) (n := k + 1) (by omega)
    have h23 : firstNPrimes 2 = [2, 3] := by decide
    rw [hfp, h23] at h2
    simpa using h2
  subst hr₀
  have e : k - 1 + 2 = k + 1 := by omega
  unfold primeGaps halfGaps
  rw [e, hfp, diffList_cons_cons]
  simp only [List.tail_cons]
  rw [map_double_half (diffList_even_of_same_parity (3 :: rest) 1 hodd)]
  rfl

/-- **Reducción exacta.** Si toda cabeza del array de las brechas impares
    divididas por 2 vale `≤ 1`, la Conjetura de Gilbreath es verdadera. -/
theorem gilbreath_of_halfGaps (hb : ∀ s, 1 ≤ s → arr (halfGaps s) (s - 1) 1 ≤ 1) :
    GilbreathConjecture := by
  intro n k hn hk hkn
  rw [gilbreathRow_head_eq_arr hk hkn]
  congr 1
  show (diffIter (k - 1) (primeGaps k)).getD (1 - 1) 0 = 1
  rw [primeGaps_eq hk]
  have hB : (halfGaps (k - 1)).length = k - 1 := halfGaps_length _
  have key : ∀ t, t ≤ k - 1 →
      (diffIter t (1 :: (halfGaps (k - 1)).map (2 * ·))).getD 0 0 = 1 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [head_step _ _ t (by rw [hB]; omega), ih (by omega)]
      have hbt := hb (t + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hbt
      have heq : (diffIter t (halfGaps (k - 1))).getD 0 0 = arr (halfGaps (t + 1)) t 1 := by
        show _ = (diffIter t (halfGaps (t + 1))).getD 0 0
        rw [← halfGaps_take (s := t + 1) (m := k - 1) (by omega), getD_zero_diffIter_take]
      rw [heq]
      generalize arr (halfGaps (t + 1)) t 1 = b at hbt ⊢
      unfold absDiff
      split <;> omega
  exact key (k - 1) (Nat.le_refl _)

/-- Verificación directa (finita y decidible) de las cabezas `b_0, …, b_{K₀−1}`. -/
def HalfGapsUpTo (K₀ : Nat) : Prop :=
  ∀ s, s < K₀ + 1 → 1 ≤ s → arr (halfGaps s) (s - 1) 1 ≤ 1

instance (K₀ : Nat) : Decidable (HalfGapsUpTo K₀) := by
  unfold HalfGapsUpTo; infer_instance

/-- **Hipótesis aritmética ABIERTA**: a partir de `K₀`, las primeras `s` brechas
    impares divididas por 2 satisfacen las hipótesis del Teorema 1.6 (con `N = s`).
    Los autores señalan que (i) se sigue de la conjetura de Cramér, y que (ii) y
    (iii) parecen difíciles incluso suponiendo Hardy–Littlewood. -/
def HalfGapsSatisfyCHT (C₁ K₀ : Nat) : Prop :=
  ∀ s, K₀ < s → ∃ N' M L R, CHTHypotheses C₁ (halfGaps s) s N' M L R

/-- **Reducción, sin `sorry`**: el criterio, una verificación finita y la hipótesis
    aritmética sobre las brechas divididas por 2 implican la conjetura. -/
theorem gilbreath_from_cht (C₁ K₀ : Nat)
    (hcrit : ∀ (a : List Nat) (N N' M L : Nat) (R : Nat → Nat),
      CHTHypotheses C₁ a N N' M L R → arr a (N - 1) 1 ≤ 1)
    (hlow : HalfGapsUpTo K₀) (hhigh : HalfGapsSatisfyCHT C₁ K₀) :
    GilbreathConjecture := by
  apply gilbreath_of_halfGaps
  intro s hs
  by_cases hle : s ≤ K₀
  · exact hlow s (by omega) hs
  · obtain ⟨N', M, L, R, hH⟩ := hhigh s (by omega)
    exact hcrit _ _ _ _ _ _ hH

set_option maxRecDepth 10000 in
/-- La parte finita es computable: `b_0, …, b_7` (primos hasta 29). -/
example : HalfGapsUpTo 8 := by decide

#eval halfGaps 8   -- [1, 1, 2, 1, 2, 1, 2, 3]

/-! ### Herramientas: cada escala `{0, d}` es absorbente -/

/-- Un bloque valuado en `{0, d}`. -/
def ValuedIn (b : List Nat) (d : Nat) : Prop := ∀ x ∈ b, x = 0 ∨ x = d

instance (b : List Nat) (d : Nat) : Decidable (ValuedIn b d) := by
  unfold ValuedIn; infer_instance

/-- Para cada `d`, `{0, d}` es cerrado bajo `absDiff`. -/
theorem valuedIn_absDiff {d a b : Nat}
    (ha : a = 0 ∨ a = d) (hb : b = 0 ∨ b = d) :
    absDiff a b = 0 ∨ absDiff a b = d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    unfold absDiff <;> split <;> omega

/-- Cada escala `d` es una copia isomorfa de la dinámica 𝔽₂-lineal. -/
theorem absDiff_scaled (d : Nat) (x y : Bool) :
    absDiff (if x then d else 0) (if y then d else 0) = if (x != y) then d else 0 := by
  cases x <;> cases y
  · show absDiff 0 0 = 0
    rfl
  · show absDiff 0 d = d
    unfold absDiff
    split <;> omega
  · show absDiff d 0 = d
    unfold absDiff
    split <;> omega
  · show absDiff d d = 0
    unfold absDiff
    split <;> omega

/-- Un bloque `{0,d}` se propaga intacto a la fila siguiente. -/
theorem valuedIn_diffList :
    ∀ (b : List Nat) (d : Nat), ValuedIn b d → ValuedIn (diffList b) d
  | [], _, _ => by simp [diffList, ValuedIn]
  | [_], _, _ => by simp [diffList, ValuedIn]
  | x :: y :: rest, d, h => by
      intro z hz
      rw [diffList] at hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst hz
        exact valuedIn_absDiff (h x (by simp)) (h y (by simp))
      · exact valuedIn_diffList (y :: rest) d (fun a ha => h a (by simp [ha])) z hz

end ProthGilbreath
