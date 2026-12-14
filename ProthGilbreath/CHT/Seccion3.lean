import ProthGilbreath.CHT.Enunciado

/-! # Parte 7.1–7.5: Sección 3 del artículo (Lemas 3.7, 3.8, 3.13)

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 7. Hacia la prueba del Teorema 1.6 — Sección 3 del artículo
    ═══════════════════════════════════════════════════════════════════════

    La Sección 5 (prueba del Teorema 1.6) usa de la Sección 3 solo los
    Lemas 3.7 (ii)–(iii), 3.8 y 3.13. Aquí quedan demostrados 3.7 y 3.8.
    Algunos lemas auxiliares (`absDiff_le_of_le`, `diffList_bound`,
    `diffIter_bound`, `mod_eq_of_absDiff_zero_or_d`,
    `eq_mod_or_add_of_lt_two_mul`) vienen de la versión de Gemini
    (`finalproof.txt`), adaptados para compilar también sin Mathlib.
-/

/-! ### 7.1 La recursión del array: `a_{(i+1,j)} = |a_{(i,j)} − a_{(i,j+1)}|` -/

/-- **Recursión del array.** Vale en toda posición válida `(i, j)` con
    `1 ≤ j` y `j + i < N` (es decir, `(i, j+1)` también existe). -/
theorem arr_succ (a : List Nat) (i j : Nat) (hj : 1 ≤ j) (hlen : j + i < a.length) :
    arr a (i + 1) j = absDiff (arr a i j) (arr a i (j + 1)) := by
  unfold arr
  rw [diffIter_succ', diffList_getD _ (j - 1) (by rw [diffIter_length]; omega)]
  have e : j - 1 + 1 = j + 1 - 1 := by omega
  rw [e]

/-! ### 7.2 Bloques y Lema 3.7 (Herencia) -/

/-- El bloque `(i, j) + [k]` (posiciones `j, …, j + k − 1` de la fila `i`)
    toma todos sus valores en `V`. -/
def BlockIn (a : List Nat) (i j k : Nat) (V : Nat → Prop) : Prop :=
  ∀ t < k, V (arr a i (j + t))

/-- El bloque `(i, j) + [k]` alcanza el valor `v`. -/
def BlockAttains (a : List Nat) (i j k v : Nat) : Prop :=
  ∃ t < k, arr a i (j + t) = v

/-- El bloque `(i, j) + [k]` está dentro de la fila `i`, que tiene `N − i` entradas. -/
def ValidBlock (a : List Nat) (i j k : Nat) : Prop :=
  1 ≤ j ∧ j + k ≤ a.length - i + 1

/-- Un conjunto de valores cerrado bajo la diferencia absoluta. -/
def AbsClosed (V : Nat → Prop) : Prop :=
  ∀ x y, V x → V y → V (absDiff x y)

theorem absDiff_le_of_le {a b D : Nat} (ha : a ≤ D) (hb : b ≤ D) : absDiff a b ≤ D := by
  unfold absDiff
  split <;> omega

/-- `{0, …, d}` es cerrado (caso (ii) del Lema 3.7). -/
theorem absClosed_le (d : Nat) : AbsClosed (fun x => x ≤ d) :=
  fun _ _ hx hy => absDiff_le_of_le hx hy

/-- `{0, d}` es cerrado (caso (iii) del Lema 3.7). -/
theorem absClosed_zero_or (d : Nat) : AbsClosed (fun x => x = 0 ∨ x = d) :=
  fun _ _ hx hy => valuedIn_absDiff hx hy

/-- **Lema 3.7, un paso.** El hijo `(i+1, j) + [k]` de un bloque válido
    `(i, j) + [k+1]` con valores en un conjunto cerrado hereda la propiedad. -/
theorem blockIn_child {a : List Nat} {i j k : Nat} {V : Nat → Prop} (hV : AbsClosed V)
    (hv : ValidBlock a i j (k + 1)) (h : BlockIn a i j (k + 1) V) :
    BlockIn a (i + 1) j k V := by
  obtain ⟨hj, hlen⟩ := hv
  intro t ht
  rw [arr_succ a i (j + t) (by omega) (by omega)]
  exact hV _ _ (h t (by omega)) (h (t + 1) (by omega))

/-- **Lema 3.7 (Herencia).** Todo descendiente `(i+s, j) + [k]` de un bloque
    válido `(i, j) + [k+s]` con valores en un conjunto cerrado los conserva. -/
theorem blockIn_descendant {a : List Nat} {V : Nat → Prop} (hV : AbsClosed V) :
    ∀ (s i j k : Nat), ValidBlock a i j (k + s) → BlockIn a i j (k + s) V →
      BlockIn a (i + s) j k V
  | 0, _, _, _, _, h => h
  | s + 1, i, j, k, hv, h => by
      have h1 : BlockIn a (i + 1) j (k + s) V := blockIn_child hV hv h
      have hv1 : ValidBlock a (i + 1) j (k + s) := by
        obtain ⟨hj, hlen⟩ := hv
        exact ⟨hj, by omega⟩
      have h2 := blockIn_descendant hV s (i + 1) j k hv1 h1
      have e : i + 1 + s = i + (s + 1) := by omega
      rwa [e] at h2

/-- Corolario global (Gemini): el máximo de las filas no crece al iterar. -/
theorem diffList_bound : ∀ (l : List Nat) (D : Nat),
    (∀ x ∈ l, x ≤ D) → ∀ z ∈ diffList l, z ≤ D
  | [], _, _ => by simp [diffList]
  | [_], _, _ => by simp [diffList]
  | x :: y :: rest, D, h => by
      intro z hz
      rw [diffList_cons_cons] at hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst hz
        exact absDiff_le_of_le (h x (by simp)) (h y (by simp))
      · exact diffList_bound (y :: rest) D (fun a ha => h a (by simp [ha])) z hz

theorem diffIter_bound : ∀ (k : Nat) (l : List Nat) (D : Nat),
    (∀ x ∈ l, x ≤ D) → ∀ z ∈ diffIter k l, z ≤ D
  | 0, _, _, h => by simpa [diffIter] using h
  | k + 1, l, D, h => by
      rw [diffIter]
      exact diffIter_bound k (diffList l) D (diffList_bound l D h)

/-! ### 7.3 Lema 3.8 (Parentesco) -/

/-- Si `|x − y| ∈ {0, d}`, entonces `x ≡ y (mod d)`. -/
theorem mod_eq_of_absDiff_zero_or_d {x y d : Nat}
    (h : absDiff x y = 0 ∨ absDiff x y = d) : x % d = y % d := by
  unfold absDiff at h
  rcases h with h0 | hd
  · have hxy : x = y := by split at h0 <;> omega
    rw [hxy]
  · split at hd
    · have hxy : x = y + d := by omega
      rw [hxy, Nat.add_mod_right]
    · have hxy : y = x + d := by omega
      rw [hxy, Nat.add_mod_right]

/-- Un natural `< 2d` es su resto módulo `d` o su resto más `d`. -/
theorem eq_mod_or_add_of_lt_two_mul {x d : Nat} (hx : x < 2 * d) :
    x = x % d ∨ x = x % d + d := by
  have h := Nat.div_add_mod x d
  rcases Nat.lt_or_ge (x / d) 1 with hq | hq
  · have h0 : x / d = 0 := Nat.lt_one_iff.mp hq
    rw [h0, Nat.mul_zero, Nat.zero_add] at h
    exact Or.inl h.symm
  · rcases Nat.lt_or_ge (x / d) 2 with hq2 | hq2
    · have h1 : x / d = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hq2) hq
      rw [h1, Nat.mul_one] at h
      exact Or.inr (by omega)
    · have hm : d * 2 ≤ d * (x / d) := Nat.mul_le_mul_left d hq2
      omega

/-- Dos valores de `{c, c + d}` a distancia `d` son uno `c` y el otro `c + d`. -/
theorem pair_of_absDiff_eq {x y c d : Nat} (hd : 1 ≤ d)
    (hx : x = c ∨ x = c + d) (hy : y = c ∨ y = c + d) (h : absDiff x y = d) :
    (x = c ∧ y = c + d) ∨ (x = c + d ∧ y = c) := by
  unfold absDiff at h
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> split at h <;> omega

/-- **Lema 3.8 (Parentesco).** Sea el bloque hijo `(i+1, j) + [k]` con valores en
    `{0, d}` (`d ≥ 1`) que alcanza `d`. Entonces su padre `(i, j) + [k+1]`:
    (i) vive en `{0, d}` y alcanza `0` y `d`; o
    (ii) vive en `{c, c + d}` con `0 < c < d` y alcanza `c` y `c + d`; o
    (iii) alcanza un valor `≥ 2d`. -/
theorem parentage {a : List Nat} {i j k d : Nat} (hd : 1 ≤ d)
    (hv : ValidBlock a i j (k + 1))
    (hC : BlockIn a (i + 1) j k (fun x => x = 0 ∨ x = d))
    (hatt : BlockAttains a (i + 1) j k d) :
    (BlockIn a i j (k + 1) (fun x => x = 0 ∨ x = d) ∧
        BlockAttains a i j (k + 1) 0 ∧ BlockAttains a i j (k + 1) d) ∨
    (∃ c, 0 < c ∧ c < d ∧ BlockIn a i j (k + 1) (fun x => x = c ∨ x = c + d) ∧
        BlockAttains a i j (k + 1) c ∧ BlockAttains a i j (k + 1) (c + d)) ∨
    (∃ t < k + 1, 2 * d ≤ arr a i (j + t)) := by
  obtain ⟨hj, hlen⟩ := hv
  have hrec : ∀ t < k,
      arr a (i + 1) (j + t) = absDiff (arr a i (j + t)) (arr a i (j + t + 1)) :=
    fun t ht => arr_succ a i (j + t) (by omega) (by omega)
  -- Todo el bloque padre es congruente módulo `d`.
  have hmod : ∀ t, t < k + 1 → arr a i (j + t) % d = arr a i j % d := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have h1 := hC t (by omega)
      rw [hrec t (by omega)] at h1
      rw [← ih (by omega)]
      exact (mod_eq_of_absDiff_zero_or_d h1).symm
  by_cases hbig : ∃ t < k + 1, 2 * d ≤ arr a i (j + t)
  · exact Or.inr (Or.inr hbig)
  · have hlt : ∀ t < k + 1, arr a i (j + t) < 2 * d := by
      intro t ht
      rcases Nat.lt_or_ge (arr a i (j + t)) (2 * d) with h | h
      · exact h
      · exact absurd ⟨t, ht, h⟩ hbig
    -- Cada valor del padre es `c` o `c + d`, con `c = a_{(i,j)} mod d`.
    have hpair : ∀ t < k + 1, arr a i (j + t) = arr a i j % d ∨
        arr a i (j + t) = arr a i j % d + d := by
      intro t ht
      have hm := hmod t ht
      rcases eq_mod_or_add_of_lt_two_mul (hlt t ht) with h | h
      · exact Or.inl (by rw [← hm]; exact h)
      · exact Or.inr (by rw [← hm]; exact h)
    -- Donde el hijo vale `d`, el padre tiene `c` y `c + d` lado a lado.
    obtain ⟨t₀, ht₀, hd₀⟩ := hatt
    rw [hrec t₀ ht₀] at hd₀
    have hboth := pair_of_absDiff_eq hd (hpair t₀ (by omega)) (hpair (t₀ + 1) (by omega)) hd₀
    have hattc : BlockAttains a i j (k + 1) (arr a i j % d) := by
      rcases hboth with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨t₀, by omega, h1⟩
      · exact ⟨t₀ + 1, by omega, h2⟩
    have hattcd : BlockAttains a i j (k + 1) (arr a i j % d + d) := by
      rcases hboth with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ⟨t₀ + 1, by omega, h2⟩
      · exact ⟨t₀, by omega, h1⟩
    have hclt : arr a i j % d < d := Nat.mod_lt _ (by omega)
    rcases Nat.eq_zero_or_pos (arr a i j % d) with hc0 | hcpos
    · refine Or.inl ⟨fun t ht => ?_, ?_, ?_⟩
      · rcases hpair t ht with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · rw [← hc0]; exact hattc
      · have e : arr a i j % d + d = d := by omega
        rw [← e]; exact hattcd
    · exact Or.inr (Or.inl ⟨arr a i j % d, hcpos, hclt, hpair, hattc, hattcd⟩)

/-! ### 7.4 Triángulos `∇^I` -/

/-- La ubicación `(t, x)` está en el triángulo `∇^I` del bloque `I = (i, j) + [k]`:
    las filas `t = i, …, i + k − 1`, con la fila `t` igual a `(t, j) + [i + k − t]`. -/
def InTri (i j k t x : Nat) : Prop :=
  i ≤ t ∧ j ≤ x ∧ x + t + 1 ≤ j + i + k

/-- El triángulo `∇^{(i,j)+[k]}` toma todos sus valores en `V`. -/
def TriIn (a : List Nat) (i j k : Nat) (V : Nat → Prop) : Prop :=
  ∀ t x, InTri i j k t x → V (arr a t x)

/-- El bloque `(i, j) + [k]` está contenido en el triángulo `∇^{(i₀,j₀)+[k₀]}`. -/
def BlockInTri (i₀ j₀ k₀ i j k : Nat) : Prop :=
  i₀ ≤ i ∧ j₀ ≤ j ∧ j + k + i ≤ j₀ + i₀ + k₀

/-- Por el Lema 3.7, un triángulo hereda los valores de su bloque superior. -/
theorem triIn_of_blockIn {a : List Nat} {i j k : Nat} {V : Nat → Prop} (hV : AbsClosed V)
    (hv : ValidBlock a i j k) (h : BlockIn a i j k V) : TriIn a i j k V := by
  intro t x ⟨h1, h2, h3⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = i + s := ⟨t - i, by omega⟩
  obtain ⟨u, rfl⟩ : ∃ u, x = j + u := ⟨x - j, by omega⟩
  have e : k - s + s = k := by omega
  have hv' : ValidBlock a i j (k - s + s) := by rw [e]; exact hv
  have h' : BlockIn a i j (k - s + s) V := by rw [e]; exact h
  exact blockIn_descendant hV s i j (k - s) hv' h' u (by omega)

/-! ### 7.5 Torres (Definición 3.12) y Lema 3.13 -/

/-- Un nivel de una torre: el triángulo `∇^I` con `I = (i, j) + [k]` y su valor `d`. -/
structure TowerLevel where
  d : Nat
  i : Nat
  j : Nat
  k : Nat

/-- **Definición 3.12 (Torre)**, dentro de `∇^{I*}` con `I* = (i₀, j₀) + [k₀]` y
    complejidad `D`. La lista va de abajo hacia arriba; `TowerFrom … dmin pi pj T`
    dice que `T` es una cadena de torre cuyo primer triángulo tiene vértice
    inferior `(pi, pj)` y cuyos valores son `> dmin`, estrictamente crecientes y
    `≤ D`. Cada triángulo está en `∇^{I*}`; el vértice inferior del siguiente
    está en el padre `I⁻` del bloque superior del actual; el último bloque
    superior está en la fila de `I*` (y por lo tanto es un sub-bloque de `I*`). -/
def TowerFrom (D i₀ j₀ k₀ : Nat) : Nat → Nat → Nat → List TowerLevel → Prop
  | _, _, _, [] => False
  | dmin, pi, pj, L :: rest =>
      dmin < L.d ∧ L.d ≤ D ∧ 1 ≤ L.k ∧ L.i + L.k = pi + 1 ∧ L.j = pj ∧
      BlockInTri i₀ j₀ k₀ L.i L.j L.k ∧
      (match rest with
       | [] => L.i = i₀
       | _ :: _ => 1 ≤ L.i ∧ ∃ qj, L.j ≤ qj ∧ qj ≤ L.j + L.k ∧
           TowerFrom D i₀ j₀ k₀ L.d (L.i - 1) qj rest)

/-- Una torre está **alcanzada** si cada triángulo `∇^{I_r}` vive en `{0, d_r}`. -/
def TowerAttained (a : List Nat) (T : List TowerLevel) : Prop :=
  ∀ L ∈ T, TriIn a L.i L.j L.k (fun x => x = 0 ∨ x = L.d)

/-- **Escalada.** Desde el bloque `B_s = (p_i − s, p_j) + [s + 1]` (ancestro de `p`)
    con valores en `{0, d}` que alcanza `d`, se sube aplicando el Lema 3.8 hasta
    llegar a la fila superior de `∇^{I*}` o hasta que el padre alcance un valor `> d`. -/
theorem climb {a : List Nat} {i₀ j₀ k₀ pi pj d : Nat}
    (hv : ValidBlock a i₀ j₀ k₀) (hp : InTri i₀ j₀ k₀ pi pj) (hd : 1 ≤ d) :
    ∀ n s, s + n = pi - i₀ →
      BlockIn a (pi - s) pj (s + 1) (fun x => x = 0 ∨ x = d) →
      BlockAttains a (pi - s) pj (s + 1) d →
      ∃ s', s' ≤ pi - i₀ ∧ BlockIn a (pi - s') pj (s' + 1) (fun x => x = 0 ∨ x = d) ∧
        (s' = pi - i₀ ∨ (s' < pi - i₀ ∧ ∃ t < s' + 2, d < arr a (pi - s' - 1) (pj + t)))
  | 0, s, hs, hB, _ => ⟨s, by omega, hB, Or.inl (by omega)⟩
  | n + 1, s, hs, hB, hA => by
      have e : pi - s = (pi - s - 1) + 1 := by omega
      have hB' : BlockIn a ((pi - s - 1) + 1) pj (s + 1) (fun x => x = 0 ∨ x = d) := by
        rw [← e]; exact hB
      have hA' : BlockAttains a ((pi - s - 1) + 1) pj (s + 1) d := by
        rw [← e]; exact hA
      have hvP : ValidBlock a (pi - s - 1) pj (s + 1 + 1) :=
        ⟨by have := hv.1; have := hp.2.1; omega,
         by have := hv.2; have := hp.2.2; have := hv.1; omega⟩
      rcases parentage hd hvP hB' hA' with ⟨hP, _, hPd⟩ | ⟨c, hc0, _, _, _, hatt⟩ | ⟨t, ht, hbig⟩
      · have e2 : pi - (s + 1) = pi - s - 1 := by omega
        obtain ⟨s', h2, h3, h4⟩ := climb hv hp hd n (s + 1) (by omega)
          (by rw [e2]; exact hP) (by rw [e2]; exact hPd)
        exact ⟨s', h2, h3, h4⟩
      · obtain ⟨t, ht, hval⟩ := hatt
        exact ⟨s, by omega, hB, Or.inr ⟨by omega, t, ht, by omega⟩⟩
      · exact ⟨s, by omega, hB, Or.inr ⟨by omega, t, ht, by omega⟩⟩

/-- Un paso de la construcción: o se llega arriba con un único triángulo, o aparece
    un punto `q` en el padre con valor estrictamente mayor. -/
theorem climb_step {a : List Nat} {i₀ j₀ k₀ pi pj : Nat}
    (hv : ValidBlock a i₀ j₀ k₀) (hp : InTri i₀ j₀ k₀ pi pj) (hd : 1 ≤ arr a pi pj) :
    (∃ s, s = pi - i₀ ∧
        BlockIn a (pi - s) pj (s + 1) (fun x => x = 0 ∨ x = arr a pi pj)) ∨
    (∃ s qj, s < pi - i₀ ∧
        BlockIn a (pi - s) pj (s + 1) (fun x => x = 0 ∨ x = arr a pi pj) ∧
        pj ≤ qj ∧ qj ≤ pj + s + 1 ∧ arr a pi pj < arr a (pi - s - 1) qj) := by
  have hB0 : BlockIn a (pi - 0) pj (0 + 1) (fun x => x = 0 ∨ x = arr a pi pj) := by
    intro t ht
    have : t = 0 := by omega
    subst this
    exact Or.inr (by simp)
  have hA0 : BlockAttains a (pi - 0) pj (0 + 1) (arr a pi pj) := ⟨0, by omega, by simp⟩
  obtain ⟨s, hs1, hB, hcase⟩ :=
    climb hv hp hd (pi - i₀) 0 (by omega) hB0 hA0
  rcases hcase with h | ⟨hlt, t, ht, hval⟩
  · exact Or.inl ⟨s, h, hB⟩
  · exact Or.inr ⟨s, pj + t, hlt, hB, by omega, by omega, hval⟩

/-- Construcción de la torre desde un punto `(pi, pj)` de `∇^{I*}`, por inducción
    en `D − a(pi, pj)`: los valores suben estrictamente y están acotados por `D`. -/
theorem tower_from {a : List Nat} {D i₀ j₀ k₀ : Nat}
    (hv : ValidBlock a i₀ j₀ k₀) (hD : TriIn a i₀ j₀ k₀ (fun x => x ≤ D)) :
    ∀ (m pi pj dmin : Nat), D - arr a pi pj ≤ m → InTri i₀ j₀ k₀ pi pj →
      dmin < arr a pi pj →
      ∃ T, TowerFrom D i₀ j₀ k₀ dmin pi pj T ∧ TowerAttained a T := by
  intro m
  induction m with
  | zero =>
    intro pi pj dmin hm hp hdmin
    have hpD : arr a pi pj ≤ D := hD _ _ hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    rcases climb_step hv ⟨hp1, hp2, hp3⟩ (by omega) with ⟨s, hs, hB⟩ | ⟨s, qj, hs, _, hq1, hq2, hlt⟩
    · refine ⟨[⟨arr a pi pj, pi - s, pj, s + 1⟩], ⟨hdmin, hpD, by dsimp only; omega, by dsimp only; omega, rfl,
        ⟨by dsimp only; omega, hp2, by dsimp only; omega⟩, by show pi - s = i₀; omega⟩, ?_⟩
      intro L hL
      simp only [List.mem_singleton] at hL
      subst hL
      show TriIn a (pi - s) pj (s + 1) (fun x => x = 0 ∨ x = arr a pi pj)
      exact triIn_of_blockIn (absClosed_zero_or _)
        ⟨by have := hv.1; omega, by have := hv.2; have := hv.1; omega⟩ hB
    · exfalso
      have hqD : arr a (pi - s - 1) qj ≤ D := hD _ _ ⟨by omega, by omega, by omega⟩
      omega
  | succ m ih =>
    intro pi pj dmin hm hp hdmin
    have hpD : arr a pi pj ≤ D := hD _ _ hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hvB : ∀ s, s ≤ pi → ValidBlock a (pi - s) pj (s + 1) := fun s hs =>
      ⟨by have := hv.1; omega, by have := hv.2; have := hv.1; omega⟩
    rcases climb_step hv ⟨hp1, hp2, hp3⟩ (by omega) with ⟨s, hs, hB⟩ | ⟨s, qj, hs, hB, hq1, hq2, hlt⟩
    · refine ⟨[⟨arr a pi pj, pi - s, pj, s + 1⟩], ⟨hdmin, hpD, by dsimp only; omega, by dsimp only; omega, rfl,
        ⟨by dsimp only; omega, hp2, by dsimp only; omega⟩, by show pi - s = i₀; omega⟩, ?_⟩
      intro L hL
      simp only [List.mem_singleton] at hL
      subst hL
      exact triIn_of_blockIn (absClosed_zero_or _) (hvB s (by omega)) hB
    · have hqT : InTri i₀ j₀ k₀ (pi - s - 1) qj := ⟨by omega, by omega, by omega⟩
      have hqD : arr a (pi - s - 1) qj ≤ D := hD _ _ hqT
      obtain ⟨T, hT, hA⟩ := ih (pi - s - 1) qj (arr a pi pj) (by omega) hqT hlt
      refine ⟨⟨arr a pi pj, pi - s, pj, s + 1⟩ :: T, ?_, ?_⟩
      · cases T with
        | nil => exact absurd hT (by simp [TowerFrom])
        | cons L' rest =>
          exact ⟨hdmin, hpD, by dsimp only; omega, by dsimp only; omega, rfl, ⟨by dsimp only; omega, hp2, by dsimp only; omega⟩,
            by show 1 ≤ pi - s; omega, qj, hq1, by show qj ≤ pj + (s + 1); omega, hT⟩
      · intro L hL
        rcases List.mem_cons.mp hL with rfl | hL
        · exact triIn_of_blockIn (absClosed_zero_or _) (hvB s (by omega)) hB
        · exact hA L hL

/-- **Lema 3.13 (Torre alcanzada).** Si el triángulo `∇^{I*}` vive en `{0, …, D}` y
    su vértice inferior `I*^{+∞} = (i₀ + k₀ − 1, j₀)` vale más que 1, entonces se
    alcanza alguna torre de complejidad `D` en `∇^{I*}`. -/
theorem attained_tower {a : List Nat} {D i₀ j₀ k₀ : Nat}
    (hv : ValidBlock a i₀ j₀ k₀) (hk : 1 ≤ k₀)
    (hD : TriIn a i₀ j₀ k₀ (fun x => x ≤ D))
    (hbot : 1 < arr a (i₀ + k₀ - 1) j₀) :
    ∃ T, TowerFrom D i₀ j₀ k₀ 1 (i₀ + k₀ - 1) j₀ T ∧ TowerAttained a T :=
  tower_from hv hD _ _ _ _ (Nat.le_refl _) ⟨by omega, Nat.le_refl _, by omega⟩ hbot

end ProthGilbreath
