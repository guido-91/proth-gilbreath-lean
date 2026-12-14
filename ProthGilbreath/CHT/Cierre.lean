import ProthGilbreath.CHT.Seccion5

/-! # Parte 7.11: cierre del Teorema 1.6 con C₁ = 17

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ### 7.11 Sección 5.4: cierre del Teorema 1.6

    Se arma todo por el contrarrecíproco. Si el vértice inferior vale `≥ 2`:
    1. La Proposición 5.3 da el triángulo `∇^{I*}` (fila superior `R_m`, valores
       `≤ D = 2^(M−m)`, vértice inferior `d_* > D/2`).
    2. El Lema 5.2 da un punto `p` de valor `≥ d_*` a profundidad `2R_m`.
    3. El triángulo de ancestros de `p` desde la fila `R_m` está dentro de
       `∇^{I*}` (los conos de luz se anidan): el posible hueco señalado en el
       texto no es tal.
    4. El Lema 3.13 da una torre en ese triángulo; sus alturas suman `R_m + 1` y
       tiene a lo sumo `D ≤ 2^M` pisos, así que por palomar algún piso mide
       `≥ 17·4^M·L` (con `C₁ = 17`).
    5. Su bloque superior está dentro de un bloque bueno, que por el Lema 5.8 es
       enorme: cubre la fila salvo `6·2^M·L` posiciones.
    6. Ese bloque bueno viola el axioma (iii) con la escala `m + 1`. -/

/-- Las alturas de los pisos de una torre suman la altura del rango cubierto. -/
theorem towerFrom_sum {D i₀ j₀ k₀ : Nat} : ∀ (T : List TowerLevel) (dmin pi pj : Nat),
    TowerFrom D i₀ j₀ k₀ dmin pi pj T → (T.map (·.k)).sum + i₀ = pi + 1
  | [], _, _, _, h => h.elim
  | [L], _, _, _, h => by
      obtain ⟨_, _, _, h4, _, ⟨b1, _, _⟩, h7⟩ := h
      have h7' : L.i = i₀ := h7
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  | L :: L' :: rest, _, _, _, h => by
      obtain ⟨_, _, _, h4, _, ⟨b1, _, _⟩, ⟨h7, qj, _, _, hrest⟩⟩ := h
      have ih := towerFrom_sum (L' :: rest) _ _ _ hrest
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- Una torre tiene a lo sumo `D − dmin` pisos. -/
theorem towerFrom_length {D i₀ j₀ k₀ : Nat} : ∀ (T : List TowerLevel) (dmin pi pj : Nat),
    TowerFrom D i₀ j₀ k₀ dmin pi pj T → T.length + dmin ≤ D
  | [], _, _, _, h => h.elim
  | [L], _, _, _, h => by
      obtain ⟨h1, h2, _⟩ := h
      simp only [List.length_cons, List.length_nil]
      omega
  | L :: L' :: rest, _, _, _, h => by
      obtain ⟨h1, h2, _, _, _, _, ⟨_, qj, _, _, hrest⟩⟩ := h
      have ih := towerFrom_length (L' :: rest) _ _ _ hrest
      simp only [List.length_cons] at ih ⊢
      omega

/-- Cada piso de una torre tiene valor en `(dmin, D]` y está en el triángulo. -/
theorem towerFrom_mem {D i₀ j₀ k₀ : Nat} : ∀ (T : List TowerLevel) (dmin pi pj : Nat),
    TowerFrom D i₀ j₀ k₀ dmin pi pj T → ∀ L ∈ T,
      dmin < L.d ∧ L.d ≤ D ∧ 1 ≤ L.k ∧ BlockInTri i₀ j₀ k₀ L.i L.j L.k
  | [], _, _, _, h, _, _ => h.elim
  | [L], _, _, _, h, X, hX => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      subst hX
      obtain ⟨h1, h2, h3, _, _, h6, _⟩ := h
      exact ⟨h1, h2, h3, h6⟩
  | L :: L' :: rest, _, _, _, h, X, hX => by
      obtain ⟨h1, h2, h3, _, _, h6, ⟨_, qj, _, _, hrest⟩⟩ := h
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact ⟨h1, h2, h3, h6⟩
      · obtain ⟨g1, g2, g3, g4⟩ := towerFrom_mem (L' :: rest) _ _ _ hrest X hX'
        exact ⟨by omega, g2, g3, g4⟩

/-- Palomar: si todos los pisos miden `< K`, la suma de alturas es `< (pisos)·K`. -/
theorem pigeon_k {K : Nat} : ∀ (T : List TowerLevel), (∀ L ∈ T, L.k < K) →
    (T.map (·.k)).sum + T.length ≤ T.length * K
  | [], _ => by simp
  | L :: rest, h => by
      have h1 := h L (by simp)
      have ih := pigeon_k rest (fun X hX => h X (by simp [hX]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        at ih ⊢
      omega

/-- Un bloque `{0, d}` dentro de `∇^{I*}` que toca un bloque bueno de valor `d`
    queda contenido en él (por maximalidad del bloque bueno). -/
theorem good_contains {S : GoodSetting} {i j k d c l x : Nat} (hG : Good S i j k d)
    (hT : BlockInTri S.i₀ S.j₀ S.k₀ i c l) (hB : BlockIn S.a i c l (fun v => v = 0 ∨ v = d))
    (hx1 : c ≤ x) (hx2 : x < c + l) (hxJ1 : j ≤ x) (hxJ2 : x < j + k) :
    j ≤ c ∧ c + l ≤ j + k := by
  obtain ⟨_, _, _, _, _, _, hl, hr⟩ := hG
  obtain ⟨t1, t2, t3⟩ := hT
  have hval : ∀ z, c ≤ z → z < c + l → (arr S.a i z = 0 ∨ arr S.a i z = d) := by
    intro z h1 h2
    have h := hB (z - c) (by omega)
    rwa [show c + (z - c) = z by omega] at h
  constructor
  · rcases Nat.lt_or_ge c j with h | h
    · exact absurd (hval (j - 1) (by omega) (by omega)) (hl ⟨t1, by omega, by omega⟩)
    · exact h
  · rcases Nat.lt_or_ge (j + k) (c + l) with h | h
    · exact absurd (hval (j + k) (by omega) (by omega)) (hr ⟨t1, by omega, by omega⟩)
    · exact h

/-- `2^M · (17·4^M·L) = 17·L·8^M`. -/
theorem pow_budget (M L : Nat) : 2 ^ M * (17 * (2 ^ M * (2 ^ M * L))) = 17 * L * 8 ^ M := by
  rw [show (8 : Nat) = 2 * (2 * 2) from rfl, Nat.mul_pow, Nat.mul_pow]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- **Teorema 1.6 (Criterio determinista), Chase–Hunter–Tao — DEMOSTRADO.**
    Con `C₁ = 17` (el artículo deja la constante sin fijar): bajo los axiomas
    (i)–(iii), el vértice inferior del array de Gilbreath está en `{0, 1}`. -/
theorem cht_criterion_17 : ∀ (a : List Nat) (N N' M L : Nat) (R : Nat → Nat),
    CHTHypotheses 17 a N N' M L R → arr a (N - 1) 1 ≤ 1 := by
  intro a N N' M L R hH
  obtain ⟨hN, hP, hI, hZ, hNS⟩ := hH
  apply Nat.le_of_not_lt
  intro hbot
  have hP0 := hP
  obtain ⟨hM, hL, hN'1, hN'N, hR0, hRinc, hRM, h17, h18⟩ := hP0
  -- Paso 1: Proposición 5.3.
  obtain ⟨m, js, ds, hmM, hds1, hds2, hjs1, hjs2, hvT, hTD, hbotv⟩ :=
    locate_large_triangle (by decide) hN hP hI hZ hbot
  have hRm1 : R m < R (m + 1) := hRinc m hmM
  have h4 : 4 * R m ≤ R (m + 1) := by
    have h := h17 (m + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at h
  have hR0m : R 0 ≤ R m := R_mono hRinc 0 m (Nat.zero_le _) (by omega)
  have hpow : 2 ^ (M - m) = 2 * 2 ^ (M - (m + 1)) := by
    rw [show M - m = M - (m + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hDle : 2 ^ (M - m) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
  have hZ' : NoLongZeroBlock a a.length L := by rw [hN]; exact hZ
  obtain ⟨S, hSa, hSM, hSL, hSi, hSj, hSk, hSD, hSds⟩ : ∃ S : GoodSetting,
      S.a = a ∧ S.M = M ∧ S.L = L ∧ S.i₀ = R m ∧ S.j₀ = js ∧
      S.k₀ = R (m + 1) - R m + 1 ∧ S.D = 2 ^ (M - m) ∧ S.ds = ds :=
    ⟨{ a := a, M := M, L := L, i₀ := R m, j₀ := js, k₀ := R (m + 1) - R m + 1,
       D := 2 ^ (M - m), ds := ds, hL := hL, hI := hI, hZ := hZ',
       hk := by omega, hv := hvT, hD := hTD,
       hbot := by rw [show R m + (R (m + 1) - R m + 1) - 1 = R (m + 1) by omega]; exact hbotv,
       hds := by omega },
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst hSa hSM hSL hSj hSds
  have hv1 := S.hv.1
  have hv2 := S.hv.2
  -- Paso 2: un punto p = (2R_m, y) con valor ≥ d_* (Lema 5.2).
  obtain ⟨y, hyT, hyv, _, _⟩ :=
    near_value (S := S) (t := 2 * R m) (x := S.j₀) ⟨by omega, Nat.le_refl _, by omega⟩
  obtain ⟨y1, y2, y3⟩ := hyT
  -- Paso 3: el triángulo de ancestros de p desde la fila R_m está dentro de ∇^{I*}.
  have hvSub : ValidBlock S.a (R m) y (R m + 1) := ⟨by omega, by omega⟩
  have hDsub : TriIn S.a (R m) y (R m + 1) (fun x => x ≤ S.D) := by
    intro t x hx
    obtain ⟨x1, x2, x3⟩ := hx
    exact S.hD t x ⟨by omega, by omega, by omega⟩
  -- Paso 4: torre (Lema 3.13) con valores ≥ d_*.
  have hdpos := S.ds_pos
  obtain ⟨T, hTow, hAtt⟩ := tower_from hvSub hDsub _ (2 * R m) y (S.ds - 1) (Nat.le_refl _)
    ⟨by omega, Nat.le_refl _, by omega⟩ (by omega)
  have hsum := towerFrom_sum T _ _ _ hTow
  have hlen := towerFrom_length T _ _ _ hTow
  obtain ⟨hW, hWL, hBW, _⟩ := huge_aux S.M S.L S.hL
  have hbud := pow_budget S.M S.L
  have hKpos : 17 * (2 ^ S.M * (2 ^ S.M * S.L)) ≤ 2 ^ S.M * (17 * (2 ^ S.M * (2 ^ S.M * S.L))) := by
    have h := Nat.mul_le_mul_right (17 * (2 ^ S.M * (2 ^ S.M * S.L))) (Nat.two_pow_pos S.M)
    rwa [Nat.one_mul] at h
  -- Palomar: algún piso mide ≥ 17·4^M·L.
  have hbig : ∃ Lv ∈ T, 17 * (2 ^ S.M * (2 ^ S.M * S.L)) ≤ Lv.k := by
    apply Classical.byContradiction
    intro hne
    have hall : ∀ Lv ∈ T, Lv.k < 17 * (2 ^ S.M * (2 ^ S.M * S.L)) := by
      intro Lv hLv
      rcases Nat.lt_or_ge Lv.k (17 * (2 ^ S.M * (2 ^ S.M * S.L))) with h | h
      · exact h
      · exact absurd ⟨Lv, hLv, h⟩ hne
    have hpg := pigeon_k T hall
    have hm1 : T.length * (17 * (2 ^ S.M * (2 ^ S.M * S.L))) ≤
        2 ^ S.M * (17 * (2 ^ S.M * (2 ^ S.M * S.L))) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Lv, hLv, hLvk⟩ := hbig
  obtain ⟨hLd1, hLd2, hLk, ⟨q1, q2, q3⟩⟩ := towerFrom_mem T _ _ _ hTow Lv hLv
  -- Paso 5: el bloque superior del piso está en un bloque bueno, que es enorme.
  have hTop : BlockInTri S.i₀ S.j₀ S.k₀ Lv.i Lv.j Lv.k := ⟨by omega, by omega, by omega⟩
  have hTopB : BlockIn S.a Lv.i Lv.j Lv.k (fun x => x = 0 ∨ x = Lv.d) :=
    fun u hu => hAtt Lv hLv Lv.i (Lv.j + u) ⟨Nat.le_refl _, by omega, by omega⟩
  obtain ⟨u, hu, hud⟩ := attains_of_long S hTop (by omega) hTopB
  obtain ⟨jJ, kJ, hG, hJ1, hJ2⟩ :=
    exists_good_of_value (S := S) (t := Lv.i) (x := Lv.j + u)
      ⟨by omega, by omega, by omega⟩ (by omega)
  rw [hud] at hG
  obtain ⟨hc1, hc2⟩ := good_contains hG hTop hTopB (x := Lv.j + u) (by omega) (by omega)
    hJ1 hJ2
  have hhl := good_huge_left hG (by omega)
  have hhr := good_huge_right hG (by omega)
  obtain ⟨⟨g1, g2, g3⟩, _, _, _, hGB, _⟩ := hG
  -- Paso 6: ese bloque bueno viola el axioma (iii) con la escala m + 1.
  apply hNS
  refine ⟨m + 1, Lv.d, Lv.i, kJ, jJ, by omega, by omega, by omega, ?_, ?_, ?_, by omega,
    by omega, hGB⟩
  · rw [show S.M - (m + 1) + 1 = S.M - m by omega]
    omega
  · rw [Nat.add_sub_cancel]
    omega
  · rw [Nat.add_sub_cancel]
    omega

/-- **Teorema 1.6 (Criterio determinista de Chase–Hunter–Tao).** -/
theorem cht_deterministic_criterion : CHTCriterion := ⟨17, cht_criterion_17⟩

/-- **Estado final de la reducción.** Con el Teorema 1.6 ya demostrado, la
    conjetura de Gilbreath queda reducida a una verificación finita y a la
    hipótesis aritmética abierta `HalfGapsSatisfyCHT` (con `C₁ = 17`). -/
theorem gilbreath_reduction :
    ∃ C₁ : Nat, ∀ K₀ : Nat,
      HalfGapsUpTo K₀ → HalfGapsSatisfyCHT C₁ K₀ → GilbreathConjecture := by
  obtain ⟨C₁, hC⟩ := cht_deterministic_criterion
  exact ⟨C₁, fun K₀ hlow hhigh => gilbreath_from_cht C₁ K₀ hC hlow hhigh⟩

end ProthGilbreath
