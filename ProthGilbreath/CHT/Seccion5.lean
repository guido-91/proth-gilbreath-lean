import ProthGilbreath.CHT.Seccion3

/-! # Parte 7.6–7.10: Sección 5 del artículo (Lemas 5.1–5.8)

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ### 7.6 Lema 5.1 (afirmación inductiva) y Lema 5.2 (monotonía gruesa)

    Coordenadas: el artículo usa la coordenada central `x(i,j) = j + i/2` y, para
    un bloque `I = (i,j) + [k]`, `x(I) = j + i/2 + (k−1)/2`. Para evitar fracciones
    trabajamos con el DOBLE: `X(i,j) = 2j + i` y `X(I) = 2j + i + k − 1`. La
    holgura `(2^M − d + 1)(L + 1/2)` se vuelve `(2^M − d + 1)(2L + 1)`. -/

theorem getD_le_of_forall {B : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x ≤ B) →
    ∀ n, l.getD n 0 ≤ B
  | [], _, _ => by simp
  | x :: xs, h, 0 => by simpa using h x (by simp)
  | _ :: xs, h, n + 1 => by
      simpa using getD_le_of_forall (l := xs) (fun y hy => h y (by simp [hy])) n

/-- Con el axioma (i), todas las entradas del array están acotadas por `2^M`. -/
theorem arr_le {a : List Nat} {B : Nat} (h : ∀ x ∈ a, x ≤ B) (t x : Nat) : arr a t x ≤ B :=
  getD_le_of_forall (diffIter_bound t a B h) _

/-- Holgura del Lema 5.1, duplicada: `(2^M − d + 1)(2L + 1)`. -/
def slack (M L d : Nat) : Nat := (2 ^ M - d + 1) * (2 * L + 1)

theorem slack_ge (M L d : Nat) : 2 * L + 1 ≤ slack M L d := by
  unfold slack
  calc 2 * L + 1 = 1 * (2 * L + 1) := (Nat.one_mul _).symm
    _ ≤ (2 ^ M - d + 1) * (2 * L + 1) := Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)

/-- Subir de valor `d` a `d' > d` libera al menos `2L + 1` de holgura. -/
theorem slack_step {M L d d' : Nat} (h : d < d') (hd' : d' ≤ 2 ^ M) :
    slack M L d' + (2 * L + 1) ≤ slack M L d := by
  unfold slack
  have h1 : 2 ^ M - d' + 1 + 1 ≤ 2 ^ M - d + 1 := by
    generalize 2 ^ M = P at hd' ⊢
    omega
  calc (2 ^ M - d' + 1) * (2 * L + 1) + (2 * L + 1)
      = (2 ^ M - d' + 1 + 1) * (2 * L + 1) := (Nat.succ_mul (2 ^ M - d' + 1) (2 * L + 1)).symm
    _ ≤ (2 ^ M - d + 1) * (2 * L + 1) := Nat.mul_le_mul_right _ h1

theorem slack_le {M L d : Nat} (hd : 1 ≤ d) : slack M L d ≤ 2 ^ M * (2 * L + 1) := by
  unfold slack
  have hP := Nat.two_pow_pos M
  have h1 : 2 ^ M - d + 1 ≤ 2 ^ M := by
    generalize 2 ^ M = P at hP ⊢
    omega
  exact Nat.mul_le_mul_right _ h1

/-- **Lema 5.1 (afirmación inductiva), en coordenadas duplicadas.**
    Hipótesis globales: axioma (i) (`a_n ≤ 2^M`) y axioma (ii) (no hay `L` ceros
    seguidos). Sea `I = (i, j) + [k]` un bloque válido con `1 ≤ k ≤ L`, valores en
    `{0, d}` (`d ≥ 1`) que alcanza `d`, y sea `p' = (i', j')` con `i' ≤ i`
    (`n = i − i'`). Si `E ≥ max(|X(p') − X(I)| − n − (k − 1), 0)`, existe
    `p'' = (i', j'')` dentro de los ancestros de `I` (`j ≤ j'' < j + k + n`) con
    `a(p'') ≥ d` y `|X(p'') − X(p')| ≤ E + (2^M − d + 1)(2L + 1)`. -/
theorem inductive_claim {a : List Nat} {M L : Nat} (hL : 1 ≤ L)
    (hI : ∀ x ∈ a, x ≤ 2 ^ M) (hZ : NoLongZeroBlock a a.length L) (i' j' : Nat) :
    ∀ (n i j k d : Nat) (E : Int), i = i' + n →
      ValidBlock a i j k → 1 ≤ k → k ≤ L → 1 ≤ d →
      BlockIn a i j k (fun x => x = 0 ∨ x = d) → BlockAttains a i j k d → 0 ≤ E →
      (2 * j' + i' : Int) - (2 * j + i + k - 1) - n - (k - 1) ≤ E →
      (2 * j + i + k - 1 : Int) - (2 * j' + i') - n - (k - 1) ≤ E →
      ∃ j'', j ≤ j'' ∧ j'' < j + k + n ∧ d ≤ arr a i' j'' ∧
        (2 * j'' + i' : Int) - (2 * j' + i') ≤ E + slack M L d ∧
        (2 * j' + i' : Int) - (2 * j'' + i') ≤ E + slack M L d := by
  intro n
  induction n with
  | zero =>
    intro i j k d E hi hv hk1 hkL hd hB hA hE h1 h2
    have hi' : i = i' := by omega
    subst hi'
    obtain ⟨t, ht, hval⟩ := hA
    have hs := slack_ge M L d
    refine ⟨j + t, by omega, by omega, by omega, ?_, ?_⟩ <;> push_cast at h1 h2 ⊢ <;> omega
  | succ m ih =>
    intro i j k d E hi hv hk1 hkL hd hB hA hE h1 h2
    obtain ⟨i0, rfl⟩ : ∃ i0, i = i0 + 1 := ⟨i - 1, by omega⟩
    have hi0 : i0 = i' + m := by omega
    have hvP : ValidBlock a i0 j (k + 1) := ⟨hv.1, by have := hv.1; have := hv.2; omega⟩
    have hvP1 := hvP.1
    have hvP2 := hvP.2
    -- Casos (ii) y (iii) del Lema 3.8: en el padre aparece un valor `d' > d`.
    have key : ∀ t, t < k + 1 → d < arr a i0 (j + t) →
        ∃ j'', j ≤ j'' ∧ j'' < j + k + (m + 1) ∧ d ≤ arr a i' j'' ∧
          (2 * j'' + i' : Int) - (2 * j' + i') ≤ E + slack M L d ∧
          (2 * j' + i' : Int) - (2 * j'' + i') ≤ E + slack M L d := by
      intro t ht hlt
      have hd'M : arr a i0 (j + t) ≤ 2 ^ M := arr_le hI _ _
      have hstep := slack_step (L := L) hlt hd'M
      have hvq : ValidBlock a i0 (j + t) 1 := ⟨by omega, by omega⟩
      have hBq : BlockIn a i0 (j + t) 1 (fun x => x = 0 ∨ x = arr a i0 (j + t)) := by
        intro u hu
        have hu0 : u = 0 := by omega
        subst hu0
        exact Or.inr rfl
      have hAq : BlockAttains a i0 (j + t) 1 (arr a i0 (j + t)) := ⟨0, by omega, rfl⟩
      obtain ⟨j'', hj1, hj2, hj3, hj4, hj5⟩ :=
        ih i0 (j + t) 1 (arr a i0 (j + t)) (E + 2 * L) hi0 hvq (Nat.le_refl 1) hL
          (by omega) hBq hAq (by omega) (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
      exact ⟨j'', by omega, by omega, by omega, by omega, by omega⟩
    rcases parentage hd hvP hB hA with ⟨hP, _, hPd⟩ | ⟨c, hc0, _, _, _, hatt⟩ | ⟨t, ht, hbig⟩
    · -- Caso (i): el padre sigue en `{0, d}`.
      rcases Nat.lt_or_ge k L with hkl | hkl
      · -- El padre tiene longitud `k + 1 ≤ L`: se aplica la hipótesis inductiva a él.
        obtain ⟨j'', hj1, hj2, hj3, hj4, hj5⟩ :=
          ih i0 j (k + 1) d E hi0 hvP (by omega) hkl hd hP hPd hE
            (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
        exact ⟨j'', hj1, by omega, hj3, hj4, hj5⟩
      · -- El padre tiene longitud `L + 1`: se toma el sub-bloque de longitud `L`
        -- del lado de `p'`. Por el axioma (ii) ese sub-bloque alcanza `d`.
        have hkL' : k = L := by omega
        by_cases hside : (2 * j + (i0 + 1) + k - 1 : Int) ≤ (2 * j' + i')
        · have hJB : BlockIn a i0 (j + 1) k (fun x => x = 0 ∨ x = d) := by
            intro u hu
            have := hP (u + 1) (by omega)
            rwa [show j + (u + 1) = j + 1 + u by omega] at this
          have hJA : BlockAttains a i0 (j + 1) k d := by
            rcases Classical.em (BlockAttains a i0 (j + 1) k d) with h | h
            · exact h
            · exfalso
              apply hZ
              refine ⟨i0, j + 1, by omega, by omega, by omega, fun u hu => ?_⟩
              rcases hJB u (by omega) with h0 | hdd
              · exact h0
              · exact absurd ⟨u, by omega, hdd⟩ h
          obtain ⟨j'', hj1, hj2, hj3, hj4, hj5⟩ :=
            ih i0 (j + 1) k d E hi0 ⟨by omega, by omega⟩ hk1 hkL hd hJB hJA hE
              (by push_cast at h1 ⊢; omega) (by push_cast at h2 hside ⊢; omega)
          exact ⟨j'', by omega, by omega, hj3, hj4, hj5⟩
        · have hJB : BlockIn a i0 j k (fun x => x = 0 ∨ x = d) :=
            fun u hu => hP u (by omega)
          have hJA : BlockAttains a i0 j k d := by
            rcases Classical.em (BlockAttains a i0 j k d) with h | h
            · exact h
            · exfalso
              apply hZ
              refine ⟨i0, j, by omega, by omega, by omega, fun u hu => ?_⟩
              rcases hJB u (by omega) with h0 | hdd
              · exact h0
              · exact absurd ⟨u, by omega, hdd⟩ h
          obtain ⟨j'', hj1, hj2, hj3, hj4, hj5⟩ :=
            ih i0 j k d E hi0 ⟨by omega, by omega⟩ hk1 hkL hd hJB hJA hE
              (by push_cast at h1 hside ⊢; omega) (by push_cast at h2 ⊢; omega)
          exact ⟨j'', hj1, by omega, hj3, hj4, hj5⟩
    · -- Caso (ii): el padre alcanza `c + d > d`.
      obtain ⟨t, ht, hval⟩ := hatt
      exact key t ht (by omega)
    · -- Caso (iii): el padre alcanza un valor `≥ 2d > d`.
      exact key t ht (by omega)

/-- **Lema 5.2 (Monotonía gruesa), en coordenadas duplicadas.** Si `p = (ip, jp)`
    vale `d ≥ 1` y `p' = (i', j')` está en el cono de luz `∇_p`, existe `p''` en
    `∇_p` a la profundidad de `p'` con `a(p'') ≥ d` y `|X(p'') − X(p')| ≤ 2^M(2L+1)`
    (es decir, `|x(p'') − x(p')| ≤ 2^M(L + 1/2)`). -/
theorem coarse_monotonicity {a : List Nat} {M L : Nat} (hL : 1 ≤ L)
    (hI : ∀ x ∈ a, x ≤ 2 ^ M) (hZ : NoLongZeroBlock a a.length L)
    {ip jp d i' j' : Nat} (hp1 : 1 ≤ jp) (hp2 : jp + ip ≤ a.length)
    (hd : 1 ≤ d) (hval : arr a ip jp = d)
    (hi' : i' ≤ ip) (hj1 : jp ≤ j') (hj2 : j' ≤ jp + (ip - i')) :
    ∃ j'', jp ≤ j'' ∧ j'' ≤ jp + (ip - i') ∧ d ≤ arr a i' j'' ∧
      (2 * j'' + i' : Int) - (2 * j' + i') ≤ ((2 ^ M * (2 * L + 1) : Nat) : Int) ∧
      (2 * j' + i' : Int) - (2 * j'' + i') ≤ ((2 ^ M * (2 * L + 1) : Nat) : Int) := by
  have hB : BlockIn a ip jp 1 (fun x => x = 0 ∨ x = d) := by
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact Or.inr hval
  have hA : BlockAttains a ip jp 1 d := ⟨0, by omega, hval⟩
  obtain ⟨j'', hj3, hj4, hj5, hj6, hj7⟩ :=
    inductive_claim hL hI hZ i' j' (ip - i') ip jp 1 d 0 (by omega) ⟨hp1, by omega⟩
      (Nat.le_refl 1) hL hd hB hA (Int.le_refl 0) (by push_cast; omega) (by push_cast; omega)
  have hs : slack M L d ≤ 2 ^ M * (2 * L + 1) := slack_le hd
  generalize 2 ^ M * (2 * L + 1) = B at hs ⊢
  exact ⟨j'', hj3, by omega, hj5, by omega, by omega⟩

/-! ### 7.7 Proposición 5.3 (ubicar un triángulo grande)

    Se asume la negación de la conclusión del Teorema 1.6: el vértice inferior vale
    `≥ 2`. Notación del artículo: `J_m = (R_m, N') + [N − N' − R_m]`, la mitad derecha
    de la fila `R_m`. En el código la escala que falla es `m + 1` (con `m < M`), para
    evitar restas; equivale a `1 ≤ m ≤ M` en el artículo. Diferencia con el texto:
    el bloque superior del triángulo mide `R_{m+1} − R_m + 1`, no `R_{m+1} − R_m`,
    para que su vértice inferior quede exactamente a profundidad `R_{m+1}`. -/

theorem exists_first_failure {Q : Nat → Prop} :
    ∀ M, Q 0 → ¬ Q M → ∃ m, m < M ∧ Q m ∧ ¬ Q (m + 1)
  | 0, h0, hM => absurd h0 hM
  | M + 1, h0, hM => by
      by_cases hq : Q M
      · exact ⟨M, by omega, hq, hM⟩
      · obtain ⟨m, hm, h1, h2⟩ := exists_first_failure M h0 hq
        exact ⟨m, by omega, h1, h2⟩

/-- Por (1.6), las escalas `R_m` crecen. -/
theorem R_mono {R : Nat → Nat} {M : Nat} (h : ∀ m < M, R m < R (m + 1)) :
    ∀ i j, i ≤ j → j ≤ M → R i ≤ R j
  | i, 0, hij, _ => by
      have hi : i = 0 := by omega
      subst hi
      exact Nat.le_refl _
  | i, j + 1, hij, hj => by
      rcases Nat.lt_or_ge i (j + 1) with hlt | hge
      · have h1 := R_mono h i j (by omega) (by omega)
        have h2 := h j (by omega)
        omega
      · have hi : i = j + 1 := by omega
        subst hi
        exact Nat.le_refl _

/-- El radio del Lema 5.2, `2^M (2L + 1)`, entra en `R₀` gracias a (1.8). -/
theorem cone_budget {C₁ L M : Nat} (hC : 3 ≤ C₁) (hL : 1 ≤ L) :
    2 ^ M * (2 * L + 1) ≤ C₁ * L * 8 ^ M := by
  have h8 : 2 ^ M ≤ 8 ^ M := Nat.pow_le_pow_left (by decide) M
  have h3 : 3 * L ≤ C₁ * L := Nat.mul_le_mul_right L hC
  have h1 : 2 * L + 1 ≤ C₁ * L := by omega
  calc 2 ^ M * (2 * L + 1) ≤ 2 ^ M * (C₁ * L) := Nat.mul_le_mul_left _ h1
    _ = C₁ * L * 2 ^ M := Nat.mul_comm _ _
    _ ≤ C₁ * L * 8 ^ M := Nat.mul_le_mul_left _ h8

/-- `J_m` (la mitad derecha de la fila `R_m`) tiene valores `≤ 2^(M − m)`. -/
def JBounded (a : List Nat) (N N' M : Nat) (R : Nat → Nat) (m : Nat) : Prop :=
  BlockIn a (R m) N' (N - N' - R m) (fun x => x ≤ 2 ^ (M - m))

/-- **Proposición 5.3 (Ubicar un triángulo grande).** Bajo los parámetros
    (1.6)–(1.8) (con `C₁ ≥ 3`) y los axiomas (i)–(ii), si el vértice inferior vale
    `≥ 2`, existe una escala `m + 1 ∈ {1, …, M}` y un triángulo cuyo bloque superior
    está en la fila `R_m` (mitad derecha), con todos sus valores `≤ 2^(M−m)`, y cuyo
    vértice inferior, en la fila `R_{m+1}`, vale `d ∈ (2^(M−m−1), 2^(M−m)]`. -/
theorem locate_large_triangle {a : List Nat} {C₁ N N' M L : Nat} {R : Nat → Nat}
    (hC : 3 ≤ C₁) (hN : a.length = N) (hP : CHTParameters C₁ N N' M L R)
    (hI : NoLargeInitialValues a M) (hZ : NoLongZeroBlock a N L)
    (hbot : 2 ≤ arr a (N - 1) 1) :
    ∃ m j d, m < M ∧ 2 ^ (M - (m + 1)) < d ∧ d ≤ 2 ^ (M - m) ∧
      N' ≤ j ∧ j + R (m + 1) + 1 ≤ N ∧
      ValidBlock a (R m) j (R (m + 1) - R m + 1) ∧
      TriIn a (R m) j (R (m + 1) - R m + 1) (fun x => x ≤ 2 ^ (M - m)) ∧
      arr a (R (m + 1)) j = d := by
  obtain ⟨hM, hL, hN'1, hN'N, hR0, hRinc, hRM, h17, h18⟩ := hP
  have hmono := R_mono hRinc
  subst hN
  -- Paso 1: J_0 está acotado por 2^M (axioma (i) + Lema 3.7).
  have hQ0 : JBounded a a.length N' M R 0 := by
    unfold JBounded BlockIn
    intro t _
    have h := arr_le hI (R 0) (N' + t)
    simpa using h
  -- Paso 2: J_M alcanza un valor ≥ 2. Lema 5.2 desde el vértice inferior hacia el
  -- centro de J_M; el radio 2^M(2L+1) cabe en J_M gracias a (1.6) y (1.8).
  have hbudget := cone_budget (M := M) hC hL
  have hR0M := hmono 0 M (Nat.zero_le _) (Nat.le_refl _)
  have hnotM : ¬ JBounded a a.length N' M R M := by
    intro hQM
    obtain ⟨j'', hj3, hj4, hj5, hj6, hj7⟩ := coarse_monotonicity hL hI hZ
      (ip := a.length - 1) (jp := 1) (d := arr a (a.length - 1) 1)
      (i' := R M) (j' := N' + (a.length - N' - R M) / 2)
      (Nat.le_refl 1) (by omega) (by omega) rfl (by omega) (by omega) (by omega)
    generalize 2 ^ M * (2 * L + 1) = B at hj6 hj7 hbudget
    have hin : j'' - N' < a.length - N' - R M := by omega
    have h1 := hQM (j'' - N') hin
    rw [show N' + (j'' - N') = j'' by omega, Nat.sub_self, Nat.pow_zero] at h1
    omega
  -- Paso 3: la primera escala en la que J deja de estar acotado.
  obtain ⟨m, hmM, hQm, hQm1⟩ :=
    exists_first_failure (Q := JBounded a a.length N' M R) M hQ0 hnotM
  have hex : ∃ t, t < a.length - N' - R (m + 1) ∧
      2 ^ (M - (m + 1)) < arr a (R (m + 1)) (N' + t) := by
    apply Classical.byContradiction
    intro hne
    apply hQm1
    unfold JBounded BlockIn
    intro t ht
    rcases Nat.lt_or_ge (2 ^ (M - (m + 1))) (arr a (R (m + 1)) (N' + t)) with h | h
    · exact absurd ⟨t, ht, h⟩ hne
    · exact h
  obtain ⟨t, ht, hgt⟩ := hex
  have hRm1 : R m < R (m + 1) := hRinc m hmM
  have hRm1M : R (m + 1) ≤ R M := hmono _ _ (by omega) (by omega)
  -- J_{m+1} desciende de J_m, así que hereda la cota 2^(M−m) (Lema 3.7).
  have hvJm : ValidBlock a (R m) N' (a.length - N' - R m) := ⟨hN'1, by omega⟩
  have hdesc : BlockIn a (R (m + 1)) N' (a.length - N' - R (m + 1))
      (fun x => x ≤ 2 ^ (M - m)) := by
    have e : a.length - N' - R (m + 1) + (R (m + 1) - R m) = a.length - N' - R m := by omega
    have hv' : ValidBlock a (R m) N' (a.length - N' - R (m + 1) + (R (m + 1) - R m)) := by
      rw [e]; exact hvJm
    have hB' : BlockIn a (R m) N' (a.length - N' - R (m + 1) + (R (m + 1) - R m))
        (fun x => x ≤ 2 ^ (M - m)) := by
      rw [e]; exact hQm
    have h := blockIn_descendant (absClosed_le _) (R (m + 1) - R m) (R m) N' _ hv' hB'
    rwa [show R m + (R (m + 1) - R m) = R (m + 1) by omega] at h
  have hdle : arr a (R (m + 1)) (N' + t) ≤ 2 ^ (M - m) := hdesc t ht
  -- El triángulo con vértice inferior en ese punto, dentro de la región de J_m.
  have hvT : ValidBlock a (R m) (N' + t) (R (m + 1) - R m + 1) := ⟨by omega, by omega⟩
  have hBT : BlockIn a (R m) (N' + t) (R (m + 1) - R m + 1) (fun x => x ≤ 2 ^ (M - m)) := by
    intro u hu
    have h := hQm (t + u) (by omega)
    rwa [show N' + (t + u) = N' + t + u by omega] at h
  exact ⟨m, N' + t, arr a (R (m + 1)) (N' + t), hmM, hgt, hdle, by omega, by omega, hvT,
    triIn_of_blockIn (absClosed_le _) hvT hBT, rfl⟩

/-! ### 7.8 Definición 5.4 (bloques buenos) y Lema 5.5

    Contexto fijado por la Proposición 5.3: un triángulo `∇^{I*}` con
    `I* = (i₀, j₀) + [k₀]`, valores `≤ D` (en el artículo `D = 2^{M−m+1}`) y vértice
    inferior de valor `d_*` con `D < 2·d_*` (porque `d_* > 2^{M−m}`). Valen además
    los axiomas (i) y (ii). -/

/-- Contexto de la Sección 5.3. -/
structure GoodSetting where
  a : List Nat
  M : Nat
  L : Nat
  i₀ : Nat
  j₀ : Nat
  k₀ : Nat
  D : Nat
  ds : Nat
  hL : 1 ≤ L
  hI : ∀ x ∈ a, x ≤ 2 ^ M
  hZ : NoLongZeroBlock a a.length L
  hk : 1 ≤ k₀
  hv : ValidBlock a i₀ j₀ k₀
  hD : TriIn a i₀ j₀ k₀ (fun x => x ≤ D)
  hbot : arr a (i₀ + k₀ - 1) j₀ = ds
  hds : D < 2 * ds

theorem GoodSetting.ds_pos (S : GoodSetting) : 1 ≤ S.ds := by
  have := S.hds
  omega

/-- **Definición 5.4 (Bloque bueno).** El bloque `(i, j) + [k]` está en `∇^{I*}`,
    vive en `{0, d}` con `d_* ≤ d ≤ D`, alcanza `d`, y no se puede extender: cada
    vecino horizontal, `(i, j − 1)` y `(i, j + k)`, o está fuera de `∇^{I*}` o tiene
    un valor fuera de `{0, d}`. -/
def Good (S : GoodSetting) (i j k d : Nat) : Prop :=
  BlockInTri S.i₀ S.j₀ S.k₀ i j k ∧ 1 ≤ k ∧ S.ds ≤ d ∧ d ≤ S.D ∧
  BlockIn S.a i j k (fun x => x = 0 ∨ x = d) ∧ BlockAttains S.a i j k d ∧
  (InTri S.i₀ S.j₀ S.k₀ i (j - 1) → ¬ (arr S.a i (j - 1) = 0 ∨ arr S.a i (j - 1) = d)) ∧
  (InTri S.i₀ S.j₀ S.k₀ i (j + k) → ¬ (arr S.a i (j + k) = 0 ∨ arr S.a i (j + k) = d))

/-- **Axioma (ii')**: un bloque de `∇^{I*}` con valores en `{0, d}` y
    longitud `≥ L` alcanza `d` (si no, sería un bloque de `L` ceros). -/
theorem attains_of_long (S : GoodSetting) {i c l d : Nat}
    (hT : BlockInTri S.i₀ S.j₀ S.k₀ i c l) (hl : S.L ≤ l)
    (hB : BlockIn S.a i c l (fun x => x = 0 ∨ x = d)) : BlockAttains S.a i c l d := by
  rcases Classical.em (BlockAttains S.a i c l d) with h | h
  · exact h
  · exfalso
    apply S.hZ
    have hv1 := S.hv.1
    have hv2 := S.hv.2
    have hk := S.hk
    have hL := S.hL
    obtain ⟨h1, h2, h3⟩ := hT
    refine ⟨i, c, by omega, by omega, by omega, fun u hu => ?_⟩
    rcases hB u (by omega) with h0 | hdd
    · exact h0
    · exact absurd ⟨u, by omega, hdd⟩ h

theorem zero_or_of_absDiff_left {v w d D : Nat} (hw : w = 0 ∨ w = d)
    (h : absDiff v w = 0 ∨ absDiff v w = d) (hv : v ≤ D) (hD : D < 2 * d) :
    v = 0 ∨ v = d := by
  unfold absDiff at h
  rcases hw with rfl | rfl <;> rcases h with h | h <;> split at h <;> omega

theorem zero_or_of_absDiff_right {v w d D : Nat} (hw : w = 0 ∨ w = d)
    (h : absDiff w v = 0 ∨ absDiff w v = d) (hv : v ≤ D) (hD : D < 2 * d) :
    v = 0 ∨ v = d := by
  unfold absDiff at h
  rcases hw with rfl | rfl <;> rcases h with h | h <;> split at h <;> omega

/-- **Lema 5.5 (i) (Disjunción gruesa).** Dos bloques buenos de la misma fila que
    comparten un tramo de longitud `≥ L` son el mismo bloque (con el mismo `d`). -/
theorem good_unique {S : GoodSetting} {i j k d j' k' d' c : Nat}
    (hG : Good S i j k d) (hG' : Good S i j' k' d')
    (hc1 : j ≤ c) (hc2 : j' ≤ c) (hc3 : c + S.L ≤ j + k) (hc4 : c + S.L ≤ j' + k') :
    j = j' ∧ k = k' ∧ d = d' := by
  obtain ⟨hT, hk, hds, hdD, hB, hA, hl, hr⟩ := hG
  obtain ⟨hT', hk', hds', hdD', hB', hA', hl', hr'⟩ := hG'
  have hdpos := S.ds_pos
  have hval : ∀ x, j ≤ x → x < j + k → (arr S.a i x = 0 ∨ arr S.a i x = d) := by
    intro x h1 h2
    have h := hB (x - j) (by omega)
    rwa [show j + (x - j) = x by omega] at h
  have hval' : ∀ x, j' ≤ x → x < j' + k' → (arr S.a i x = 0 ∨ arr S.a i x = d') := by
    intro x h1 h2
    have h := hB' (x - j') (by omega)
    rwa [show j' + (x - j') = x by omega] at h
  obtain ⟨a1, a2, a3⟩ := hT
  obtain ⟨b1, b2, b3⟩ := hT'
  have hin : ∀ x, j ≤ x → x < j + k → InTri S.i₀ S.j₀ S.k₀ i x :=
    fun x h1 h2 => ⟨a1, by omega, by omega⟩
  have hin' : ∀ x, j' ≤ x → x < j' + k' → InTri S.i₀ S.j₀ S.k₀ i x :=
    fun x h1 h2 => ⟨b1, by omega, by omega⟩
  -- El tramo común K = (i, c) + [L] alcanza d, y por lo tanto d = d'.
  have hKT : BlockInTri S.i₀ S.j₀ S.k₀ i c S.L := ⟨a1, by omega, by omega⟩
  have hKB : BlockIn S.a i c S.L (fun x => x = 0 ∨ x = d) :=
    fun u hu => hval (c + u) (by omega) (by omega)
  obtain ⟨u, hu, hud⟩ := attains_of_long S hKT (Nat.le_refl _) hKB
  have hdd' : d = d' := by
    rcases hval' (c + u) (by omega) (by omega) with h0 | h1 <;> omega
  subst hdd'
  -- Por maximalidad, los dos bloques empiezan y terminan en el mismo lugar.
  have hjj : j = j' := by
    rcases Nat.lt_trichotomy j j' with h | h | h
    · exact absurd (hval (j' - 1) (by omega) (by omega)) (hl' (hin (j' - 1) (by omega) (by omega)))
    · exact h
    · exact absurd (hval' (j - 1) (by omega) (by omega)) (hl (hin' (j - 1) (by omega) (by omega)))
  subst hjj
  refine ⟨rfl, ?_, rfl⟩
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact absurd (hval' (j + k) (by omega) (by omega)) (hr (hin' (j + k) (by omega) (by omega)))
  · exact h
  · exact absurd (hval (j + k') (by omega) (by omega)) (hr' (hin (j + k') (by omega) (by omega)))

/-- **Lema 5.5 (ii) (Parentesco de bloques buenos).** Si `I = (i+1, j) + [k]` es
    bueno con valor `d`, su padre `I⁻ = (i, j) + [k+1]` está en `∇^{I*}` y no es
    bueno con valor `d`, entonces `I⁻` alcanza un `d'` con `d < d' < 2·d_*`, y todo
    sub-bloque de `I⁻` de longitud `≥ L + 1` alcanza `d'`. -/
theorem good_parent {S : GoodSetting} {i j k d : Nat} (hG : Good S (i + 1) j k d)
    (hPT : BlockInTri S.i₀ S.j₀ S.k₀ i j (k + 1)) (hnot : ¬ Good S i j (k + 1) d) :
    ∃ d', d < d' ∧ d' < 2 * S.ds ∧ BlockAttains S.a i j (k + 1) d' ∧
      ∀ c l, j ≤ c → S.L + 1 ≤ l → c + l ≤ j + (k + 1) → BlockAttains S.a i c l d' := by
  obtain ⟨hT, hk, hds, hdD, hB, hA, hl, hr⟩ := hG
  have hdpos := S.ds_pos
  have hdsD := S.hds
  have hv1 := S.hv.1
  have hv2 := S.hv.2
  have hk₀ := S.hk
  have hL := S.hL
  obtain ⟨p1, p2, p3⟩ := hPT
  obtain ⟨t1, t2, t3⟩ := hT
  have hvP : ValidBlock S.a i j (k + 1) := ⟨by omega, by omega⟩
  have hinP : ∀ x, j ≤ x → x < j + (k + 1) → InTri S.i₀ S.j₀ S.k₀ i x :=
    fun x h1 h2 => ⟨p1, by omega, by omega⟩
  rcases parentage (by omega) hvP hB hA with ⟨hP, _, hPd⟩ | ⟨c, hc0, hcd, hPc, _, hAcd⟩ |
      ⟨t, ht, hbig⟩
  · -- Caso (i) del Lema 3.8: el padre sería bueno con valor d.
    exfalso
    apply hnot
    refine ⟨⟨p1, p2, p3⟩, by omega, hds, hdD, hP, hPd, ?_, ?_⟩
    · intro hin hv
      obtain ⟨q1, q2, q3⟩ := hin
      apply hl ⟨by omega, q2, by omega⟩
      have hrec := arr_succ S.a i (j - 1) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at hrec
      rw [hrec]
      have hj := hP 0 (by omega)
      rw [Nat.add_zero] at hj
      exact valuedIn_absDiff hv hj
    · intro hin hv
      obtain ⟨q1, q2, q3⟩ := hin
      apply hr ⟨by omega, by omega, by omega⟩
      rw [arr_succ S.a i (j + k) (by omega) (by omega)]
      exact valuedIn_absDiff (hP k (by omega)) hv
  · -- Caso (ii) del Lema 3.8: el padre vive en {c, c + d} y alcanza c + d.
    obtain ⟨t, ht, hval⟩ := hAcd
    have hbd : arr S.a i (j + t) ≤ S.D := S.hD _ _ (hinP (j + t) (by omega) (by omega))
    refine ⟨c + d, by omega, by omega, ⟨t, ht, hval⟩, ?_⟩
    intro c₀ l hc₀ hl1 hc₀l
    rcases Classical.em (BlockAttains S.a i c₀ l (c + d)) with h | h
    · exact h
    · -- Si no, el sub-bloque vale constantemente c y su hijo es un bloque de ceros.
      exfalso
      have hallc : ∀ u, u < l → arr S.a i (c₀ + u) = c := by
        intro u hu
        have h1 := hPc (c₀ - j + u) (by omega)
        rw [show j + (c₀ - j + u) = c₀ + u by omega] at h1
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd ⟨u, hu, h1⟩ h
      apply S.hZ
      refine ⟨i + 1, c₀, by omega, by omega, by omega, fun u hu => ?_⟩
      rw [arr_succ S.a i (c₀ + u) (by omega) (by omega), hallc u (by omega)]
      have h2 : arr S.a i (c₀ + u + 1) = c := hallc (u + 1) (by omega)
      rw [h2]
      unfold absDiff
      split <;> omega
  · -- Caso (iii): imposible, porque 2d ≥ 2·d_* > D.
    exfalso
    have hbd : arr S.a i (j + t) ≤ S.D := S.hD _ _ (hinP (j + t) (by omega) (by omega))
    omega

/-- **Lema 5.5 (iii), un paso (Herencia).** El hijo de un bloque bueno, si mide
    `≥ L`, es bueno con el mismo valor. -/
theorem good_child {S : GoodSetting} {i j k d : Nat} (hG : Good S i j (k + 1) d)
    (hk : S.L ≤ k) : Good S (i + 1) j k d := by
  obtain ⟨hT, hk1, hds, hdD, hB, hA, hl, hr⟩ := hG
  have hdpos := S.ds_pos
  have hdsD := S.hds
  have hv1 := S.hv.1
  have hv2 := S.hv.2
  have hk₀ := S.hk
  have hL := S.hL
  obtain ⟨p1, p2, p3⟩ := hT
  have hvP : ValidBlock S.a i j (k + 1) := ⟨by omega, by omega⟩
  have hBc : BlockIn S.a (i + 1) j k (fun x => x = 0 ∨ x = d) :=
    blockIn_child (absClosed_zero_or d) hvP hB
  have hTc : BlockInTri S.i₀ S.j₀ S.k₀ (i + 1) j k := ⟨by omega, p2, by omega⟩
  refine ⟨hTc, by omega, hds, hdD, hBc, attains_of_long S hTc hk hBc, ?_, ?_⟩
  · -- Si el hijo se extendiera a la izquierda, también se extendería I.
    intro hin hv
    obtain ⟨q1, q2, q3⟩ := hin
    have hinP : InTri S.i₀ S.j₀ S.k₀ i (j - 1) := ⟨p1, q2, by omega⟩
    apply hl hinP
    have hrec := arr_succ S.a i (j - 1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at hrec
    rw [hrec] at hv
    have hj := hB 0 (by omega)
    rw [Nat.add_zero] at hj
    exact zero_or_of_absDiff_left hj hv (S.hD _ _ hinP) (by omega)
  · -- Lo mismo a la derecha.
    intro hin hv
    obtain ⟨q1, q2, q3⟩ := hin
    have hinP : InTri S.i₀ S.j₀ S.k₀ i (j + (k + 1)) := ⟨p1, by omega, by omega⟩
    apply hr hinP
    rw [arr_succ S.a i (j + k) (by omega) (by omega)] at hv
    exact zero_or_of_absDiff_right (hB k (by omega)) hv (S.hD _ _ hinP) (by omega)

/-- **Lema 5.5 (iii) (Herencia).** Todo descendiente de longitud `≥ L` de un
    bloque bueno es bueno con el mismo valor. -/
theorem good_descendant {S : GoodSetting} {d : Nat} :
    ∀ (s i j k : Nat), Good S i j (k + s) d → S.L ≤ k → Good S (i + s) j k d
  | 0, _, _, _, h, _ => h
  | s + 1, i, j, k, h, hk => by
      have h1 : Good S (i + 1) j (k + s) d := good_child h (by omega)
      have h2 := good_descendant s (i + 1) j k h1 hk
      rwa [show i + 1 + s = i + (s + 1) by omega] at h2

/-- Tramo `x − l, …, x` de la fila `t` dentro de `∇^{I*}` con valores en `{0, d}`. -/
def LeftRun (S : GoodSetting) (t x d l : Nat) : Prop :=
  ∀ u, u ≤ l → u ≤ x ∧ InTri S.i₀ S.j₀ S.k₀ t (x - u) ∧
    (arr S.a t (x - u) = 0 ∨ arr S.a t (x - u) = d)

/-- Tramo `x, …, x + r` de la fila `t` dentro de `∇^{I*}` con valores en `{0, d}`. -/
def RightRun (S : GoodSetting) (t x d r : Nat) : Prop :=
  ∀ u, u ≤ r → InTri S.i₀ S.j₀ S.k₀ t (x + u) ∧
    (arr S.a t (x + u) = 0 ∨ arr S.a t (x + u) = d)

/-- Toda ubicación de `∇^{I*}` con valor `d ∈ [d_*, D]` está en un bloque bueno
    de valor `d`: se lo extiende al máximo hacia ambos lados. -/
theorem exists_good_of_value {S : GoodSetting} {t x : Nat}
    (hx : InTri S.i₀ S.j₀ S.k₀ t x) (hd : S.ds ≤ arr S.a t x) :
    ∃ j k, Good S t j k (arr S.a t x) ∧ j ≤ x ∧ x < j + k := by
  have hdD : arr S.a t x ≤ S.D := S.hD _ _ hx
  have hv1 := S.hv.1
  obtain ⟨x1, x2, x3⟩ := hx
  -- Extensión maximal hacia la izquierda.
  have hP0 : LeftRun S t x (arr S.a t x) 0 := by
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact ⟨Nat.zero_le _, ⟨x1, x2, x3⟩, Or.inr rfl⟩
  have hPx : ¬ LeftRun S t x (arr S.a t x) x := by
    intro h
    obtain ⟨_, ⟨_, h2, _⟩, _⟩ := h x (Nat.le_refl _)
    omega
  obtain ⟨l, hlx, hPl, hPl1⟩ := exists_first_failure (Q := LeftRun S t x (arr S.a t x)) x hP0 hPx
  -- Extensión maximal hacia la derecha.
  have hQ0 : RightRun S t x (arr S.a t x) 0 := by
    intro u hu
    have hu0 : u = 0 := by omega
    subst hu0
    exact ⟨⟨x1, x2, x3⟩, Or.inr rfl⟩
  have hQB : ¬ RightRun S t x (arr S.a t x) (S.j₀ + S.i₀ + S.k₀) := by
    intro h
    obtain ⟨⟨_, _, h3⟩, _⟩ := h _ (Nat.le_refl _)
    omega
  obtain ⟨r, _, hQr, hQr1⟩ :=
    exists_first_failure (Q := RightRun S t x (arr S.a t x)) _ hQ0 hQB
  obtain ⟨_, ⟨l1, l2, l3⟩, _⟩ := hPl l (Nat.le_refl _)
  obtain ⟨⟨r1, r2, r3⟩, _⟩ := hQr r (Nat.le_refl _)
  refine ⟨x - l, l + r + 1, ⟨⟨x1, l2, by omega⟩, by omega, hd, hdD, ?_, ?_, ?_, ?_⟩,
    by omega, by omega⟩
  · intro u hu
    rcases Nat.lt_or_ge l u with h | h
    · have h1 := (hQr (u - l) (by omega)).2
      rwa [show x + (u - l) = x - l + u by omega] at h1
    · have h1 := (hPl (l - u) (by omega)).2.2
      rwa [show x - (l - u) = x - l + u by omega] at h1
  · exact ⟨l, by omega, by rw [show x - l + l = x by omega]⟩
  · intro hin hv
    apply hPl1
    intro u hu
    rcases Nat.lt_or_ge l u with h | h
    · have hul : u = l + 1 := by omega
      subst hul
      rw [show x - l - 1 = x - (l + 1) by omega] at hin hv
      exact ⟨by omega, hin, hv⟩
    · exact hPl u h
  · intro hin hv
    apply hQr1
    intro u hu
    rcases Nat.lt_or_ge r u with h | h
    · have hur : u = r + 1 := by omega
      subst hur
      rw [show x - l + (l + r + 1) = x + (r + 1) by omega] at hin hv
      exact ⟨hin, hv⟩
    · exact hQr u h

/-- **Lema 5.5 (iv) (Cubrimiento grueso).** Toda ubicación de `∇^{I*}` está a
    distancia horizontal `≤ 2^M(L + 1/2)` de un bloque bueno de su misma fila
    (en coordenadas duplicadas: `|2x'' − 2x| ≤ 2^M(2L + 1)`). -/
theorem good_cover {S : GoodSetting} {t x : Nat} (hx : InTri S.i₀ S.j₀ S.k₀ t x) :
    ∃ j k d x'', Good S t j k d ∧ j ≤ x'' ∧ x'' < j + k ∧
      (2 * x'' : Int) - 2 * x ≤ ((2 ^ S.M * (2 * S.L + 1) : Nat) : Int) ∧
      (2 * x : Int) - 2 * x'' ≤ ((2 ^ S.M * (2 * S.L + 1) : Nat) : Int) := by
  have hv1 := S.hv.1
  have hv2 := S.hv.2
  have hk₀ := S.hk
  have hdsD := S.hds
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨j'', hj3, hj4, hj5, hj6, hj7⟩ := coarse_monotonicity S.hL S.hI S.hZ
      (ip := S.i₀ + S.k₀ - 1) (jp := S.j₀) (d := S.ds) (i' := t) (j' := x)
      (by omega) (by omega) (by omega) S.hbot (by omega) x2 (by omega)
  have hin : InTri S.i₀ S.j₀ S.k₀ t j'' := ⟨x1, hj3, by omega⟩
  obtain ⟨j, k, hG, hj1, hj2⟩ := exists_good_of_value hin hj5
  exact ⟨j, k, _, j'', hG, hj1, hj2, by omega, by omega⟩

/-! ### 7.9 Lema 5.7 (Monotonía estricta hacia arriba)

    HUECO REAL EN EL ENUNCIADO, REPARADO. El artículo afirma que el punto nuevo `p'`
    cumple `j_l(p) ≤ j_l(p') ≤ j_l(p) + L`. La prueba construye `p'` dentro del
    padre de un ancestro del bloque bueno `J` que contiene a `p`, y ese bloque
    empieza en `j_l(J) ≤ j_l(p)`: la cota inferior no se sigue. Lo que la prueba
    sí da —eligiendo bien la ventana de longitud `L + 1` dentro de ese padre— es
    `|j_l(p') − j_l(p)| ≤ L`. Esa versión, más débil pero correcta, es la que se
    formaliza; alcanza para el Lema 5.8 porque el margen ahí es enorme. La versión
    derecha es simétrica, con la coordenada derecha `j_r(i, j) = j + i`. -/

/-- **Lema 5.7, versión izquierda (reparada).** `I = (iI, jI) + [kI]` bueno; `p`
    en `∇^{I*}` con valor `≥ d_*`, a la izquierda de `I` (`g = jI − jp > 0`) y con
    `iI + g + L ≤ ip ≤ iI + kI − L`. Entonces hay `p'` en `∇^{I*}` con
    `ip − g − L ≤ i' < ip`, `|j' − jp| ≤ L` y valor estrictamente mayor que `p`. -/
theorem upward_left {S : GoodSetting} {iI jI kI dI ip jp : Nat}
    (hGI : Good S iI jI kI dI) (hp : InTri S.i₀ S.j₀ S.k₀ ip jp) (hd : S.ds ≤ arr S.a ip jp)
    (hg : jp < jI) (hlow : iI + (jI - jp) + S.L ≤ ip) (hhigh : ip + S.L ≤ iI + kI) :
    ∃ i' j', ip - (jI - jp) - S.L ≤ i' ∧ i' < ip ∧ jp ≤ j' + S.L ∧ j' ≤ jp + S.L ∧
      arr S.a ip jp < arr S.a i' j' ∧ InTri S.i₀ S.j₀ S.k₀ i' j' := by
  have hL := S.hL
  obtain ⟨A, lJ, hJ, hA1, hA2⟩ := exists_good_of_value hp hd
  obtain ⟨jt1, jt2, jt3⟩ := hJ.1
  obtain ⟨it1, it2, it3⟩ := hGI.1
  -- Ancestros J^{-s} = (ip − s, A) + [lJ + s] del bloque bueno J que contiene a p.
  have hQ0 : Good S (ip - 0) A (lJ + 0) (arr S.a ip jp) := by simpa using hJ
  -- J^{-(g+L)} no puede ser bueno: chocaría con la fila de ∇^I a esa profundidad.
  have hQg : ¬ Good S (ip - (jI - jp + S.L)) A (lJ + (jI - jp + S.L)) (arr S.a ip jp) := by
    intro hG
    have hrow := good_descendant (ip - (jI - jp + S.L) - iI) iI jI
      (kI - (ip - (jI - jp + S.L) - iI))
      (by rw [show kI - (ip - (jI - jp + S.L) - iI) + (ip - (jI - jp + S.L) - iI) = kI by omega]
          exact hGI)
      (by omega)
    rw [show iI + (ip - (jI - jp + S.L) - iI) = ip - (jI - jp + S.L) by omega] at hrow
    obtain ⟨h1, _, _⟩ := good_unique hG hrow (c := jI) (by omega) (Nat.le_refl _) (by omega)
      (by omega)
    omega
  obtain ⟨s, hs, hQs, hQs1⟩ :=
    exists_first_failure (Q := fun s => Good S (ip - s) A (lJ + s) (arr S.a ip jp)) _ hQ0 hQg
  -- Primer ancestro bueno cuyo padre deja de serlo: Lema 5.5 (ii).
  have e1 : ip - s = (ip - s - 1) + 1 := by omega
  have hJs : Good S ((ip - s - 1) + 1) A (lJ + s) (arr S.a ip jp) := by
    rw [← e1]; exact hQs
  have hPT : BlockInTri S.i₀ S.j₀ S.k₀ (ip - s - 1) A (lJ + s + 1) := ⟨by omega, jt2, by omega⟩
  have hnot : ¬ Good S (ip - s - 1) A (lJ + s + 1) (arr S.a ip jp) := by
    rw [show ip - s - 1 = ip - (s + 1) by omega, show lJ + s + 1 = lJ + (s + 1) by omega]
    exact hQs1
  obtain ⟨d', hdd', _, hPatt, hsub⟩ := good_parent hJs hPT hnot
  -- Elección de la ventana de longitud L + 1 dentro del padre (ip − s − 1, A) + [lJ + s + 1].
  have key : ∀ c l, A ≤ c → S.L + 1 ≤ l → c + l ≤ A + (lJ + s + 1) → jp ≤ c + S.L →
      c + l ≤ jp + S.L + 1 →
      ∃ i' j', ip - (jI - jp) - S.L ≤ i' ∧ i' < ip ∧ jp ≤ j' + S.L ∧ j' ≤ jp + S.L ∧
        arr S.a ip jp < arr S.a i' j' ∧ InTri S.i₀ S.j₀ S.k₀ i' j' := by
    intro c l h1 h2 h3 h4 h5
    obtain ⟨u, hu, hval⟩ := hsub c l h1 h2 h3
    exact ⟨ip - s - 1, c + u, by omega, by omega, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega⟩⟩
  rcases Nat.lt_or_ge (A + lJ + s) (jp + S.L) with hc1 | hc1
  · rcases Nat.lt_or_ge (A + lJ + s) (A + S.L) with hc2 | hc2
    · -- El padre mide ≤ L: se usa el padre entero.
      obtain ⟨u, hu, hval⟩ := hPatt
      exact ⟨ip - s - 1, A + u, by omega, by omega, by omega, by omega, by omega,
        ⟨by omega, by omega, by omega⟩⟩
    · exact key (A + lJ + s - S.L) (S.L + 1) (by omega) (Nat.le_refl _) (by omega) (by omega)
        (by omega)
  · exact key jp (S.L + 1) hA1 (Nat.le_refl _) (by omega) (by omega) (by omega)

/-- **Lema 5.7, versión derecha (reparada).** Simétrica, con la coordenada derecha
    `j_r = j + i`: si `p` está a la derecha de `I` (`g = j_r(p) − j_r(I) > 0`) y
    `iI + g + L ≤ ip ≤ iI + kI − L`, hay `p'` con `ip − g − L ≤ i' < ip`,
    `|j_r(p') − j_r(p)| ≤ L` y valor estrictamente mayor. -/
theorem upward_right {S : GoodSetting} {iI jI kI dI ip jp : Nat}
    (hGI : Good S iI jI kI dI) (hp : InTri S.i₀ S.j₀ S.k₀ ip jp) (hd : S.ds ≤ arr S.a ip jp)
    (hg : jI + iI + kI < jp + ip + 1)
    (hlow : iI + (jp + ip + 1 - (jI + iI + kI)) + S.L ≤ ip) (hhigh : ip + S.L ≤ iI + kI) :
    ∃ i' j', ip - (jp + ip + 1 - (jI + iI + kI)) - S.L ≤ i' ∧ i' < ip ∧
      jp + ip ≤ j' + i' + S.L ∧ j' + i' ≤ jp + ip + S.L ∧
      arr S.a ip jp < arr S.a i' j' ∧ InTri S.i₀ S.j₀ S.k₀ i' j' := by
  have hL := S.hL
  obtain ⟨A, lJ, hJ, hA1, hA2⟩ := exists_good_of_value hp hd
  obtain ⟨jt1, jt2, jt3⟩ := hJ.1
  obtain ⟨it1, it2, it3⟩ := hGI.1
  have hQ0 : Good S (ip - 0) A (lJ + 0) (arr S.a ip jp) := by simpa using hJ
  have hQg : ¬ Good S (ip - (jp + ip + 1 - (jI + iI + kI) + S.L)) A
      (lJ + (jp + ip + 1 - (jI + iI + kI) + S.L)) (arr S.a ip jp) := by
    intro hG
    have hrow := good_descendant (ip - (jp + ip + 1 - (jI + iI + kI) + S.L) - iI) iI jI
      (kI - (ip - (jp + ip + 1 - (jI + iI + kI) + S.L) - iI))
      (by rw [show kI - (ip - (jp + ip + 1 - (jI + iI + kI) + S.L) - iI) +
              (ip - (jp + ip + 1 - (jI + iI + kI) + S.L) - iI) = kI by omega]
          exact hGI)
      (by omega)
    rw [show iI + (ip - (jp + ip + 1 - (jI + iI + kI) + S.L) - iI) =
        ip - (jp + ip + 1 - (jI + iI + kI) + S.L) by omega] at hrow
    obtain ⟨h1, h2, _⟩ := good_unique hG hrow (c := jp + 1) (by omega) (by omega) (by omega)
      (by omega)
    omega
  obtain ⟨s, hs, hQs, hQs1⟩ :=
    exists_first_failure (Q := fun s => Good S (ip - s) A (lJ + s) (arr S.a ip jp)) _ hQ0 hQg
  have e1 : ip - s = (ip - s - 1) + 1 := by omega
  have hJs : Good S ((ip - s - 1) + 1) A (lJ + s) (arr S.a ip jp) := by
    rw [← e1]; exact hQs
  have hPT : BlockInTri S.i₀ S.j₀ S.k₀ (ip - s - 1) A (lJ + s + 1) := ⟨by omega, jt2, by omega⟩
  have hnot : ¬ Good S (ip - s - 1) A (lJ + s + 1) (arr S.a ip jp) := by
    rw [show ip - s - 1 = ip - (s + 1) by omega, show lJ + s + 1 = lJ + (s + 1) by omega]
    exact hQs1
  obtain ⟨d', hdd', _, hPatt, hsub⟩ := good_parent hJs hPT hnot
  -- Objetivo: posición x del padre con |x − (jp + s + 1)| ≤ L.
  have key : ∀ c l, A ≤ c → S.L + 1 ≤ l → c + l ≤ A + (lJ + s + 1) →
      jp + s + 1 ≤ c + S.L → c + l ≤ jp + s + 1 + S.L + 1 →
      ∃ i' j', ip - (jp + ip + 1 - (jI + iI + kI)) - S.L ≤ i' ∧ i' < ip ∧
        jp + ip ≤ j' + i' + S.L ∧ j' + i' ≤ jp + ip + S.L ∧
        arr S.a ip jp < arr S.a i' j' ∧ InTri S.i₀ S.j₀ S.k₀ i' j' := by
    intro c l h1 h2 h3 h4 h5
    obtain ⟨u, hu, hval⟩ := hsub c l h1 h2 h3
    exact ⟨ip - s - 1, c + u, by omega, by omega, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega⟩⟩
  rcases Nat.lt_or_ge (jp + s + 1) (A + S.L) with hc1 | hc1
  · rcases Nat.lt_or_ge (A + lJ + s) (A + S.L) with hc2 | hc2
    · obtain ⟨u, hu, hval⟩ := hPatt
      exact ⟨ip - s - 1, A + u, by omega, by omega, by omega, by omega, by omega,
        ⟨by omega, by omega, by omega⟩⟩
    · exact key A (S.L + 1) (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega) (by omega)
  · exact key (jp + s + 1 - S.L) (S.L + 1) (by omega) (Nat.le_refl _) (by omega) (by omega)
      (by omega)

/-! ### 7.10 Lema 5.8 (Bloques buenos: chicos o enormes)

    Con el Lema 5.7 reparado (`|Δj| ≤ L` por paso en vez de una cota monótona), la
    brecha `g` entre el punto y el bloque `I` puede subir o bajar `L` en cada paso.
    Se itera a lo sumo `2^M` veces (los valores suben estrictamente y están
    acotados por `2^M`, axioma (i)), así que `g` se mueve como mucho `2^M·L` en
    total. Con `W = 2^M·L`: se arranca con `g₀ ∈ [W + 1, 5W + 1]`, así que `g`
    queda en `[1, 6W + 1]`, y cada paso baja la profundidad en `≤ 8W`. Alcanza con
    `l(I) ≥ 17·4^M·L` (el artículo usa `100·4^M·L`), y la conclusión resulta un
    poco mejor que la del artículo: `3W` en lugar de `5W`. -/

/-- Punto con valor `≥ d_*` cerca de cualquier ubicación de `∇^{I*}` (Lema 5.2
    aplicado desde el vértice inferior `p_*`). -/
theorem near_value {S : GoodSetting} {t x : Nat} (hx : InTri S.i₀ S.j₀ S.k₀ t x) :
    ∃ y, InTri S.i₀ S.j₀ S.k₀ t y ∧ S.ds ≤ arr S.a t y ∧
      (2 * y : Int) - 2 * x ≤ ((2 ^ S.M * (2 * S.L + 1) : Nat) : Int) ∧
      (2 * x : Int) - 2 * y ≤ ((2 ^ S.M * (2 * S.L + 1) : Nat) : Int) := by
  have hv1 := S.hv.1
  have hv2 := S.hv.2
  have hk₀ := S.hk
  have hdsD := S.hds
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y, hj3, hj4, hj5, hj6, hj7⟩ := coarse_monotonicity S.hL S.hI S.hZ
      (ip := S.i₀ + S.k₀ - 1) (jp := S.j₀) (d := S.ds) (i' := t) (j' := x)
      (by omega) (by omega) (by omega) S.hbot (by omega) x2 (by omega)
  exact ⟨y, ⟨x1, hj3, by omega⟩, hj5, by omega, by omega⟩

/-- Datos numéricos auxiliares con `W = 2^M·L`. -/
theorem huge_aux (M L : Nat) (hL : 1 ≤ L) :
    2 ^ M ≤ 2 ^ M * L ∧ L ≤ 2 ^ M * L ∧ 2 ^ M * L ≤ 2 ^ M * (2 ^ M * L) ∧
      2 ^ M * (2 * L + 1) = 2 * (2 ^ M * L) + 2 ^ M := by
  have hB := Nat.two_pow_pos M
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left (2 ^ M) hL
    rwa [Nat.mul_one] at h
  · have h := Nat.mul_le_mul_right L hB
    rwa [Nat.one_mul] at h
  · have h := Nat.mul_le_mul_right (2 ^ M * L) hB
    rwa [Nat.one_mul] at h
  · rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

/-- **Lema 5.8, lado izquierdo.** Un bloque bueno de longitud `≥ 17·4^M·L` empieza
    a distancia `≤ 3·2^M·L` del borde izquierdo de `∇^{I*}`. -/
theorem good_huge_left {S : GoodSetting} {iI jI kI dI : Nat} (hG : Good S iI jI kI dI)
    (hk : 17 * (2 ^ S.M * (2 ^ S.M * S.L)) ≤ kI) :
    jI ≤ S.j₀ + 3 * (2 ^ S.M * S.L) := by
  apply Nat.le_of_not_lt
  intro hfar
  have hL := S.hL
  have hdpos := S.ds_pos
  obtain ⟨hW, hWL, hBW, hrad⟩ := huge_aux S.M S.L hL
  obtain ⟨it1, it2, it3⟩ := hG.1
  -- Paso 0: un punto de valor ≥ d_* a la izquierda de I, en la fila iI + kI − L.
  obtain ⟨y0, hy0T, hy0v, hy01, hy02⟩ :=
    near_value (S := S) (t := iI + kI - S.L) (x := jI - 3 * (2 ^ S.M * S.L) - 1)
      ⟨by omega, by omega, by omega⟩
  rw [hrad] at hy01 hy02
  -- Iteración del Lema 5.7: invariante tras n pasos.
  have iter : ∀ n, n ≤ 2 ^ S.M → ∃ i y, InTri S.i₀ S.j₀ S.k₀ i y ∧ S.ds + n ≤ arr S.a i y ∧
      y < jI ∧ 2 ^ S.M * S.L + 1 ≤ jI - y + n * S.L ∧
      jI - y ≤ 5 * (2 ^ S.M * S.L) + 1 + n * S.L ∧
      iI + kI - S.L ≤ i + n * (8 * (2 ^ S.M * S.L)) ∧ i ≤ iI + kI - S.L := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨iI + kI - S.L, y0, hy0T, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _⟩ <;>
        (try simp only [Nat.zero_mul, Nat.add_zero]) <;> omega
    | succ n ih =>
      intro hn
      obtain ⟨i, y, hT, hv, hy, hg1, hg2, hd1, hd2⟩ := ih (by omega)
      have hnL : (n + 1) * S.L ≤ 2 ^ S.M * S.L := Nat.mul_le_mul_right _ hn
      have hn8 : n * (8 * (2 ^ S.M * S.L)) ≤ 8 * (2 ^ S.M * (2 ^ S.M * S.L)) := by
        have h := Nat.mul_le_mul_right (8 * (2 ^ S.M * S.L)) (show n ≤ 2 ^ S.M by omega)
        rwa [Nat.mul_left_comm (2 ^ S.M) 8] at h
      simp only [Nat.add_mul, Nat.one_mul] at hnL ⊢
      obtain ⟨i', y', h1, h2, h3, h4, h5, h6⟩ :=
        upward_left hG hT (by omega) hy (by omega) (by omega)
      exact ⟨i', y', h6, by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- Tras 2^M pasos el valor superaría 2^M: contradicción con el axioma (i).
  obtain ⟨i, y, _, hv, _⟩ := iter (2 ^ S.M) (Nat.le_refl _)
  have := arr_le S.hI i y
  omega

/-- **Lema 5.8, lado derecho.** Un bloque bueno de longitud `≥ 17·4^M·L` termina
    a distancia `≤ 3·2^M·L` del borde derecho de `∇^{I*}` (coordenada `j + i`). -/
theorem good_huge_right {S : GoodSetting} {iI jI kI dI : Nat} (hG : Good S iI jI kI dI)
    (hk : 17 * (2 ^ S.M * (2 ^ S.M * S.L)) ≤ kI) :
    S.j₀ + S.i₀ + S.k₀ ≤ jI + iI + kI + 3 * (2 ^ S.M * S.L) := by
  apply Nat.le_of_not_lt
  intro hfar
  have hL := S.hL
  have hdpos := S.ds_pos
  obtain ⟨hW, hWL, hBW, hrad⟩ := huge_aux S.M S.L hL
  obtain ⟨it1, it2, it3⟩ := hG.1
  obtain ⟨y0, hy0T, hy0v, hy01, hy02⟩ :=
    near_value (S := S) (t := iI + kI - S.L) (x := jI + 3 * (2 ^ S.M * S.L) + S.L)
      ⟨by omega, by omega, by omega⟩
  rw [hrad] at hy01 hy02
  have iter : ∀ n, n ≤ 2 ^ S.M → ∃ i y, InTri S.i₀ S.j₀ S.k₀ i y ∧ S.ds + n ≤ arr S.a i y ∧
      jI + iI + kI < y + i + 1 ∧
      2 ^ S.M * S.L + 1 ≤ y + i + 1 - (jI + iI + kI) + n * S.L ∧
      y + i + 1 - (jI + iI + kI) ≤ 5 * (2 ^ S.M * S.L) + 1 + n * S.L ∧
      iI + kI - S.L ≤ i + n * (8 * (2 ^ S.M * S.L)) ∧ i ≤ iI + kI - S.L := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨iI + kI - S.L, y0, hy0T, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _⟩ <;>
        (try simp only [Nat.zero_mul, Nat.add_zero]) <;> omega
    | succ n ih =>
      intro hn
      obtain ⟨i, y, hT, hv, hy, hg1, hg2, hd1, hd2⟩ := ih (by omega)
      have hnL : (n + 1) * S.L ≤ 2 ^ S.M * S.L := Nat.mul_le_mul_right _ hn
      have hn8 : n * (8 * (2 ^ S.M * S.L)) ≤ 8 * (2 ^ S.M * (2 ^ S.M * S.L)) := by
        have h := Nat.mul_le_mul_right (8 * (2 ^ S.M * S.L)) (show n ≤ 2 ^ S.M by omega)
        rwa [Nat.mul_left_comm (2 ^ S.M) 8] at h
      simp only [Nat.add_mul, Nat.one_mul] at hnL ⊢
      obtain ⟨i', y', h1, h2, h3, h4, h5, h6⟩ :=
        upward_right hG hT (by omega) hy (by omega) (by omega)
      exact ⟨i', y', h6, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨i, y, _, hv, _⟩ := iter (2 ^ S.M) (Nat.le_refl _)
  have := arr_le S.hI i y
  omega

/-- **Lema 5.8 (Chicos o enormes).** Todo bloque bueno es *chico*
    (`l(I) < 17·4^M·L`) o *enorme*: está a distancia `≤ 3·2^M·L` de ambos bordes de
    `∇^{I*}`, así que cubre toda su fila salvo `≤ 6·2^M·L` posiciones. -/
theorem good_small_or_huge {S : GoodSetting} {iI jI kI dI : Nat} (hG : Good S iI jI kI dI) :
    kI < 17 * (2 ^ S.M * (2 ^ S.M * S.L)) ∨
      (jI ≤ S.j₀ + 3 * (2 ^ S.M * S.L) ∧
        S.j₀ + S.i₀ + S.k₀ ≤ jI + iI + kI + 3 * (2 ^ S.M * S.L)) := by
  rcases Nat.lt_or_ge kI (17 * (2 ^ S.M * (2 ^ S.M * S.L))) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨good_huge_left hG h, good_huge_right hG h⟩

end ProthGilbreath
