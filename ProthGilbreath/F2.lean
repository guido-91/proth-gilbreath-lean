import ProthGilbreath.Brechas

/-! # Parte 5: el régimen {0,2} como sistema lineal sobre 𝔽₂

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 5. El régimen {0,2} es un sistema lineal sobre 𝔽₂
    ═══════════════════════════════════════════════════════════════════════ -/

/-- Proyección: `0 ↦ false`, `2 ↦ true`. -/
def toBool (n : Nat) : Bool := n == 2

/-- Inclusión: `false ↦ 0`, `true ↦ 2`. -/
def ofBool (b : Bool) : Nat := if b then 2 else 0

theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b := by
  cases b <;> rfl

theorem ofBool_toBool {n : Nat} (h : ZeroOrTwo n) : ofBool (toBool n) = n := by
  rcases h with rfl | rfl <;> rfl

theorem zeroOrTwo_ofBool (b : Bool) : ZeroOrTwo (ofBool b) := by
  cases b <;> simp [ofBool, ZeroOrTwo]

/-- **`absDiff` es XOR** (dirección proyección). -/
theorem toBool_absDiff {a b : Nat} (ha : ZeroOrTwo a) (hb : ZeroOrTwo b) :
    toBool (absDiff a b) = (toBool a != toBool b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

/-- **`absDiff` es XOR** (dirección inclusión, sin hipótesis). -/
theorem absDiff_ofBool (x y : Bool) :
    absDiff (ofBool x) (ofBool y) = ofBool (x != y) := by
  cases x <;> cases y <;> rfl

example : absDiff 0 0 = 0 ∧ absDiff 0 2 = 2 ∧ absDiff 2 0 = 2 ∧ absDiff 2 2 = 0 := by
  decide

/-- La regla 60: cada entrada es el XOR de sus dos vecinas de arriba. -/
def xorList : List Bool → List Bool
  | [] => []
  | [_] => []
  | x :: y :: rest => (x != y) :: xorList (y :: rest)

/-- `diffList` conjugado por `ofBool` es exactamente `xorList`. -/
theorem diffList_map_ofBool : ∀ l : List Bool,
    diffList (l.map ofBool) = (xorList l).map ofBool
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [List.map_cons, diffList, xorList, absDiff_ofBool]
      exact congrArg _ (diffList_map_ofBool (y :: rest))

/-- Si la fila vive en `{0, 2}`, su imagen booleana evoluciona por `xorList`. -/
theorem map_toBool_diffList : ∀ (l : List Nat), (∀ x ∈ l, ZeroOrTwo x) →
    (diffList l).map toBool = xorList (l.map toBool)
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, h => by
      have hx : ZeroOrTwo x := h x (by simp)
      have hy : ZeroOrTwo y := h y (by simp)
      simp only [List.map_cons, diffList, xorList, toBool_absDiff hx hy]
      exact congrArg _ (map_toBool_diffList (y :: rest) (fun a ha => h a (by simp [ha])))

/-- **`xorList` es 𝔽₂-lineal**: conmuta con la suma puntual (XOR) de filas. -/
theorem xorList_add : ∀ l m : List Bool,
    xorList (List.zipWith xor l m) = List.zipWith xor (xorList l) (xorList m)
  | [], _ => rfl
  | _ :: _, [] => by simp [xorList]
  | [_], [_] => rfl
  | [_], _ :: _ :: _ => rfl
  | _ :: _ :: _, [_] => by simp [xorList]
  | a :: b :: l, c :: d :: m => by
      simp only [List.zipWith_cons_cons, xorList]
      congr 1
      · revert a b c d; decide
      · simpa [List.zipWith_cons_cons] using xorList_add (b :: l) (d :: m)

def xorIter : Nat → List Bool → List Bool
  | 0, l => l
  | n + 1, l => xorIter n (xorList l)

-- Triángulo de Sierpinski (Pascal mod 2) a partir de un delta:
#eval (List.range 8).map fun k =>
  (xorIter k (List.replicate 8 false ++ true :: List.replicate 8 false)).map
    fun b => if b then 1 else 0

end ProthGilbreath
