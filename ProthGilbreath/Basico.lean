import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.List.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Partes 0 y 1: definiciones base y lema de preservación

    Módulo de `ProthGilbreath`; ver el archivo raíz `ProthGilbreath.lean`. -/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 0. Definiciones base
    ═══════════════════════════════════════════════════════════════════════ -/

/-- Diferencia absoluta sobre `Nat`. -/
def absDiff (x y : Nat) : Nat := if x ≥ y then x - y else y - x

/-- Diferencias absolutas entre elementos consecutivos. -/
def diffList : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => absDiff x y :: diffList (y :: rest)

/-- `diffList` sobre un par consecutivo es exactamente `absDiff`. -/
theorem diffList_cons_cons (x y : Nat) (rest : List Nat) :
    diffList (x :: y :: rest) = absDiff x y :: diffList (y :: rest) := by
  rw [diffList]

/-- `n` iteraciones de `diffList`. -/
def diffIter : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => diffIter n (diffList l)

/-- Un natural es 0 o 2. -/
def ZeroOrTwo (n : Nat) : Prop := n = 0 ∨ n = 2

instance (n : Nat) : Decidable (ZeroOrTwo n) := by
  unfold ZeroOrTwo; infer_instance

/-- Longitud: cada paso acorta la lista en 1. -/
theorem diffList_length : ∀ l : List Nat, (diffList l).length = l.length - 1
  | [] => by simp [diffList]
  | [_] => by simp [diffList]
  | x :: y :: rest => by
      rw [diffList]
      simp [diffList_length (y :: rest)]

/-- Iterar `a + b` veces es iterar `a` veces y luego `b`. -/
theorem diffIter_add : ∀ (a b : Nat) (l : List Nat),
    diffIter (a + b) l = diffIter b (diffIter a l)
  | 0, b, l => by simp [diffIter]
  | a + 1, b, l => by
      rw [Nat.add_right_comm]
      simp only [diffIter]
      exact diffIter_add a b (diffList l)

/-- Cada iteración acorta la lista en 1. -/
theorem diffIter_length : ∀ (n : Nat) (l : List Nat),
    (diffIter n l).length = l.length - n
  | 0, l => by simp [diffIter]
  | n + 1, l => by
      rw [diffIter, diffIter_length n, diffList_length]
      omega

/-- Paridad de la diferencia absoluta: `|a - b| ≡ a + b (mod 2)`. -/
theorem absDiff_mod_two (a b : Nat) : absDiff a b % 2 = (a + b) % 2 := by
  unfold absDiff
  split <;> omega

/-! ═══════════════════════════════════════════════════════════════════════
    # Parte 1. Lema de preservación (Proth–Gilbreath)
    ═══════════════════════════════════════════════════════════════════════ -/

/-- La lista empieza con 1 y todo lo demás es 0 o 2. -/
def Gilbreath (l : List Nat) : Prop :=
  ∃ t : List Nat, l = 1 :: t ∧ ∀ x ∈ t, ZeroOrTwo x

theorem gilbreath_cons_iff (t : List Nat) :
    Gilbreath (1 :: t) ↔ ∀ x ∈ t, ZeroOrTwo x := by
  constructor
  · rintro ⟨s, hs, hall⟩
    have : s = t := by simpa using hs.symm
    subst this
    exact hall
  · intro h
    exact ⟨t, rfl, h⟩

/-- La diferencia absoluta de dos elementos de {0,2} sigue en {0,2}. -/
theorem zeroOrTwo_absDiff {x y : Nat} (hx : ZeroOrTwo x) (hy : ZeroOrTwo y) :
    ZeroOrTwo (absDiff x y) := by
  unfold ZeroOrTwo at hx hy ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- `diffList` preserva "todos los elementos son 0 o 2". -/
theorem diffList_zeroOrTwo :
    ∀ (l : List Nat), (∀ x ∈ l, ZeroOrTwo x) → ∀ z ∈ diffList l, ZeroOrTwo z
  | [], _ => by simp [diffList]
  | [_], _ => by simp [diffList]
  | x :: y :: rest, h => by
      intro z hz
      rw [diffList] at hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst hz
        exact zeroOrTwo_absDiff (h x (by simp)) (h y (by simp))
      · exact diffList_zeroOrTwo (y :: rest) (fun a ha => h a (by simp [ha])) z hz

/-- La cabeza vuelve a ser 1. -/
theorem diffList_head_one {y : Nat} (hy : ZeroOrTwo y) (rest : List Nat) :
    diffList (1 :: y :: rest) = 1 :: diffList (y :: rest) := by
  rw [diffList]
  unfold ZeroOrTwo at hy
  rcases hy with rfl | rfl <;> simp [absDiff]

/-- **Teorema principal** (forma explícita). -/
theorem diffList_gilbreath (y : Nat) (rest : List Nat)
    (h : ∀ x ∈ y :: rest, ZeroOrTwo x) :
    Gilbreath (diffList (1 :: y :: rest)) := by
  rw [diffList_head_one (h y (by simp)) rest]
  exact (gilbreath_cons_iff _).mpr (diffList_zeroOrTwo (y :: rest) h)

/-- **Teorema principal** (con el predicado, para listas de longitud ≥ 2). -/
theorem diffList_gilbreath' (l : List Nat) (hG : Gilbreath l) (hlen : 2 ≤ l.length) :
    Gilbreath (diffList l) := by
  obtain ⟨t, rfl, ht⟩ := hG
  cases t with
  | nil => simp at hlen
  | cons y rest => exact diffList_gilbreath y rest ht

/-- Corolario: la propiedad se conserva tras `n` pasos, si la lista es larga. -/
theorem gilbreath_iterate :
    ∀ (n : Nat) (l : List Nat), Gilbreath l → n + 1 ≤ l.length → Gilbreath (diffIter n l)
  | 0, l, hG, _ => by simpa [diffIter] using hG
  | n + 1, l, hG, hlen => by
      rw [diffIter]
      have h2 : 2 ≤ l.length := by omega
      have hstep : Gilbreath (diffList l) := diffList_gilbreath' l hG h2
      have hlen' : n + 1 ≤ (diffList l).length := by
        rw [diffList_length]; omega
      exact gilbreath_iterate n (diffList l) hstep hlen'

/-- Una lista con forma de Gilbreath empieza con 1. -/
theorem gilbreath_head {l : List Nat} (h : Gilbreath l) : l.head? = some 1 := by
  obtain ⟨t, rfl, _⟩ := h
  rfl

/-- Criterio práctico: cabeza 1, todo acotado por 2 y cola par ⇒ forma de Gilbreath. -/
theorem gilbreath_of_head_bound {l : List Nat} (hhead : l.head? = some 1)
    (hb : ∀ x ∈ l, x ≤ 2) (hev : ∀ x ∈ l.tail, x % 2 = 0) : Gilbreath l := by
  cases l with
  | nil => simp at hhead
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    refine ⟨t, rfl, fun x hx => ?_⟩
    have h1 := hb x (List.mem_cons_of_mem _ hx)
    have h2 := hev x hx
    unfold ZeroOrTwo
    omega

example : diffList [1, 0, 2, 2, 0] = [1, 2, 0, 2] := by decide

end ProthGilbreath
