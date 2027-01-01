module

public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.Tauto

/-!
# Joining information about HE return values

Scalar, variable and empty-tuple alternatives can coexist with a
marking discipline. A literal tuple with exact marks can take part
either in a completed delivery or in a literal-list delivery. Other
incompatible expression markings require the general evaluator.
The order below concerns delivery to an HE consumer. It does not
identify raw operand syntax with a computation on that syntax.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

inductive Flag where
  | scalar | variableValue | emptyTuple
  deriving DecidableEq

inductive Mark where
  | absent | exact | completed | literal | raw | collected | stuck
  deriving DecidableEq

namespace Mark

/-- A more precise marking can stand in for the one requested. -/
def fits (x y : Mark) : Bool :=
  x == absent || x == y || (x == exact && (y == completed || y == literal))

def merge (x y : Mark) : Option Mark :=
  if fits x y then some y else if fits y x then some x else none

theorem reflexive (m : Mark) : fits m m := by simp [fits]

theorem antisymmetric (x y : Mark) : fits x y → fits y x → x = y := by
  cases x <;> cases y <;> decide

theorem transitive (x y z : Mark) : fits x y → fits y z → fits x z := by
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  grind

/-- Incompatible leaves have no common representable marking. -/
theorem merge_iff (x y z : Mark) :
    (match merge x y with
     | some m => fits m z
     | none => false) = true ↔ fits x z ∧ fits y z := by
  by_cases xy : fits x y
  · rw [merge, ite_eq_left xy]
    exact ⟨fun h => ⟨transitive x y z xy h, h⟩, fun h => h.2⟩
  rw [merge, ite_eq_right xy]
  by_cases yx : fits y x
  · rw [ite_eq_left yx]
    exact ⟨fun h => ⟨h, transitive y x z yx h⟩, fun h => h.1⟩
  rw [ite_eq_right yx]
  simp only [Bool.false_eq_true, false_iff]
  simp only [fits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  grind

end Mark

inductive Info where
  | cases (flags : Flag → Bool) (mark : Mark)
  | unknown

namespace Info

def below : Info → Info → Prop
  | _, .unknown => True
  | .unknown, .cases _ _ => False
  | .cases f m, .cases g n => f ≤ g ∧ m.fits n

def combine : Info → Info → Info
  | .unknown, _ | _, .unknown => .unknown
  | .cases f m, .cases g n =>
    match m.merge n with
    | none => .unknown
    | some k => .cases (f ⊔ g) k

instance : PartialOrder Info where
  le := below
  le_refl a := by
    cases a with
    | unknown => trivial
    | cases f m => exact ⟨le_rfl, m.reflexive⟩
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp only [below] <;> try tauto
    rintro ⟨l, p⟩ ⟨r, q⟩
    exact ⟨l.trans r, Mark.transitive _ _ _ p q⟩
  le_antisymm a b := by
    cases a <;> cases b <;> simp only [below] <;> try tauto
    rintro ⟨l, p⟩ ⟨r, q⟩
    rw [le_antisymm l r, Mark.antisymmetric _ _ p q]

theorem combine_le (a b c : Info) : combine a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  change below (combine a b) c ↔ below a c ∧ below b c
  cases c with
  | unknown => simp [below]
  | cases f m =>
    cases a with
    | unknown => simp [combine, below]
    | cases g n =>
      cases b with
      | unknown => simp [combine, below]
      | cases j k =>
        have spec := Mark.merge_iff n k m
        cases eq : n.merge k <;> simp only [combine, below, eq, sup_le_iff] at spec ⊢ <;> grind

instance : SemilatticeSup Info where
  sup := combine
  le_sup_left a b := ((combine_le a b _).mp le_rfl).1
  le_sup_right a b := ((combine_le a b _).mp le_rfl).2
  sup_le a b c l r := (combine_le a b c).mpr ⟨l, r⟩

instance : BoundedOrder Info where
  bot := .cases ⊥ .absent
  top := .unknown
  bot_le a := by
    cases a with
    | unknown => trivial
    | cases f m => exact ⟨bot_le, by simp [Mark.fits]⟩
  le_top a := by cases a <;> trivial

def marked (m : Mark) : Info := .cases ⊥ m
def flag (i : Flag) : Info := .cases (fun j => decide (i = j)) .absent

theorem exact_completed : marked .exact ⊔ marked .completed = marked .completed := by
  change Info.cases (⊥ ⊔ ⊥) .completed = _
  rw [sup_idem]
  rfl

theorem exact_literal : marked .literal ⊔ marked .exact = marked .literal := by
  change Info.cases (⊥ ⊔ ⊥) .literal = _
  rw [sup_idem]
  rfl

theorem incompatible : marked .literal ⊔ marked .completed = unknown := rfl

/-- An empty alternative adds no requirement. Aggregation records
possibilities without changing the order or number of answers. -/
def summarize : List Info → Info
  | [] => ⊥
  | x :: xs => x ⊔ summarize xs

theorem least (xs : List Info) (upper : Info) :
    summarize xs ≤ upper ↔ ∀ x ∈ xs, x ≤ upper := by
  induction xs with
  | nil => simp [summarize]
  | cons x xs ih => simp [summarize, ih]

theorem permutation {xs ys : List Info} (perm : xs.Perm ys) : summarize xs = summarize ys := by
  apply le_antisymm
  · rw [least]
    exact fun x h => (least ys _).mp le_rfl x (perm.mem_iff.mp h)
  · rw [least]
    exact fun x h => (least xs _).mp le_rfl x (perm.mem_iff.mpr h)

end Info

end Mettapedia.Languages.MeTTa.HE.Returns
