module

meta import Lean.Elab.Command

/-!
Declarations that are hard to write as atoms. `check.metta` says what has to come out.
-/

@[expose] public section

set_option autoImplicit false

/-! Constants with the names of words in the format. -/

def bound (n : Nat) : Nat := n
def const : Nat := 3
def part : Nat := 3

theorem words_of_the_format : bound const = part := rfl

namespace Cases

/-- The sum does not depend on the order.
"Quotes", a back\slash, a tab	and (parentheses; semicolons) with a $variable. -/
theorem sum_comm (x y : Nat) : x + y = y + x := Nat.add_comm x y

/-! Names -/

def «two words» : Nat := 1
def «(paren)» : Nat := 2
def «"quote"» : Nat := 3
def «semi;colon» : Nat := 4
def «back\slash» : Nat := 5
def «$dollar» : Nat := 6
def «1» : Nat := 7
def «!» : Nat := 8

theorem odd_names : «two words» + «(paren)» = «"quote"» := rfl
theorem more_odd_names : «semi;colon» + «back\slash» + «$dollar» + «1» = «!» + 14 := rfl

/-! Visibility -/

/-- Only this file sees it. -/
private theorem hidden : 1 + 1 = 2 := rfl
theorem uses_hidden : 1 + 1 = 2 := hidden
protected theorem own : 1 + 1 = 2 := hidden

/-! Instance arguments -/

theorem instances {α : Type} [Add α] [Mul α] (a b c : α) (h : ∀ x y : α, x + y = y + x) :
    a * b + c = c + a * b := h _ _

theorem instance_of_variable (f : ∀ (α : Type) [Inhabited α], α) : f Nat = f Nat := rfl

def Chooser : Type 1 := ∀ (α : Type) [Inhabited α], α
theorem instance_behind_definition (f : Chooser) : f Nat = f Nat := rfl

/-! Binders -/

theorem unused (n m : Nat) (_ : m = m) : n = n := rfl
theorem same_name (x : Nat) (_ : x = x) : ∀ x : Bool, x = x := fun _ => rfl
theorem named_i (i : Nat) : i + i = i + i := rfl
theorem inner (P : Nat → Nat → Prop)
    (h : ∀ n, P n n → ∃ m, P m n ∧ ∀ k, P k m) (start : P 0 0) : ∃ m, P m 0 :=
  (h 0 start).imp fun _ both => both.1
theorem strict ⦃n : Nat⦄ {m : Nat} (h : n = m) : m = n := h.symm
theorem local_value : (let y := 2; y + y) = 4 := rfl

/-! Literals and sorts -/

theorem large_number :
    123456789012345678901234567890 = 123456789012345678901234567889 + 1 := rfl
theorem text : "a \"b\" \\ \n(;" = "a \"b\" \\ \n(;" := rfl
theorem sorts.{u, v} (α : Type u) (β : Sort v) (p : Prop) (_ : α) (_ : β) (h : p) : p := h

/-! Types and what Lean makes for them -/

/-- A point. -/
structure Point where
  /-- To the right. -/
  x : Nat
  y : Nat := 0
  deriving DecidableEq

class Shape (α : Type) extends Inhabited α where
  area : α → Nat

instance : Shape Point where
  default := ⟨0, 0⟩
  area p := p.x * p.y

inductive Tree where
  | leaf
  | node (left right : Tree)

def Tree.size : Tree → Nat
  | .leaf => 1
  | .node l r => l.size + r.size

-- This makes Lean prove the equations of `Tree.size`.
theorem size_leaf : Tree.leaf.size = 1 := by rw [Tree.size]

abbrev Number := Nat
opaque unknown : Nat

/-! Constants that a command makes, without a place in the source. `_moved.copy` was made for `_moved`,
and it is the first that uses it. -/

open Lean Elab Command in
run_cmd liftCoreM do
  let add (name : Name) (value : Expr) : CoreM Unit := addDecl <| .defnDecl {
    name, value, type := mkConst ``Nat, levelParams := [], hints := .abbrev, safety := .safe }
  add `Cases._moved (mkRawNatLit 1)
  add `Cases._moved.copy (mkConst `Cases._moved)
  add `Cases.made (mkConst `Cases._moved)
  add `Cases._alone (mkRawNatLit 2)
  add `Cases._alone.copy (mkConst `Cases._alone)

/-! Doc strings that stand elsewhere or have a structure -/

/-- The original text. -/
def original : Nat := 0
@[inherit_doc original] def copy : Nat := 0

set_option doc.verso true in
/-- Some *bold* text. -/
def structured : Nat := 0

/-! Axioms -/

theorem without : 2 + 2 = 4 := rfl
theorem classical (p : Prop) : p ∨ ¬p := Classical.em p

/-- The axiom is in the type of the constructor only. -/
structure Chosen where
  below : Fin (Classical.choice ⟨1⟩)
def mentions_type (_ : Chosen) : Nat := 0
def mentions_constructor (f : Fin (Classical.choice ⟨1⟩)) : Chosen := ⟨f⟩

/-! Shared parts: each step doubles the type, so this statement has millions of terms. -/

def twice {α : Type} (a : α) : α × α := (a, a)

theorem wide (n : Nat) :
    twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
      (twice (twice (twice (twice (twice (twice (twice n))))))))))))))))))) =
    twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice (twice
      (twice (twice (twice (twice (twice (twice (twice n))))))))))))))))))) := rfl

end Cases
