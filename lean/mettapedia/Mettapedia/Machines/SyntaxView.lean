module

public import Init.Control.Lawful.Basic

/-!
# A decision procedure over local views of syntax

A view gives one layer of a term. Its recursive fields may be addresses,
closures or other terms. A consumer can query a child under a new input
or request its complete syntax. The latter is delayed, since checking an
argument and needing its actual syntax are different observations.

The result includes failures and every other distinction the consumer
chooses to make. The bound is the depth of nested questions. It does
not measure the work or memory required by a choice of representation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SyntaxView

variable {F : Type → Type} {T X Y I A : Type}

/-- The two operations used on a representation. Correctness is a separate
law so that views can be composed before a consumer is chosen. -/
structure Access (F : Type → Type) (T X : Type) where
  head : X → F X
  read : X → T

variable [Functor F]

def Access.Accurate (a : Access F T X) (expose : T → F T) : Prop :=
  ∀ x, a.read <$> a.head x = expose (a.read x)

/-- A second representation can first be read into the first one. -/
def Access.comp (a : Access F T X) (b : Access F X Y) : Access F T Y :=
  ⟨b.head, a.read ∘ b.read⟩

theorem Access.Accurate.comp [LawfulFunctor F] {a : Access F T X} {b : Access F X Y}
    {expose : T → F T} (ha : a.Accurate expose) (hb : b.Accurate a.head) :
    (a.comp b).Accurate expose := by
  intro y
  change (a.read ∘ b.read) <$> b.head y = expose (a.read (b.read y))
  rw [comp_map, hb y, ha]

structure Child (T I A : Type) where
  force : Unit → T
  visit : I → A

/-- The extra operation of the step visits a newly constructed expression,
for example the expansion of a literal. It receives the smaller depth. -/
structure Procedure (F : Type → Type) (T I A : Type) where
  stop : I → A
  step : (T → I → A) → F (Child T I A) → I → A

namespace Procedure

variable (q : Procedure F T I A) (expose : T → F T)

/-- Evaluate directly on syntax, with no intermediate representation. -/
def direct : Nat → T → I → A
  | 0, _ => q.stop
  | n+1, t => q.step (direct n)
      ((fun child => ⟨fun _ => child, direct n child⟩) <$> expose t)

/-- Use only the immediate view. Reading a complete child and visiting
it recursively are both suspended until requested by the procedure. -/
def run (a : Access F T X) : Nat → X → I → A
  | 0, _ => q.stop
  | n+1, x => q.step (q.direct expose n)
      ((fun child => ⟨fun _ => a.read child, run a n child⟩) <$> a.head x)

/-- Every result agrees at every depth. Neither a particular traversal
order nor a requirement to visit every child is imposed. -/
theorem through_view [LawfulFunctor F] {a : Access F T X} (law : a.Accurate expose)
    (n : Nat) (x : X) :
    q.run expose a n x = q.direct expose n (a.read x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [run, direct, ← law x, Functor.map_map]
    simp only [ih]

end Procedure

/-- A row may contain any number of references, including repeated
references to one child. Its reference type excludes cycles. -/
structure Rows (F : Type → Type) (n : Nat) where
  cell : (i : Fin n) → F (Fin i.val)

namespace Rows

variable {n : Nat} (rows : Rows F n)

def address (i : Fin n) (j : Fin i.val) : Fin n :=
  ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

/-- Immediate access does not decode the children. -/
def head (i : Fin n) : F (Fin n) := address i <$> rows.cell i

/-- Decoding gives the ordinary meaning of a record. -/
def decode (build : F T → T) (i : Fin n) : T :=
  build ((fun j => decode build (address i j)) <$> rows.cell i)
termination_by i.val
decreasing_by exact j.isLt

def access (build : F T → T) : Access F T (Fin n) :=
  ⟨rows.head, rows.decode build⟩

theorem accurate [LawfulFunctor F] {build : F T → T} {expose : T → F T}
    (law : ∀ t, expose (build t) = t) : (rows.access build).Accurate expose := by
  intro i
  change rows.decode build <$> rows.head i = expose (rows.decode build i)
  rw [head, Functor.map_map, decode, law]

end Rows

end Mettapedia.Machines.SyntaxView
