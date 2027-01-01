module

public import Mettapedia.Machines.SyntaxView
public import Mettapedia.Machines.TelescopeDemand

/-!
# An arbitrary binding signature seen one constructor at a time

Each child carries its own binder count. A substitution descends through a
field only when its child is visited. At an index the lookup yields a term
already living outside the substitution. Substituting again in that term
would in general capture its free indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SyntaxView.Binding

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.Delayed.BindingTrees

variable {H X I A : Type}

inductive Layer (H X : Type) where
  | idx (index : Nat)
  | node (op : H) (children : List (Nat × X))

instance : Functor (Layer H) where
  map f
    | .idx i => .idx i
    | .node h xs => .node h (xs.map fun p => (p.1, f p.2))

instance : LawfulFunctor (Layer H) where
  map_const := rfl
  id_map x := by cases x <;> simp [Functor.map]
  comp_map f g x := by cases x <;> simp [Functor.map, List.map_map]

def children : Fields H → List (Nat × Term H)
  | .nil => []
  | .cons d x xs => (d, x) :: children xs

def fields : List (Nat × Term H) → Fields H
  | [] => .nil
  | (d, x) :: xs => .cons d x (fields xs)

def expose : Term H → Layer H (Term H)
  | .idx i => .idx i
  | .node h fs => .node h (children fs)

def build : Layer H (Term H) → Term H
  | .idx i => .idx i
  | .node h xs => .node h (fields xs)

private theorem list_fields (xs : List (Nat × Term H)) : children (fields xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => cases p; simp [fields, children, ih]

theorem expose_build (u : Layer H (Term H)) : expose (build u) = u := by
  cases u <;> simp [build, expose, list_fields]

private theorem fields_list : ∀ fs : Fields H, fields (children fs) = fs
  | .nil => rfl
  | .cons _ _ xs => by rw [children, fields, fields_list xs]

theorem build_expose (t : Term H) : build (expose t) = t := by
  cases t <;> simp [build, expose, fields_list]

inductive Position (H X : Type) where
  | delayed (x : X) (σ : Nat → Term H)
  | supplied (t : Term H)

variable (a : Access (Layer H) (Term H) X)

def read : Position H X → Term H
  | .delayed x σ => Term.substituteMany σ (a.read x)
  | .supplied t => t

def push (σ : Nat → Term H) : Layer H X → Layer H (Position H X)
  | .idx i => Position.supplied <$> expose (σ i)
  | .node h xs => .node h (xs.map fun p => (p.1, .delayed p.2 (underBinders p.1 σ)))

def view : Access (Layer H) (Term H) (Position H X) where
  head
    | .delayed x σ => push σ (a.head x)
    | .supplied t => Position.supplied <$> expose t
  read := read a

private theorem children_subst (σ : Nat → Term H) (xs : List (Nat × X)) :
    children (substituteFields σ (fields (xs.map fun p => (p.1, a.read p.2)))) =
      xs.map fun p => (p.1, Term.substituteMany (underBinders p.1 σ) (a.read p.2)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons, fields, substitute_fields_cons, children, ih, List.map_cons]

theorem accurate (law : a.Accurate expose) : (view a).Accurate expose := by
  intro pos
  cases pos with
  | supplied t =>
    change read a <$> (Position.supplied <$> expose t) = expose t
    rw [Functor.map_map]
    exact id_map (expose t)
  | delayed x σ =>
    change read a <$> push σ (a.head x) = expose (Term.substituteMany σ (a.read x))
    have same := congrArg build (law x)
    rw [build_expose] at same
    rw [← same]
    cases a.head x with
    | idx i =>
      change read a <$> (Position.supplied <$> expose (σ i)) =
        expose (Term.substituteMany σ (.idx i))
      rw [Term.substituteMany_idx, Functor.map_map]
      exact id_map (expose (σ i))
    | node h xs =>
      simp only [push, Functor.map, List.map_map, build, substitute_node, expose,
        children_subst, Function.comp_def, read]

variable (q : Procedure (Layer H) (Term H) I A)

/-- A saved substitution and a topologically ordered record can be used
together. Repeated links under different binder depths carry separate
environments. -/
theorem rows_subst {n : Nat} (rs : Rows (Layer H) n) (i : Fin n)
    (ρ : List (Term H)) (depth fuel : Nat) :
    q.run expose (view (rs.access build)) fuel (.delayed i (underBinders depth (slots ρ))) =
      q.direct expose fuel (fill ρ depth (rs.decode build i)) :=
  q.through_view expose (accurate _ (rs.accurate expose_build)) _ _

/-- Agreement at the syntactically demanded slots suffices for the
procedure. The answer can forget distinctions made by readback. -/
theorem reuse (law : a.Accurate expose) (x : X) (width fuel : Nat)
    (σ τ : Nat → Term H) (same : ∀ i ∈ Telescope.uses width (a.read x), σ i = τ i) :
    q.run expose (view a) fuel (.delayed x (Plans.atWidth width (σ ∘ Telescope.site width))) =
    q.run expose (view a) fuel (.delayed x (Plans.atWidth width (τ ∘ Telescope.site width))) := by
  have eq := (Telescope.row width (a.read x) σ τ).mpr same
  simp only [Telescope.openAt, Plans.image, Plans.correct, underBinders_zero] at eq
  rw [q.through_view expose (accurate a law), q.through_view expose (accurate a law)]
  simp only [view, read, eq]

end Mettapedia.Machines.SyntaxView.Binding
