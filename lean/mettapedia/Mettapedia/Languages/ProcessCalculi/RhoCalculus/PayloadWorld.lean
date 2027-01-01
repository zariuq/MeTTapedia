module

public import Mathlib.Data.List.Basic

/-!
# Local writes at a reflective communication

The world is a list of facts with repetitions. A payload starts with one
shared snapshot. Within the payload, the second half of a sequence sees
the first half's scratch world. Distinct communications have separate
worlds. A host call contributes a list of alternatives, each with a
singleton answer. An empty answer list in a *successful* branch is
different from a host call with no derivations.

A second evaluator stores just the added prefix. Opening a communication
uses an empty prefix irrespective of the shared world's length. Only an
explicit enumeration asks for the combined list. Both evaluators produce
the same answers, in order, even after an observation that can reject an
entire result list. For instance a check for duplicate handles must run
before discarding multiplicity.
-/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.PayloadWorld

variable {A B : Type*}

inductive Expr (A : Type*) where
  | none
  | host (choices : List A)
  | read
  | put (x : A) (body : Expr A)
  | both (first second : Expr A)

abbrev Results (A : Type*) := List (List A × List A)

/-- Materialized world, with a scratch state per derivation. -/
def run : Expr A → List A → Results A
  | .none, w => [(w,[])]
  | .host xs, w => xs.map (fun x => (w,[x]))
  | .read, w => [(w,w)]
  | .put x e, w => run e (x :: w)
  | .both l r, w => (run l w).flatMap fun (s,xs) =>
      (run r s).map fun (t,ys) => (t,xs ++ ys)

/-- A read-only base with a private prefix shared by subsequent branches
inside this communication. No copy of the input is needed for a write. -/
def localRun (base : List A) : Expr A → List A → Results A
  | .none, delta => [(delta,[])]
  | .host xs, delta => xs.map (fun x => (delta,[x]))
  | .read, delta => [(delta,delta ++ base)]
  | .put x e, delta => localRun base e (x :: delta)
  | .both l r, delta => (localRun base l delta).flatMap fun (d,xs) =>
      (localRun base r d).map fun (d',ys) => (d',xs ++ ys)

def restore (base : List A) (result : List A × List A) :=
  (result.1 ++ base, result.2)

/-- Even a caller observing the whole output scratch state sees the
same list of derivations after reattaching the base. -/
theorem prefix_restores (base : List A) (e : Expr A) (delta : List A) :
    (localRun base e delta).map (restore base) = run e (delta ++ base) := by
  induction e generalizing delta with
  | none => simp [run, localRun, restore]
  | read => simp [run, localRun, restore]
  | host => simp [run, localRun, List.map_map, Function.comp_def, restore]
  | put x e ih => simpa [run,localRun] using ih (x :: delta)
  | both l r left right =>
    rw [localRun,run, ← left, List.map_flatMap, List.flatMap_map]
    congr 1
    funext p
    obtain ⟨d,xs⟩ := p
    simp [Function.comp_def, restore, ← right, List.map_map]

/-- End of one communication. Observe each list as a whole, then drop its
private state. The observation may return no answer, many, or a fault. -/
def deliver (observe : List A → List B) (base : List A) (e : Expr A) : List B :=
  (localRun base e []).flatMap fun p => observe p.2

theorem deliver_eq (observe : List A → List B) (base : List A) (e : Expr A) :
    deliver observe base e = (run e base).flatMap fun p => observe p.2 := by
  have h := prefix_restores base e []
  rw [List.nil_append] at h
  rw [← h, List.flatMap_map]
  rfl

/-- Executing two independent communications produces the same pairs
in the two orders, up to permutation. The names of the two ports stay
fixed, so the second schedule swaps each pair back. -/
theorem siblings (observe : List A → List B) (base : List A) (a b : Expr A) :
    ((deliver observe base a).flatMap fun x => (deliver observe base b).map (x, ·)).Perm
      ((deliver observe base b).flatMap fun y => (deliver observe base a).map (·, y)) := by
  generalize deliver observe base a = xs
  generalize deliver observe base b = ys
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    refine (List.Perm.append_left _ ih).trans ?_
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append]
      apply List.Perm.cons
      refine List.Perm.trans ?_ (List.Perm.append_left _ ih)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

/-- Reads inside the same payload still see earlier local writes. -/
theorem inside (x : A) (w : List A) :
    deliver id w (.both (.put x .none) .read) = x :: w := by
  simp [deliver,localRun]

theorem outside (x : A) (w : List A) :
    deliver id w (.read : Expr A) ≠ deliver id w (.both (.put x .none) .read) := by
  rw [inside]
  simp [deliver, localRun]

/-- Returning no answers can succeed internally. Having no derivation
prevents the second half of the same communication from running. -/
theorem no_derivation (x : A) (w : List A) :
    deliver id w (.both .none (.host [x])) = [x] ∧
    deliver id w (.both (.host []) (.host [x])) = [] := by
  simp [deliver,localRun]

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.PayloadWorld
