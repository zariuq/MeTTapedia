module

public import Mettapedia.Languages.MeTTa.SpaceTheory.EquationalLookupProtection
public import Mettapedia.Languages.MeTTa.SpaceTheory.ProfiledRuleReads
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# An extension invisible to the reads a term actually makes

A request identifies the part of the old theory on which a decision
depends. Candidate lists include every occurrence the dispatcher must
test, even ones that later fail. Empty reads matter, as do calls made
through values, and declarations read as data. The same atom can be
visible through several interfaces.

An equation class has a different observation. Its boundary is preserved
iff no added equation in any term context crosses it. Looking at the
chosen representative, its orientation or its proof must additionally
read the corresponding declarations.

The read trace is dynamic in the sense of Acar, Blume and Donham,
*A Consistent Semantics of Self-Adjusting Computation* (2011).
We use the existing read-only decision trees, including their record
of unsuccessful reads, on two fixed snapshots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (Program run run_agrees run_eq_of_agrees)
open Atoms (content)
open EquationalLookupProtection (ClosedClass class_append_iff)
open ProfiledRuleReads (RuleForms selects headMatches)

def weightedHead : Atom → Option Atom
  | .expression [.symbol "=w",lhs,_,_] => some lhs
  | .expression [.symbol "=w",lhs,_,_,.expression [.symbol "admit",_]] => some lhs
  | .expression [.symbol "=",lhs,_,.expression [.symbol "where",_]] => some lhs
  | .expression [.symbol "=",lhs,_,.expression [.symbol "where",_,
      .expression [.symbol "admit",_]]] => some lhs
  | _ => none

/-- Each bucket describes an ordered posting list, including duplicates.
The joint bucket preserves interleaving between plain and graded clauses.
A further head reachable via aliasing is asked for explicitly. -/
inductive Bucket where
  | definitions (head : Option String)
  | rules (profile : RuleForms) (name : String)
  | weights (profile : RuleForms) (name : String)
  | combined (profile : RuleForms) (name : String)
  | judgment (subject : Atom)
  | supers (smaller : Atom)
  | declarations (name : String)
  | equation (member : Atom)
  | data (head : String)
  | all

def graded (f : RuleForms) (h : String) (a : Atom) :=
  (weightedHead a).any (headMatches f (· == ·) h)

def Bucket.accepts : Bucket → Atom → Bool
  | .definitions h, a =>
    match Atoms.definition? a with
    | none => false
    | some (l,_) => decide (Atoms.literalHead l = none ∨ Atoms.literalHead l = h)
  | .rules f h, a => selects f (· == ·) h id a
  | .weights f h, a => graded f h a
  | .combined f h, a => selects f (· == ·) h id a || graded f h a
  | .judgment term, a =>
    match content a with
    | .assignment x _ => decide (x = term)
    | _ => false
  | .supers small, a =>
    match content a with
    | .subtype x _ => decide (x = small)
    | _ => false
  | .declarations name, a =>
    match content a with
    | .assignment t _ => (Atoms.literalHead t).all (· == name)
    | _ => false
  | .equation pt, a =>
    match content a with
    | .equation _ x y rest => decide (pt ∈ x::y::rest)
    | _ => false
  | .data h, a => (Atoms.literalHead a).all (· == h)
  | .all, _ => true

inductive Request where
  | rows (key : Bucket)
  | classOf (term : Atom)

inductive Reply where
  | rows (items : List Atom)
  | classOf (contains : Atom → Prop)

def read (program : List Atom) : Request → Reply
  | .rows q => .rows (program.filter q.accepts)
  | .classOf t => .classOf (AtomEquations.Equivalent program t)

def Outside (program added : List Atom) : Request → Prop
  | .rows q => ∀ a ∈ added, q.accepts a = false
  | .classOf term => ClosedClass program added term

theorem filter_same (program added : List Atom) (q : Bucket) :
    (program ++ added).filter q.accepts = program.filter q.accepts ↔
      ∀ a ∈ added, q.accepts a = false := by
  rw [List.filter_append]
  have cut {α : Type} (xs ys : List α) : xs ++ ys = xs ↔ ys = [] := by
    constructor
    · intro h
      exact List.append_cancel_left (h.trans (List.append_nil xs).symm)
    · rintro rfl; exact List.append_nil _
  simp [cut,List.filter_eq_nil_iff]

theorem observe_iff (program added : List Atom) (request : Request) :
    read (program ++ added) request = read program request ↔ Outside program added request := by
  cases request with
  | rows q => simp only [read,Reply.rows.injEq,Outside,filter_same]
  | classOf t =>
    rw [read,read,Reply.classOf.injEq,Outside,← class_append_iff]
    exact ⟨fun h a => iff_of_eq (congrFun h a).symm,fun h => funext fun a => propext (h a).symm⟩

abbrev Query (A : Type) := Program Request Reply A

variable {A : Type} (program added : List Atom) (q : Query A)

def Unreached := ∀ p ∈ (run (read program) q).reads, Outside program added p.1

/-- Necessary and sufficient for preserving the ordered observations
of this run. Preserving its final answer alone can cost less. -/
theorem trace_iff :
    run (read (program ++ added)) q = run (read program) q ↔ Unreached program added q := by
  constructor
  · intro eq p hp
    have old := run_agrees (read program) q p hp
    have new := run_agrees (read (program ++ added)) q p (by rw [eq]; exact hp)
    exact (observe_iff ..).mp (new.trans old.symm)
  · intro safe
    exact run_eq_of_agrees _ _ _ fun p hp =>
      ((observe_iff ..).mpr (safe p hp)).trans (run_agrees _ _ p hp)

/-- Index and consumer prices can inspect all returned items. They
cannot charge for unconsulted parts of the store in this model. -/
def charge (q : Query A) (program : List Atom) (price : Request → Reply → Nat) :=
  ((run (read program) q).reads.map fun p => price p.1 p.2).sum

theorem answer_and_work (safe : Unreached program added q) (price : Request → Reply → Nat) :
    (run (read (program ++ added)) q).answer = (run (read program) q).answer ∧
    charge q (program ++ added) price = charge q program price := by
  unfold charge
  rw [(trace_iff ..).mpr safe]
  exact ⟨rfl,rfl⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable
