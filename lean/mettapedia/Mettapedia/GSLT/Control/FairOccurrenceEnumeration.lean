module

public import Mettapedia.GSLT.Distinction.OrderedSimulation

/-! # Fair enumeration of answer occurrences from finite branching

A round visits every occurrence at a given depth. A returned answer appears
once per finite derivation reaching its reporting state. Dead ends disappear
from the following layer; an infinite sibling cannot monopolize service.
The initial occurrence is visited at depth zero. Exhaustion of the frontier
certifies completion; exhausting a prefix of rounds need not do so.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.FairOccurrenceEnumeration
open Mettapedia.GSLT.Distinction (OrderedSystem OrderedSimulation)
variable {S T A : Type*}

def layer (next : S → List S) : Nat → List S → List S
  | 0, roots => roots
  | n+1, roots => (layer next n roots).flatMap next

def batch (next : S → List S) (report : S → Option A) (roots : List S) (round : Nat) : List A :=
  (layer next round roots).filterMap report

/-- Batches up to but excluding the indicated round, in increasing depth order. -/
def prefixAnswers (next : S → List S) (report : S → Option A) (roots : List S) (rounds : Nat) : List A :=
  (List.range rounds).flatMap (batch next report roots)

theorem prefix_succ (next : S → List S) (report : S → Option A) (roots : List S) (n : Nat) :
    prefixAnswers next report roots (n+1) = prefixAnswers next report roots n ++ batch next report roots n := by
  simp [prefixAnswers,List.range_succ]

inductive AtDepth (step : S → S → Prop) (roots : List S) : Nat → S → Prop where
  | root {s : S} (initial : s ∈ roots) : AtDepth step roots 0 s
  | advance {n s t} (before : AtDepth step roots n s) (one : step s t) : AtDepth step roots (n+1) t

theorem mem_layer_iff {step : S → S → Prop} (next : S → List S) (one : ∀ s t, t ∈ next s ↔ step s t)
    (roots : List S) (n : Nat) (t : S) :
    t ∈ layer next n roots ↔ AtDepth step roots n t := by
  induction n generalizing t with
  | zero => exact ⟨.root,fun h => by cases h with | root h => exact h⟩
  | succ n ih =>
    simp only [layer,List.mem_flatMap]
    constructor
    · rintro ⟨s,h,hit⟩
      exact .advance ((ih s).mp h) ((one s t).mp hit)
    · intro path
      cases path with
      | advance prior fired => exact ⟨_,(ih _).mpr prior,(one _ _).mpr fired⟩

theorem eventually_iff {step : S → S → Prop} (next : S → List S) (one : ∀ s t, t ∈ next s ↔ step s t)
    (report : S → Option A) (roots : List S) (a : A) :
    (∃ rounds, a ∈ prefixAnswers next report roots rounds) ↔
      ∃ n s, AtDepth step roots n s ∧ report s = some a := by
  simp only [prefixAnswers,batch,List.mem_flatMap,List.mem_range,List.mem_filterMap,mem_layer_iff next one]
  constructor
  · rintro ⟨_,n,_,s,path,hit⟩; exact ⟨n,s,path,hit⟩
  · rintro ⟨n,s,path,hit⟩; exact ⟨n+1,n,Nat.lt_succ_self n,s,path,hit⟩

theorem empty_stays_empty {next : S → List S} {roots : List S} {n : Nat}
    (empty : layer next n roots = []) (later : Nat) : layer next (n+later) roots = [] := by
  induction later with
  | zero => exact empty
  | succ k ih =>
    change (layer next (n+k) roots).flatMap next = []
    rw [ih]; rfl

inductive Status where | pending | complete deriving Repr, DecidableEq

def status (next : S → List S) (roots : List S) (rounds : Nat) : Status :=
  if (layer next rounds roots).isEmpty then .complete else .pending

theorem complete_no_later_answers {next : S → List S} {roots : List S} {rounds : Nat}
    (done_ : status next roots rounds = .complete) (report : S → Option A) (more : Nat) :
    batch next report roots (rounds+more) = [] := by
  have empty : layer next rounds roots = [] := by
    unfold status at done_; split at done_
    · exact List.isEmpty_iff.mp ‹_›
    · contradiction
  simp [batch,empty_stays_empty empty more]

theorem layer_related {src : OrderedSystem S} {dst : OrderedSystem T} {R : S → T → Prop}
    (simulation : OrderedSimulation src dst R) {xs ys} (roots : List.Forall₂ R xs ys) (n : Nat) :
    List.Forall₂ R (layer src.step n xs) (layer dst.step n ys) := by
  induction n with
  | zero => exact roots
  | succ _ ih => exact OrderedSimulation.forall₂_flatMap ih simulation.step

theorem batch_equal {src : OrderedSystem S} {dst : OrderedSystem T} {R : S → T → Prop}
    (simulation : OrderedSimulation src dst R) {xs ys} (roots : List.Forall₂ R xs ys)
    (read : S → Option A) (read' : T → Option A) (agrees : ∀ s t, R s t → read s = read' t) (n : Nat) :
    batch src.step read xs n = batch dst.step read' ys n := by
  unfold batch
  have rel := layer_related simulation roots n
  generalize layer src.step n xs = left at rel ⊢
  generalize layer dst.step n ys = right at rel ⊢
  induction rel with
  | nil => rfl
  | @cons a b _ _ h _ ih => simp only [List.filterMap_cons,agrees a b h,ih]

theorem prefix_equal {src : OrderedSystem S} {dst : OrderedSystem T} {R : S → T → Prop}
    (simulation : OrderedSimulation src dst R) {xs ys} (roots : List.Forall₂ R xs ys)
    (read : S → Option A) (read' : T → Option A) (agrees : ∀ s t, R s t → read s = read' t) (n : Nat) :
    prefixAnswers src.step read xs n = prefixAnswers dst.step read' ys n := by
  unfold prefixAnswers
  exact List.flatMap_congr fun k _ => batch_equal simulation roots read read' agrees k

end Mettapedia.GSLT.Control.FairOccurrenceEnumeration
