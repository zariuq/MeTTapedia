module

public import Mettapedia.GSLT.Dynamics.ObservableSearch

/-!
# Replacing one scheduler by another on the same search

Test every report prefix by the finite bags that can be delivered.
The full replacement criterion is already forced by the fixed pair
of strategies acting on a producer with two roots. If both strategies
serve all multiplicities the requirement disappears.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.SearchStrategySubstitution

open Mettapedia.GSLT.Core InferenceControl SearchMultiplicity
open BranchingTemporal (BranchingSystem Scheduler)
open ObservableSearch
open Mettapedia.Logic.Metaphysics.Ultrainfinite.JointObservation (Tape reliableOn)

variable {X N M Y Z : Type*}

/-- No hypothesis about the projection is needed when both runs
already agree on every positive test of the actual answers. -/
theorem mapped {p q : ℕ → Multiset X} (same : observations p = observations q) (f : X → Y) :
    answersAt f p = answersAt f q := by
  have move {a b : ℕ → Multiset X} (h : observations a ⊆ observations b) :
      answersAt f a ⊆ answersAt f b := by
    rintro want ⟨n,ok⟩
    obtain ⟨k,le⟩ := h (show a n ∈ observations a from ⟨n,le_rfl⟩)
    exact ⟨k,ok.trans (Multiset.map_le_map le)⟩
  exact Set.Subset.antisymm (move same.le) (move same.ge)

theorem complete_pair (system : BranchingSystem N X) (roots : List N)
    (left : Controller N X M) (right : Controller N X Z)
    (first : clears system left roots) (second : clears system right roots)
    (f : X → Y) :
    answersAt f (issued system left roots) = answersAt f (issued system right roots) :=
  mapped ((output_exact _ _ _ first).trans (output_exact _ _ _ second).symm) _

/-- Only transformations preserving the advertised input observations
are candidates. This does not require arbitrary strategies to agree. -/
def replaceable (m : X → Tape) (f : X → Y) :=
  ∀ (N M L : Type) (system : BranchingSystem N X) (roots : List N)
      (left : Controller N X M) (right : Controller N X L),
    (∀ d, answersAt (readAt m d) (issued system left roots) =
      answersAt (readAt m d) (issued system right roots)) →
    answersAt f (issued system left roots) = answersAt f (issued system right roots)

theorem growing (system : BranchingSystem N X) (c : Controller N X M) (roots : List N) :
    Monotone (issued system c roots) := by
  intro m n le
  rw [(balance ..).2,(balance ..).2]
  exact bind_mono (served_mono _ _ _ le) _

theorem sufficient {m : X → Tape} {f : X → Y} (ok : preserves m f) :
    replaceable m f :=
  fun _ _ _ _ _ _ _ => ok _ _ (growing ..) (growing ..)

section TwoRoots

variable (x : X) (a : ℕ → X)

/-- One pending answer beside an endless source. The controller does
not inspect either value. -/
def source : BranchingSystem (Option ℕ) X where
  emit
    | none => some x
    | some n => some (a n)
  successors
    | none => []
    | some n => [some (n+1)]

def pair : List (Option ℕ) := [none,some 0]

abbrev queue : Controller (Option ℕ) X Unit := Controller.fixed Scheduler.breadthFirst
abbrev rear : Controller (Option ℕ) X Unit := Controller.fixed Scheduler.reverseBreadthFirst

theorem queue_front (n : ℕ) :
    (cut (source x a) queue pair (n+1)).search.frontier = [some n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BranchingTemporal.tick (source x a) Scheduler.breadthFirst
      (cut (source x a) queue pair (n+1)).search).frontier = _
    rw [BranchingTemporal.tick,ih]
    rfl

theorem rear_front (n : ℕ) :
    (cut (source x a) rear pair n).search.frontier = [none,some n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BranchingTemporal.tick (source x a) Scheduler.reverseBreadthFirst
      (cut (source x a) rear pair n).search).frontier = _
    rw [BranchingTemporal.tick,ih]
    rfl

theorem output (policy : Controller (Option ℕ) X Unit) (seq : ℕ → X)
    (chosen : ∀ n, (Snapshot.selected policy (cut (source x a) policy pair n)).bind
      (source x a).emit = some (seq n)) :
    issued (source x a) policy pair = batch seq := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [(balance ..).2,served,Multiset.add_bind,← (balance ..).2,ih,batch,add_comm]
    specialize chosen n
    cases e : Snapshot.selected policy (cut (source x a) policy pair n) with
    | none => rw [e] at chosen; contradiction
    | some c =>
      rw [e,Option.bind_some] at chosen
      rw [BranchingTemporal.optionBag,Multiset.singleton_bind,answers,chosen]
      rfl

theorem queue_output :
    issued (source x a) queue pair = batch (before x a) := by
  apply output
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    change ((cut (source x a) queue pair (n+1)).search.frontier.head?).bind
      (source x a).emit = _
    rw [queue_front]
    rfl

theorem rear_output : issued (source x a) rear pair = batch a := by
  apply output
  intro n
  change ((cut (source x a) rear pair n).search.frontier.reverse.head?).bind
    (source x a).emit = _
  rw [rear_front]
  rfl

theorem test (f : X → Y) :
    answersAt f (issued (source x a) queue pair) =
      answersAt f (issued (source x a) rear pair) ↔
      ∀ i, ∃ j ≥ i, f (a j) = f x := by
  rw [queue_output,rear_output,insertion_iff]

end TwoRoots

variable {m : X → Tape} {f : X → Y}

theorem criterion : replaceable m f ↔ preserves m f := by
  refine ⟨?_,sufficient⟩
  intro replace
  apply one_insertion.mp
  intro x a
  have special := replace _ _ _ (source x a) pair queue rear
  simpa only [queue_output,rear_output] using special

theorem pairing :
    replaceable m f ↔
      ∀ g : X → Bool, reliableOn m g → reliableOn m (fun x => (f x,g x)) :=
  criterion.trans pairing_iff

namespace Controls

open ObservableSearch.Pulses
open Mettapedia.Logic.Metaphysics.Ultrainfinite.JointObservation (silent accepts)

abbrev stream := source silent delayed

theorem finite (d : ℕ) :
    answersAt (readAt id d) (issued stream queue pair) =
    answersAt (readAt id d) (issued stream rear pair) := by
  rw [stream,queue_output,rear_output]
  exact same_input d

theorem separated :
    answersAt (accepts false) (issued stream queue pair) ≠
    answersAt (accepts false) (issued stream rear pair) := by
  rw [stream,queue_output,rear_output]
  exact exposed

theorem first_changes :
    (issued stream queue pair 1).map (fun x => x 1) ≠
    (issued stream rear pair 1).map (fun x => x 1) := by
  rw [stream,queue_output,rear_output]
  exact first_cut

end Controls

end Mettapedia.GSLT.Dynamics.SearchStrategySubstitution
