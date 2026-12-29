module

public import Mettapedia.GSLT.Compilation.FiniteServiceReplies
public import Mettapedia.GSLT.Control.EvaluationMust

/-! # Existential and universal first replies on a finite reachable graph

The state space may be infinite. Before the first recognizable reply, each
visited state must have a certified finite successor table. A closed finite
region then determines both the possible replies and whether every execution
returns. A cycle with an exit can contribute an answer and fail the latter
test. The graph summary observes reply membership and universal predicates.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ServiceReplyGraph
open InevitableObservation (Inevitable)
open DeterministicSegments (firstReply)
open FiniteServiceReplies (EveryReply)
open Mettapedia.Logic.Relation (saturate subset_saturate mem_saturateStep saturateStep_saturate_of_carrier saturate_subset_of_closed)
open Control.AuthoredEvaluation
variable {X A B : Type} [DecidableEq X] [DecidableEq A]

structure Summary (A : Type) where
  replies : Finset A
  total : Bool
  deriving DecidableEq

def Summary.accepts (s : Summary A) (p : A → Prop) : Prop := s.total = true ∧ ∀ a ∈ s.replies, p a

def edges (next : X → Option (List X)) (read : X → Option A) (x : X) : Finset X :=
  if (read x).isSome then ∅ else ((next x).getD []).toFinset

def covered (next : X → Option (List X)) (read : X → Option A) (region : Finset X) : Bool :=
  decide ((∀ x ∈ region, ((read x).isSome || (next x).isSome) = true) ∧
    ∀ x ∈ region, edges next read x ⊆ region)

def summarize (next : X → Option (List X)) (read : X → Option A) (n : Nat) (x : X) : Option (Summary A) :=
  let g := edges next read
  let region := saturate g n {x}
  if covered next read region then
    let start : region := ⟨x,subset_saturate _ _ (Finset.mem_singleton_self x)⟩
    let must := Must.inspectVerdict g (fun y => (read y).isSome) region start
    some ⟨region.biUnion (fun y => (read y).toList.toFinset),must == .yes⟩
  else none

omit [DecidableEq A] in
private theorem mem_edges {next : X → Option (List X)} {read : X → Option A} {step : X → X → Prop}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    {x : X} (ready : ((read x).isSome || (next x).isSome) = true) (y : X) :
    y ∈ edges next read x ↔ read x = none ∧ step x y := by
  cases r : read x with
  | some a => simp [edges,r]
  | none =>
    obtain ⟨ys,h⟩ := Option.isSome_iff_exists.mp (by simpa [r] using ready : (next x).isSome = true)
    simp [edges,r,h,tables _ _ h]

private theorem reachable_of_mem (g : X → Finset X) (x : X) (n : Nat) {y : X}
    (member : y ∈ saturate g n {x}) : Relation.ReflTransGen (fun u v => v ∈ g u) x y := by
  suffices ∀ seeds : Finset X, (∀ u ∈ seeds, Relation.ReflTransGen (fun u v => v ∈ g u) x u) →
      ∀ v ∈ saturate g n seeds, Relation.ReflTransGen (fun u v => v ∈ g u) x v from
    this {x} (by intro u h; obtain rfl := Finset.mem_singleton.mp h; exact .refl) y member
  clear member
  induction n with
  | zero => exact fun _ seed => seed
  | succ n ih =>
    intro seeds seed
    rw [saturate]
    split
    · exact seed
    · apply ih
      intro u h
      rcases mem_saturateStep.mp h with orig | ⟨z,hz,edge⟩
      · exact seed u orig
      · exact (seed z hz).tail edge

private theorem determined {g : X → Finset X} {step : X → X → Prop} {region : Finset X} {x : X}
    (initial : x ∈ region) (closed : ∀ z ∈ region, g z ⊆ region)
    (localSteps : ∀ z ∈ region, ∀ y, y ∈ g z ↔ step z y) (p : X → Prop) :
    Inevitable (fun u v => v ∈ g u) p x ↔ Inevitable step p x := by
  let related : X → X → Prop := fun u v => u = v ∧ u ∈ region
  have forth : ∀ u v, related u v → ∀ z, z ∈ g u → ∃ w, step v w ∧ related z w := by
    rintro u _ ⟨rfl,h⟩ z edge
    exact ⟨z,(localSteps u h z).mp edge,rfl,closed u h edge⟩
  have back : ∀ u v, related u v → ∀ w, step v w → ∃ z, z ∈ g u ∧ related z w := by
    rintro u _ ⟨rfl,h⟩ w legal
    have edge := (localSteps u h w).mpr legal
    exact ⟨w,edge,rfl,closed u h edge⟩
  exact ⟨fun h => Must.carry (rel := related) (fun _ _ r => r.1 ▸ id) forth back h x ⟨rfl,initial⟩,
    fun h => Must.carry (rel := fun v u => related u v) (fun _ _ r => r.1 ▸ id)
      (fun v u r => back u v r) (fun v u r => forth u v r) h x ⟨rfl,initial⟩⟩

omit [DecidableEq X] [DecidableEq A] in
theorem every_iff (step : X → X → Prop) (read : X → Option A) (x : X) (p : A → Prop) :
    EveryReply step read x p ↔
      Inevitable (fun u v => read u = none ∧ step u v) (fun u => (read u).isSome = true) x ∧
      ∀ a, firstReply step read x a → p a := by
  constructor
  · intro h
    constructor
    · induction h with
      | hit ok => obtain ⟨a,r,_⟩ := ok; exact .hit (by simp [r])
      | progress enabled _ ih => exact .progress enabled ih
    · rintro a ⟨z,path,r⟩
      have atZ : EveryReply step read z p := by
        clear r
        induction path with
        | refl => exact h
        | tail _ edge ih =>
          apply InevitableObservation.next ih
          obtain ⟨quiet,move⟩ := edge
          have silent := Option.isNone_iff_eq_none.mp quiet
          exact ⟨by simp [silent],silent,move⟩
      cases atZ with
      | hit sat => simpa [r] using sat
      | progress enabled _ =>
        obtain ⟨_,none_,_⟩ := enabled
        simp [r] at none_
  · rintro ⟨must,all⟩
    induction must with
    | @hit z seen =>
      obtain ⟨a,r⟩ := Option.isSome_iff_exists.mp seen
      exact .hit ⟨a,r,all a ⟨z,.refl,r⟩⟩
    | @progress z live _ ih =>
      apply Inevitable.progress live
      intro y edge
      exact ih y edge fun a ⟨last,path,r⟩ => all a
        ⟨last,.head ⟨by simp [edge.1],edge.2⟩ path,r⟩

omit [DecidableEq A] in
private theorem region_paths {next : X → Option (List X)} {step : X → X → Prop}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (n : Nat) (x : X)
    (safe : covered next read (saturate (edges next read) n {x}) = true) (y : X) :
    y ∈ saturate (edges next read) n {x} ↔ Relation.ReflTransGen (fun u v => (read u).isNone = true ∧ step u v) x y := by
  let g := edges next read
  let region := saturate g n {x}
  have initial : x ∈ region := subset_saturate _ _ (Finset.mem_singleton_self _)
  obtain ⟨ready,closed⟩ := of_decide_eq_true safe
  have edgesEq := fun u (h : u ∈ region) => mem_edges tables (ready u h)
  constructor
  · intro mem
    have path := reachable_of_mem g x n mem
    suffices y ∈ region ∧ Relation.ReflTransGen (fun u v => (read u).isNone = true ∧ step u v) x y from this.2
    clear mem
    induction path with
    | refl => exact ⟨initial,.refl⟩
    | tail _ edge ih =>
      obtain ⟨quiet,legal⟩ := (edgesEq _ ih.1 _).mp edge
      exact ⟨closed _ ih.1 edge,ih.2.tail ⟨by simp [quiet],legal⟩⟩
  · intro path
    induction path with
    | refl => exact initial
    | tail _ edge ih =>
      exact closed _ ih ((edgesEq _ ih _).mpr ⟨Option.isNone_iff_eq_none.mp edge.1,edge.2⟩)

theorem exact_summary {next : X → Option (List X)} {step : X → X → Prop}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (n : Nat) (x : X) {s : Summary A} (ok : summarize next read n x = some s) :
    (∀ a, a ∈ s.replies ↔ firstReply step read x a) ∧
    (∀ p : A → Prop, s.accepts p ↔ EveryReply step read x p) := by
  let g := edges next read
  let region := saturate g n {x}
  have initial : x ∈ region := subset_saturate _ _ (Finset.mem_singleton_self _)
  let start : region := ⟨x,initial⟩
  simp only [summarize,Must.inspectVerdict_eq] at ok
  split at ok
  next complete =>
    obtain ⟨ready,closed⟩ := of_decide_eq_true complete
    obtain rfl := Option.some.inj ok
    have edgesEq := fun u (h : u ∈ region) => mem_edges tables (ready u h)
    have regionEq (y : X) : y ∈ region ↔ Relation.ReflTransGen (fun u v => (read u).isNone = true ∧ step u v) x y :=
      region_paths tables read n x complete y
    have seen (a : A) : a ∈ region.biUnion (fun y => (read y).toList.toFinset) ↔ firstReply step read x a := by
      simp [firstReply,regionEq]
    refine ⟨seen,fun p => ?_⟩
    rw [every_iff]
    have cutClosed : ∀ y ∈ region, Must.cut g (fun z => (read z).isSome) y ⊆ region := by
      intro y member
      unfold Must.cut
      split
      · exact Finset.empty_subset _
      · exact closed _ member
    have det := determined (g := g) initial closed edgesEq (fun u => (read u).isSome = true)
    have must := (Must.inspect_exact g (fun z => (read z).isSome) region start cutClosed).trans det
    have yes : ((Must.inspect g (fun z => (read z).isSome) region start).verdict == .yes) = true ↔
        Must.inspect g (fun z => (read z).isSome) region start = .yes := by
      cases Must.inspect g (fun z => (read z).isSome) region start <;> simp [Must.Result.verdict]
    refine and_congr (yes.trans must) ?_
    change (∀ a ∈ region.biUnion (fun y => (read y).toList.toFinset), p a) ↔ _
    simp only [seen]
  next => contradiction

/-- A fixed provider admits some graph summary exactly when the pre-reply
reachable set is finite and it supplies a table at each of its silent states.
No termination hypothesis is used. -/
theorem coverage {next : X → Option (List X)} {step : X → X → Prop}
    (tables : ∀ x ys, next x = some ys → ∀ y, step x y ↔ y ∈ ys)
    (read : X → Option A) (x : X) :
    (∃ n s, summarize next read n x = some s) ↔
      ∃ bound : Finset X,
        (∀ y, y ∈ bound ↔ Relation.ReflTransGen (fun u v => (read u).isNone = true ∧ step u v) x y) ∧
        ∀ y ∈ bound, read y = none → (next y).isSome = true := by
  let g := edges next read
  constructor
  · rintro ⟨n,s,ok⟩
    simp only [summarize] at ok
    split at ok
    next safe =>
      refine ⟨saturate g n {x},region_paths tables read n x safe,?_⟩
      intro y mem quiet
      have ready := (of_decide_eq_true safe).1 y mem
      simpa [quiet] using ready
    next => contradiction
  · rintro ⟨bound,paths,tablesHere⟩
    have initial : {x} ⊆ bound := Finset.singleton_subset_iff.mpr ((paths x).mpr .refl)
    have ready (y : X) (h : y ∈ bound) : ((read y).isSome || (next y).isSome) = true := by
      cases r : read y with
      | some a => rfl
      | none => exact tablesHere y h r
    have closed : ∀ y ∈ bound, g y ⊆ bound := by
      intro y inside z edge
      obtain ⟨quiet,move⟩ := (mem_edges tables (ready y inside) z).mp edge
      exact (paths z).mpr (((paths y).mp inside).tail ⟨by simp [quiet],move⟩)
    let region := saturate g bound.card {x}
    have sub : region ⊆ bound := saturate_subset_of_closed closed _ _ initial
    have fixed := saturateStep_saturate_of_carrier g bound closed bound.card {x} initial (by omega)
    have safe : covered next read region = true := decide_eq_true <| And.intro
      (fun z hz => ready z (sub hz)) (fun z hz y edge => by
        change y ∈ saturate g bound.card {x}
        rw [← fixed]
        exact mem_saturateStep.mpr (.inr ⟨z,hz,edge⟩))
    refine ⟨bound.card,?_⟩
    simp only [summarize,show covered next read (saturate (edges next read) bound.card {x}) = true from safe,↓reduceIte]
    exact ⟨_,rfl⟩

end Mettapedia.GSLT.Compilation.ServiceReplyGraph
