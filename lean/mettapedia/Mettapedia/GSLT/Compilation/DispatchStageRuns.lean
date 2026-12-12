module

public import Mettapedia.GSLT.Compilation.DispatchStageRefinement
public import Mettapedia.GSLT.Control.EvaluationMust

/-! # Arbitrary guest runs through the generated dispatch program

One static qualification establishes the result for every original store
in the guest alphabet. Divergence within a service is retained. The final
store is part of every publication observation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStageMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Control.AuthoredEvaluation (Machine SourceStep)
open InevitableObservation (Inevitable)
open EvaluationMachineLowering.RootExecution (Ground)
open DispatchSourceResolution (Result Source Resolves MustResolve)
variable {p : String} {s : Source} {arms : List String} {m : Machine} (q : Qualified p s arms m)
include q

theorem preserves_path {x y : State} (initial : Invariant (alphabet s.language) arms x)
    (path : Relation.ReflTransGen (Move s arms) x y) : Invariant (alphabet s.language) arms y := by
  induction path with
  | refl => exact initial
  | tail _ one ih => exact preserves q ih one

theorem reached {x : State} (initial : Invariant (alphabet s.language) arms x) (endpoint : Pattern) :
    Relation.ReflTransGen (SourceStep s.env m.language m.spec) (wire p x) endpoint ↔
      ∃ y, Relation.ReflTransGen (Move s arms) x y ∧ Invariant (alphabet s.language) arms y ∧ endpoint = wire p y := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨x,.refl,initial,rfl⟩
    | tail _ edge ih =>
      obtain ⟨y,path,live,rfl⟩ := ih
      obtain ⟨z,step,rfl⟩ := (step_exact q y live _).mp edge
      exact ⟨z,path.tail step,preserves q live step,rfl⟩
  · rintro ⟨y,path,live,rfl⟩
    clear live
    suffices Invariant (alphabet s.language) arms y ∧
        Relation.ReflTransGen (SourceStep s.env m.language m.spec) (wire p x) (wire p y) from this.2
    induction path with
    | refl => exact ⟨initial,.refl⟩
    | tail _ one ih => exact ⟨preserves q ih.1 one,ih.2.tail ((step_exact q _ ih.1 _).mpr ⟨_,one,rfl⟩)⟩

def published (stem : String) (accept : Result → Prop) (t : Pattern) := ∃ r, t = wire stem (.done_ r) ∧ accept r

omit q in
private theorem published_iff (stem : String) (accept : Result → Prop) (x : State) :
    published stem accept (wire stem x) ↔ publication accept x := by
  simp only [published,(wire_injective stem).eq_iff]
  cases x with
  | scan | guard_ | trial => simp [publication]
  | done_ r =>
    constructor
    · rintro ⟨z,h,good⟩; exact State.done_.inj h ▸ good
    · exact fun h => ⟨r,rfl,h⟩

theorem universal {x : State} (initial : Invariant (alphabet s.language) arms x) (accept : Result → Prop) :
    Inevitable (SourceStep s.env m.language m.spec) (published p accept) (wire p x) ↔
      Inevitable (Move s arms) (publication accept) x := by
  let link : State → Pattern → Prop := fun node t => Invariant (alphabet s.language) arms node ∧ t = wire p node
  have fwd : ∀ a b, link a b → ∀ u, Move s arms a u → ∃ v, SourceStep s.env m.language m.spec b v ∧ link u v := by
    rintro a _ ⟨live,rfl⟩ u step
    exact ⟨_,(step_exact q a live _).mpr ⟨u,step,rfl⟩,preserves q live step,rfl⟩
  have back : ∀ a b, link a b → ∀ v, SourceStep s.env m.language m.spec b v → ∃ u, Move s arms a u ∧ link u v := by
    rintro a _ ⟨live,rfl⟩ v step
    obtain ⟨u,one,rfl⟩ := (step_exact q a live _).mp step
    exact ⟨u,one,preserves q live one,rfl⟩
  constructor
  · intro win
    exact Control.AuthoredEvaluation.Must.carry (rel := fun t node => link node t)
      (by rintro _ a ⟨_,rfl⟩; exact (published_iff p accept a).mp)
      (fun b a r => back a b r) (fun b a r => fwd a b r) win _ ⟨initial,rfl⟩
  · intro win
    exact Control.AuthoredEvaluation.Must.carry (rel := link)
      (by rintro a _ ⟨_,rfl⟩; exact (published_iff p accept a).mpr) fwd back win _ ⟨initial,rfl⟩

theorem source_reach (w : Pattern) (pure_ : Ground (alphabet s.language) w) (r : Result) :
    Relation.ReflTransGen (SourceStep s.env m.language m.spec) (wire p (.scan 0 w)) (wire p (.done_ r)) ↔
      Resolves s arms w r := by
  have start : Invariant (alphabet s.language) arms (.scan 0 w) := ⟨Nat.zero_le _,pure_⟩
  rw [← reach_iff s arms arms 0 w r (by simp) (Nat.zero_le _)]
  constructor
  · intro path
    obtain ⟨_,used,_,same⟩ := (reached q start _).mp path
    exact wire_injective p same ▸ used
  · intro path
    exact (reached q start _).mpr ⟨_,path,preserves_path q start path,rfl⟩

theorem source_must (w : Pattern) (pure_ : Ground (alphabet s.language) w) (accept : Result → Prop) :
    Inevitable (SourceStep s.env m.language m.spec) (published p accept) (wire p (.scan 0 w)) ↔
      MustResolve s arms w accept :=
  (universal q (x := .scan 0 w) ⟨Nat.zero_le _,pure_⟩ accept).trans
    (must_iff s arms arms 0 w accept (by simp) (Nat.zero_le _))
end Mettapedia.GSLT.Compilation.DispatchStageMachine
