module

public import Mettapedia.GSLT.Compilation.Reachability.Coherent
public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceLimits

/-!
# Coverage from the completed pass

Completion supplies the closure premise for a coherent canonical
reading. It is enough to admit the subject and check each visited
row. The result also relates the number of distinct targets to the
graded modality in the original language.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Relation

namespace CoherentSearch

variable {env : RelationEnv} {L : LanguageDef.Source} {fuel visits : ℕ}
    (F : CanonicalForms env L fuel) {s t : Pattern} {runnable : Bool}

theorem target_of_full (complete : (read F s).complete = true)
    (step : (referenceStructure env L F.reading).step s .any t) : F.domain t = true := by
  unfold read at complete
  split at complete
  · cases complete
  · next xs listed =>
    obtain ⟨u,mem,eq⟩ := (ownSuccessors F).complete listed t step
    exact F.canonical.invariant (List.all_eq_true.mp (show xs.all F.domain = true from complete) u mem) eq

/-- All the source states reachable through a term's own steps
are admitted and represented in the finished queue. -/
theorem covered (start : F.domain s = true)
    (done : status (evaluate F visits s) runnable = .complete) :
    ∀ x, Reached env L F.reading s x → F.domain x = true ∧ F.canon x ∈ (evaluate F visits s).found := by
  have full := (complete_iff _ _).mp done
  have exactAt := (Search.initial.run (start := F.canon s) (valid F) visits).reached full
  intro x path
  induction path with
  | refl => exact ⟨start,(exactAt _).mpr .refl⟩
  | @tail a b _ hop ih =>
    obtain ⟨label,own,hs,ht,r,c,w,placed,hr,fire,hc,after,_⟩ := hop
    have basic : (referenceStructure env L F.reading).step a .any b :=
      ⟨hs,ht,r,c,w,(placed_iff rfl).mpr ((placed_iff own).mp placed),hr,fire,hc,after,rfl⟩
    have sat := referenceStructure_saturated env L F.reading
    have represented := sat.stepSource (F.canonical.indistinct ih.1) basic
    have target := target_of_full F (Search.covered full ih.2) represented
    exact ⟨target,(exactAt _).mpr (((exactAt _).mp ih.2).tail
      ⟨sat.stepTarget (F.canonical.indistinct target) represented,
        F.canonical.admitted_canon target,F.canonical.idempotent target⟩)⟩

theorem form_iff (start : F.domain s = true)
    (done : status (evaluate F visits s) runnable = .complete) (goal : F.domain t = true) :
    F.canon t ∈ (evaluate F visits s).forms ↔
      (referenceStructure env L F.reading).sat Env.closed (normalForm t) s :=
  decides F (fun x path => (covered F start done x path).1) done goal

theorem atLeast_iff (start : F.domain s = true)
    (done : status (evaluate F visits s) runnable = .complete) (count : ℕ) :
    (referenceStructure env L F.reading).sat Env.closed (.atLeast count .forward .any .top) s ↔
      count ≤ (read F (F.canon s)).targets.dedup.length := by
  have all := covered F start done
  have full := Search.covered ((complete_iff _ _).mp done) (all s .refl).2
  have v := valid F (F.canon s)
  let xs := (read F (F.canon s)).targets.dedup
  rw [behaviour F (fun x h => (all x h).1) _ rfl]
  constructor
  · rintro ⟨ys,len,diff,each⟩
    have unique : ys.Nodup := diff
    rw [← len]
    exact unique.length_le_of_subset fun {y} h =>
      List.mem_dedup.mpr (v.covers full y (each y h).1)
  · intro many
    have unique : xs.Nodup := List.nodup_dedup _
    refine ⟨xs.take count,?_,unique.sublist (List.take_sublist _ _),?_⟩
    · rw [List.length_take]
      exact Nat.min_eq_left many
    · intro y h
      exact ⟨v.sound y (List.mem_dedup.mp (List.take_subset count xs h)),trivial⟩

end CoherentSearch
end Mettapedia.GSLT.Compilation.Reachability
