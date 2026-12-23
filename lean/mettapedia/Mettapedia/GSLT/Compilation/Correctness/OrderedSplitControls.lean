module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitOpen

/-!
# Capture and a refusal despite successful individual replays

An arbitrary ambient variable remains outside the lambda at its
shifted index, alongside the local zero. Inserting a Step into that
same slot is well scoped and admits both receiving proof trees. The
first produces a Pair where the second expects a Mid, so the two
commitments cannot form the required path.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native (Mark)
open Substitution (liftBVars liftBVars_zero)
open Batch.Phase (direct front back)

open ContextSubstitution (Assignment)
open Structural (Event)

def ambient {m : Nat} (i : Fin m) : InputsAt m :=
  ⟨⟨fun _ => .bvar i.val,fun _ _ => by simp [Pattern.isWellScopedAt,i.isLt]⟩,rfl,rfl⟩

theorem capture_safe {m : Nat} (i : Fin m) :
    data (ambient i) = .apply "Pair" [.bvar 0,.bvar (i.val+1)] ∧
    (single .early (applyEarly (data (ambient i)))).start =
      .apply "Pair" [.apply "Pair" [.bvar 0,.bvar (i.val+1)],
        .apply "Pair" [.bvar 0,.bvar (i.val+1)]] := by
  have eq : data (ambient i) = .apply "Pair" [.bvar 0,.bvar (i.val+1)] := by
    simp [data,ambient,fill,liftBVars]
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem ambient_path {m : Nat} (i : Fin m) :
    Schedule.Related .rows chosen earlier later (wrapped.specialize (ambient i).val.val) ∧
    ∀ d ∈ chosen.phases,
      Event.program later (d.send (wrapped.specialize (ambient i).val.val)).event := issued (ambient i)

theorem each_apart (l : Leg) (used : l ≠ .late) :
    (apart l).valid (env l) entry.language := by
  cases l with
  | source => exact quick_sent.sound.1
  | early => exact quick_sent.sound.2 _ List.mem_cons_self
  | late => contradiction

theorem each_branch (l : Leg) (u : Pattern) :
    (branch l u).valid (env l) entry.language := by
  have leaf : (single l u).valid (env l) entry.language :=
    (Native.read_iff .rows _ _ _).mp
      ⟨_,Native.read_flatten (single_panels l u),fun _ h => nomatch h⟩
  refine (Native.read_iff .rows _ _ _).mp ⟨_,read_branch l u,?_⟩
  intro c mem
  cases l with
  | source =>
    change c ∈ [single .source u,apart .source] at mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact leaf
    · rw [List.mem_singleton.mp m]
      exact each_apart .source (by decide)
  | early =>
    change c ∈ [single .early u,apart .early] at mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact leaf
    · rw [List.mem_singleton.mp m]
      exact each_apart .early (by decide)
  | late =>
    rw [List.mem_singleton.mp (show c ∈ [single .late u] from mem)]
    exact leaf

theorem each_box (l : Leg) (u : Pattern) :
    (box l u).valid (env l) entry.language := by
  refine (Native.read_iff .rows _ _ _).mp ⟨_,Native.read_flatten (box_panels l u),?_⟩
  intro c mem
  rw [List.mem_singleton.mp (show c ∈ [branch l u] from mem)]
  exact each_branch l u

theorem independent (σ : Assignment) :
    (wrapped.specialize σ).valid Batch.source entry.language ∧
    ∀ c ∈ chosen.steps (wrapped.specialize σ), c.valid Batch.target entry.language := by
  rw [exact_steps,(assigned σ).2]
  refine ⟨each_box .source _,?_⟩
  intro c mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact each_box .early _
  · rw [List.mem_singleton.mp m]
    exact each_box .late _

def collision : Context 1 0 :=
  ⟨fun _ => .apply "Step" [Batch.b],fun _ _ => rfl⟩

theorem refused :
    let a := wrapped.specialize collision.val
    a.valid Batch.source entry.language ∧
    (∀ c ∈ chosen.steps a, c.valid Batch.target entry.language) ∧
    ¬ Schedule.accepts .rows chosen Batch.source entry.language Batch.target entry.language a := by
  obtain ⟨input,both⟩ := independent collision.val
  refine ⟨input,both,?_⟩
  rw [exact_domain,Stable]
  decide +kernel

#print axioms capture_safe
#print axioms ambient_path
#print axioms independent
#print axioms refused

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob
