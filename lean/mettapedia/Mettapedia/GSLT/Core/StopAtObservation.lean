module

public import Mettapedia.GSLT.Core.GSLTConstructions
public import Mettapedia.GSLT.Core.DefinitionalExtension

/-! # Stopping when an observation holds

Cutting outgoing edges at observed states preserves existential reachability
of that very observation. Other observations can distinguish the cut.
-/


@[expose] public section

namespace Mettapedia.GSLT.StopAtObservation

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

variable {S : GSLT} (goal : EquationPredicate S)

def filter : S.StepFilter where
  keep x y := ¬ goal x ∧ S.Step x y
  keep_sound h := h.2
  resp_left eq h := by
    obtain ⟨y, moved, same⟩ := S.rewrites_resp_left eq h.2
    exact ⟨y, ⟨fun now => h.1 ((goal.2 eq).mpr now), moved⟩, same⟩
  resp_right h eq := ⟨h.1, S.rewrites_resp_right h.2 eq⟩

abbrev stopped := S.restrict (filter goal)

theorem target_reachable_iff (start : S.Term) :
    (∃ last, (stopped goal).MultiStep start last ∧ goal last) ↔ semanticReach S goal start := by
  constructor
  · rintro ⟨last, path, hit⟩
    refine ⟨last, ?_, hit⟩
    exact @GSLT.MultiStep.rec (stopped goal) (fun x y _ => S.MultiStep x y)
      (fun x => @GSLT.MultiStep.refl S x) (fun {_ _ _} edge _ ih => @GSLT.MultiStep.step S _ _ _ edge.2 ih) start last path
  · rintro ⟨last, path, hit⟩
    induction path with
    | refl => exact ⟨_, .refl _, hit⟩
    | @step x y _ edge _ ih =>
      by_cases atGoal : goal x
      · exact ⟨x, .refl _, atGoal⟩
      · obtain ⟨final, path, found⟩ := ih hit
        exact ⟨final, .step ⟨atGoal, edge⟩ path, found⟩

theorem path_from_hit {x y : S.Term} (hit : goal x) (path : (stopped goal).MultiStep x y) :
    x = y := by
  exact @GSLT.MultiStep.rec (stopped goal) (fun a b _ => goal a → a = b)
    (fun _ _ => rfl) (fun {_ _ _} edge _ _ h => (edge.1 h).elim) x y path hit

/-- A distinct old endpoint reachable after success rules out a
definitional extension with the identity inclusion on the old terms. -/
theorem no_identity_extension {x y : S.Term} (hit : goal x) (different : x ≠ y)
    (continues : S.MultiStep x y) :
    ¬ ∃ e : DefinitionalExtension S (stopped goal), ∀ t, e.inclusion.mapTerm t = t := by
  rintro ⟨extension, identical⟩
  have path := (extension.inclusion_multiStep_iff x y).mpr continues
  rw [identical, identical] at path
  exact different (path_from_hit goal hit path)

private abbrev clock := GSLT.tickSystem.spendLift GSLT.tickSpend

private noncomputable def atTwo : EquationPredicate clock :=
  ⟨fun x => x.2 = 2, fun {x y} eq => by change x.2 = 2 ↔ y.2 = 2; rw [eq.2]⟩

/-- The same clock has a later observable value four. Starting at two
already settles the first query, and making two absorbing loses four. -/
example : clock.Step ((),2) ((),4) ∧ ¬ (stopped atTwo).MultiStep ((),2) ((),4) := by
  refine ⟨⟨2, rfl, rfl⟩, ?_⟩
  intro path
  have same := path_from_hit atTwo (x := ((),2)) rfl path
  have impossible : (2 : Nat) = 4 := congrArg Prod.snd same
  contradiction

end Mettapedia.GSLT.StopAtObservation
