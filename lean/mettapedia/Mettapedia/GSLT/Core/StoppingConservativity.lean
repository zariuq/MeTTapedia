module

public import Mettapedia.GSLT.Core.StopAtObservation

/-! # When making observed states terminal is conservative

Preserving every one-step move and preserving every reachable endpoint are
different requirements. For an identity-on-terms inclusion, the equivalent
local conditions differ exactly on self-loops at observed states.
-/


@[expose] public section

namespace Mettapedia.GSLT.StopAtObservation

open IndexedOperational Mettapedia.OSLF.Framework.GSLTTypeSynthesis

variable {S : GSLT} (goal : EquationPredicate S)

def eraseCut : OperationalTranslation (stopped goal) S where
  mapTerm := id
  mapEquiv e := e
  mapStep edge := edge.2

/-- If every goal state is already terminal, every original step survives
the cut. This gives the two actual translations witnessing the extension. -/
def terminalExtension (terminal : ∀ x, goal x → S.IsNormalForm x) : DefinitionalExtension S (stopped goal) where
  inclusion :=
    { mapTerm := id
      mapEquiv := fun e => e
      mapStep := fun {x y} edge => ⟨fun hit => terminal x hit ⟨y,edge⟩,edge⟩ }
  expansion := OperationalRealization.ofTranslation (eraseCut goal)
  expand_inclusion _ := rfl
  unfold_equiv x := S.equations.iseqv.refl x

theorem identity_extension_iff (S : GSLT) (goal : EquationPredicate S) :
    (∃ e : DefinitionalExtension S (stopped goal), ∀ x, e.inclusion.mapTerm x = x) ↔
      ∀ x, goal x → S.IsNormalForm x := by
  constructor
  · rintro ⟨e,identical⟩ x hit ⟨y,edge⟩
    have surviving := e.inclusion.mapStep edge
    have absent : ¬ goal (e.inclusion.mapTerm x) := surviving.1
    exact absent ((identical x).symm ▸ hit)
  · exact fun terminal => ⟨terminalExtension goal terminal,fun _ => rfl⟩

/-- Finite unlabelled endpoint reachability has a weaker exact condition:
an original edge out of a hit may return to that very same state. -/
theorem all_endpoints_iff :
    (∀ x y, (stopped goal).MultiStep x y ↔ S.MultiStep x y) ↔
      ∀ x y, goal x → S.Step x y → x = y := by
  constructor
  · intro all x y hit move
    exact path_from_hit goal hit ((all x y).mpr (.step move (.refl _)))
  · intro onlySelf x y
    constructor
    · exact (OperationalRealization.ofTranslation (eraseCut goal)).mapMultiStep
    · intro path
      refine @GSLT.MultiStep.rec S (fun s t _ => (stopped goal).MultiStep s t)
        (fun s => @GSLT.MultiStep.refl (stopped goal) s) ?_ x y path
      intro s t finish move _ ih
      by_cases hit : goal s
      · exact (onlySelf s t hit move).symm ▸ ih
      · exact @GSLT.MultiStep.step (stopped goal) s t finish ⟨hit,move⟩ ih

private def tickGoal : EquationPredicate GSLT.tickSystem := ⟨fun _ => True,fun {_ _} _ => Iff.rfl⟩

/-- Counting zero or more moves cannot detect the loss of the only loop,
whereas step-preserving inclusion detects it. -/
example :
    (∀ x y, (stopped tickGoal).MultiStep x y ↔ GSLT.tickSystem.MultiStep x y) ∧
      ¬∃ e : DefinitionalExtension GSLT.tickSystem (stopped tickGoal), ∀ x, e.inclusion.mapTerm x = x := by
  refine ⟨(all_endpoints_iff tickGoal).mpr (fun x y _ _ => @Subsingleton.elim Unit inferInstance x y), ?_⟩
  intro ext
  have terminal := (identity_extension_iff _ tickGoal).mp ext () trivial
  exact terminal ⟨(),trivial⟩

end Mettapedia.GSLT.StopAtObservation
