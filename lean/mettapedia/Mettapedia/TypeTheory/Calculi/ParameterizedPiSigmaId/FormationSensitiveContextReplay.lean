module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralTypingReplayContextSupport
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaboration

/-! # Reusing accepted submissions in another telescope

The variable occurrences of a checked term specify which ambient lookups
must agree. The candidate telescope still undergoes its own formation check.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.FormationSensitiveElaboration

open StructuralTypingReplay
variable {Head : Type} {n : Nat} (R : Rules Head) [DecidableEq Head]
  [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
  [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]
variable (decoder : StructuralConversionCode.RootDecoder R.computation)

abbrev replayConversion {k : Nat} (code : ConversionCode Head decoder.Code k) (left right : Tm Head k) : Bool :=
  code.check R.headEq decoder.decode left right

def Submission.requiredSlots (subject type : Tm Head n) (submission : Submission Head decoder.Code n) :
    List (Fin n) :=
  StructuralTypingReplay.requiredSlots R (replayConversion R decoder) subject type submission.term

/-- All conclusions of the original full Boolean checker are retained,
including rejection of a telescope with the wrong formation certificate. -/
theorem replay_from_reference {reference : Ctx Head n} (subject type : Tm Head n)
    (submission : Submission Head decoder.Code n) (accepted : replay R decoder reference subject type submission = true)
    (target : Ctx Head n) :
    replay R decoder target subject type submission =
      (checkContext R (replayConversion R decoder) target submission.context &&
        (submission.requiredSlots R decoder subject type).all
          (fun i => decide (target.lookup i = reference.lookup i))) := by
  change (checkContext R (replayConversion R decoder) reference submission.context &&
    StructuralTypingReplay.check R (replayConversion R decoder) reference subject type submission.term) = true at accepted
  exact congrArg (fun verdict => checkContext R (replayConversion R decoder) target submission.context && verdict)
    (check_eq_requiredSlots R (replayConversion R decoder) subject type submission.term
      (Bool.and_eq_true_iff.mp accepted).2 target)

/-- Every raw declaration can be recovered from its lookup by opening the
weakening. The opening argument disappears on every term in its image. -/
theorem _root_.Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Ctx.eq_of_lookup
    {H : Type} : ∀ {k} (a b : Ctx H k), (∀ i, a.lookup i = b.lookup i) → a = b
  | _, .nil, .nil, _ => rfl
  | _, .snoc prefixA A, .snoc prefixB B, same => by
    have last : A = B := by
      simpa only [Ctx.lookup_snoc_zero, inst0_rename_wk] using congrArg (inst0 A) (same 0)
    have prior := Ctx.eq_of_lookup prefixA prefixB fun i => by
      simpa only [Ctx.lookup_snoc_succ, inst0_rename_wk] using congrArg (inst0 A) (same i.succ)
    rw [prior, last]

/-- When every slot is observed, exact reuse of a fully checked submission
reduces to equality with the reference telescope. -/
theorem replay_eq_reference_of_all_slots {reference : Ctx Head n} (subject type : Tm Head n)
    (submission : Submission Head decoder.Code n) (accepted : replay R decoder reference subject type submission = true)
    (all : ∀ i, i ∈ submission.requiredSlots R decoder subject type) (target : Ctx Head n) :
    replay R decoder target subject type submission = decide (target = reference) := by
  by_cases same : target = reference
  · subst target
    simpa only [decide_true] using accepted
  · have missed : (submission.requiredSlots R decoder subject type).all
        (fun i => decide (target.lookup i = reference.lookup i)) = false := by
      apply Bool.eq_false_iff.mpr
      intro covered
      apply same
      exact Ctx.eq_of_lookup _ _ fun i => of_decide_eq_true (List.all_eq_true.mp covered i (all i))
    rw [replay_from_reference R decoder subject type submission accepted, missed, Bool.and_false]
    exact (decide_eq_false same).symm

#print axioms replay_from_reference
#print axioms replay_eq_reference_of_all_slots
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.FormationSensitiveElaboration
