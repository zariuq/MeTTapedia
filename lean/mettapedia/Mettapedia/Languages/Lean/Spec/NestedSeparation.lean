module

public import Mettapedia.Languages.Lean.Spec.NestedAdmission
public import Mettapedia.Languages.Lean.Spec.NestedPhantom
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# A concrete separation of the two formation rules

The fieldless container is itself admitted from the empty environment.
Its good specialization needs a new, fresh type as its argument. The
staged rule accepts that argument. The base-environment requirement of
the original rule makes it impossible there, independently of the
constructor judgment chosen for the second stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Block

namespace Phantom

def baseRules := Nested.equations (fun _ => False) family

theorem built : TypedEnvExt true .strictNeverZero {}
    (Env.empty, fun _ => False) (base,baseRules) := by
  rw [base,published_eq]
  exact .step (.refl _) (Check.checkDecl_sound (eqL := []) (arithL := []) (eqs := fun _ => False)
    (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) (Check.verdict_ok_iff.mp installed) rfl)

theorem separation :
    ∃ p, Checked true .strictNeverZero base baseRules fuel (source target) p ∧
      (∀ old next, ¬ WF (typedJ true .strictNeverZero base baseRules .safe)
        old next (restore p)) ∧
      EnvClosed (published base (restore p)) (Nested.equations baseRules (restore p)) ∧
      SafeClosed (published base (restore p)) (Nested.equations baseRules (restore p)) := by
  obtain ⟨p,hp⟩ := good
  have checked := check_sound (eqs := baseRules) (fun _ h => Or.inr h) hp
  refine ⟨p,checked,?_,checked.closed built.envClosed_of_empty,
    checked.safe built.safeClosed_of_empty⟩
  have saved : (trial target).map (fun q => (restore q).types[1]?.bind InductiveType.container) =
      .ok (some ⟨`P,[],[target]⟩) := by rfl
  have made : trial target = .ok p := (check_iff.mp hp).1
  rw [made] at saved
  obtain ⟨t,slot,copy⟩ := Option.bind_eq_some_iff.mp (Except.ok.inj saved)
  intro old next
  exact fresh_argument built (List.mem_of_getElem? slot) copy
    (n := `T) (us := []) (xs := []) (List.mem_cons_self ..) rfl

/-- Exhaustion during expansion and exhaustion during replay are both
observed for a source which succeeds with more fuel. -/
theorem more_fuel :
    check base equations [family] (source target) 0 = .error .exhausted ∧
    ∃ p, checkExpansion base equations [family] p 0 = .out ∧
      ∀ g ≥ fuel, check base equations [family] (source target) g = .ok (.ok p) := by
  refine ⟨by rfl,?_⟩
  obtain ⟨p,hp⟩ := good
  refine ⟨p,?_,fun _ le => check_ok_mono le hp⟩
  have unfinished : (trial target).map (fun q => checkExpansion base equations [family] q 0) =
      .ok .out := by rfl
  have made : trial target = .ok p := (check_iff.mp hp).1
  rw [made] at unfinished
  exact Except.ok.inj unfinished

/-- No fuel bound yields success for the malformed specialization. -/
theorem malformed_never (g : Nat) (p : Expansion) :
    check base equations [family] (source malformed) g ≠ .ok (.ok p) :=
  no_admission bad g p

end Phantom

#print axioms Phantom.separation
#print axioms Phantom.more_fuel
#print axioms Phantom.malformed_never

end Mettapedia.Languages.Lean.Spec.Nested
