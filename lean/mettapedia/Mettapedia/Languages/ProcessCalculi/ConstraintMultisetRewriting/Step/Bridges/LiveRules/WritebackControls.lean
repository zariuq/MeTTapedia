module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Bridges.LiveRules.Writeback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.RuleOccurrences.Counting

/-!
# Writeback with two identities, and exhaustion of the identity supply

The named ground link runs with the finite rule-identity type `Bool`.
One identity initially holds the rule and the other receives it. Holding both
identities makes the same writeback profile stuck although the base rule is
admitted. The condition concerns rule identities, not a global infinity law.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.LiveRules.WritebackControls

open RuleSyntax RuleSyntax.RuleOccurrences
open OneFrame (Terms frames ext)
open Derived (link)

abbrev X := frames (Closed.action Nat)
abbrev E := ext (Closed.action Nat)
abbrev program : Program (Terms Nat) := {link 1 2}
def zones (_ : Rule (Terms Nat)) : Unit := ()
def code (_ : Bool) : Rule (Terms Nat) := link 1 2

theorem offers : Offers program ({false} : Finset Bool) code := by
  intro rule
  constructor
  · intro member
    exact ⟨false, Finset.mem_singleton_self _, (Program.mem_singleton.mp member).symm⟩
  · rintro ⟨_, _, same⟩
    exact Program.mem_singleton.mpr same.symm

/-- The one site of the link in the program. -/
abbrev linkSite : program.Occurrences (link 1 2) := ⟨PUnit.unit, rfl⟩

def initial := WritingBack.consuming zones Closed.token ({false} : Finset Bool) code

theorem represented : Writeback.Represents zones program Closed.token initial :=
  ⟨{false}, code, offers, ⟨true, by decide⟩, rfl⟩

theorem finite_identity_execution :
    ∃ run : (rstep X Nat Bool E (WritingBack.codes zones) (∅ : Set (Rule (Terms Nat)))).toStep.Run initial,
      run.word.length = 1 ∧ run.last.rules = {true} ∧ run.last.label 1 = 2 := by
  obtain ⟨firing, admitted, endpoint⟩ := WritingBack.lift_admits X (zoneOf := zones)
    (Closed.tokenFiring linkSite) (Closed.token_admitted linkSite)
    (rules := ({false} : Finset Bool)) (code := code) (Finset.mem_singleton_self false) rfl
    (ρ' := true) (by decide)
  refine ⟨.cons firing admitted (.nil _), rfl, ?_, ?_⟩
  · change (firing.result X).rules = {true}
    rw [endpoint]
    simp [WritingBack.consuming]
  · change (firing.result X).label 1 = 2
    rw [endpoint]
    rfl

def full := WritingBack.consuming zones Closed.token (Finset.univ : Finset Bool) code

theorem no_spare_refuses :
    (Closed.tokenFiring linkSite).Admits X Closed.token ∧
      ¬ ∃ firing, (rstep X Nat Bool E (WritingBack.codes zones) (∅ : Set (Rule (Terms Nat)))).toStep.Admits
        (s := full) firing := by
  refine ⟨Closed.token_admitted linkSite, ?_⟩
  rintro ⟨firing, admitted⟩
  exact WritingBack.stuck_of_no_identity X firing (fun identity => Finset.mem_univ identity) admitted

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Bridges.LiveRules.WritebackControls
