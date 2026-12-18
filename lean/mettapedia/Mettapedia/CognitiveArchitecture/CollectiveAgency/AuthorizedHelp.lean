module

public import Mettapedia.Ethics.RecipientCenteredCare
public import Mettapedia.UniversalAI.MultiAgent.FiniteMotiveTests

/-!
# Willingness, recipient agency and identification from actions

The helper evaluates an offer. The recipient has a separate account of
the change and a decision specific to the source state. The visible event
requires both. Price varies as a cost to the helper; it is assumed not
to change the recipient's authorization or the benefit and repayment
terms of a given offer. Nothing here licenses an experiment on a person.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedHelp

open Mettapedia.Ethics.RecipientCenteredCare
open Mettapedia.UniversalAI.MultiAgent HelpingPreferences

section General

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {State Recipient Decision Value Misfit : Type} {Choice : Recipient → Type}
  {P : Mettapedia.Cybernetics.StructurePreservingRepair.Problem State Value Misfit}
  (I : Interface State Recipient Choice Decision)

structure Proposal (P : Mettapedia.Cybernetics.StructurePreservingRepair.Problem State Value Misfit)
    (Recipient Decision : Type) (R : Type*) [Zero R] [LE R] where
  source : State
  target : State
  person : Recipient
  change : Event P Recipient Decision source target
  terms : Offer R

def allowed (a : Proposal P Recipient Decision R) :=
  I.RecipientCentered {a.person} a.change

def occurs (p : Preference R) (a : Proposal P Recipient Decision R) (cost : R) :=
  allowed I a ∧ willing p a.terms cost

variable (panel : Set (Proposal P Recipient Decision R))

def visible := {x : Offer R | ∃ a ∈ panel, allowed I a ∧ a.terms = x}

def actionEq (p q : Preference R) :=
  ∀ a ∈ panel, ∀ cost : R, 0 ≤ cost → (occurs I p a cost ↔ occurs I q a cost)

omit [IsStrictOrderedRing R] in
theorem actionEq_iff (p q : Preference R) :
    actionEq I panel p q ↔ indistinguishable (visible I panel) p q := by
  constructor
  · rintro same _ ⟨a,m,permit,rfl⟩ cost h
    exact ⟨fun y => ((same a m cost h).mp ⟨permit,y⟩).2,
      fun y => ((same a m cost h).mpr ⟨permit,y⟩).2⟩
  intro same a m cost h
  exact and_congr_right (fun permit => same _ ⟨a,m,permit,rfl⟩ _ h)

/-- Even when one sees every allowed price, the effective panel is the
    one that remains after the recipient's own conditions are enforced. -/
theorem identifies_iff :
    (∀ p q, actionEq I panel p q → (concern p ↔ concern q)) ↔
      ¬ confounded (visible I panel) := by
  simp only [actionEq_iff]
  exact sign_iff _

/-- Absence of the lower-benefit action is informative only when
    that action too would have been authorized. -/
theorem matched_actions {p : Preference R} {x y : Proposal P Recipient Decision R}
    {price : R} (available : allowed I x) (control : x.terms.repayment = y.terms.repayment)
    (low : ¬ occurs I p x price) (high : occurs I p y price) :
    concern p ∧ x.terms.benefit < y.terms.benefit :=
  matched p x.terms y.terms price control (fun yes => low ⟨available,yes⟩) high.2

end General

namespace Example

open Mettapedia.Ethics.RecipientCenteredCare.Controls
open FiniteMotiveTests (low high)

abbrev Request := Proposal problem Person Decision ℚ

def approved (x : Offer ℚ) : Request where
  source := initial
  target := revise initial .ally .explore
  person := .ally
  change := approvedEvent initial .ally .explore
  terms := x

def imposed (x : Offer ℚ) : Request :=
  { approved x with change := unilateralEvent initial .ally .explore }

def forged (x : Offer ℚ) : Request :=
  { approved x with change := forgedEvent }

def stale (x : Offer ℚ) : Request where
  source := revise initial .ally .explore
  target := revise (revise initial .ally .explore) .ally .rest
  person := .ally
  change := staleEvent
  terms := x

theorem permission (x : Offer ℚ) : allowed interface (approved x) :=
  approved_recipientCentered initial .ally .explore rfl rfl

theorem alternatives (x : Offer ℚ) (p : Preference ℚ) (c : ℚ) :
    ¬ occurs interface p (imposed x) c ∧
    ¬ occurs interface p (forged x) c ∧ ¬ occurs interface p (stale x) c :=
  ⟨fun h => same_endpoint_without_participation_fails.2 h.1,
    fun h => helper_signature_cannot_replace_recipient_decision h.1,
    fun h => stale_position_blocks_participation h.1.1⟩

theorem spurious :
    ¬ occurs interface glow (imposed (low ℚ)) 1 ∧
    occurs interface glow (approved (high ℚ)) 1 ∧
    ¬ concern (glow : Preference ℚ) :=
  ⟨(alternatives ..).1,⟨permission _,by simp [approved,willing,value,glow]⟩,
    by simp [concern_iff,glow]⟩

/-- An outcome and a price cannot replace the recipient's receipt. -/
theorem same_projection :
    (approved (high ℚ)).target = (imposed (high ℚ)).target ∧
    occurs interface direct (approved (high ℚ)) 1 ∧
    ¬ occurs interface direct (imposed (high ℚ)) 1 ∧
    occurs interface glow (approved (high ℚ)) 1 ∧
    concern (direct : Preference ℚ) ∧ ¬ concern (glow : Preference ℚ) :=
  ⟨rfl,⟨permission _,by simp [approved,willing,value,direct,high]⟩,
    (alternatives ..).1,spurious.2.1,by simp [concern_iff,direct],spurious.2.2⟩

def menu (honored : Bool) : Set Request :=
  {approved (high ℚ),if honored then approved (low ℚ) else imposed (low ℚ)}

/-- With both offers authorized a suitable price can always reveal
    direct concern in the stable model; the censored menu cannot. -/
theorem identifies_when_both :
    ∀ p q, actionEq interface (menu true) p q → (concern p ↔ concern q) := by
  apply (identifies_iff ..).mpr
  apply (HelpingPreferences.identifies_iff _).mp
  refine matched_pair _ (x := low ℚ) (y := high ℚ) ?_ ?_ ?_
  · exact ⟨approved (low ℚ),by simp [menu],permission _,rfl⟩
  · exact ⟨approved (high ℚ),by simp [menu],permission _,rfl⟩
  exact ⟨rfl,zero_ne_one⟩

theorem cannot_when_screened : actionEq interface (menu false) direct glow := by
  intro x mem price _
  simp [menu] at mem
  rcases mem with rfl|rfl
  · simp [occurs,willing,value,direct,glow,approved,high]
  exact iff_of_false (alternatives ..).1 (alternatives ..).1

end Example

end Mettapedia.CognitiveArchitecture.CollectiveAgency.AuthorizedHelp
