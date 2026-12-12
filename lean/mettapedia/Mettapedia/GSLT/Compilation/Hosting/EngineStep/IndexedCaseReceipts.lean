module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts
public import TCalcSpec.DerivationInduction

/-!
# Checking the cases of indexed induction

A case requests the motive at a particular constructor instance. Its
context contains the scoped premises and the scoped smaller instances
of the motive. A private answer is accepted at that exact judgment and
context, including the output ports. The induction theorem consumes
checks at all admissible instances of a constructor.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.IndexedCaseReceipts

open TCalcSpec.Theory
open ScopedCalls (Judgment Context Rule Rules)
open ScopedCallReceipts

structure Goal where
  context : Context
  judgment : Judgment

/-- Case scope is computed from the rule instance. The originating
    premise stays under each assumption and fresh-name binder. -/
def constructorGoal (I : Judgment → Bool) (P : Judgment → Judgment)
    (hyp : Nat → Judgment → Judgment → Judgment) (hypAll : (Nat → Option Judgment) → Judgment)
    (smaller brought : Nat) (Γ : Context) (r : Rule) : Goal :=
  ⟨ihAssumptions I P hyp hypAll smaller r.prems ++
    broughtAssumptions hyp hypAll brought r.prems ++ Γ, P r.concl⟩

/-- Compare the expected case with a checked answer. A report can
    contain several answers whose output ports differ. -/
def checkGoal (plan : Plan) (fresh : OpeningCheck) (expected : Goal) (report : Report) : Bool :=
  match verifyReceipts plan fresh report.evidence #[] with
  | none => false
  | some seen =>
      let request := (expected.context, expected.judgment.1, expected.judgment.2.1)
      sameRequest request report.request && report.answers.any fun id =>
        (atAddress seen id).any fun r =>
          sameContext r.context expected.context && judgmentEq r.judgment expected.judgment

theorem checkGoal_sound {plan : Plan} {expected : Goal} {report : Report}
    (fresh : FreshChecks plan) (accepted : checkGoal plan fresh.allowed expected report = true) :
    SDerivable (rules plan) expected.context expected.judgment := by
  unfold checkGoal at accepted
  cases checked : verifyReceipts plan fresh.allowed report.evidence #[] with
  | none => simp [checked] at accepted
  | some seen =>
      rw [checked] at accepted
      simp only [Bool.and_eq_true] at accepted
      obtain ⟨_, answer⟩ := accepted
      obtain ⟨id, _, matchAnswer⟩ := List.any_eq_true.mp answer
      cases found : atAddress seen id with
      | none => simp [found] at matchAnswer
      | some r =>
          simp only [found, Option.any_some, Bool.and_eq_true] at matchAnswer
          obtain ⟨context, conclusion⟩ := matchAnswer
          have derived := verifyReceipts_sound fresh checked (by
            intro i x impossible
            cases i <;> cases impossible) id r found
          rw [← (judgmentEq_iff _ _).mp conclusion]
          obtain ⟨forward, backward⟩ := (sameContext_iff _ _).mp context
          exact derived.congr forward backward

/-- Close an induction with replayed case reports. Each constructor
    ranges over all instances of the inducted rules. A symbolic case
    elaborator must justify its check after arbitrary well-scoped
    instantiation of the constructor's variables. -/
theorem induction_of_reports {source : Rules} {plan : Plan}
    {I : Judgment → Bool} {P : Judgment → Judgment}
    {hyp : Nat → Judgment → Judgment → Judgment} {hypAll : (Nat → Option Judgment) → Judgment}
    {smaller brought : Nat} {families : List Nat} {allowed : Nat → Judgment → Prop}
    (fresh : FreshChecks plan)
    (free : ∀ r, rules plan r → ∀ p ∈ r.prems, GuardsWithin [] p)
    (stratSmaller : ∀ r, rules plan r → ∀ p ∈ r.prems, PremStratified smaller families p)
    (stratGiven : ∀ r, rules plan r → ∀ p ∈ r.prems, PremStratified brought families p)
    (inSmaller : smaller ∈ families) (inGiven : brought ∈ families)
    (includes : ∀ r, source r → rules plan r)
    (introHyp : ∀ f a b, rules plan ⟨[.withAssump f a (.req b)], hyp f a b⟩)
    (introAll : ∀ g, rules plan ⟨[.all fun x => optPrem (g x)], hypAll g⟩)
    (scope : ∀ r, source r → I r.concl = true → ∀ p ∈ r.prems,
      PremAllows (fun f a => f ∈ families ∧ allowed f a) p)
    (variableCase : ∀ Γ, IndCtx (rules plan) I P families Γ → ∀ f a,
      allowed f a → I a = true →
      ∃ report, checkGoal plan fresh.allowed ⟨(f, a) :: Γ, P a⟩ report = true)
    (ruleCases : ∀ Γ, IndCtx (rules plan) I P families Γ → ∀ r,
      source r → I r.concl = true →
      ∃ report, checkGoal plan fresh.allowed
        (constructorGoal I P hyp hypAll smaller brought Γ r) report = true)
    {Γ : Context} (ctx : IndCtx (rules plan) I P families Γ)
    {j : Judgment} (derivation : SDerivable source Γ j) (selected : I j = true) :
    SDerivable (rules plan) Γ (P j) :=
  derivation.induction_brought free stratSmaller stratGiven inSmaller inGiven includes
    introHyp introAll scope
    (fun Γ valid f a admissible selectedGoal =>
      let ⟨_, accepted⟩ := variableCase Γ valid f a admissible selectedGoal
      checkGoal_sound fresh accepted)
    (fun Γ valid r licensed selectedGoal =>
      let ⟨_, accepted⟩ := ruleCases Γ valid r licensed selectedGoal
      checkGoal_sound fresh accepted)
    ctx selected

#print axioms checkGoal_sound
#print axioms induction_of_reports

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.IndexedCaseReceipts
