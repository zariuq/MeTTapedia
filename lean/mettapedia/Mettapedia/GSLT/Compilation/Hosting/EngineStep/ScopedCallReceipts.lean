module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCalls

/-!
# Replay of scoped call receipts

The report uses one-based addresses. A premise must cite an earlier
receipt, with the expected request, context and reply. Checking consumes
these addresses in order. The theory supplies the ground rule of a
production and the expected reads and computations independently of
the addresses a receipt cites.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts

open TCalcSpec (Term)
open TCalcSpec.HigherOrder (termBeq_iff termBeqList_iff)
open TCalcSpec.Theory (ScopedPrem SDerivable SPremDerivable)
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
open ScopedCalls (Rule Rules Judgment Context Request)

structure Receipt where
  /-- Assumption family or source rule index, respectively. -/
  source : Sum Nat Nat
  context : Context
  judgment : Judgment
  parents : List Nat
  reads : List Nat
  computations : List Term
  openings : List Nat := []

def Receipt.request (r : Receipt) : Request := (r.context, r.judgment.1, r.judgment.2.1)

structure Production where
  rule : Rule
  reads : List Nat
  computations : List Term

abbrev Plan := Nat → Request → Term → Option Production

def rules (plan : Plan) : Rules :=
  fun r => ∃ index request reply production, plan index request reply = some production ∧ production.rule = r

def atAddress (seen : Array Receipt) (id : Nat) : Option Receipt :=
  match id with
  | 0 => none
  | i + 1 => seen[i]?

def judgmentEq (a b : Judgment) : Bool :=
  a.1 == b.1 && a.2.1.beq b.2.1 && a.2.2.beq b.2.2

theorem judgmentEq_iff (a b : Judgment) : judgmentEq a b = true ↔ a = b := by
  rcases a with ⟨_, _, _⟩
  rcases b with ⟨_, _, _⟩
  simp [judgmentEq, termBeq_iff, and_assoc]

def contains (Γ : Context) (a : Nat × Judgment) : Bool :=
  Γ.any fun b => a.1 == b.1 && judgmentEq a.2 b.2

theorem contains_iff (Γ : Context) (a : Nat × Judgment) : contains Γ a = true ↔ a ∈ Γ := by
  simp only [contains, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, judgmentEq_iff]
  constructor
  · rintro ⟨b, inside, family, judgment⟩
    rwa [Prod.ext family judgment]
  · intro inside
    exact ⟨a, inside, rfl, rfl⟩

def sameContext (Γ Δ : Context) : Bool :=
  Γ.all (contains Δ) && Δ.all (contains Γ)

theorem sameContext_iff (Γ Δ : Context) : sameContext Γ Δ = true ↔
    (∀ a ∈ Γ, a ∈ Δ) ∧ (∀ a ∈ Δ, a ∈ Γ) := by
  simp [sameContext, List.all_eq_true, contains_iff]

def sameRequest (q r : Request) : Bool :=
  q.2.1 == r.2.1 && q.2.2.beq r.2.2 && sameContext q.1 r.1

theorem sameRequest_iff (q r : Request) : sameRequest q r = true ↔
    (q.2.1 = r.2.1 ∧ q.2.2 = r.2.2) ∧ (∀ a ∈ q.1, a ∈ r.1) ∧ (∀ a ∈ r.1, a ∈ q.1) := by
  simp [sameRequest, termBeq_iff, sameContext_iff]

def emptyCheck (g : ScopedCalls.Test) : Bool :=
  g.1.all fun a => !(g.2.contains a.1)

theorem emptyCheck_iff (g : ScopedCalls.Test) :
    emptyCheck g = true ↔ ScopedCalls.emptyHolds g := by
  simp [emptyCheck, ScopedCalls.emptyHolds, List.all_eq_true]

abbrev OpeningCheck := Context → (Nat → ScopedPrem Nat Judgment) → Nat → Bool

/-- A source plan licenses the opening checks of its declared premises.
    A proof of this licence is available before reading any child address. -/
def OpeningLicence (R : Rules) (allows : OpeningCheck) (Γ : Context) : ScopedPrem Nat Judgment → Prop
  | .req _ | .empty _ => True
  | .withAssump family assumption child => OpeningLicence R allows ((family, assumption) :: Γ) child
  | .reset families child => OpeningLicence R allows (TCalcSpec.Theory.resetFams families Γ) child
  | .all body => ∀ name, allows Γ body name = true →
      OpeningLicence R allows Γ (body name) ∧ (SPremDerivable R Γ (body name) → SPremDerivable R Γ (.all body))

structure FreshChecks (plan : Plan) where
  allowed : OpeningCheck
  licensed : ∀ {index request reply production}, plan index request reply = some production →
    ∀ p ∈ production.rule.prems, OpeningLicence (rules plan) allowed request.1 p

theorem emptyLicence (R : Rules) (Γ : Context) (p : ScopedPrem Nat Judgment) :
    OpeningLicence R (fun _ _ _ => false) Γ p := by
  induction p generalizing Γ with
  | req _ | empty _ => exact True.intro
  | withAssump _ _ _ ih | reset _ _ ih => exact ih _
  | all _ _ => intro name impossible; cases impossible

def FreshChecks.empty (plan : Plan) : FreshChecks plan where
  allowed := fun _ _ _ => false
  licensed := fun _ p _ => emptyLicence _ _ p

/-- A selected opening suffices when name swaps preserve the admitted
    rules and fix the outer context and the binder template. -/
theorem openingLicence_of_swap {R : Rules} {allows : OpeningCheck} {Γ : Context} {body : Nat → ScopedPrem Nat Judgment}
    (swap : Nat → Nat → Judgment → Judgment)
    (equivariant : ∀ a b r, R r → R (r.swap swap a b))
    (nested : ∀ name, allows Γ body name = true → OpeningLicence R allows Γ (body name))
    (support : ∀ name, allows Γ body name = true → ∃ avoid : List Nat,
      ∀ x, x ∉ avoid → TCalcSpec.Theory.ctxSwap swap name x Γ = Γ ∧ (body name).swap swap name x = body x) :
    OpeningLicence R allows Γ (.all body) := by
  intro name accepted
  refine ⟨nested name accepted, fun branch => ?_⟩
  obtain ⟨avoid, fixes⟩ := support name accepted
  exact SPremDerivable.all_of_fresh equivariant (F := avoid) fixes branch

abbrev Ports := List Nat × List Nat

/-- The ordered child address and the ordered fresh opening are distinct
    ports. A wrapper changes the context used to check its child. -/
def verifyPremise (fresh : OpeningCheck) (seen : Array Receipt) (Γ : Context) :
    ScopedPrem Nat Judgment → Ports → Option Ports
  | .req (j, input, output), (id :: rest, names) =>
      match atAddress seen id with
      | none => none
      | some receipt =>
          if sameRequest (Γ, j, input) receipt.request && receipt.judgment.2.2.beq output
          then some (rest, names) else none
  | .req _, ([], _) => none
  | .withAssump family assumption child, ports => verifyPremise fresh seen ((family, assumption) :: Γ) child ports
  | .reset families child, ports => verifyPremise fresh seen (TCalcSpec.Theory.resetFams families Γ) child ports
  | .empty families, ports => if emptyCheck (Γ, families) then some ports else none
  | .all body, (parents, name :: names) =>
      if fresh Γ body name then verifyPremise fresh seen Γ (body name) (parents, names) else none
  | .all _, (_, []) => none

def UsesPremise (fresh : OpeningCheck) (seen : Array Receipt) (Γ : Context) :
    ScopedPrem Nat Judgment → Ports → Ports → Prop
  | .req (j, input, output), (id :: rest, names), after =>
      ∃ receipt, atAddress seen id = some receipt ∧
        (sameRequest (Γ, j, input) receipt.request && receipt.judgment.2.2.beq output) = true ∧
        after = (rest, names)
  | .req _, ([], _), _ => False
  | .withAssump family assumption child, ports, after =>
      UsesPremise fresh seen ((family, assumption) :: Γ) child ports after
  | .reset families child, ports, after =>
      UsesPremise fresh seen (TCalcSpec.Theory.resetFams families Γ) child ports after
  | .empty families, ports, after => ScopedCalls.emptyHolds (Γ, families) ∧ after = ports
  | .all body, (parents, name :: names), after =>
      fresh Γ body name = true ∧ UsesPremise fresh seen Γ (body name) (parents, names) after
  | .all _, (_, []), _ => False

theorem verifyPremise_iff (fresh : OpeningCheck) (seen : Array Receipt) (Γ : Context)
    (p : ScopedPrem Nat Judgment) (before after : Ports) :
    verifyPremise fresh seen Γ p before = some after ↔ UsesPremise fresh seen Γ p before after := by
  induction p generalizing Γ before after with
  | req j =>
      rcases j with ⟨j, input, output⟩
      rcases before with ⟨ids, names⟩
      cases ids with
      | nil => simp [verifyPremise, UsesPremise]
      | cons id ids =>
          cases found : atAddress seen id with
          | none => simp [verifyPremise, UsesPremise, found]
          | some receipt =>
              simp only [verifyPremise, UsesPremise, found, Option.some.injEq]
              have listed : (∃ r, receipt = r ∧
                  (sameRequest (Γ, j, input) r.request && r.judgment.2.2.beq output) = true ∧
                  after = (ids, names)) ↔
                  (sameRequest (Γ, j, input) receipt.request && receipt.judgment.2.2.beq output) = true ∧
                  after = (ids, names) := by
                constructor
                · rintro ⟨r, rfl, ports⟩
                  exact ports
                · intro ports
                  exact ⟨_, rfl, ports⟩
              rw [listed]
              by_cases good : (sameRequest (Γ, j, input) receipt.request &&
                  receipt.judgment.2.2.beq output) = true
              · simpa only [good, ite_true, Option.some.injEq, true_and] using
                  (eq_comm (a := (ids, names)) (b := after))
              · simp only [good, ite_false, reduceCtorEq, false_and]
  | withAssump _ _ _ ih => exact ih _ _ _
  | reset _ _ ih => exact ih _ _ _
  | empty families =>
      by_cases good : emptyCheck (Γ, families) = true
      · have holds := (emptyCheck_iff _).mp good
        simpa [verifyPremise, UsesPremise, good, holds] using (eq_comm (a := before) (b := after))
      · have refused : ¬ScopedCalls.emptyHolds (Γ, families) := fun h => good ((emptyCheck_iff _).mpr h)
        simp [verifyPremise, UsesPremise, good, refused]
  | all body ih =>
      rcases before with ⟨parents, openings⟩
      cases openings with
      | nil => simp [verifyPremise, UsesPremise]
      | cons name tail =>
          by_cases valid : fresh Γ body name = true <;>
            simp [verifyPremise, UsesPremise, valid, ih]

inductive Uses (fresh : OpeningCheck) (Γ : Context) (seen : Array Receipt) :
    List (ScopedPrem Nat Judgment) → Ports → Ports → Prop where
  | done (ports : Ports) : Uses fresh Γ seen [] ports ports
  | next {p rest before middle after} : UsesPremise fresh seen Γ p before middle →
      Uses fresh Γ seen rest middle after → Uses fresh Γ seen (p :: rest) before after

def verifySequence (fresh : OpeningCheck) (Γ : Context) (seen : Array Receipt) :
    List (ScopedPrem Nat Judgment) → Ports → Option Ports
  | [], ports => some ports
  | p :: rest, ports => (verifyPremise fresh seen Γ p ports).bind (verifySequence fresh Γ seen rest)

def verifyUses (fresh : OpeningCheck) (Γ : Context) (seen : Array Receipt)
    (prems : List (ScopedPrem Nat Judgment)) (parents openings : List Nat) : Bool :=
  verifySequence fresh Γ seen prems (parents, openings) == some ([], [])

private theorem verifySequence_iff (fresh : OpeningCheck) (Γ : Context) (seen : Array Receipt)
    (prems : List (ScopedPrem Nat Judgment)) (before after : Ports) :
    verifySequence fresh Γ seen prems before = some after ↔ Uses fresh Γ seen prems before after := by
  constructor
  · intro accepted
    induction prems generalizing before with
    | nil => cases accepted; exact .done _
    | cons p rest ih =>
        obtain ⟨middle, first, later⟩ := Option.bind_eq_some_iff.mp accepted
        exact .next ((verifyPremise_iff _ _ _ _ _ _).mp first) (ih _ later)
  · intro used
    induction used with
    | done => rfl
    | next first _ ih =>
        exact Option.bind_eq_some_iff.mpr ⟨_, (verifyPremise_iff _ _ _ _ _ _).mpr first, ih⟩

theorem verifyUses_iff (fresh : OpeningCheck) (Γ : Context) (seen : Array Receipt)
    (prems : List (ScopedPrem Nat Judgment)) (parents openings : List Nat) :
    verifyUses fresh Γ seen prems parents openings = true ↔ Uses fresh Γ seen prems (parents, openings) ([], []) := by
  simpa only [verifyUses, beq_iff_eq] using verifySequence_iff fresh Γ seen prems (parents, openings) ([], [])

def ValidPrefix (plan : Plan) (seen : Array Receipt) : Prop :=
  ∀ id r, atAddress seen id = some r → SDerivable (rules plan) r.context r.judgment

private theorem usesPremise_derives {plan : Plan} (fresh : FreshChecks plan) {seen : Array Receipt}
    {Γ : Context} {p : ScopedPrem Nat Judgment} {before after : Ports}
    (uses : UsesPremise fresh.allowed seen Γ p before after) (valid : ValidPrefix plan seen)
    (licence : OpeningLicence (rules plan) fresh.allowed Γ p) :
    SPremDerivable (rules plan) Γ p := by
  induction p generalizing Γ before after with
  | req j =>
      rcases j with ⟨judgment, input, output⟩
      rcases before with ⟨ids, names⟩
      cases ids with
      | nil => exact uses.elim
      | cons id ids =>
          obtain ⟨receipt, found, matchPorts, _⟩ := uses
          simp only [Bool.and_eq_true, termBeq_iff] at matchPorts
          obtain ⟨request, returned⟩ := matchPorts
          have ⟨fields, inReceipt, inCaller⟩ := (sameRequest_iff _ _).mp request
          have h := (valid _ _ found).congr inCaller inReceipt
          change judgment = receipt.judgment.1 ∧ input = receipt.judgment.2.1 at fields
          apply SPremDerivable.req
          change SDerivable _ _ (judgment, input, output)
          rw [fields.1, fields.2, ← returned]
          exact h
  | withAssump _ _ _ ih => exact .withAssump (ih uses licence)
  | reset _ _ ih => exact .reset (ih uses licence)
  | empty _ => exact .empty uses.1
  | all body ih =>
      rcases before with ⟨parents, openings⟩
      cases openings with
      | nil => exact uses.elim
      | cons name tail =>
          obtain ⟨child, sound⟩ := licence name uses.1
          exact sound (ih name uses.2 child)

theorem Uses.derives {plan : Plan} (fresh : FreshChecks plan) {Γ : Context} {seen : Array Receipt}
    {prems : List (ScopedPrem Nat Judgment)} {before after : Ports}
    (uses : Uses fresh.allowed Γ seen prems before after) (valid : ValidPrefix plan seen)
    (licence : ∀ p ∈ prems, OpeningLicence (rules plan) fresh.allowed Γ p) :
    ∀ p ∈ prems, SPremDerivable (rules plan) Γ p := by
  induction uses with
  | done => simp
  | next first _ ih =>
      rw [List.forall_mem_cons] at licence ⊢
      exact ⟨usesPremise_derives fresh first valid licence.1, ih licence.2⟩

def verifyReceipt (plan : Plan) (fresh : OpeningCheck) (seen : Array Receipt) (r : Receipt) : Bool :=
  match r.source with
  | .inl family =>
      r.parents.isEmpty && r.reads.isEmpty && r.computations.isEmpty && r.openings.isEmpty &&
      contains r.context (family, r.judgment)
  | .inr index =>
      match plan index r.request r.judgment.2.2 with
      | none => false
      | some production =>
          judgmentEq production.rule.concl r.judgment &&
          (production.reads == r.reads) && Term.beqList production.computations r.computations &&
          verifyUses fresh r.context seen production.rule.prems r.parents r.openings

def ValidReceipt (plan : Plan) (fresh : OpeningCheck) (seen : Array Receipt) (r : Receipt) : Prop :=
  match r.source with
  | .inl family =>
      r.parents = [] ∧ r.reads = [] ∧ r.computations = [] ∧ r.openings = [] ∧
      (family, r.judgment) ∈ r.context
  | .inr index =>
      ∃ production, plan index r.request r.judgment.2.2 = some production ∧
        (((production.rule.concl = r.judgment ∧ production.reads = r.reads) ∧
          production.computations = r.computations) ∧
          Uses fresh r.context seen production.rule.prems (r.parents, r.openings) ([], []))

theorem verifyReceipt_iff (plan : Plan) (fresh : OpeningCheck) (seen : Array Receipt) (r : Receipt) :
    verifyReceipt plan fresh seen r = true ↔ ValidReceipt plan fresh seen r := by
  cases origin : r.source with
  | inl family => simp [verifyReceipt, ValidReceipt, origin, contains_iff, and_assoc]
  | inr index =>
    cases selected : plan index r.request r.judgment.2.2 with
    | none => simp [verifyReceipt, ValidReceipt, origin, selected]
    | some production =>
        simp [verifyReceipt, ValidReceipt, origin, selected, judgmentEq_iff, termBeqList_iff, verifyUses_iff]

theorem verifyReceipt_sound {plan : Plan} {seen : Array Receipt} {r : Receipt}
    (fresh : FreshChecks plan) (accepted : verifyReceipt plan fresh.allowed seen r = true)
    (valid : ValidPrefix plan seen) :
    SDerivable (rules plan) r.context r.judgment := by
  unfold verifyReceipt at accepted
  split at accepted
  · simp only [Bool.and_eq_true, contains_iff] at accepted
    exact .assumption accepted.2
  · next index _ =>
    split at accepted
    · contradiction
    · next production found =>
      simp only [Bool.and_eq_true, judgmentEq_iff] at accepted
      have uses := (verifyUses_iff _ _ _ _ _ _).mp accepted.2
      rw [← accepted.1.1.1]
      exact .rule ⟨index, r.request, r.judgment.2.2, production, found, rfl⟩ (uses.derives fresh valid (fresh.licensed found))

def verifyReceipts (plan : Plan) (fresh : OpeningCheck) : List Receipt → Array Receipt → Option (Array Receipt)
  | [], seen => some seen
  | r :: rest, seen =>
      if verifyReceipt plan fresh seen r then verifyReceipts plan fresh rest (seen.push r) else none

inductive Chronological (plan : Plan) (fresh : OpeningCheck) : Array Receipt → List Receipt → Array Receipt → Prop where
  | done (seen : Array Receipt) : Chronological plan fresh seen [] seen
  | next {seen r later verified} (valid : ValidReceipt plan fresh seen r)
      (rest : Chronological plan fresh (seen.push r) later verified) :
      Chronological plan fresh seen (r :: later) verified

theorem verifyReceipts_iff (plan : Plan) (fresh : OpeningCheck) (supplied : List Receipt) (seen verified : Array Receipt) :
    verifyReceipts plan fresh supplied seen = some verified ↔ Chronological plan fresh seen supplied verified := by
  constructor
  · intro accepted
    induction supplied generalizing seen with
    | nil =>
        cases accepted
        exact .done _
    | cons r later ih =>
        simp only [verifyReceipts] at accepted
        split at accepted
        · next h => exact .next ((verifyReceipt_iff _ _ _ _).mp h) (ih _ accepted)
        · cases accepted
  · intro chronological
    induction chronological with
    | done => rfl
    | next valid _ ih =>
        simp only [verifyReceipts, (verifyReceipt_iff _ _ _ _).mpr valid, ite_true]
        exact ih

theorem verifyReceipts_sound {plan : Plan} {supplied : List Receipt} {seen verified : Array Receipt}
    (fresh : FreshChecks plan) (accepted : verifyReceipts plan fresh.allowed supplied seen = some verified)
    (already : ValidPrefix plan seen) :
    ValidPrefix plan verified := by
  induction supplied generalizing seen with
  | nil =>
      cases accepted
      exact already
  | cons r rest ih =>
      simp only [verifyReceipts] at accepted
      split at accepted
      · next good =>
        apply ih accepted
        intro id receipt lookup
        cases id with
        | zero => cases lookup
        | succ id =>
            change (seen.push r)[id]? = some receipt at lookup
            rw [Array.getElem?_push] at lookup
            split at lookup
            · cases lookup
              exact verifyReceipt_sound fresh good already
            · exact already (id + 1) receipt lookup
      · cases accepted

structure Report where
  request : Request
  evidence : List Receipt
  answers : List Nat

def checkWith (plan : Plan) (fresh : OpeningCheck) (report : Report) : Bool :=
  match verifyReceipts plan fresh report.evidence #[] with
  | none => false
  | some seen => !report.answers.isEmpty && report.answers.all fun id =>
      (atAddress seen id).any fun r => sameRequest report.request r.request

def check (plan : Plan) (report : Report) : Bool :=
  checkWith plan (FreshChecks.empty plan).allowed report

/-- Every advertised address in an accepted report names a checked
    derivation of the requested judgment. -/
theorem check_sound {plan : Plan} {report : Report} (fresh : FreshChecks plan)
    (accepted : checkWith plan fresh.allowed report = true) :
    ∃ seen, verifyReceipts plan fresh.allowed report.evidence #[] = some seen ∧
      ∀ id ∈ report.answers, ∃ r, atAddress seen id = some r ∧
        ScopedCalls.derives (rules plan) report.request r.judgment.2.2 := by
  unfold checkWith at accepted
  cases checked : verifyReceipts plan fresh.allowed report.evidence #[] with
  | none => simp [checked] at accepted
  | some seen =>
      rw [checked] at accepted
      simp only [Bool.and_eq_true] at accepted
      refine ⟨seen, rfl, fun id inside => ?_⟩
      have answer := List.all_eq_true.mp accepted.2 id inside
      cases found : atAddress seen id with
      | none => simp [found] at answer
      | some r =>
          simp only [found, Option.any_some] at answer
          obtain ⟨fields, inReceipt, inRoot⟩ := (sameRequest_iff _ _).mp answer
          have h := verifyReceipts_sound fresh checked (by
            intro i x impossible
            cases i <;> cases impossible) id r found
          refine ⟨r, rfl, ?_⟩
          change SDerivable _ _ (_, _, _)
          rw [fields.1, fields.2]
          exact h.congr inRoot inReceipt

theorem check_returns {plan : Plan} {report : Report} (fresh : FreshChecks plan)
    (accepted : checkWith plan fresh.allowed report = true) :
    ∃ seen, verifyReceipts plan fresh.allowed report.evidence #[] = some seen ∧
      ∀ id ∈ report.answers, ∃ r, atAddress seen id = some r ∧
        ScopedCalls.Returns (rules plan) report.request r.judgment.2.2 := by
  obtain ⟨seen, verified, sound⟩ := check_sound fresh accepted
  refine ⟨seen, verified, fun id inside => ?_⟩
  obtain ⟨r, receipt, proof⟩ := sound id inside
  exact ⟨r, receipt, ScopedCalls.returns_iff_derives.mpr proof⟩

#print axioms verifyUses_iff
#print axioms verifyReceipts_iff
#print axioms check_sound
#print axioms check_returns

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.ScopedCallReceipts
