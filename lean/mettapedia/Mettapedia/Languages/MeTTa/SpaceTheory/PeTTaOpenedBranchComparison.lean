module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceEvidence
public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameAgreement

/-! # A pinned callable-head read under independent name supplies
Compare a proposal at an existing original body boundary. This call has
no guest goal, continuation, or write primitive. Its positive read is one
of the inputs to publication, not authority to execute the body again. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenedBranchComparison
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Mettapedia.Logic.LP
open Mettapedia.Util.IncrementalNameAlignment (Links Obeys)
open MainlineClauseExecution (Session support matchingHead)
open MainlineOpenTypeGuard (Bindings)
open MainlineBodyPlanning (Clause)
open PeTTaHeadOccurrenceEvidence (Records capture lookup)
open ClauseHeadFrameAlignment (Cut Invocation State Known Result observe)
open ClauseHeadFrameAgreement (body BodyAgreement)
variable {C W G Eta : Type} [DecidableEq C]

def compare (s : State) (records : Records G Eta) (atoms : List Atom) (l r : Invocation)
    (e : ClauseHeadEvidence.Event (Cut C)) (proposed : ClauseHeadComparison.Claim (Cut C)) : Result :=
  if e.site ≠ .beforeBody then .unchecked else
    let fetch := lookup records atoms
    observe s (ClauseHeadFrameAlignment.packet fetch l e) (match fetch proposed.slot with
      | none => none
      | some plan => if matchingHead r.head r.args.length plan then
          some (body r proposed.slot proposed.firstName plan proposed.bindings proposed.cut)
        else none)

def accepted : Result → Bool
  | .accepted _ => true
  | _ => false

theorem reached_iff {s : State} {vs cs : Links Nat} (old : Known s vs cs) (rec_ : Records G Eta)
    (atoms : List Atom) (i j : Nat) (plan : Clause G Eta) (l r : Invocation)
    (xs : List (Nat × Clause G Eta)) (captured : capture rec_ 0 atoms = some xs) (chosen : (i,plan) ∈ xs)
    (candidate : lookup rec_ atoms j = some plan) (control)
    (entL : matchingHead l.head l.args.length plan = true) (entR : matchingHead r.head r.args.length plan = true)
    (base next : Nat) (a b : Bindings) (view : W → Cut C) (session : Session W) (cut : Cut C) :
    let e := ClauseHeadEvidence.event view l.observed (base+·) i (support plan) .beforeBody (some a) session
    accepted (compare s rec_ atoms l r e ⟨j,next,cut,b⟩) = true ↔
      (∃ atom eqn, PeTTaPresentation.readEquation atom = some eqn ∧ rec_ i = some ⟨atom,plan⟩ ∧
        CataloguePublication.Pinned RulePositions.top (PeTTaAddressedEquationBranch.roots atoms control)
          [((i,[]),PeTTaAddressedEquationBranch.atomCode atom)] (atoms.length,[])) ∧
      ∃ v k : Equiv.Perm Nat, Obeys v vs ∧ Obeys k cs ∧
        BodyAgreement v k l r i j base next plan a b (view session.world) cut := by
  intro e
  have original := PeTTaHeadOccurrenceEvidence.captured_lookup _ _ _ captured _ _ chosen
  rw [and_iff_right (PeTTaHeadOccurrenceEvidence.pins_original _ _ _ _ original control)]
  have reached := ClauseHeadFrameAgreement.reached (lookup rec_ atoms) l i base plan original entL a view session
  change ClauseHeadFrameAlignment.packet _ l e = _ at reached
  have site : e.site = .beforeBody := rfl
  simp only [compare,site,ne_eq,not_true_eq_false,ite_false,reached,candidate,entR,ite_true,observe]
  let left := body l i base plan a (view session.world)
  let right := body r j next plan b cut
  change accepted (match ClauseHeadFrameAlignment.scan s [left] [right] with
    | some t => Result.accepted t | none => Result.mismatch) = true ↔ _
  have observation : accepted (match ClauseHeadFrameAlignment.scan s [left] [right] with
      | some t => Result.accepted t | none => Result.mismatch) = (ClauseHeadFrameAlignment.scan s [left] [right]).isSome := by
    cases ClauseHeadFrameAlignment.scan s [left] [right] <;> rfl
  rw [observation,ClauseHeadFrameAlignment.scan_iff old]
  simp [left,right,ClauseHeadFrameAgreement.body_iff]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenedBranchComparison

