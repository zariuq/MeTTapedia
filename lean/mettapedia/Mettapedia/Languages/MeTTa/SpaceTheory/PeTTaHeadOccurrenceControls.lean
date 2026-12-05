import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceEvidence
import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadEvidenceControls

/-! # Physical evidence from two equal declarations separated by data -/
set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceControls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Logic.LP (Subst)
open IntrinsicTypeFacts (TypeTerm signature named)
open ClauseHeadEvidence (marked enriched)
open ClauseHeadEvidenceControls (Goal sample engine World Mark Cut args admissions)
open PeTTaHeadOccurrenceEvidence (Records Record capture lookup)
open MainlineClauseExecution (run initialNames)

private def app (h : String) (xs : List Atom) := Atom.expression (.symbol h :: xs)
private def eqn := app "=" [app "f" [app "head-choice" []],app "let"
  [.var "u",app "add-atom" [.symbol "&events",app "published" []],.symbol "yes"]]
private def atoms : List Atom := [.symbol "metadata",eqn,.symbol "between",eqn]

private def records : Records Goal Empty := fun i =>
  if i=1 ∨ i=3 then some ⟨eqn,sample⟩ else none

private def opened := initialNames (named "f") [] args none
private def claim (id base : Nat) (cut : Cut) : ClauseHeadComparison.Claim Cut :=
  ⟨id,base,cut,fun name => if name=40 ∨ name=base then named "cooked" else .var name⟩

private def events := do
  let cs ← capture records 0 atoms
  return admissions (run 96 (enriched id args (engine (Sum.inr : String → Sum Mark String)))
    (marked cs) [] [] (named "f") args none)

/-- Two head successes per declaration. Neither inserting a fact between
them nor using equal clause text collapses the physical occurrences. -/
theorem physical_word : events.map (List.map (·.slot)) = some [1,1,3,3] := by decide +kernel

theorem compared_at_original :
    let checks := do
      let es ← events
      let first ← es[0]?
      let second ← es[1]?
      let check_ := ClauseHeadComparison.compare (lookup records atoms) (named "f") args
      let proposal := claim 1 opened ["first"]
      return [check_ first proposal,check_ first {proposal with slot:=3},
        check_ first {proposal with firstName:=opened+1},check_ second proposal,
        check_ first {proposal with bindings:=Subst.id signature},
        check_ {first with projection:=none} proposal]
    checks = some [.agree,.disagree,.unchecked,.disagree,.disagree,.unchecked] := by decide +kernel

theorem missing_declines :
    let partial_ : Records Goal Empty := fun i => if i=3 then none else records i
    let stale : Records Goal Empty := fun i => if i=3 then some ⟨.symbol "old",sample⟩ else records i
    let wrong : Records Goal Empty := fun i =>
      if i=3 then some ⟨eqn,{sample with head:={sample.head with name:="other"}}⟩ else records i
    (capture partial_ 0 atoms).isNone ∧ (capture stale 0 atoms).isNone ∧ (capture wrong 0 atoms).isNone ∧
      (capture records 0 atoms).isSome := by decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceControls

