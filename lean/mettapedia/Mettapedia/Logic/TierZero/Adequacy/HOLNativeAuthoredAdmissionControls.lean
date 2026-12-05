import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
import Mettapedia.Languages.HOLLight.ExportReplay

/-! Source-first startup controls for named BETA, frozen rehosting and hostile snapshots. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeCompleteness.Compiler

private def nested : Option Image := do
  let x := Name.global "x"
  let y := Name.global "y"
  let t := Ty.var (.global "A")
  let var : SourceTerm := .var x t
  let body : SourceTerm := .abs y t var
  let name ← ExportReplay.checkedSource? (.app (.abs x t body) var)
  let request : RuleRequest := .inference (.beta name)
  let claim ← request.check (fun _ => False)
  let cert : ProofSystem.Certificate := ([⟨claim,request,[],("named-beta",0)⟩],0)
  guard ((ProofSystem.checker (fun _ => False)).check claim cert)
  compile {} #[] claim cert

/-- The binder input occurs as both a named variable and the argument of a
closed redex. Erased, reordered and cyclic name rows fail independently of
the canonical type and term banks, which stay valid in every variant. -/
private def startup : Option Bool := do
  let img ← nested
  let g := img.graph
  let initial ← admitSyntax g
  let key := g.named.size - 1
  let n ← g.named[key]?
  let nom ← g.named[0]?
  let badTerm := {g with named := g.named.setIfInBounds key {n with term := nom.term}}
  let cycle := {g with named := g.named.setIfInBounds key {n with key := .app key key}}
  let swap := {g with named := (g.named.setIfInBounds 0 n).setIfInBounds key nom}
  let (gt,further) ← mkType g (.var (.global "unrelated"))
  let (host,_) ← mkFree gt (.global "unrelated") further
  let replayed ← admitSyntax host
  return initial.size == g.terms.size && replayed.size == g.terms.size+1 &&
    host.named == g.named && g.scopes.isEmpty && g.uses.isEmpty && g.named.size == 4 &&
    (checkTerms badTerm).isSome && (admitSyntax badTerm).isNone &&
    (checkTerms swap).isSome && (admitSyntax swap).isNone &&
    (checkTerms cycle).isSome && (admitSyntax cycle).isNone

theorem nested_source_rehost_and_three_hostile_snapshots : startup = some true := by decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission.Controls
