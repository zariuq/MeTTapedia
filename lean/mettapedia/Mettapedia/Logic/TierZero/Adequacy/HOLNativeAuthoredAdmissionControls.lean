module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
public import Mettapedia.Languages.HOLLight.ExportReplay

import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission
import all Mettapedia.Languages.HOLLight.ExportReplay
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessSource
import all Mettapedia.Languages.HOLLight.ProofExecution
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessCertificate
import all Mettapedia.Languages.HOLLight.Rules
import all Mettapedia.Languages.HOLLight.DefinitionAdapters
import all Mettapedia.Logic.DerivationGraph
import all Mettapedia.GSLT.Core.GSLT
import all Mettapedia.GSLT.Core.GSLTConstructions
import all Mettapedia.OSLF.Framework.GSLTTypeSynthesis
import all Mettapedia.TypeTheory.ExtensionalReadout
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.List.Basic
import all Init.Data.List.Impl
import all Init.Data.List.TakeDrop
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Decode
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Option.Basic
import all Init.Data.Bool

@[expose] public section

/-! Source-first startup controls for named BETA, frozen rehosting and hostile snapshots. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmission.Controls
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeCompleteness.Compiler

def nested : Option Image := do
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
def startup : Option Bool := do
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
