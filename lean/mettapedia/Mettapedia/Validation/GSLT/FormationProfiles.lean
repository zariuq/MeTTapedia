module

public import Mettapedia.Validation.GSLT.FormationProfileReceipts

/-!
# LF, polymorphism and the calculus of constructions

Select all three applications from one supplied grammar tree and
library. Check the declaration order, the exact formation profile and
the two layers of proof transport. These controls use the common
dependent-signature machine for sort declarations and the scoped
ordinary judgment interpreter for applications of contextual formals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationProfiles

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ModuleGrammar (Files)
open LbnfDecode (Decode)
open LanguageDef.LF (Srt)
open LanguageDef.LFProfile (ProductRule Profile typeTypeType typeKindKind kindKindKind)
open FormationLaws.Transport (Stage Plan Arrow Certified)
open FormationLaws.Patterns.Closed (Proposal)
open Compilation.Correctness.DependentJudgments
open Mettapedia.Validation.GSLT.DependentJudgments (allowance node literal)
open FormationActions.Inventory (receipt word)
open FormationLaws.Patterns.Closed (issue)

def labels (p : Layer) : List String :=
  ["SortIntro","Constant","Product","Abstraction","Application","Beta",
    "Universe","ProductType","ProductKind","NatType","FamilyType","ZeroType","OneType"] ++
    match p with
    | .lf => []
    | .polymorphic => ["ProductOverTypes"]
    | .coc => ["ProductOverTypes","ProductOverKinds"]

/-- Compare the two readings of a rule after resolving the bound
names of the object terms. Hypothetical binders keep their scopes. -/
def agrees (r : JudgmentTelescopes.Rule) (j : Judgments.Inference) : Bool :=
  let resolve : Change := ⟨id,id,Mettapedia.OSLF.MeTTaIL.CoreReduction.bindNames []⟩
  let fields := j.context.mapM (fun (n,t) => JudgmentTelescopes.ordinary n t)
  fields.toOption == some r.arguments && r.name == j.name &&
    r.premises.map resolve.premise == j.premises && resolve.call r.conclusion == j.conclusion

def aligned (x : Snapshot) (p : Layer) :=
  x.shared.language.instructions.map (·.label) == labels p &&
    x.stage.rules.map (·.name) == labels p && x.stage.promoted.isEmpty &&
    x.stage.program.input.ordinary.map (·.1.val) == List.range x.stage.original.length &&
    (x.shared.rules.zip x.stage.original).all fun (r,t) => agrees r t

def ports (n : Nat) := (List.range n).map fun i => Pattern.fvar s!"port{i}"

def inclusion (L : Language) : Direct.Data :=
  { judgments := L.judgments.map fun d => (d.header.name,⟨d.header.name,ports d.count⟩)
    instances := L.instructions.zipIdx.map fun (c,i) => (i,ports c.size) }

def trace (L : Language) (xs : Record L) : List (Bool × Nat) :=
  xs.filterMap fun
    | .enter t => match t.citation with
      | .hypothesis _ _ i => some (false,i.val)
      | .rule i .. => some (true,i.val)
    | _ => none

/-- This assertion specifically uses the operation Type as a value
of Level. It coexists with the generated universes of Expr and Level. -/
def sharedImage (x y : Snapshot) : Decode Unit := do
  let r := x.shared
  let s := y.shared
  let L := r.language
  let K := s.language
  let a := allowance L.entry
  let b := allowance K.entry
  let some f := Direct.read L K (inclusion L) | throw "ill-scoped declaration map"
  let some source := propose L.entry a L.declarations | throw "source evidence unavailable"
  let some target := propose K.entry b K.declarations | throw "target evidence unavailable"
  let some i := (List.finRange L.instructions.length)[0]? | throw "missing SortIntro"
  let some j := (List.finRange L.instructions.length)[6]? | throw "missing Universe"
  let some initial := proposeAt L a i .nil [] [literal "Type",literal "Kind"]
    | throw "Type did not elaborate as an object of Level"
  let some ax := proposeAt L a j .nil [] [] | throw "missing sort axiom"
  let ask := use ⟨"typing",[carrier,kindSort]⟩
  let some q := r.request r.empty ask | throw "invalid universe query"
  let some v := s.request s.empty ask | throw "invalid receiving query"
  let log := node L initial [ax]
  let some sent := f.transfer b q source target log | throw "the shared proof did not transfer"
  unless f.templates.request q == v && s.check v sent &&
      trace L log == [(true,0),(true,6)] && trace K sent == trace L log do
    throw "the shared premise or conclusion changed"
  if r.check q (node L initial []) || r.check q (node L initial [ax,ax]) then
    throw "a missing or duplicated sort premise survived"

/-- All proofs are sent from their actual source positions, including
the older local hypothesis underneath the second binder. -/
def carry {P Q : Stage} (f : Arrow P Q) (claims : List Claim) : Decode Unit := do
  for c in claims do
    let some before := issue P.program .empty 1 [] c.proof | throw "untyped assignment"
    let sent ← receipt f c.head c.args c.proof
    unless word sent == word before do throw s!"an occurrence moved in {c.head}"

def extension (x y : Snapshot) : Decode (Arrow x.stage y.stage) := do
  let [f] := Plan.arrows x.stage y.stage | throw "no unique ordinary extension"
  unless (List.range x.stage.rules.length).all (fun i => f.index i == i) do
    throw "an old declaration changed positions"
  unless (Plan.search y.stage x.stage).isEmpty do throw "the larger table mapped backwards"
  sharedImage x y
  return f

def checkLayer (p : Layer) (x : Snapshot) : Decode Nat := do
  unless aligned x p do throw s!"{p.name} changed a clause or position"
  unless inventory x.stage p && x.verify p do throw s!"{p.name} has an incorrect formation table"
  let expected := [(common,true),(overTypes,p != .lf),(overKinds,p == .coc),(damaged,false)]
  let mut count := 0
  for (tests,wanted) in expected do
    for claim in tests do
      unless claim.check x.stage == wanted do throw s!"{p.name} disagrees at {repr claim.args}"
      count := count + 1
  return count

def inspect (files : Files Atom) : Decode Nat := do
  let lf ← load files .lf
  let mid ← load files .polymorphic
  let coc ← load files .coc
  let a ← checkLayer .lf lf
  let b ← checkLayer .polymorphic mid
  let c ← checkLayer .coc coc
  let first ← extension lf mid
  let second ← extension mid coc
  let direct ← extension lf coc
  carry first common
  carry second (common ++ overTypes)
  carry direct common
  carry (first.comp second) common
  return a + b + c

end Mettapedia.Validation.GSLT.FormationProfiles
