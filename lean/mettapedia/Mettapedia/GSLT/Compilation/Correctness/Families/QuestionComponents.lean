module

public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionRoutes
public import Mettapedia.GSLT.Compilation.Correctness.Families.QuestionContexts

/-!
# The origin of each part of a family question

A path can have ends in different languages. The hypotheses of a
sequent can also have distinct origins. Read each occurrence where
it was written and apply the composite action of its declared route,
retaining its local names until the contexts are joined.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.TypedDiagram

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Receiving (Plan Hop positive)
open IndCompiler.Contextual DependentJudgments
open LbnfDecode (Decode)
open SortReadback (bind_ok)

open QuestionContexts (Label Frame)
variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

structure LocalCall where
  context : List Atom
  assignments : Option (List Atom)
  predicate : Atom

def LocalCall.applied (f : LocalCall) : Atom :=
  match f.assignments with
  | none => f.predicate
  | some xs => .expression [.symbol "apply",.expression (.symbol "assignments" :: xs),f.predicate]

inductive Part
  | endpoint (site t x : Atom)
  | statement (site : Atom) (q : LocalCall)

namespace Part

def site : Part → Atom
  | .endpoint atSite .. | .statement atSite .. => atSite

def bindings : Part → List Atom
  | .endpoint .. => []
  | .statement _ f => f.context

def read (s : Submission) : Part → Decode s.Claim
  | .endpoint _ t x => Questions.between s.program t x t x
  | .statement _ c => Questions.sequent s.program c.context [] c.applied

/-- Caller slots are appended in source order. The newest slot has
index zero. A rigid object can itself occur in the type of another. -/
def labels (s : Submission) (p : Part) : Decode (List QuestionContexts.Label) := do
  let raw := match p with
    | .endpoint _ t x =>
      Atom.expression [.symbol "prove",.expression [.symbol "sorts",t,t],x,.symbol "~>*",x]
    | .statement _ c => .expression (c.context ++ [c.applied])
  let keys := ProviderTables.freshNames s.program.root raw
  let locals ← p.bindings.mapM fun row => do
    let [x,_] ← fields "binding" row | throw "expected a named caller slot"
    return Label.caller (← Questions.parameterName x)
  return locals.reverse ++ keys.map (fun x => QuestionContexts.Label.rigid x.2)

def pointAt (row : Atom) : Decode Part := do
  let [atSite,t,x] ← fields "at" row | throw "expected a stage, sort and term"
  return .endpoint atSite t x

def callAt (row : Atom) : Decode (Atom × LocalCall) := do
  match ← fields "at" row with
  | [s,q] => pure (s,⟨[],none,q⟩)
  | [s,.expression (.symbol "context" :: slots),q] => pure (s,⟨slots,none,q⟩)
  | [s,caller,q] => do
    let ctx :: params ← fields "into" caller | throw "missing caller context"
    pure (s,⟨← fields "context" ctx,some params,q⟩)
  | _ => throw "expected a judgment at a stage"

/-- A direct context keeps caller variables in order. Only an explicit
`into` supplies the extra formal assignment. -/
example (s q : Atom) (xs : List Atom) :
    callAt (.expression [.symbol "at",s,.expression (.symbol "context" :: xs),q]) =
      .ok (s,⟨xs,none,q⟩) := by rfl

example (s q : Atom) :
    (callAt (.expression [.symbol "at",s,.expression [.symbol "into"],q])).isOk = false := by rfl

def statementAt (row : Atom) : Decode Part := do
  let (s,q) ← callAt row
  return .statement s q

end Part

structure Arrival where
  source : Part
  visit : D.Visit
  route : D.depart source.site = .ok visit
  authorized : visit.certified D.rank
  original : visit.input.Claim
  read : Part.read visit.input source = .ok original
  tags : List QuestionContexts.Label
  named : Part.labels visit.input source = .ok tags
  measured : tags.length = original.val.depth

def arrive (p : Part) : Decode D.Arrival := do
  match path : D.depart p.site with
  | .error msg => throw msg
  | .ok v =>
    if laws : v.certified D.rank then
      readAt v path laws
    else throw "an interpretation on the route has no established image at this rank"
where
  readAt (v : D.Visit) (path : D.depart p.site = .ok v) (laws : v.certified D.rank) :
      Decode D.Arrival := do
    match read : Part.read v.input p with
    | .error msg => throw msg
    | .ok q =>
      match named : Part.labels v.input p with
      | .error msg => throw msg
      | .ok tags =>
        if ok : tags.length = q.val.depth then
          return ⟨p,v,path,laws,q,read,tags,named,ok⟩
        else throw "the local telescope and its labels differ"

theorem arrives {p : Part} {v : D.Arrival} (ok : D.arrive p = .ok v) : v.source = p := by
  unfold arrive at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  unfold arrive.readAt at ok
  repeat' first | contradiction | split at ok
  cases Except.ok.inj ok
  rfl

namespace Arrival

variable {D : TypedDiagram r lookup plan} (a : D.Arrival)

abbrev image := a.visit.via.action.claim a.original

def frame : Frame :=
  ⟨a.image.val.depth,a.image.val.context,fun j => a.tags.get (j.cast a.measured.symm)⟩

/-- A proof at the origin has an image whenever the selected
declaration maps carry the positive observations. -/
theorem received (ok : Positive.Family.answers a.visit.input.program a.original) :
    Positive.Family.answers D.receiver.program a.image :=
  a.visit.carry a.authorized a.original ok

end Arrival

#print axioms Arrival.received

end Mettapedia.GSLT.FamilyInterpretation.TypedDiagram
