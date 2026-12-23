module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualPresentations
public import Mettapedia.GSLT.Compilation.Correctness.Binding.SourceOperands

/-! # Install a selected source with its declared relation providers -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SourceInstallation

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open DependentJudgments
open IndCompiler.Contextual
open LbnfDecode (Decode)
open SourceOperands (natural)
open Motion (Query)

def route (T : Motion.Theory) (side : String) : Atom → Decode PortProjection
  | .expression (.symbol key :: ty :: ports) => do
    unless key == side do throw "wrong endpoint direction"
    let output ← SourceOperands.typeOf T 0 [] ty
    match ports with
    | [.grounded (.int i)] => return ⟨output,none,[← natural (.grounded (.int i))]⟩
    | .grounded (.string f) :: slots =>
      let label := Pattern.literalHead f
      let some i := ConstructorNames.lookup T.entry.view .operation label
        | throw s!"unknown provider operation {f}"
      unless i.source.available && (Motion.nominalName? label).isNone do
        throw "unavailable provider operation"
      return ⟨output,some label,← slots.mapM natural⟩
    | _ => throw "expected a field or operation projection"
  | _ => throw "missing endpoint"

/-- A table key types its fields independently. A dependent relation
can use the row after conversion, even if the original index was written
using another representative. -/
def tuple (T : Motion.Theory) (ts : List (Term 0)) (xs : Atom) : Decode (List (Term 0)) := do
  let .expression (.symbol "tuple" :: fields) := xs | throw "missing provider tuple"
  unless ts.length == fields.length do throw "wrong tuple length"
  (ts.zip fields).mapM fun (a,x) => do return (← SourceOperands.endpoint T .nil [] a x).2.value

def service (T : Motion.Theory) : Atom → Decode Service
  | .expression (.symbol "relation-table" :: .grounded (.string name) ::
        .expression (.symbol "sorts" :: sorts) :: rows) => do
    let fields ← sorts.mapM (SourceOperands.typeOf T 0 [])
    return ⟨name,.table fields (← rows.mapM (tuple T fields))⟩
  | .expression [.symbol "relation-step",.grounded (.string name),
      .expression (.symbol "sorts" :: sorts),x,y] => do
    let fields ← sorts.mapM (SourceOperands.typeOf T 0 [])
    return ⟨name,.projected fields (← route T "from" x) (← route T "to" y)⟩
  | .expression [.symbol "collection-members",.grounded (.string name),
      .expression [.symbol "sorts",.expression [.symbol k,a],b]] => do
    let x ← SourceOperands.typeOf T 0 [] a
    unless x = (← SourceOperands.typeOf T 0 [] b) do throw "different element sorts"
    return ⟨name,.members (← SourceOperands.kind k) x⟩
  | _ => throw "expected a relation provider"

def selection (pick : Option String) (env : Atom) : Selection where
  name := pick
  advice := Motion.Binders.advise
  providers T := match env with
    | .symbol "relations" => pure []
    | .expression (.symbol "relations" :: rows) => rows.mapM (service T)
    | _ => throw "expected a relation environment"

/-- The search follows the declared types and the terms of its checks. A theory
without types still has judgments and rules to check. -/
def proposal (t : Motion.Theory) :=
  propose t.entry (Motion.allowanceFor t.entry t.declarations) t.declarations

/-- The selected source, parse and typed program belong to one installation.
An ordinary selection and a supplied indexed selection differ only in
the notation recorded by the caller. -/
structure Selected (s : Source) (p : ModuleGrammar.Reader.Parse) where
  stage : Installation
  checked : Installation.submit s p proposal = .ok stage

def Selected.submission {s : Source} {p : ModuleGrammar.Reader.Parse}
    (a : Selected s p) : Submission :=
  ⟨s,p,proposal,a.stage,a.checked⟩

abbrev Selected.program {s : Source} {p : ModuleGrammar.Reader.Parse}
    (a : Selected s p) := a.stage.program

def select (s : Source) (p : ModuleGrammar.Reader.Parse) : Decode (Selected s p) :=
  match ok : Installation.submit s p proposal with
  | .error msg => .error msg
  | .ok a => .ok ⟨a,ok⟩

def submit (s : Source) (p : ModuleGrammar.Reader.Parse) : Decode Submission :=
  (select s p).map Selected.submission

/-- Every checking path starts with this installation. The finite
formation proposal can fail to find a certificate. Such a failure makes
no claim about the existence of another reading. -/
def install (parser : ModuleGrammar.Reader) (input : ModuleGrammar.Files String)
    (pick : Option String) (p : ModuleGrammar.Reader.Parse) (env : Atom) :
    Decode Installation :=
  Installation.submit ⟨parser,input,selection pick env⟩ p proposal

end Mettapedia.GSLT.Compilation.Correctness.SourceInstallation
