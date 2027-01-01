module

public import Mettapedia.Validation.GSLT.TelescopeRecordTerms

/-!
# Registered telescopes and declaration origins

The field names of the selected spelling accompany the resolved field
types. A family and an operation can have the same spelling. Registration
order and role distinguish them. Input and output positions belong to
one ordered telescope, so an output can mention a preceding output.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TelescopeRecord

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open FamilyRecord (array tag kind)
open LbnfDecode (Decode)
open ModuleGrammar (Files)

open Mettapedia.GSLT.LanguageDef.ContextualOperationDeclarations (Argument)
open Mettapedia.GSLT.LanguageDef.DependentSignatures (Profile)

def locals (args : List Argument) : Json :=
  array (args.map fun a => toJson (a.locals.map (·.name)))

def observation : Judgments.Observation → String
  | .ordinary => "ordinary"
  | .step => "step"
  | .equation => "equation"
  | .path => "path"

/-- The recorded mode keeps a reachability query distinct from a single step. -/
theorem observation_injective : Function.Injective observation := by
  intro a b
  cases a <;> cases b <;> simp [observation]

def profileData (vocabulary : Symbols) (role name : String) (names : List String)
    (binders : Json) (p : Profile Tower.Head) : Decode Json := do
  let columns ← fields vocabulary names p.arguments
  let out ← sort vocabulary (roles names) p.result
  return array [.str role,.str name,columns,out,binders]

variable (e : Entry)

def profile (key : DeclName) (p : Profile Tower.Head) : Decode Json := do
  let (role,name,names,binders) ← match e.symbols.find?
      (fun s => ConstructorNames.key e.symbols s == key) with
    | some s =>
      let args := s.active.operation.arguments
      let role := if (Motion.nominalName? s.label).isSome then "reserved" else match s.kind with
        | .family => "family"
        | .operation => "operation"
      pure (role,s.label,args.map (·.name),locals args)
    | none =>
      let names := (List.range p.arity).map (fun i => s!"p{i}")
      pure ("reserved",key.toString,names,array (List.replicate p.arity (array [])))
  profileData (symbols e) role name names binders p

def mode (j : Declaration) : Decode Json := do
  let args := j.header.fields
  let columns ← fields (symbols e) (args.map (·.name)) j.telescope
  return array [.str j.header.name,.str (observation j.header.observation),
    toJson j.header.inputs.length,columns,locals args]

variable (c : Checked)

def role : MovementTelescopes.Statement → String
  | .inference _ => "inference"
  | .movement m => if m.producesEquation then "equation" else "rewrite"

def locations (t : Motion.Theory) : Json :=
  let first := (program t.entry).profiles.length + t.judgments.length
  let rec ranges (start : Nat) : List (MovementTelescopes.Site × Motion.Scheme t.judgments) → List Json
    | [] => []
    | (site,s) :: tail =>
      let o := site.origin
      let count := s.formation.length
      let row := array [.str site.statement.name,toJson o.imports,toJson o.instanceIndex,.str o.owner,
        toJson o.block,toJson o.position,toJson site.afterObjects,toJson start,toJson count,
        .str (role site.statement)]
      row :: ranges (start+count) tail
  array (ranges first (t.source.sites.zip t.sites))

/-- The head, the field and the number of binders above each position. -/
def positions : Json :=
  array ((IndCompiler.Contextual.positions c.program.source).map fun (_,p) =>
    array [.str p.head,toJson p.slot,toJson p.width])

def header (owner : String) : Decode (List (String × Json)) := do
  let t := c.theory
  let profiles ← (program t.entry).profiles.mapM fun (key,p) => profile t.entry key p
  let modes ← t.judgments.mapM (mode t.entry)
  return [("owner",.str owner),("target",toJson t.source.target),
    ("profiles",array profiles),("judgments",array modes),("sites",locations t),
    ("positions",positions c)]

end Mettapedia.Validation.GSLT.TelescopeRecord
