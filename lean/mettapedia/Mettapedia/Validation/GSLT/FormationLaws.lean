module

public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPositions
public import Mettapedia.Validation.GSLT.FormationLawBoundary
public import Mettapedia.Validation.GSLT.FormationLawControls
public import Mettapedia.Validation.GSLT.FormationLawInputs

/-!
# Checking applications from the authored formation corpus
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationLaws.Inventory

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws

open ModuleGrammar (Files)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Judgments (Declaration Inference)

/-- The three groups take separate grammar inputs, including their
own import libraries. The checks run after selection and assembly. -/
inductive Selection where
  | witness
  | irrelevance
  | base
  | extended
  | joined
  | unmarked
  | hypothetical
  deriving Repr, DecidableEq

def name : Selection → String
  | .witness => "Witness"
  | .irrelevance => "Irrelevance"
  | .base => "Base"
  | .extended => "Extended"
  | .joined => "Joined"
  | .unmarked => "Source"
  | .hypothetical => "Beta"

/-- Original inferences, promoted equations and total instructions. -/
def counts : Selection → Nat × Nat × Nat
  | .witness => (17,1,18)
  | .irrelevance => (17,2,19)
  | .base => (7,5,13)
  | .extended => (8,5,14)
  | .joined => (9,6,16)
  | .unmarked => (5,0,7)
  | .hypothetical => (4,1,5)

structure Observation where
  original : List Inference
  declarations : List Declaration
  promoted : List Record
  objects : List Equation
  movements : List RewriteRule
  deriving DecidableEq

def observe (p : Program) : Observation :=
  ⟨p.original,p.declarations,p.conversions,(language p.rows).equations,
    (language p.rows).rewrites⟩

def verify (pick : Selection) (p : Program) : Except String Unit := do
  let actual := (p.original.length,p.conversions.length,p.signature.rules.length)
  unless actual == counts pick do throw s!"unexpected inventory for {name pick}, {actual}"
  unless p.unchanged do throw s!"an inference body changed its collection reading in {name pick}"
  if pick = .witness || pick = .irrelevance then
    unless Boundary.both p do throw "the raw beta matcher lost the distinguishing instances"
  match pick with
  | .witness => Beta.checkBeta p
  | .irrelevance => Beta.checkBeta p *> Beta.checkIrrelevance p
  | .base | .extended => Controls.base p
  | .joined => Controls.base p *> Controls.joined p
  | .unmarked => Controls.Older.structural p
  | .hypothetical => Controls.Older.beta p

def inspect (files : Files ModuleGrammar.Proofs.Authored) (pick : Selection) :
    Except String Observation := do
  let docs := selectEntry files (some (name pick))
  let p ← prepare docs
  unless p.rows.length = p.input.family.signature.equations.length do
    throw s!"unexpected alternatives for {name pick}"
  verify pick p
  return observe p

def fromGrammar (files : Files Atom) (pick : Selection) : Except String Observation := do
  let some docs := ModuleGrammar.Proofs.decode files | throw "cannot read the judgment family"
  inspect docs pick

end Mettapedia.Validation.GSLT.FormationLaws.Inventory
