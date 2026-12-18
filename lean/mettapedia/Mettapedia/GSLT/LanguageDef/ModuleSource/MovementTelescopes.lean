module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementDeclarations

/-!
# Selecting movement and inference declarations together

An occurrence retains the import chain, the selected application of
its theory, and the block and statement positions within that theory.
Applications with identical spelling can have different positions.
Shared applications appear once in the plan.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list)
open JudgmentTelescopes (Library Section Rule)

structure Origin where
  imports : List (String × Nat)
  instanceIndex : Nat
  owner : String
  block : Nat
  position : Nat
  deriving DecidableEq, Repr

inductive Statement where
  | inference (r : Rule)
  | movement (m : Movements.Movement)

def Statement.name : Statement → String
  | .inference r => r.name
  | .movement m => m.label

structure Site where
  origin : Origin
  statement : Statement
  afterObjects : Nat

structure Declarations where
  parts : List Section := []
  sites : List Site := []

def objects (xs : List Section) : Nat := xs.countP fun
  | .objects _ => true
  | _ => false

def shift (k : Nat) (s : Site) : Site :=
  {s with afterObjects := k + s.afterObjects}

def combine : List Declarations → Declarations
  | [] => {}
  | d :: ds =>
    let tail := combine ds
    ⟨d.parts ++ tail.parts,d.sites ++ tail.sites.map (shift (objects d.parts))⟩

theorem combined_origins (xs : List Declarations) :
    (combine xs).sites.map Site.origin = xs.flatMap (fun x => x.sites.map Site.origin) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [combine,List.map_map,Function.comp_def,shift]
    exact ih

def sectionAt (whereAt : Origin) (b : Atom) : Decode Declarations := do
  match ← node b with
  | ("BInferences",[items]) =>
    let entries ← (← Judgments.Notation.inferences items).mapM JudgmentTelescopes.rule
    return {sites := entries.zipIdx.map fun (r,i) =>
      ⟨{whereAt with position := i},.inference r,0⟩}
  | ("BRewrites",[items]) | ("BEquations",[items]) =>
    let entries ← (← list items).zipIdx.mapM fun (item,i) => do
      let r ← Movements.movement whereAt.owner i item
      return Site.mk {whereAt with position := i} (.movement r) 0
    return {sites := entries}
  | _ => return {parts := [← JudgmentTelescopes.sectionOf b]}

structure BlockAt where
  owner : String
  position : Nat
  syntaxTree : Atom

def selected (root : Atom) (name : Option String) :
    Decode (ParametricAssembly.Entry BlockAt) := do
  let src ← ParametricAssembly.decompose root
  let spine := match name with
    | none => src.spine
    | some t => {src.spine with entry := some ([t],[])}
  let blocks := src.blocks.map fun (owner,items) =>
    (owner,items.zipIdx.map (fun (item,i) => BlockAt.mk owner i item))
  ParametricAssembly.plan ⟨spine,blocks⟩

def layers (library : Library) :
    Nat → List (String × Nat) → ParametricAssembly.Entry BlockAt → Decode Declarations
  | 0,_,_ => throw "cyclic dependency between theories"
  | n+1,history,entry => do
    let parts ← entry.occurrences.mapM fun (link,sectionData) => do
      let i := link.id
      match sectionData with
      | .own blocks =>
        return combine (← blocks.mapM fun b =>
          sectionAt ⟨history,i,b.owner,b.position,0⟩ b.syntaxTree)
      | .imported file name =>
        let some tree := library.lookup file | throw s!"missing dependency {file}"
        layers library n (history ++ [(file,i)]) (← selected tree (some name))
    return combine parts

structure Selection extends Declarations where
  target : Path
  distinct : (sites.map Site.origin).Nodup

def select (library : Library) (root : Atom) (name : Option String := none) :
    Decode Selection := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  let plan ← selected root name
  let ds ← layers library (library.length + 1) [] plan
  if unique : (ds.sites.map Site.origin).Nodup then
    return ⟨{ds with parts := JudgmentTelescopes.locate 0 ds.parts},plan.target,unique⟩
  else throw "repeated declaration position"

theorem same_origin (s : Selection) (i j : Fin s.sites.length)
    (same : (s.sites.get i).origin = (s.sites.get j).origin) : i = j := by
  let xs := s.sites.map Site.origin
  let a : Fin xs.length := ⟨i.val,by simp [xs]⟩
  let b : Fin xs.length := ⟨j.val,by simp [xs]⟩
  have eq : xs.get a = xs.get b := by simpa [a,b,xs] using same
  have atIndex : Function.Injective xs.get := List.nodup_iff_injective_get.mp s.distinct
  have sameValue := congrArg Fin.val (atIndex eq)
  exact Fin.ext sameValue

end Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes.same_origin
