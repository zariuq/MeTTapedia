module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

/-!
# Applying imported theories to previously selected arguments

Resolve formal parameters where the theory is declared. Evaluate actual
arguments in the caller's scope. Both use the same instance counter and
sharing rules as local applications. In particular an imported extension
receives its argument's declaration sites, including judgments and formation
blocks that are absent from an ordinary grammar.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryArguments

open LbnfDecode (Decode)
open ParametricAssembly (Plan Build Calls Source resolve enter)
open MovementTelescopes (BlockAt Site Selection)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

structure Binding where
  key : Path
  invoke : List Plan → Build Plan

abbrev Scope := List (Path × Binding)

def find (scope : Scope) (path : Path) : Decode Binding :=
  match scope.lookup path with
  | none => throw s!"unknown theory {path}"
  | some value => return value

def calls (scope : Scope) : Calls := fun path args =>
  match scope.lookup path with
  | none => ParametricAssembly.environment [] [] path args
  | some c => c.invoke args

def requirement (scope : Scope) (x : Param) : Decode Param := do
  return ⟨x.name,(← find scope x.theory).key⟩

def bindTheory (visit : ParametricAssembly.Visit) (file : Option String) (scope : Scope)
    (t : Theory) : Decode Scope := do
  let requirements ← t.params.mapM (requirement scope)
  unless (requirements.map Param.name).Nodup do throw s!"duplicate theory parameter in {t.name}"
  let key := file.toList ++ [t.name]
  let binding : Binding := ⟨key,visit key t requirements (calls scope)⟩
  return ([t.name],binding) :: scope

abbrev Library := List (String × Source Atom)

def bindingsWith (visit : ParametricAssembly.Visit) (lib : Library) :
    Nat → Option String → ModuleData → Decode Scope
  | 0,_,_ => throw "cyclic dependency between modules"
  | n+1,file,m => do
    unless (m.imports.map Import.qualifier).Nodup do throw "duplicate import qualifier"
    unless (m.theories.map Theory.name).Nodup do throw "duplicate theory"
    let mut scope : Scope := []
    for i in m.imports do
      let some d := lib.lookup i.file | throw s!"missing dependency {i.file}"
      let imported ← bindingsWith visit lib n (some i.file) d.spine
      for (key,binding) in imported do
        if key.length == 1 then scope := (i.qualifier :: key,binding) :: scope
    m.theories.foldlM (bindTheory visit file) scope

def bindings := bindingsWith ParametricAssembly.invoke

def node (lib : Library) (root : Source Atom) (i : ParametricAssembly.Instance) :
    Decode (ParametricAssembly.Link × ParametricAssembly.Layer BlockAt) := do
  let (file,name) ← match i.target with
    | [t] => pure (root,t)
    | [f,t] => do
      let some mod := lib.lookup f | throw s!"missing dependency {f}"
      pure (mod,t)
    | _ => throw s!"unknown theory {i.target}"
  let some bs := file.blocks.lookup name | throw s!"no declaration for {i.target}"
  return (⟨i.id,i.parents⟩,.own (MovementTelescopes.numberBlocks name bs))

/-- The order used to qualify homonymous declarations is the order of
instantiation across modules. Recover the file component after qualification
so that ordinals never depend on the name an importer chose locally. -/
def located (p : Plan) (s : Site) : Decode Site := do
  let some inst := p.parts.find? (·.id == s.origin.instanceIndex)
    | throw "missing theory application"
  match inst.target with
  | [file,_] => return {s with origin := {s.origin with imports := [(file,inst.id)]}}
  | [_] => return s
  | _ => throw "malformed theory path"

theorem location {p : Plan} {s t : Site} (h : located p s = .ok t) :
    t.statement = s.statement ∧ t.origin.instanceIndex = s.origin.instanceIndex ∧
    t.origin.owner = s.origin.owner ∧ t.origin.block = s.origin.block ∧
    t.origin.position = s.origin.position := by
  unfold located at h
  split at h
  · split at h <;> first | contradiction | cases h; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

abbrev Reader := MovementTelescopes.Origin → Atom → Decode MovementTelescopes.Declarations

/-- Both passes traverse the same selected occurrences. The first gathers
formation directives. The second uses their interpretation at each site. -/
structure Selected where
  blocks : List Atom
  read : Reader → Decode Selection

def fromPlan (p : Plan) (plan : ParametricAssembly.Entry BlockAt)
    (read : Reader) : Decode Selection := do
  let ds ← MovementTelescopes.foldLayers read MovementTelescopes.combine [] 1 [] plan
  let names ← MovementTelescopes.qualifiedSites [] plan ds.sites
  let sites ← names.mapM (located p)
  if unique : (sites.map Site.origin).Nodup then
    return ⟨⟨JudgmentTelescopes.locate 0 ds.parts,sites⟩,plan.target,unique⟩
  else throw "repeated declaration position"

def select (library : JudgmentTelescopes.Library) (tree : Atom) (name : Option String) :
    Decode Selected := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  let lib ← library.mapM fun (key,file) => return (key,← ParametricAssembly.decompose file)
  let root ← MovementTelescopes.scopedSource tree name
  let some (path,args) := (MovementTelescopes.choosing root.spine name).entry
    | throw "missing entry theory"
  let scope ← bindings lib (lib.length + 1) none root.spine
  let p ← (resolve (calls scope) [] (.apply path args)).run' 0
  let plan := ParametricAssembly.Entry.mk path (← p.parts.mapM (node lib root)) p.checks
  let blocks ← MovementTelescopes.foldLayers (fun _ b => pure [b]) List.flatten [] 1 [] plan
  return ⟨blocks, fromPlan p plan⟩

def closed (library : JudgmentTelescopes.Library) (tree : Atom) (name : Option String) :
    Decode Selected := do
  let plan ← MovementTelescopes.selected tree name
  let blocks ← MovementTelescopes.foldLayers (fun _ b => pure [b]) List.flatten library
    (library.length + 1) [] plan
  return ⟨blocks,fun read => MovementTelescopes.selectUsing read library tree name⟩

#print axioms location

end Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryArguments
