module

public import Mettapedia.GSLT.Compilation.Correctness.DependentGuardReplay
public import Mettapedia.GSLT.Compilation.Correctness.DependentJudgmentSources
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedCompilation
public import Mettapedia.GSLT.Compilation.Correctness.DependentBranchesAtJoin

/-!
# A shared theory extended by judgments and by movement

The ordinary and dependent readings use a single application graph.
The ordinary declarations are checked together. The judgments have
the object vocabulary of their own applications and predecessors.
The result is independent of which side of a join was written first.

Only the judgments called by the movement need a declaration in its
ordinary sort language. The proof of a call may use additional judgments
with genuinely dependent fields. These fields are checked in their own
telescopes, including the types of their indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Files Reader)
open LbnfDecode (Decode)
open ParametricAssembly (Source)

def documents (lib : JudgmentTelescopes.Library) (src : Source Atom)
    (edits : JointDeclarations.Instructions) :
    Decode (Files Document) := do
  if (lib.map Prod.fst).Nodup then
    let supplied ← lib.mapM fun (f,tree) => do
      let roles := JointDeclarations.forFile edits (some f)
      return (f,← JointDeclarations.host roles (← ParametricAssembly.decompose tree))
    return ⟨supplied,← JointDeclarations.host (JointDeclarations.forFile edits none) src⟩
  else throw "duplicate dependency key"

/-- A query of the ordinary language can name a sort or a product of
ordinary sorts. The check is on the resolved receiver telescope. -/
def ordinarySort (l : LanguageDef.Source) : {n : Nat} → Term n → Option TypeExpr
  | _,.const (.str .anonymous name) => do
    guard (l.types.contains name)
    return .base name
  | _,.app (.const name) elem => do
    let k ←
      if name = ConstructorNames.collTyName .hashBag then some .hashBag
      else if name = ConstructorNames.collTyName .hashSet then some .hashSet
      else if name = ConstructorNames.collTyName .vec then some .vec
      else none
    return .collection k (← ordinarySort l elem)
  | _,.pi a b => return .arrow (← ordinarySort l a) (← ordinarySort l b)
  | _,_ => none

def arguments (l : LanguageDef.Source) : {n : Nat} → Context n → Option (List TypeExpr)
  | _,.nil => some []
  | _,.snoc Γ a => return (← arguments l Γ) ++ [← ordinarySort l a]

def relation (l : LanguageDef.Source) (L : Language) (name : String) : Decode LogicRelationDecl := do
  if name = "eq" then throw "eq is an intrinsic relation"
  let some j := L.judgments.find? (·.header.name == name) | throw s!"unknown guard {name}"
  let some fields := arguments l j.telescope
    | throw s!"{name} requires its dependent interface"
  return ⟨name,fields⟩

def asked : Premise → List String
  | .relationQuery name _ => [name]
  | .forAll _ _ p => asked p
  | _ => []

def interface (l : LanguageDef.Source) (L : Language) : Decode (List LogicRelationDecl) :=
  let names := l.rewrites.flatMap (fun r => r.premises.flatMap asked) ++
    l.equations.flatMap (fun e => e.premises.flatMap asked)
  names.eraseDups.mapM (relation l L)

structure Reading (files : Files Atom) where
  source : Source Atom
  parsed : ParametricAssembly.decompose files.main = .ok source
  layout : ParametricAssembly.Entry Atom
  plan : ParametricAssembly.plan source = .ok layout
  resolved : JointDeclarations.Result
  sharedNames : JointDeclarations.prepare files.library source layout = .ok resolved
  docs : Files Document
  projected : documents files.library source resolved.actions = .ok docs
  movement : ModuleGrammar.Entry
  host : ModuleGrammar.Entry.choose docs .nominal = some movement
  conditions : Language
  claims : Shared.compile layout.target resolved = .ok conditions
  relations : List LogicRelationDecl
  connected : interface movement.language conditions = .ok relations

def known {α : Type} (x : Decode α) : Decode {a // x = .ok a} :=
  match x with
  | .error msg => .error msg
  | .ok a => .ok ⟨a,rfl⟩

def selected {α : Type} (x : Option α) (why : String) : Decode {a // x = some a} :=
  match x with
  | none => .error why
  | some a => .ok ⟨a,rfl⟩

theorem known_at {α : Type} {x : Decode α} {a} (h : x = .ok a) :
    known x = .ok ⟨a,h⟩ := by subst x; rfl

theorem selected_at {α : Type} {x : Option α} {a} (h : x = some a) (why : String) :
    selected x why = .ok ⟨a,h⟩ := by subst x; rfl

def read (files : Files Atom) : Decode (Reading files) := do
  let ⟨src,parsed⟩ ← known (ParametricAssembly.decompose files.main)
  let ⟨e,plan⟩ ← known (ParametricAssembly.plan src)
  let ⟨resolved,linked⟩ ← known (JointDeclarations.prepare files.library src e)
  let ⟨docs,host⟩ ← known (documents files.library src resolved.actions)
  let ⟨movement,chosen⟩ ← selected (ModuleGrammar.Entry.choose docs .nominal)
    "invalid joint application of object declarations"
  let ⟨conditions,claims⟩ ← known (Shared.compile e.target resolved)
  let ⟨signatures,connected⟩ ← known (interface movement.language conditions)
  return ⟨src,parsed,e,plan,resolved,linked,docs,host,movement,chosen,
    conditions,claims,signatures,connected⟩

variable {files : Files Atom}

/-- Every compatible pair of elaborations is found by a single
pass over the application graph. Distinct parse trees can still
supply different readings. -/
theorem Reading.found (r : Reading files) : read files = .ok r := by
  simp only [read,known_at r.parsed,known_at r.plan,known_at r.sharedNames,known_at r.projected,
    selected_at r.host,known_at r.claims,known_at r.connected,bind,Except.bind]
  rfl

theorem Reading.unique (a b : Reading files) : a = b :=
  Except.ok.inj (a.found.symm.trans b.found)

theorem Reading.shared (r : Reading files) :
    r.source.spine.entry = r.movement.files.main.presentation.entry ∧
    r.source.spine.imports = r.movement.files.main.presentation.imports ∧
    List.Forall₂ JointDeclarations.Preserves
      r.source.spine.theories r.movement.files.main.presentation.theories := by
  obtain ⟨same,_⟩ := (ModuleGrammar.Entry.choose_iff ..).mp r.host
  have docs := r.projected
  unfold documents at docs
  split at docs
  · obtain ⟨_,_,parts⟩ := SortReadback.bind_ok docs
    obtain ⟨root,read,eq⟩ := SortReadback.bind_ok parts
    rw [← same,← Except.ok.inj eq]
    exact JointDeclarations.host_kept read
  · contradiction

theorem Reading.positions (r : Reading files) :
    r.movement.Selected .nominal ∧
      r.conditions.instructions.map Inference.label =
        (JudgmentTelescopes.inferences r.resolved.sections).map (·.name) :=
  ⟨((ModuleGrammar.Entry.choose_iff ..).mp r.host).2,Shared.order r.claims⟩

theorem Reading.at_action (r : Reading files) {file name rs}
    (used : ((file,name),rs) ∈ r.resolved.actions) :
    rs.map (· == .inference) =
      (JointDeclarations.forFile r.resolved.actions file name).map (· == .inference) :=
  JointDeclarations.at_use (JointDeclarations.prepared r.sharedNames) used

#print axioms Reading.found
#print axioms Reading.unique
#print axioms Reading.at_action
#print axioms Reading.shared
#print axioms Reading.positions

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Guards
