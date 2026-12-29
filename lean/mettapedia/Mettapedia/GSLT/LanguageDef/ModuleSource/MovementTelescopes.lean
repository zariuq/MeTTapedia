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
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)

structure Origin where
  imports : List (String × Nat)
  instanceIndex : Nat
  owner : String
  block : Nat
  position : Nat
  /-- Alternative typed readings of one declaration retain its source position. -/
  reading : Nat := 0
  deriving DecidableEq, Repr

/-- A family-valued binder such as p : Pair(Nat,Expr) needs an applied
type. Ordinary annotations retain their original syntax. The subsequent
formation pass resolves both in the same dependent telescope. -/
structure Movement where
  label : String
  context : List (String × (TypeExpr ⊕ InductiveSyntax.Term))
  premises : List (ParametricDecode.Hypothesis TypeExpr)
  producesEquation : Bool
  left : Pattern
  right : Pattern
  localSorts : JudgmentTelescopes.LocalSorts := []
  deriving DecidableEq

def Movement.ofSyntax (r : Movements.Movement) : Movement :=
  ⟨r.label,r.context.map (Prod.map id Sum.inl),r.premises,r.producesEquation,r.left,r.right,[]⟩

def Movement.simpleField : String × (TypeExpr ⊕ InductiveSyntax.Term) → Option (String × TypeExpr)
  | (x,.inl a) => some (x,a)
  | (_, .inr _) => none

def Movement.ordinary? (r : Movement) : Option Movements.Movement := do
  guard r.localSorts.isEmpty
  let ctx ← r.context.mapM simpleField
  return ⟨r.label,ctx,r.premises,r.producesEquation,r.left,r.right⟩

theorem Movement.recover (r : Movements.Movement) : (ofSyntax r).ordinary? = some r := by
  obtain ⟨name,ctx,ps,kind,l,h⟩ := r
  have same : (ctx.map (Prod.map id Sum.inl)).mapM simpleField = some ctx := by
    induction ctx with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.mapM_cons,ih]
      rfl
  simp only [ofSyntax,ordinary?,same]
  rfl

inductive Statement where
  | inference (r : Rule)
  | movement (m : Movement)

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

def sectionUsing (rule : Atom → Decode Rule) (whereAt : Origin) (b : Atom) :
    Decode Declarations := do
  match ← node b with
  | ("BInferences",[items]) =>
    let entries ← (← Judgments.Notation.inferences items).mapM rule
    return {sites := entries.zipIdx.map fun (r,i) =>
      ⟨{whereAt with position := i},.inference r,0⟩}
  | ("BRewrites",[items]) | ("BEquations",[items]) =>
    let entries ← (← list items).zipIdx.mapM fun (item,i) => do
      let r ← Movements.movement whereAt.owner i item
      return Site.mk {whereAt with position := i} (.movement (.ofSyntax r)) 0
    return {sites := entries}
  | _ => return {parts := [← JudgmentTelescopes.sectionOf b]}

abbrev sectionAt := sectionUsing JudgmentTelescopes.rule

structure BlockAt where
  owner : String
  position : Nat
  syntaxTree : Atom

/-- An explicit selection takes precedence over the file entry.
The only implicit entry is a sole theory without supplied arguments. -/
def choosing (m : ModuleData) (name : Option String) : ModuleData :=
  {m with entry := match name, m.entry, m.theories with
    | some t, _, _ => some ([t],[])
    | none, none, [t] => some ([t.name],[])
    | _, _, _ => m.entry}

def numberBlocks (owner : String) (items : List Atom) : List BlockAt :=
  items.zipIdx.map fun (item,i) => ⟨owner,i,item⟩

def numbered (src : ParametricAssembly.Source Atom) (name : Option String) :
    ParametricAssembly.Source BlockAt :=
  ⟨choosing src.spine name,src.blocks.map fun (owner,items) => (owner,numberBlocks owner items)⟩

/-- Select the source before numbering its blocks. Both the local and
the imported-argument readings use this scope. The dependency table,
the entry and its actual arguments remain those of the original file. -/
def scopedSource (root : Atom) (name : Option String) : Decode (ParametricAssembly.Source Atom) := do
  let original ← ParametricAssembly.headers root
  let some (target,args) := (choosing original name).entry | throw "missing entry theory"
  let retained ← TheorySelection.retain root target args
  let visible ← ParametricAssembly.decompose retained
  return {visible with spine := {original with theories := visible.spine.theories}}

def selected (root : Atom) (name : Option String) :
    Decode (ParametricAssembly.Entry BlockAt) := do
  ParametricAssembly.plan (numbered (← scopedSource root name) name)

/-- Both a declaration reader and a pass collecting calls before resolving
their variadic fields must see the same import history and block order. -/
def foldLayers {S : Type} (read : Origin → Atom → Decode S) (merge : List S → S)
    (library : Library) :
    Nat → List (String × Nat) → ParametricAssembly.Entry BlockAt → Decode S
  | 0,_,_ => throw "cyclic dependency between theories"
  | n+1,history,entry => do
    let parts ← entry.occurrences.mapM fun (link,sectionData) => do
      let i := link.id
      match sectionData with
      | .own blocks =>
        return merge (← blocks.mapM fun b =>
          read ⟨history,i,b.owner,b.position,0,0⟩ b.syntaxTree)
      | .imported file name =>
        let some tree := library.lookup file | throw s!"missing dependency {file}"
        foldLayers read merge library n (history ++ [(file,i)]) (← selected tree (some name))
    return merge parts

abbrev layers := foldLayers sectionAt combine

/-- Absolute instance order in the emitting program. Imported applications
can introduce more than one declaration layer. Keep the whole import path
when numbering them, including the applications evaluated before a join. -/
abbrev InstanceKey := List (String × Nat) × Nat

def instanceOrder (library : Library) :
    Nat → List (String × Nat) → ParametricAssembly.Entry BlockAt → Decode (List InstanceKey)
  | 0,_,_ => throw "cyclic dependency between theories"
  | n+1,history,entry => do
    let layers ← (entry.nodes.mergeSort (fun a b => a.1.id ≤ b.1.id)).mapM fun (link,layer) =>
      match layer with
      | .own _ => pure [(history,link.id)]
      | .imported file name => do
        let some t := library.lookup file | throw s!"missing dependency {file}"
        instanceOrder library n (history ++ [(file,link.id)]) (← selected t (some name))
    return layers.flatten

def Origin.instanceKey (o : Origin) : InstanceKey := (o.imports,o.instanceIndex)

/-- Every checked reading of one clause has the same written address. -/
def Origin.written (o : Origin) : Origin := {o with reading := 0}

def Statement.kind : Statement → Nat
  | .inference _ => 0
  | .movement m => if m.producesEquation then 1 else 2

def sameStatement : Statement → Statement → Bool
  | .movement a,.movement b => decide (a = b)
  | .inference a,.inference b =>
    decide (a.name = b.name ∧ a.arguments = b.arguments ∧ a.localSorts = b.localSorts ∧
      a.premises = b.premises ∧ a.conclusion = b.conclusion)
  | _,_ => false

/-- A common origin contributes once. Two different uses of a name in
one instance must agree. Independent rule declarations remain distinct. -/
def distinctSites (sites : List Site) : Decode (List Site) := do
  let mut seen : List Site := []
  for s in sites do
    let prior := seen.find? fun t => t.statement.name == s.statement.name &&
      t.origin.reading == s.origin.reading &&
      t.statement.kind == s.statement.kind &&
        (s.statement.kind == 0 || t.origin.instanceKey == s.origin.instanceKey)
    if let some t := prior then
      unless t.origin.instanceKey == s.origin.instanceKey && sameStatement t.statement s.statement do
        throw s!"a join of declarations that collide at {s.statement.name}"
    else
      seen := s :: seen
  return seen.reverse

def renameSite (tag : String) (s : Site) : Site :=
  match s.statement with
  | .movement m => {s with statement := .movement {m with label := tag}}
  | .inference _ => s

theorem renameSite_origin (tag : String) (s : Site) : (renameSite tag s).origin = s.origin := by
  unfold renameSite
  split <;> rfl

def qualifiedSites (library : Library) (plan : ParametricAssembly.Entry BlockAt)
    (sites : List Site) : Decode (List Site) := do
  if (sites.map (·.statement.name)).Nodup then return sites
  let unique ← distinctSites sites
  let names := (unique.filter (·.origin.reading == 0)).map (·.statement.name)
  if names.Nodup then return unique
  let mark := qualificationPrefix names
  let keys ← instanceOrder library (library.length + 1) [] plan
  unique.mapM fun s => do
    let .movement m := s.statement | return s
    if names.count m.label < 2 then return s
    let some i := keys.idxOf? s.origin.instanceKey | throw "missing declaration origin"
    let suffix := if m.producesEquation then "" else ":rewrite"
    return renameSite (mark ++ m.label ++ "@" ++ toString i ++ suffix) s

structure Selection extends Declarations where
  target : Path
  distinct : (sites.map Site.origin).Nodup

/-- Changing the block reader leaves application sharing, source
positions, declaration order and the full import traversal unchanged. -/
def selectUsing (sectionReader : Origin → Atom → Decode Declarations) (library : Library) (root : Atom)
    (name : Option String) : Decode Selection := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  let plan ← selected root name
  let ds ← foldLayers sectionReader combine library (library.length + 1) [] plan
  let sites ← qualifiedSites library plan ds.sites
  if unique : (sites.map Site.origin).Nodup then
    return ⟨⟨JudgmentTelescopes.locate 0 ds.parts,sites⟩,plan.target,unique⟩
  else throw "repeated declaration position"

def select (library : Library) (root : Atom) (name : Option String := none) :=
  selectUsing sectionAt library root name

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
