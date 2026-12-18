module

public import Mettapedia.GSLT.LanguageDef.SortRenaming
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports

/-!
# Exporting a parametric signature

The source has already distinguished each local sort parameter from
every global sort head. Renaming a global therefore leaves the scheme's
parameter telescope unchanged, including where spellings coincide.
The constructor, relation and rule orders are retained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricExports

open Parametric
open ParametricDecode (Family Context Declarations heads)
open ParametricImports (labels moveRule moveJudgment)
open LbnfDecode (Decode node list token)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeDecl)

def family (f : String → String) (s : Family) : Family :=
  {s with head := {s.head with name := f s.head.name}}

private theorem lookup {fs : List Family} (unique : (labels fs).Nodup) {s : Family}
    (member : s ∈ fs) : heads fs s.head.name = some s.names.length := by
  induction fs with
  | nil => cases member
  | cons g gs ih =>
    simp only [labels,List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp member with rfl | later
    · simp [heads]
    · have ne : g.head.name ≠ s.head.name := fun eq =>
        unique.1 (eq.symm ▸ List.mem_map_of_mem later)
      simpa [heads,ne] using ih unique.2 later

def image (fs : List Family) (f : String → String)
    (ok : (labels (fs.map (family f))).Nodup) :
    SortMap (heads fs) (heads (fs.map (family f))) where
  name := f
  image := by
    intro x n formed
    obtain ⟨entry,h,rfl⟩ := Option.map_eq_some_iff.mp formed
    have name : entry.head.name = x := by simpa using List.find?_some h
    subst x
    exact lookup ok (s := family f entry) (List.mem_map_of_mem (List.mem_of_find?_eq_some h))

variable {H K : Sorts}

def move {F : Type → Type} (ρ : SortMap H K)
    (action : ∀ {A B}, (A → B) → (F A → F B)) (s : Scheme H F) : Scheme K F :=
  ⟨s.names,s.distinct,action ρ.act s.body⟩

/-- Auxiliary dependency annotations on an ordinary import are written
in its original vocabulary. The typed parameters of a source scheme
retain their lexical scope. -/
def rule (old target : String) (ρ : SortMap H K)
    (s : Scheme H ParametricDecode.Rule) : Scheme K ParametricDecode.Rule :=
  let written := move ρ moveRule s
  let spec := if old ∈ s.names then s.body.bindings else s.body.bindings.map fun sp =>
    { sp with dependencies := sp.dependencies.map fun e => (e.1, e.2.map (renameType old target)) }
  {written with body := {written.body with bindings := spec}}

def transport (old target : String) (ρ : SortMap H K) (ds : Declarations H) : Declarations K :=
  ⟨ds.constructors.map (move ρ Constructor.map),
   ds.judgments.map (move ρ moveJudgment),
   ds.rules.map (rule old target ρ)⟩

theorem rule_spelling (old target : String) (ρ : SortMap H K) (ds : Declarations H) :
    (transport old target ρ ds).rules.map (fun s => (s.body.label,s.names)) =
      ds.rules.map (fun s => (s.body.label,s.names)) := by
  simp [transport,rule,move,moveRule,Function.comp_def]

def rename (c : Context) (old target : String)
    (ok : (labels (c.families.map (family (renameName old target)))).Nodup) : Context :=
  ⟨_,transport old target (image c.families (renameName old target) ok) c.signature⟩

def publish (c : Context) (e : Export) : Decode Context := do
  let declared := (heads c.families e.sort).isSome
  match e.renamed with
  | none =>
    if declared then return c
    let extra := [Family.mk (TypeDecl.plain e.sort) []]
    if ok : (labels (ParametricImports.vocabulary [c] extra)).Nodup then
      return ParametricImports.link [c] extra ok {}
    throw s!"duplicate sort {e.sort}"
  | some target =>
    unless declared do throw s!"undeclared exported sort {e.sort}"
    if ok : (labels (c.families.map (family (renameName e.sort target)))).Nodup then
      return rename c e.sort target ok
    throw s!"conflicting exported sort {target}"

def exports (rows : Atom) : Decode (List Export) := do
  (← list rows).mapM fun a => do
    match ← node a with
    | ("ERow",[x]) => return ⟨← token x,none⟩
    | ("ERename",[x,y]) => return ⟨← token x,some (← token y)⟩
    | (tag,_) => throw s!"unexpected export {tag}"

/-- An export acts on exactly the declarations in scope at that point.
Consecutive ordinary blocks form one local signature. -/
inductive Action (α : Type) where
  | extend (blocks : α)
  | expose (e : Export)
  | replace (row : Replacement)

abbrev Piece := Action (List Atom)

def pieces : List Atom → Decode (List Piece)
  | [] => .ok []
  | b :: bs => do
    let tail ← pieces bs
    match ← node b with
    | ("BExports",[rows]) => return (← exports rows).map .expose ++ tail
    | ("BReplacements",[_]) =>
      let .replacements rows ← (LbnfDecode.block b).run' ("",0)
        | throw "expected constructor replacements"
      return rows.map .replace ++ tail
    | _ =>
      match tail with
      | .extend rest :: others => return .extend (b::rest) :: others
      | _ => return .extend [b] :: tail

#print axioms image
#print axioms rule_spelling

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricExports
