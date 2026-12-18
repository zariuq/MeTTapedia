module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JointVocabulary

/-!
# Resolving edits of a shared declaration

A module application sees only the declarations of the indicated
parents. The host checks the original object expressions with the
directives for indexed symbols assigned to the dependent reader.
The original site of an action is retained through imports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.JointDeclarations

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open JudgmentTelescopes (Section Library)
open LbnfDecode (Decode)
open ParametricAssembly (Link Layer Source)

abbrev Key := Option String × String
abbrev Instructions := List (Key × List Role)

def forFile (actions : Instructions) (file : Option String) : Projection :=
  fun owner => (actions.lookup (file,owner)).getD []

/-- A source definition can be applied several times. An edit of a
formal symbol must still act on the same components in each use.
A movement symbol may also be used in a judgment at another site. -/
def uniform (xs : Instructions) : Bool :=
  xs.all fun (k,rs) =>
    (rs.map (· == .inference)) == ((xs.lookup k).getD []).map (· == .inference)

theorem at_use {xs : Instructions} (checked : uniform xs) {file name rs}
    (used : ((file,name),rs) ∈ xs) :
    rs.map (· == .inference) = (forFile xs file name).map (· == .inference) :=
  beq_iff_eq.mp (List.all_eq_true.mp checked _ used)

abbrev Application := List Nat

/-- A lexical component retains the paths to its actual parents.
The first component of an import lives below its invocation. -/
structure ComponentAt where
  name : Application
  parents : List Application
  body : List Section

structure Result where
  names : Vocabulary := []
  components : List ComponentAt := []
  actions : Instructions := []

def Result.sections (output : Result) := output.components.flatMap ComponentAt.body

structure Component where
  part : Part
  source : Key ⊕ Result

def readComponent (path : List Nat) (active : Bool) (parents : Vocabulary)
    (c : Component) : Decode Result := do
  let name := path ++ [c.part.link.id]
  match c.source with
  | .inl key =>
    let side := if active then Role.object else Role.movement
    let issued ← c.part.body.foldlM (visit (path ++ [c.part.link.id]) side) {names := parents}
    let parents := c.part.link.parents.map (fun i => path ++ [i])
    return ⟨issued.names,[⟨name,parents,issued.sections⟩],[(key,issued.roles)]⟩
  | .inr child =>
    if active then
      let some root := child.components.getLast? | throw "empty imported application"
      return {child with components := child.components ++ [⟨name,[root.name],[]⟩]}
    return {child with names := child.names.map fun item => {item with body := .movement}
                       components := [⟨name,[],[]⟩]}

abbrev Store := List (Nat × Result)

def earlier (seen : Store) (i : Nat) : Decode Result :=
  match seen.lookup i with
  | some value => .ok value
  | none => .error "a parent application is missing or out of order"

def inheritedNames (seen : Store) (ids : List Nat) : Decode Vocabulary :=
  ids.foldlM (fun acc i => do join acc (← earlier seen i).names) []

def resolve (path : List Nat) (active : List Nat) (seen : Store) (c : Component) :
    Decode Store := do
  let i := c.part.link.id
  if (seen.lookup i).isSome then throw "two applications have the same origin"
  let result ← readComponent path (active.contains i) (← inheritedNames seen c.part.link.parents) c
  return (i,result) :: seen

/-- Issue in evaluation order and observe in the order of the
selected root. Strictly evaluated arguments can be unused. -/
def run (path order : List Nat) (checks : List (List Nat)) (nodes : List Component) : Decode Result := do
  let parts := nodes.map (fun x => (x.part.link.id,x.part))
  let chosen ← order.mapM fun i => do
    let some p := parts.lookup i | throw "missing component"
    return p
  let active := (selected chosen).map (·.link.id)
  let seen ← nodes.foldlM (resolve path active) []
  let (_,root) :: _ := seen | throw "empty application"
  let _ ← checks.mapM (inheritedNames seen)
  let visible ← order.mapM (earlier seen)
  return ⟨root.names,visible.flatMap Result.components,seen.flatMap (·.2.actions)⟩

def compute (lib : Library) :
    Nat → Option String → List Nat → Source Atom → ParametricAssembly.Entry Atom → Decode Result
  | 0,_,_,_,_ => .error "cyclic dependency between theories"
  | n+1,file,path,src,e => do
    let (_,plan) ← ParametricAssembly.applications src.spine
    let nodes ← e.nodes.mapM fun (link,data) => do
      match data with
      | .own blocks =>
        let some part := plan.parts.find? (·.id == link.id) | throw "unknown application"
        let [name] := part.target | throw "expected a local declaration"
        return Component.mk ⟨link,← localParts blocks⟩ (.inl (file,name))
      | .imported f name =>
        let some tree := lib.lookup f | throw s!"missing dependency {f}"
        let parsed ← ParametricAssembly.decompose tree
        let child := {parsed with spine := {parsed.spine with entry := some ([name],[])}}
        let result ← compute lib n (some f) (path ++ [link.id]) child (← ParametricAssembly.plan child)
        return Component.mk ⟨link,result.sections⟩ (.inr result)
    run path (ParametricAssembly.rootOrder e.links) e.checks nodes

def prepare (lib : Library) (src : Source Atom) (e : ParametricAssembly.Entry Atom) :
    Decode Result := do
  let available ← compute lib (lib.length + 1) none [] src e
  if uniform available.actions then return available
  throw "one lexical edit selects different kinds of declaration"

theorem prepared {lib src e result} (ok : prepare lib src e = .ok result) :
    uniform result.actions := by
  unfold prepare at ok
  obtain ⟨_,_,accepted⟩ := SortReadback.bind_ok ok
  split at accepted
  · obtain rfl := Except.ok.inj accepted
    assumption
  · contradiction

#print axioms at_use
#print axioms prepared

end Mettapedia.GSLT.LanguageDef.ModuleSource.JointDeclarations
