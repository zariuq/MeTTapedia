module

public import Mettapedia.Machines.DependencyComponents
public import Mettapedia.Languages.Lean.Spec.SourcePermission
public import Mettapedia.Languages.Lean.Spec.SourceDeclarations
public import Mettapedia.Languages.Lean.Spec.ModuleStatementLinks

/-!
# Reconstructing earlier recursive groups

An import presents definitions individually. The dependency relation
uses their bodies in the provider's view. The current declaration is
a separate request, even when it is a simultaneous declaration. A
prior definition requiring a member of that request cannot be
licensed by merging the two groups.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Groups

open _root_.Lean (Name DefinitionVal DefinitionSafety)
open Lean4Lean
open Mettapedia.Machines.DependencyWalk
open ModuleSurface.Publication.Links (references)

/-- Projection labels participate in name resolution. Binder names
and source annotations do not denote declarations. -/
def namesIn : _root_.Lean.Expr → List Name
  | .const n _ => [n]
  | .proj n _ x => n :: namesIn x
  | .mdata _ x => namesIn x
  | .lam _ a b _ | .forallE _ a b _ | .app a b => namesIn a ++ namesIn b
  | .letE _ a v b _ => namesIn a ++ namesIn v ++ namesIn b
  | .lit .. | .sort .. | .bvar .. | .fvar .. | .mvar .. => []

variable {us : List Name} {k : Nat} {raw : _root_.Lean.Expr} {t : Expr}

theorem reader (ok : read us k raw = some t) : namesIn raw = references t := by
  induction raw generalizing k t <;> simp [read, bind] at ok
  case bvar => obtain ⟨_,rfl⟩ := ok; rfl
  case sort | const => obtain ⟨_,_,rfl⟩ := ok; rfl
  case lit => cases ok; rfl
  case mdata ih => exact ih ok
  case proj ih => obtain ⟨_,a,rfl⟩ := ok; simp only [namesIn, references, ih a]
  case letE hA hv hb =>
    obtain ⟨_,a,_,v,_,b,rfl⟩ := ok
    simp only [namesIn, references, hA a, hv v, hb b]
  all_goals
    rename_i ha hb
    obtain ⟨_,a,_,b,rfl⟩ := ok
    simp only [namesIn, references, ha a, hb b]

theorem explicit (e : Expr) : Permission.names e ⊆ references e := by
  induction e <;> simp [Permission.names, references] <;> grind

/-- All input names that are earlier, as yet uninstalled, and visible
from this provider. The library lookup is fixed throughout a pass. -/
structure Context where
  provider : Finset Name
  current : Finset Name
  installed : Finset Name
  lookup : Name → Option DefinitionVal

def Context.available (c : Context) : Finset Name :=
  c.provider.filter fun n => n ∉ c.current ∧ n ∉ c.installed ∧
    (c.lookup n).any (fun d => decide (d.safety ≠ .safe))

def Context.body (c : Context) (n : Name) : List Name :=
  ((c.lookup n).map (fun d => namesIn d.value)).getD []

def Context.dependencies (c : Context) (n : Name) : List Name :=
  ((c.lookup n).map (fun d => namesIn d.type ++ namesIn d.value)).getD []

def blocks (c : Context) (n : Name) :=
  compute c.body c.available [n]

theorem reconstructed (c : Context) (n : Name) :
    Partition c.body c.available (visited c.body c.available [n]).toFinset (blocks c n) :=
  classified _ _ _

variable {c : Context} {n a : Name} {block : List Name}

theorem earlier (group : block ∈ blocks c n) (here : a ∈ block) :
    a ∈ c.provider ∧ a ∉ c.current ∧ a ∉ c.installed ∧
      ∃ d, c.lookup a = some d ∧ d.safety ≠ .safe := by
  have reached := (reconstructed c n).cover a |>.mp
    (List.mem_flatten.mpr ⟨block,group,here⟩)
  have old := (reached_iff.mp (List.mem_toFinset.mp reached)).inside
  cases h : c.lookup a with
  | none => simp [Context.available, h] at old
  | some d => simpa [Context.available, h] using old

theorem same_group (group : block ∈ blocks c n) (here : a ∈ block) (b : Name) :
    b ∈ block ↔ Strong c.body c.available a b :=
  ((reconstructed c n).classes block group).2 a here b

/-- Companion lists are not grouping instructions. Replacing all of
them changes neither the domain nor any dependency edge. -/
def relabel (c : Context) (hints : Name → List Name) : Context :=
  { c with lookup := fun x => (c.lookup x).map fun d => {d with all := hints x} }

theorem independent (c : Context) (n : Name) (hints : Name → List Name) :
    blocks (relabel c hints) n = blocks c n := by
  have body : (relabel c hints).body = c.body := by
    funext i
    cases e : c.lookup i <;> simp [Context.body, relabel, e]
  have domain : (relabel c hints).available = c.available := by
    ext i
    cases e : c.lookup i <;> simp [Context.available, relabel, e]
  rw [blocks, body, domain, blocks]

/-- Reject an edge into the pending request even if it would otherwise
complete a strongly connected component. -/
def independentOfCurrent (c : Context) (block : List Name) : Bool :=
  block.all fun x => (c.dependencies x).all fun y => decide (y ∉ c.current)

theorem boundary :
    independentOfCurrent c block = false ↔
      ∃ x ∈ block, ∃ y ∈ c.dependencies x, y ∈ c.current := by
  simp [independentOfCurrent, List.all_eq_false]

theorem forward_body {d : DefinitionVal} {b : Name} (here : a ∈ block)
    (defn : c.lookup a = some d) (checked : read us k d.value = some t)
    (edge : b ∈ Permission.names t) (pending : b ∈ c.current) :
    independentOfCurrent c block = false := by
  apply boundary.mpr
  refine ⟨a, here, b, ?_, pending⟩
  simp only [Context.dependencies, defn, Option.map_some, Option.getD_some, reader checked]
  exact List.mem_append_right _ (explicit t edge)

/-- Even the least restrictive safety mode cannot turn a missing
constant into an allowed one. The failure survives unused arguments. -/
theorem cannot_read_later {env : Env} {later : Name}
    (checked : read us k raw = some t) (occurs : later ∈ Permission.names t)
    (absent : env.lookup later = none) (mode : DefinitionSafety) :
    Permission.rank mode < Permission.raw env raw := by
  by_contra! h
  obtain ⟨_,found,_⟩ := (Permission.direct_access checked mode).mp h later occurs
  rw [absent] at found
  contradiction

end Mettapedia.Languages.Lean.Spec.Source.Groups
