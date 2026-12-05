module

public import Mettapedia.Languages.Lean.ModuleManifest.ImportScope
public import Std.Data.HashMap.Lemmas

/-!
# First import occurrences that support a re-export

A witness is a list of positions in successive ordered headers. Suppressing
some public imports at the root filters witnesses by their first position
when imports strictly descend in a dependency order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.ExportSupport

open _root_.Lean (Name Import)

abbrev Headers := Name → Array Import
abbrev Enabled := Name → Nat → Bool

/-- Follow the named provider at each position and retain the actual flags,
with any requested changes to public visibility. -/
def readPath (header : Headers) (enabled : Enabled) (source : Name) :
    List Nat → Option (Name × List Import)
  | [] => some (source, [])
  | i :: rest => do
    let edge ← (header source)[i]?
    let (target, tail) ← readPath header enabled edge.module rest
    pure (target, { edge with isExported := edge.isExported && enabled source i } :: tail)

/-- Replay a public path from its ordered import occurrences. -/
def publicTarget (header : Headers) (enabled : Enabled) (source : Name) :
    List Nat → Option Name
  | [] => some source
  | i :: rest => do
    let edge ← (header source)[i]?
    if edge.isExported && enabled source i then
      publicTarget header enabled edge.module rest
    else none

/-- Public path checking observes the same re-export bit as the scope rules. -/
theorem publicTarget_eq (header : Headers) (enabled : Enabled) (source : Name) (path : List Nat) :
    publicTarget header enabled source path =
      (readPath header enabled source path).bind fun (target, imports) =>
        if ((.visible true true : ImportScope).followPath imports).reexports
        then some target else none := by
  have exports (imports : List Import) :
      ((.visible true true : ImportScope).followPath imports).reexports = imports.all (·.isExported) :=
    ImportScope.reexports_followPath _ _
  induction path generalizing source with
  | nil => rfl
  | cons i rest ih =>
    cases found : (header source)[i]? with
    | none => simp [publicTarget, readPath, found]
    | some edge =>
      simp only [publicTarget, readPath, found, ih]
      cases tail : readPath header enabled edge.module rest with
      | none => simp [tail]
      | some result =>
        rcases result with ⟨target, imports⟩
        cases exported : edge.isExported <;> cases enabled source i <;>
          simp [tail, exports, exported]

/-- A rank on the checked import snapshot. -/
def Descends (header : Headers) (rank : Name → Nat) : Prop :=
  ∀ (source : Name) (i : Nat) (edge : Import),
    (header source)[i]? = some edge → rank edge.module < rank source

def allEnabled : Enabled := fun _ _ => true

def omitAt (root : Name) (hidden : Nat → Bool) : Enabled :=
  fun source i => source != root || !hidden i

private theorem below_omit (header : Headers) {rank : Name → Nat} (descending : Descends header rank)
    {root source : Name} (below : rank source < rank root) (hidden : Nat → Bool) (path : List Nat) :
    publicTarget header (omitAt root hidden) source path =
      publicTarget header allEnabled source path := by
  induction path generalizing source with
  | nil => rfl
  | cons i rest ih =>
    have different : source ≠ root := fun equal => by subst source; exact Nat.lt_irrefl _ below
    cases found : (header source)[i]? with
    | none => simp [publicTarget, found]
    | some edge =>
      have lower := Nat.lt_trans (descending source i edge found) below
      simp [publicTarget, found, omitAt, allEnabled, different, ih lower]

/-- A path that starts at the edited root reaches the root only at its start. -/
theorem omit_publicTarget (header : Headers) {rank : Name → Nat} (descending : Descends header rank)
    (root : Name) (hidden : Nat → Bool) (i : Nat) (tail : List Nat) :
    publicTarget header (omitAt root hidden) root (i :: tail) =
      if hidden i then none else publicTarget header allEnabled root (i :: tail) := by
  cases found : (header root)[i]? with
  | none => cases hidden i <;> simp [publicTarget, found]
  | some edge =>
    have below := below_omit header descending (descending root i edge found) hidden tail
    cases blocked : hidden i <;> simp [publicTarget, found, omitAt, allEnabled, blocked, below]

/-- A direct occurrence supports a provider if it begins a public path to it. -/
def Supports (header : Headers) (root target : Name) (position : Nat) : Prop :=
  ∃ tail, publicTarget header allEnabled root (position :: tail) = some target

/-- Each reached provider points to its preceding import occurrence. Depth
strictly decreases when following these pointers back toward the root. -/
structure Predecessor where
  parent : Name
  slot : Nat
  depth : Nat
  deriving Inhabited

abbrev Column := Std.HashMap Name Predecessor

def publicEdge? (header : Headers) (source : Name) (i : Nat) : Option Name :=
  ((header source)[i]?.filter (·.isExported)).map (·.module)

private theorem publicTarget_cons (header : Headers) (source : Name) (i : Nat) (tail : List Nat) :
    publicTarget header allEnabled source (i :: tail) =
      (publicEdge? header source i).bind (fun next => publicTarget header allEnabled next tail) := by
  cases found : (header source)[i]? with
  | none => simp [publicTarget, publicEdge?, found]
  | some e => cases h : e.isExported <;> simp [publicTarget, publicEdge?, allEnabled, Option.filter, found, h]

/-- A public import path is a composition of partial lookups by header position. -/
theorem publicTarget_eq_foldlM (header : Headers) (source : Name) (path : List Nat) :
    publicTarget header allEnabled source path = path.foldlM (publicEdge? header) source := by
  induction path generalizing source with
  | nil => rfl
  | cons i tail ih => simp only [publicTarget_cons, List.foldlM_cons, Option.bind_eq_bind, ih]

private theorem publicTarget_append (header : Headers) (source : Name) (left right : List Nat) :
    publicTarget header allEnabled source (left ++ right) =
      (publicTarget header allEnabled source left).bind
        (fun next => publicTarget header allEnabled next right) := by
  simp only [publicTarget_eq_foldlM, List.foldlM_append, Option.bind_eq_bind]

def justified (header : Headers) (root : Name) (first : Nat) (column : Column)
    (target : Name) (row : Predecessor) : Bool :=
  publicEdge? header row.parent row.slot == some target &&
    (if row.parent == root then row.slot == first && row.depth == 1
     else column[row.parent]?.any fun parent => parent.depth + 1 == row.depth)

/-- A column starts at its direct occurrence, closes under public imports,
and supplies a locally checkable predecessor for each claimed provider. -/
def checkColumn (header : Headers) (root : Name) (first : Nat) (column : Column) : Bool :=
  ((publicEdge? header root first).all column.contains) &&
    column.toList.all fun (target, row) =>
      justified header root first column target row &&
        (header target).all fun edge => !edge.isExported || column.contains edge.module

private theorem supported_of_entry {header : Headers} {root : Name} {first : Nat} {column : Column}
    (checked : checkColumn header root first column = true) {target : Name} {row : Predecessor}
    (entry : column[target]? = some row) : Supports header root target first := by
  have listed := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr entry
  have good := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ listed)).1
  have pair := Bool.and_eq_true_iff.mp good
  have edge : publicEdge? header row.parent row.slot = some target := beq_iff_eq.mp pair.1
  by_cases atRoot : row.parent = root
  · have immediate : row.slot = first ∧ row.depth = 1 := by simpa [atRoot] using pair.2
    rw [atRoot, immediate.1] at edge
    refine ⟨[], ?_⟩
    rw [publicTarget_cons, edge]
    rfl
  · cases prior : column[row.parent]? with
    | none => simp [atRoot, prior] at pair
    | some parent =>
      have depth : parent.depth + 1 = row.depth := by simpa [atRoot, prior] using pair.2
      obtain ⟨tail, path⟩ := supported_of_entry checked prior
      refine ⟨tail ++ [row.slot], ?_⟩
      change publicTarget header allEnabled root ((first :: tail) ++ [row.slot]) = some target
      rw [publicTarget_append, path]
      change publicTarget header allEnabled row.parent [row.slot] = some target
      rw [publicTarget_cons, edge]
      rfl
termination_by row.depth

/-- An invariant preserved by public imports holds along every public path. -/
theorem publicTarget_induction {header : Headers} {holds : Name → Prop} {source target : Name}
    (closed : ∀ n, holds n → ∀ e ∈ header n, e.isExported = true → holds e.module)
    (member : holds source) (path : List Nat)
    (arrives : publicTarget header allEnabled source path = some target) : holds target := by
  induction path generalizing source with
  | nil => exact Option.some.inj arrives ▸ member
  | cons i tail ih =>
    cases found : (header source)[i]? with
    | none => simp [publicTarget, found] at arrives
    | some e =>
      cases exported : e.isExported with
      | false => simp [publicTarget, found, exported] at arrives
      | true =>
        exact ih (closed _ member e (Array.mem_of_getElem? found) exported)
          (by simpa [publicTarget, allEnabled, found, exported] using arrives)

/-- The accepted predecessor table contains exactly the providers reached
through this occurrence, including in graphs with shared dependencies. -/
theorem checkColumn_exact {header : Headers} {root target : Name} {first : Nat} {column : Column}
    (checked : checkColumn header root first column = true) :
    target ∈ column ↔ Supports header root target first := by
  constructor
  · intro member
    exact supported_of_entry checked (Std.HashMap.getElem?_eq_some_getElem member)
  · rintro ⟨tail, path⟩
    have conditions := Bool.and_eq_true_iff.mp checked
    rw [publicTarget_cons] at path
    cases start : publicEdge? header root first with
    | none => simp [start] at path
    | some n =>
      have seed : n ∈ column := by simpa [start] using conditions.1
      apply publicTarget_induction (holds := fun name => name ∈ column) _ seed tail
        (by simpa [start] using path)
      intro current member e occurs exported
      have listed := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
        (Std.HashMap.getElem?_eq_some_getElem member)
      have all := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp conditions.2 _ listed)).2
      simpa [exported] using Array.all_eq_true_iff_forall_mem.mp all e occurs

/-- Simultaneous visibility edits preserve precisely the providers with a
supporting first occurrence outside the selected set. -/
theorem reexport_after_omit_iff (header : Headers) {rank : Name → Nat}
    (descending : Descends header rank) (root target : Name) (hidden : Nat → Bool) :
    (∃ i tail, publicTarget header (omitAt root hidden) root (i :: tail) = some target) ↔
      ∃ i, hidden i = false ∧ Supports header root target i := by
  constructor
  · rintro ⟨i, tail, found⟩
    rw [omit_publicTarget header descending] at found
    cases blocked : hidden i with
    | false => exact ⟨i, blocked, tail, by simpa [blocked] using found⟩
    | true => simp [blocked] at found
  · rintro ⟨i, available, tail, found⟩
    exact ⟨i, tail, by rw [omit_publicTarget header descending]; simp [available, found]⟩

/-- A checked table predicts a batch edit from its surviving first positions. -/
theorem reexport_after_omit_iff_member (header : Headers) {rank : Name → Nat}
    (descending : Descends header rank) (root target : Name) (hidden : Nat → Bool)
    (columns : Nat → Column) (valid : ∀ i, checkColumn header root i (columns i) = true) :
    (∃ i tail, publicTarget header (omitAt root hidden) root (i :: tail) = some target) ↔
      ∃ i, hidden i = false ∧ target ∈ columns i := by
  simp only [reexport_after_omit_iff header descending, checkColumn_exact (valid _)]

end Mettapedia.Languages.Lean.ModuleManifest.ExportSupport
