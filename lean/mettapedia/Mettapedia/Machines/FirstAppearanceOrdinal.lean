module

meta import Mettapedia.Tools.ExposedRepr
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Ordinals of first appearance

An ordinal book allocates one coordinate for each private name it sees.
Later occurrences reuse that coordinate; extending the run does not
change any earlier coordinate. Authored names and private ordinals have
disjoint constructors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.FirstAppearanceOrdinal

universe u
variable {Name : Type u} [DecidableEq Name]

inductive Coordinate (Name : Type u) where
  | authored (name : Name)
  | fresh (ordinal : Nat)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Machines.FirstAppearanceOrdinal.Coordinate

def remember (earlier : List Name) (name : Name) : List Name :=
  if name ∈ earlier then earlier else earlier ++ [name]

theorem remember_prefix (earlier : List Name) (name : Name) :
    earlier <+: remember earlier name := by
  unfold remember
  split
  · exact ⟨[], List.append_nil _⟩
  · exact ⟨[name], rfl⟩

theorem mem_remember (earlier : List Name) (name query : Name) :
    query ∈ remember earlier name ↔ query ∈ earlier ∨ query = name := by
  unfold remember
  split
  · rename_i occurs
    exact ⟨Or.inl, fun choice => choice.elim id (fun equal => equal.symm ▸ occurs)⟩
  · simp

theorem remember_nodup {earlier : List Name} (distinct : earlier.Nodup) (name : Name) :
    (remember earlier name).Nodup := by
  unfold remember
  split
  · exact distinct
  · rename_i new
    refine List.pairwise_append.mpr ⟨distinct, by simp, ?_⟩
    intro first member last atLast equal
    obtain rfl := List.mem_singleton.mp atLast
    exact new (equal ▸ member)

theorem scan_prefix (earlier source : List Name) : earlier <+: source.foldl remember earlier := by
  induction source generalizing earlier with
  | nil => exact ⟨[], List.append_nil _⟩
  | cons head tail ih => exact (remember_prefix earlier head).trans (ih (remember earlier head))

theorem mem_scan (earlier source : List Name) (query : Name) :
    query ∈ source.foldl remember earlier ↔ query ∈ earlier ∨ query ∈ source := by
  induction source generalizing earlier with
  | nil => simp
  | cons head tail ih => simp [List.foldl_cons, ih, mem_remember, or_assoc]

theorem scan_nodup {earlier : List Name} (distinct : earlier.Nodup) (source : List Name) :
    (source.foldl remember earlier).Nodup := by
  induction source generalizing earlier with
  | nil => exact distinct
  | cons head tail ih => exact ih (remember_nodup distinct head)

def book (authored source : List Name) : List Name :=
  (source.filter fun name => decide (name ∉ authored)).foldl remember []

theorem book_prefix (authored first more : List Name) :
    book authored first <+: book authored (first ++ more) := by
  unfold book
  rw [List.filter_append, List.foldl_append]
  exact scan_prefix _ _

theorem mem_book (authored source : List Name) (name : Name) :
    name ∈ book authored source ↔ name ∈ source ∧ name ∉ authored := by
  simp [book, mem_scan]

theorem book_nodup (authored source : List Name) : (book authored source).Nodup :=
  scan_nodup List.nodup_nil _

def encode (authored earlier : List Name) (name : Name) : Coordinate Name :=
  if name ∈ authored then .authored name else .fresh (earlier.idxOf name)

theorem authored_kept (authored earlier : List Name) {name : Name} (member : name ∈ authored) :
    encode authored earlier name = .authored name :=
  ite_eq_left member

theorem private_stable (authored : List Name) {short long : List Name} (extendsBook : short <+: long)
    {name : Name} (seen : name ∈ short) : encode authored long name = encode authored short name := by
  simp only [encode, extendsBook.idxOf_eq_of_mem seen]

/-- The ordinal cannot identify two different supported names. An absent
name is not a valid query of this compiled book. -/
theorem coordinate_injective (authored earlier : List Name) {first second : Name}
    (seenFirst : first ∈ authored ∨ first ∈ earlier) (seenSecond : second ∈ authored ∨ second ∈ earlier)
    (same : encode authored earlier first = encode authored earlier second) : first = second := by
  by_cases permanent₁ : first ∈ authored <;> by_cases permanent₂ : second ∈ authored
  · simpa [encode, permanent₁, permanent₂] using same
  · simp [encode, permanent₁, permanent₂] at same
  · simp [encode, permanent₁, permanent₂] at same
  · have ordinal : earlier.idxOf first = earlier.idxOf second := by
      simpa [encode, permanent₁, permanent₂] using same
    have lookup := List.getElem?_idxOf (seenFirst.resolve_left permanent₁)
    rw [ordinal, List.getElem?_idxOf (seenSecond.resolve_left permanent₂)] at lookup
    exact (Option.some.inj lookup).symm

variable (rename : Name ≃ Name)

omit [DecidableEq Name] in
theorem authored_invariant {authored : List Name} (fixed : ∀ name ∈ authored, rename name = name)
    (name : Name) : rename name ∈ authored ↔ name ∈ authored := by
  constructor
  · intro member
    have same : rename name = name := rename.injective (fixed (rename name) member)
    rwa [same] at member
  · intro member
    rwa [fixed name member]

private theorem remember_map (earlier : List Name) (name : Name) :
    remember (earlier.map rename) (rename name) = (remember earlier name).map rename := by
  by_cases seen : name ∈ earlier <;>
    simp [remember, List.mem_map_of_injective rename.injective, seen]

private theorem scan_map (earlier source : List Name) :
    (source.map rename).foldl remember (earlier.map rename) = (source.foldl remember earlier).map rename := by
  induction source generalizing earlier with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.foldl_cons, remember_map, ih]

theorem book_map {authored : List Name} (fixed : ∀ name ∈ authored, rename name = name)
    (source : List Name) : book authored (source.map rename) = (book authored source).map rename := by
  unfold book
  rw [List.filter_map]
  have selection : (fun name => decide (rename name ∉ authored)) =
      (fun name => decide (name ∉ authored)) := by
    funext name
    simp only [authored_invariant rename fixed name]
  change ((source.filter fun name => decide (rename name ∉ authored)).map rename).foldl remember [] =
    ((source.filter fun name => decide (name ∉ authored)).foldl remember []).map rename
  rw [selection]
  exact scan_map rename [] _

private theorem idxOf_map (earlier : List Name) (name : Name) :
    (earlier.map rename).idxOf (rename name) = earlier.idxOf name := by
  induction earlier with
  | nil => rfl
  | cons first rest ih =>
    by_cases same : first = name
    · subst first
      simp
    · have different : rename first ≠ rename name := fun eq => same (rename.injective eq)
      simp only [List.map_cons, List.idxOf_cons, beq_false_of_ne different, beq_false_of_ne same, ih, Bool.cond_false]

theorem encode_map {authored : List Name} (fixed : ∀ name ∈ authored, rename name = name)
    (earlier : List Name) (name : Name) :
    encode authored (earlier.map rename) (rename name) = encode authored earlier name := by
  by_cases kept : name ∈ authored
  · have alsoPublic := (authored_invariant rename fixed name).mpr kept
    unfold encode
    rw [ite_eq_left alsoPublic, ite_eq_left kept, fixed name kept]
  · have alsoPrivate : rename name ∉ authored := fun h => kept ((authored_invariant rename fixed name).mp h)
    simp [encode, kept, alsoPrivate, idxOf_map]

#print axioms book_prefix
#print axioms authored_kept
#print axioms coordinate_injective
#print axioms book_map
#print axioms encode_map

end Mettapedia.Machines.FirstAppearanceOrdinal
