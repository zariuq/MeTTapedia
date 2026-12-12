module

public import Mathlib.Data.List.Nodup
public import Init.Data.Array.Lemmas
import Lean.Elab.Tactic.Omega

/-! # Ordered graph discovery over native handles

Node and symbol ordinals occupy separate indexes. The first occurrence of
each key determines its place in the worklist. Index capacity supplies no
information to the graph observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IndexedWorklist

inductive Key where
  | node (ordinal : Nat)
  | symbol (ordinal : Nat)
  deriving DecidableEq, Repr

def atMark (bits : Array Bool) (ordinal : Nat) : Bool := bits[ordinal]?.getD false

def reserve (bits : Array Bool) (capacity : Nat) : Array Bool :=
  bits ++ Array.replicate (capacity - bits.size) false

theorem atMark_reserve (bits : Array Bool) (capacity ordinal : Nat) :
    atMark (reserve bits capacity) ordinal = atMark bits ordinal := by
  simp only [atMark, reserve, Array.getElem?_append]
  by_cases present : ordinal < bits.size
  · simp [present]
  · have absent : bits[ordinal]? = none := Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt present)
    rw [ite_eq_right present, absent, Array.getElem?_replicate]
    split <;> rfl

def setMark (bits : Array Bool) (ordinal : Nat) : Array Bool :=
  (reserve bits (ordinal + 1)).setIfInBounds ordinal true

theorem atMark_setMark (bits : Array Bool) (added queried : Nat) :
    atMark (setMark bits added) queried = if added = queried then true else atMark bits queried := by
  have fits : added < (reserve bits (added+1)).size := by
    simp [reserve]
    omega
  by_cases same : added = queried
  · subst queried
    simp [atMark, setMark, fits]
  · simpa only [setMark, atMark, Array.getElem?_setIfInBounds_ne same, ite_eq_right same] using
      atMark_reserve bits (added+1) queried

structure Worklist where
  order : Array Key := #[]
  nodes : Array Bool := #[]
  symbols : Array Bool := #[]

def Worklist.marked (q : Worklist) : Key → Bool
  | .node i => atMark q.nodes i
  | .symbol i => atMark q.symbols i

def Worklist.mark (q : Worklist) : Key → Worklist
  | .node i => {q with nodes := setMark q.nodes i}
  | .symbol i => {q with symbols := setMark q.symbols i}

theorem Worklist.marked_mark (q : Worklist) (added queried : Key) :
    (q.mark added).marked queried = if added = queried then true else q.marked queried := by
  cases added <;> cases queried <;> simp [Worklist.mark, Worklist.marked, atMark_setMark]

def Worklist.consistent (q : Worklist) : Prop :=
  ∀ key, q.marked key = true ↔ key ∈ q.order.toList

theorem empty_consistent : ({} : Worklist).consistent := by
  intro key
  cases key <;> simp [Worklist.marked, atMark]

def Worklist.discover (q : Worklist) (key : Key) : Worklist :=
  if q.marked key then q
  else {q.mark key with order := q.order.push key}

def appendIfNew (known : Array Key) (key : Key) : Array Key :=
  if key ∈ known.toList then known else known.push key

theorem Worklist.discover_order {q : Worklist} (agrees : q.consistent) (key : Key) :
    (q.discover key).order = appendIfNew q.order key := by
  simp only [Worklist.discover, appendIfNew, agrees key]
  split <;> rfl

theorem Worklist.discover_consistent {q : Worklist} (agrees : q.consistent) (key : Key) :
    (q.discover key).consistent := by
  by_cases marked : q.marked key = true
  · simpa [Worklist.discover, marked] using agrees
  · intro test
    rw [Worklist.discover, ite_eq_right marked]
    simp only [Array.toList_push, List.mem_append, List.mem_singleton]
    change (q.mark key).marked test = true ↔ test ∈ q.order.toList ∨ test = key
    rw [Worklist.marked_mark]
    by_cases same : key = test
    · subst test
      simp
    · simp [same, Ne.symm same, agrees test]

/-- Cached membership returns the same ordered keys as the linear
discovery scan, including when several links target the same vertex. -/
theorem discover_matches_scan {q : Worklist} (agrees : q.consistent) (links : List Key) :
    (links.foldl Worklist.discover q).order = links.foldl appendIfNew q.order ∧
      (links.foldl Worklist.discover q).consistent := by
  induction links generalizing q with
  | nil => exact ⟨rfl, agrees⟩
  | cons key rest ih =>
    obtain ⟨order, next⟩ := ih (agrees := Worklist.discover_consistent agrees key)
    rw [List.foldl_cons, List.foldl_cons, ← Worklist.discover_order agrees key]
    exact ⟨order, next⟩

example : (([.symbol 3, .node 3, .symbol 3] : List Key).foldl Worklist.discover {}).order =
    #[.symbol 3, .node 3] := by decide

#print axioms atMark_reserve
#print axioms discover_matches_scan

section Extension

variable {α : Type} [BEq α] [LawfulBEq α]

def extend (known : Array α) (links : List α) : Array α :=
  links.foldl (fun queue key => if queue.contains key then queue else queue.push key) known

omit [LawfulBEq α] in
theorem extend_cons (known : Array α) (key : α) (links : List α) :
    extend known (key :: links) = extend (if known.contains key then known else known.push key) links := rfl

omit [LawfulBEq α] in
theorem extend_prefix (known : Array α) (links : List α) :
    known.toList <+: (extend known links).toList := by
  induction links generalizing known with
  | nil => exact List.prefix_refl _
  | cons key rest ih =>
    rw [extend_cons]
    split
    · exact ih known
    · exact (show known.toList <+: (known.push key).toList by simp).trans (ih (known.push key))

theorem mem_extend (known : Array α) (links : List α) (key : α) :
    key ∈ (extend known links).toList ↔ key ∈ known.toList ∨ key ∈ links := by
  induction links generalizing known with
  | nil => simp [extend]
  | cons head rest ih =>
    rw [extend_cons]
    simp only [List.mem_cons]
    split
    · rename_i present
      have already : head ∈ known.toList := by simpa using Array.contains_iff_mem.mp present
      rw [ih]
      constructor
      · intro h
        exact h.imp_right Or.inr
      · rintro (found | rfl | found)
        · exact .inl found
        · exact .inl already
        · exact .inr found
    · rw [ih]
      simp only [Array.toList_push,List.mem_append,List.mem_singleton,or_assoc]

theorem extend_unique (known : Array α) (links : List α) (unique : known.toList.Nodup) :
    (extend known links).toList.Nodup := by
  induction links generalizing known with
  | nil => exact unique
  | cons key rest ih =>
    rw [extend_cons]
    split
    · exact ih _ unique
    · rename_i fresh
      have absent : key ∉ known.toList := fun present => fresh (Array.contains_iff_mem.mpr (by simpa using present))
      apply ih
      rw [Array.toList_push]
      refine List.nodup_append.mpr ⟨unique,by simp,?_⟩
      intro old stored new single same
      obtain rfl : new = key := List.mem_singleton.mp single
      exact absent (same ▸ stored)

omit [BEq α] [LawfulBEq α] in
theorem prefix_with_next {rows : List α} {known : Array α} {key : α}
    (begins : rows <+: known.toList) (found : known[rows.length]? = some key) :
    rows ++ [key] <+: known.toList := by
  obtain ⟨tail,layout⟩ := begins
  have next : known.toList[rows.length]? = some key := by simpa using found
  rw [← layout,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at next
  cases tail with
  | nil => simp at next
  | cons first rest =>
    have same : first = key := Option.some.inj next
    exact ⟨rest,by simpa [same,List.append_assoc] using layout⟩

end Extension

end Mettapedia.Machines.IndexedWorklist
