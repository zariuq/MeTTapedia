module

public import Mettapedia.Machines.FoldAfterCollect
public import Mathlib.Logic.Function.Basic

/-!
# Private collections of closed answer graphs

A child is a literal or a reference to a preceding record. The
ordinary store indexes records by their ordinal, while a word block
uses the prefix sum of the lengths including one header per record.
Distinct records stay distinct. Two references to one child still
reach that same record.

Each solution gets a separate block. Its consumer is checked again
after collection. A private count uses the number of occurrences,
including duplicates, and leaves the generator's final world unchanged.
A different observation requires all values in arrival order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PackedAnswerImages

variable {V A W : Type}

inductive Field (V : Type) where
  | literal (x : V)
  | link (index : Nat)
  deriving DecidableEq

abbrev Record (V : Type) := List (Field V)
abbrev Store (V : Type) := Nat → Option V

/-- After the last record use unit spacing. An out-of-range ordinal
still has an address distinct from every valid one. -/
def offset : List Nat → Nat → Nat
  | [], i => i
  | _ :: _, 0 => 0
  | w :: ws, i + 1 => 1 + w + offset ws i

theorem offset_strict (widths : List Nat) {i j : Nat} (lt : i < j) :
    offset widths i < offset widths j := by
  induction widths generalizing i j with
  | nil => exact lt
  | cons w ws ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => simp [offset]
      | succ i =>
        have later := ih (i := i) (j := j) (by omega)
        simp only [offset]
        omega

theorem address_injective (widths : List Nat) : Function.Injective (offset widths) := by
  intro i j h
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := offset_strict widths lt
    omega
  · exact eq
  · have := offset_strict widths gt
    omega

def relabel (f : Nat → Nat) : Field V → Field V
  | .literal v => .literal v
  | .link i => .link (f i)

def read (s : Store V) : Field V → Option V
  | .literal v => some v
  | .link i => s i

def Corresponds (f : Nat → Nat) (a b : Store V) : Prop := ∀ i, b (f i) = a i

theorem read_relabel {f : Nat → Nat} {a b : Store V} (same : Corresponds f a b)
    (x : Field V) : read b (relabel f x) = read a x := by
  cases x with
  | literal => rfl
  | link i => exact same i

theorem children_relabel {f : Nat → Nat} {a b : Store V} (same : Corresponds f a b)
    (r : Record V) : (r.map (relabel f)).mapM (read b) = r.mapM (read a) := by
  induction r with
  | nil => rfl
  | cons x r ih => simp only [List.map_cons, List.mapM_cons, read_relabel same, ih]

theorem write_relabel {f : Nat → Nat} (inj : Function.Injective f)
    {a b : Store V} (same : Corresponds f a b) (i : Nat) (x : V) :
    Corresponds f (Function.update a i (some x)) (Function.update b (f i) (some x)) := by
  intro j
  by_cases eq : j = i
  · subst j
    simp
  · have ne : f j ≠ f i := fun h => eq (inj h)
    rw [Function.update_of_ne ne, Function.update_of_ne eq, same]

/-- Every field must resolve before publication, including those
outside the subgraph reachable from the final root. -/
def run (build : List V → V) (root : Field V) :
    Store V → List (Nat × Record V) → Option V
  | s, [] => read s root
  | s, (i, fields) :: rest => do
    let values ← fields.mapM (read s)
    run build root (Function.update s i (some (build values))) rest

def relocate (f : Nat → Nat) (r : Nat × Record V) := (f r.1, r.2.map (relabel f))

theorem run_relabel {f : Nat → Nat} (inj : Function.Injective f)
    (build : List V → V) (root : Field V) {a b : Store V} (same : Corresponds f a b)
    (records : List (Nat × Record V)) :
    run build (relabel f root) b (records.map (relocate f)) = run build root a records := by
  induction records generalizing a b with
  | nil => exact read_relabel same root
  | cons row records ih =>
    obtain ⟨i, fields⟩ := row
    simp only [List.map_cons, relocate, run, children_relabel same]
    cases h : fields.mapM (read a) with
    | none => rfl
    | some values => exact ih (write_relabel inj same i (build values))

def ordinal (records : List (Record V)) : List (Nat × Record V) :=
  records.zipIdx.map Prod.swap

def ordinary (build : List V → V) (root : Field V) (rs : List (Record V)) :=
  run build root (fun _ => none) (ordinal rs)

def packed (build : List V → V) (root : Field V) (rs : List (Record V)) :=
  let f := offset (rs.map List.length)
  run build (relabel f root) (fun _ => none) ((ordinal rs).map (relocate f))

theorem packed_exact (build : List V → V) (root : Field V) (rs : List (Record V)) :
    packed build root rs = ordinary build root rs :=
  run_relabel (address_injective _) build root (fun _ => rfl) _

/-- Each new block was prepended. On fallback the private prefix is
read back before any rows already in ordinary form. -/
theorem restore_order (build : List V → V) (rs : List (Field V × List (Record V)))
    (tail : List (Option V)) :
    (rs.reverse.map fun r => packed build r.1 r.2).reverse ++ tail =
      (rs.map fun r => ordinary build r.1 r.2) ++ tail := by
  simp [packed_exact, List.map_reverse]

open FoldAfterCollect

theorem private_count (next : W → Option (A × W)) (fuel : Nat) (w : W) (start : Nat) :
    interleaved next (fun _ n => some (n + 1)) fuel w start =
      (start + (collect next fuel w).1.length, (collect next fuel w).2) := by
  rw [interleaved_eq_collect]
  congr 1
  generalize (collect next fuel w).1 = xs
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    change foldAnswers _ xs (start + 1) = _
    rw [ih, List.length_cons]
    omega

/-- The guard is decided in the final world. The continuation on
fallback can make any observation of the original values. -/
theorem delivery {B : Type} (next : W → Option (A × W)) (fuel : Nat) (w : W)
    (allowed : W → Bool) (count : Nat → W → B) (other : List A → W → B) :
    let data := collect next fuel w
    let tally := interleaved next (fun _ n => some (n + 1)) fuel w 0
    (if allowed tally.2 then count tally.1 tally.2 else other data.1 tally.2) =
    (if allowed data.2 then count data.1.length data.2 else other data.1 data.2) := by
  simp [private_count]

theorem overlapping_addresses :
    run List.sum (.link 0) (fun _ => none)
      [(0,[.literal 3]),(0,[.literal 4])] = some (4 : Nat) ∧
    ordinary List.sum (.link 0) [[.literal 3],[.literal 4]] = some (3 : Nat) := by decide

theorem count_alone_loses_values :
    ([1,2] : List Nat).length = [2,1].length ∧ [1,2] ≠ [2,1] := by decide

end Mettapedia.Machines.PackedAnswerImages
