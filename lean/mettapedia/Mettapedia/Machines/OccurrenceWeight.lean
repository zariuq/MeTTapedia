module

public import Mettapedia.Algorithms.Compression.CompactDag
public import Mathlib.Data.List.Basic

/-!
# Logical size of a shared value

A size budget may be defined by the syntax the user sees. A shared
representation can pay a node's local cost once per path while computing
its subtotal once per record. The accumulator is bounded, so the exact
decision boundary matters. A separate observer can charge actual heap
occupancy. The two charges need not agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.OccurrenceWeight

open Mettapedia.Algorithms.Compression
open CompactDag FramedTree KolmogorovComplexity

/-- An immediate charge for a leaf or for a constructor of a given arity. -/
structure Charge where
  atom : BinString → Nat
  node : BinString → Nat → Nat

def weight (c : Charge) : Tree → Nat
  | .leaf bytes => c.atom bytes
  | .node tag children => c.node tag children.length + (children.map (weight c)).sum

def add (cap a b : Nat) := min cap (a + b)

theorem saturate (cap a b : Nat) :
    add cap (min cap a) (min cap b) = min cap (a + b) := by
  unfold add
  omega

/-- The order of the additions follows the order of the children. -/
def subtotal (cap : Nat) (c : Charge) (tag : BinString) (children : List Nat) :=
  children.foldl (add cap) (min cap (c.node tag children.length))

theorem accumulate (cap start : Nat) (children : List Nat) :
    (children.map (min cap)).foldl (add cap) (min cap start) =
      min cap (start + children.sum) := by
  induction children generalizing start with
  | nil => simp
  | cons n rest ih =>
    rw [List.map_cons, List.foldl_cons, saturate, ih, List.sum_cons, Nat.add_assoc]

theorem subtree (cap : Nat) (c : Charge) (t : Tree) :
    fold (fun b => min cap (c.atom b)) (subtotal cap c) t = min cap (weight c t) := by
  induction t using Tree.rec
    (motive_2 := fun children =>
      children.map (fold (fun b => min cap (c.atom b)) (subtotal cap c)) =
        (children.map (weight c)).map (min cap)) with
  | leaf => rw [fold,weight]
  | node tag children ih =>
    rw [fold,ih,subtotal,accumulate,weight,List.length_map,List.length_map]
  | nil => rfl
  | cons t ts h ih => rw [List.map_cons,List.map_cons,List.map_cons,h,ih]

def measure (cap : Nat) (c : Charge) : Forest → Option (List Nat) :=
  evaluate (fun b => min cap (c.atom b)) (subtotal cap c)

/-- Includes malformed graphs, missing roots, and repeated roots. -/
theorem measure_exact (cap : Nat) (c : Charge) (f : Forest) :
    measure cap c f = (unfold f).map (List.map fun t => min cap (weight c t)) := by
  rw [measure,evaluate_unfold]
  exact congrArg (fun g => (unfold f).map (List.map g)) (funext (subtree cap c))

def admits (cap limit : Nat) (c : Charge) (f : Forest) :=
  (measure cap c f).map (fun ws => ws.map fun w => decide (w ≤ limit))

/-- If the saturation marker lies strictly above the limit, no oversized
syntax becomes admissible. This statement is independent of sharing. -/
theorem admits_exact {cap limit : Nat} (headroom : limit < cap) (c : Charge) (f : Forest) :
    admits cap limit c f =
      (unfold f).map (List.map fun t => decide (weight c t ≤ limit)) := by
  rw [admits,measure_exact,Option.map_map]
  apply congrArg (fun g => (unfold f).map g)
  funext ts
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro t _
  exact decide_eq_decide.mpr (show min cap (weight c t) ≤ limit ↔ weight c t ≤ limit by omega)

theorem cap_is_ambiguous (cap : Nat) :
    min cap cap ≤ cap ∧ min cap (cap + 1) ≤ cap ∧ ¬cap + 1 ≤ cap := by
  omega

namespace Examples

def count : Charge := ⟨fun _ => 1, fun _ _ => 1⟩

def twice : Forest := ⟨[1, 1], [.leaf [], .node [true] [0, 0]]⟩

theorem repeated :
    twice.records.length = 2 ∧ measure 17 count twice = some [3,3] ∧
      admits 17 2 count twice = some [false,false] ∧
      admits 17 3 count twice = some [true,true] := by decide

theorem invalid : measure 10 count ⟨[0],[.node [] [0]]⟩ = none ∧
    measure 10 count ⟨[1],[.leaf []]⟩ = none := by decide

end Examples

/-- A limit in bytes may equal the marker. With eight-byte words the
marker is distinguishable from every exact byte count. -/
def fits (cap limit cells : Nat) : Bool :=
  let bytes := min cap (8 * cells)
  decide (bytes ≠ cap ∧ bytes ≤ limit)

theorem fits_words (k limit n : Nat) (bounded : limit ≤ 8*k+7) :
    fits (8*k+7) limit (min (8*k+7) n) = true ↔ 8*n ≤ limit := by
  simp only [fits,decide_eq_true_eq]
  omega

theorem word64 (limit n : Nat) (bounded : limit ≤ 2^64-1) :
    fits (2^64-1) limit (min (2^64-1) n) = true ↔ 8*n ≤ limit := by
  exact fits_words (2^61-1) limit n bounded

theorem shared_bytes (limit : Nat) (bounded : limit ≤ 2^64-1) (c : Charge) (f : Forest) :
    (measure (2^64-1) c f).map (List.map (fits (2^64-1) limit)) =
      (unfold f).map (List.map fun t => decide (8 * weight c t ≤ limit)) := by
  rw [measure_exact, Option.map_map]
  apply congrArg (fun g => (unfold f).map g)
  funext ts
  simp only [Function.comp_apply,List.map_map]
  apply List.map_congr_left
  intro t _
  exact Bool.eq_iff_iff.mpr ((word64 limit (weight c t) bounded).trans decide_eq_true_iff.symm)

theorem marker_refuses :
    fits (2^64-1) (2^64-1) (2^61) = false ∧
    fits (2^64-1) (2^64-1) (2^61-1) = true := by decide

/-- A key or transformed argument is allowed to change leaf data,
while preserving the surrounding expression and all root occurrences.
The leaf transformation may be many-to-one. -/
def image (f : BinString → BinString) : Tree → Tree :=
  fold (fun b => FramedTree.Tree.leaf (f b)) FramedTree.Tree.node

def renameRecord (f : BinString → BinString) : Record → Record
  | .leaf bytes => .leaf (f bytes)
  | .node tag js => .node tag js

def transform (f : BinString → BinString) (g : Forest) : Forest :=
  { g with records := g.records.map (renameRecord f) }

theorem transform_records (f : BinString → BinString) (rows : List Record) (vs : List Tree) :
    unfoldRecords (rows.map (renameRecord f)) vs =
      foldRecords (fun b => FramedTree.Tree.leaf (f b)) FramedTree.Tree.node rows vs := by
  induction rows generalizing vs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,unfoldRecords,foldRecords]
    have same : resolve vs (renameRecord f r) =
        interpret (fun b => FramedTree.Tree.leaf (f b)) FramedTree.Tree.node vs r := by cases r <;> rfl
    rw [same]
    cases interpret (fun b => FramedTree.Tree.leaf (f b)) FramedTree.Tree.node vs r with
    | none => rfl
    | some node => exact ih _

theorem transform_exact (f : BinString → BinString) (g : Forest) :
    unfold (transform f g) = (unfold g).map (List.map (image f)) := by
  refine Eq.trans ?_ (evaluate_unfold (fun b => FramedTree.Tree.leaf (f b)) FramedTree.Tree.node g)
  unfold transform unfold evaluate
  dsimp only
  rw [transform_records]

/-- A local lookup proposes another slot. A successful comparison
licenses that slot only if its *entire* value is interchangeable.
A rejected, missing or out-of-range suggestion keeps the original. -/
def choose {α : Type} (eq : α → α → Bool) (hint : Nat → Nat) (values : List α)
    (i : Nat) : Nat :=
  match values[i]?, values[hint i]? with
  | some a, some b => if eq a b then hint i else i
  | _, _ => i

theorem choose_exact {α : Type} (eq : α → α → Bool) (safe : ∀ a b, eq a b = true → a = b)
    (hint : Nat → Nat) (values : List α) (i : Nat) :
    values[choose eq hint values i]? = values[i]? := by
  unfold choose
  split
  · next a b ha hb =>
    split
    · next matchInputs => rw [ha,hb,safe a b matchInputs]
    · rfl
  · rfl

theorem gather_exact {α : Type} (eq : α → α → Bool) (safe : ∀ a b, eq a b = true → a = b)
    (hint : Nat → Nat) (values : List α) (indices : List Nat) :
    gather values (indices.map (choose eq hint values)) = gather values indices := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,gather,choose_exact eq safe,ih]

/-- Replacing edges only by earlier available equivalents never
changes the value read, including the case of a malformed edge. -/
def retarget (eq : Tree → Tree → Bool) (hint : Nat → Nat) (values : List Tree) : Record → Record
  | .leaf bytes => .leaf bytes
  | .node tag children => .node tag (children.map (choose eq hint values))

theorem retarget_exact (eq : Tree → Tree → Bool) (safe : ∀ a b, eq a b = true → a = b)
    (hint : Nat → Nat) (values : List Tree) (r : Record) :
    resolve values (retarget eq hint values r) = resolve values r := by
  cases r with
  | leaf => rfl
  | node tag children => simp only [resolve,retarget,gather_exact eq safe]

/-- A bounded local table may change its suggestions between
records. It need not find every equal pair. -/
inductive Sharing (eq : Tree → Tree → Bool) :
    List Tree → List Record → List Record → Prop
  | nil {values} : Sharing eq values [] []
  | keep {values rows rows' r t} (hint : Nat → Nat) :
      resolve values r = some t →
      Sharing eq (values ++ [t]) rows rows' →
      Sharing eq values (r :: rows) (retarget eq hint values r :: rows')

theorem Sharing.exact {eq : Tree → Tree → Bool} (safe : ∀ a b, eq a b = true → a = b)
    {vs : List Tree} {rows rows' : List Record} (share : Sharing eq vs rows rows') :
    unfoldRecords rows' vs = unfoldRecords rows vs := by
  induction share with
  | nil => rfl
  | keep hint step tail ih =>
    rw [unfoldRecords,unfoldRecords,retarget_exact eq safe,step]
    exact ih

theorem combine {eq : Tree → Tree → Bool} (safe : ∀ a b, eq a b = true → a = b)
    {rows rows' : List Record} (share : Sharing eq [] rows rows') (roots : List Nat)
    (f : BinString → BinString) (limit : Nat) (ok : limit ≤ 2^64-1) (c : Charge) :
    (measure (2^64-1) c (transform f ⟨roots,rows'⟩)).map (List.map (fits (2^64-1) limit)) =
      (unfold ⟨roots,rows⟩).map (List.map fun t => decide (8 * weight c (image f t) ≤ limit)) := by
  have same : unfold ⟨roots,rows'⟩ = unfold ⟨roots,rows⟩ := by
    unfold unfold
    simp only [Sharing.exact safe share]
  rw [shared_bytes limit ok,transform_exact,same, Option.map_map]
  apply congrArg (fun g => (unfold ⟨roots,rows⟩).map g)
  funext ts
  exact List.map_map

/-- A constructor summary for omitting a leaf transformation. It
asserts a condition on every leaf of the current immutable syntax. -/
def untouched (keep : BinString → Bool) : Tree → Bool :=
  fold keep (fun _ flags => flags.all id)

theorem skip (keep : BinString → Bool) (f : BinString → BinString)
    (stable : ∀ b, keep b = true → f b = b)
    (tree : Tree) (yes : untouched keep tree = true) : image f tree = tree := by
  induction tree using Tree.rec
    (motive_2 := fun children =>
      (children.map (untouched keep)).all id = true → children.map (image f) = children) with
  | leaf bytes =>
    rw [untouched,fold] at yes
    rw [image,fold,stable bytes yes]
  | node tag children ih =>
    rw [untouched,fold] at yes
    rw [image,fold]
    exact congrArg (FramedTree.Tree.node tag) (ih yes)
  | nil => rfl
  | cons t ts h ih =>
    rename_i good
    rw [List.map_cons,List.all_cons,Bool.and_eq_true] at good
    rw [List.map_cons,h good.1,ih good.2]

namespace Examples

def a : Tree := .leaf [true]
def b : Tree := .leaf [false]

def identical (x y : Tree) := FramedTree.encode x == FramedTree.encode y

theorem identical_iff (x y : Tree) : identical x y = true ↔ x = y := by
  rw [identical,beq_iff_eq,FramedTree.encode_injective.eq_iff]

theorem checked_reuse :
    let both : Record := .node [] [0,1]
    retarget identical (fun _ => 0) [a,a] both = .node [] [0,0] ∧
    retarget identical (fun _ => 0) [a,b] both = both ∧
    retarget identical (fun _ => 40) [a,b] both = both := by
  simp [retarget, choose, identical_iff, a, b]

/-- A hint alone is insufficient even when both leaves have
the same physical size. -/
theorem unchecked_reuse :
    resolve [a,b] (retarget (fun _ _ => true) (fun _ => 0) [a,b] (.node [] [0,1])) ≠
      resolve [a,b] (.node [] [0,1]) := by
  intro eq
  have observed : some (FramedTree.Tree.node [] [a,a]) = some (FramedTree.Tree.node [] [a,b]) := eq
  cases observed

theorem changed_leaf :
    let t : Tree := .node [] [a,b]
    image (fun _ => [true]) t ≠ t := by
  intro t
  simp [image,t,fold,a,b]

end Examples

end Mettapedia.Machines.OccurrenceWeight
