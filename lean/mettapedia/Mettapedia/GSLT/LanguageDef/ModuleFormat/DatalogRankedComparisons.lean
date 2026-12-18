module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIRExecutable
public import Mathlib.Order.Prod.Lex.Basic
import all Init.Data.List.Sort.Basic

/-!
# Comparing already bound Datalog values

The value dictionary gives every literal its own constructor. A second,
sorted view gives each constructor a kind and a fixed-width binary rank.
A strict comparison needs three inference rules, independent of the number
of literals. Only the two inputs to a guard are read.

The observation is the truth of a ground comparison in the positive scalar
profile. The output of a join can itself be quadratic. Work, proof trees,
and the order in which the answers are enumerated are separate observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR.Ranked

open Mettapedia.Languages.Datalog

/-- The three constructor rules for an input/input judgment. The first
unequal bit decides. Equal ends have no proof of strict inequality. -/
inductive Before : List Bool → List Bool → Prop
  | first {xs ys} : Before (false :: xs) (true :: ys)
  | low {xs ys} : Before xs ys → Before (false :: xs) (false :: ys)
  | high {xs ys} : Before xs ys → Before (true :: xs) (true :: ys)

def digits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, n =>
    if n < 2 ^ w then false :: digits w n
    else true :: digits w (n - 2 ^ w)

theorem digits_length (w n : Nat) : (digits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp only [digits]; split <;> simp [ih]

theorem before_digits {w i j : Nat} (hi : i < 2 ^ w) (hj : j < 2 ^ w) :
    Before (digits w i) (digits w j) ↔ i < j := by
  induction w generalizing i j with
  | zero =>
    simp only [Nat.pow_zero] at hi hj
    constructor
    · intro h; cases h
    · omega
  | succ w ih =>
    rw [Nat.pow_succ] at hi hj
    rw [digits, digits]
    split <;> split
    · exact ⟨fun h => by cases h with | low rest => exact (ih (by omega) (by omega)).mp rest,
        fun lt => .low ((ih (by omega) (by omega)).mpr lt)⟩
    · exact ⟨fun _ => by omega, fun _ => .first⟩
    · constructor
      · intro h; cases h
      · omega
    · have tail := ih (i := i - 2 ^ w) (j := j - 2 ^ w) (by omega) (by omega)
      constructor
      · intro h
        cases h with
        | high rest => have := tail.mp rest; omega
      · exact fun _ => .high (tail.mpr (by omega))

def width (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem capacity (n : Nat) : n ≤ 2 ^ width n := by
  unfold width
  split
  · simpa
  · have := Nat.lt_log2_self (n := n - 1)
    omega

private theorem byteList (b : ByteArray) : b.toList = b.data.toList := by
  simpa [ByteArray.toList] using loop b 0 []
where
  loop (b : ByteArray) (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    rw [ByteArray.toList.loop]
    split
    · rename_i h
      have inside : i < b.data.toList.length := by simpa using h
      have get : b.get! i = b.data.toList[i] := by
        cases b with
        | mk data => exact getElem!_pos data i h
      rw [loop b (i+1), List.drop_eq_getElem_cons inside]
      simp [get]
    · have beyond : b.data.toList.length ≤ i := by simp; omega
      simp [List.drop_eq_nil_of_le beyond]
  termination_by b.size - i

private theorem bytes_injective : Function.Injective SymbolOrder.bytes := by
  intro s t same
  have inj : Function.Injective UInt8.toNat := fun _ _ h => UInt8.toNat_inj.mp h
  have lists := (List.map_injective_iff.mpr inj) same
  rw [byteList, byteList] at lists
  apply String.toByteArray_inj.mp
  have arrays := Array.toList_inj.mp lists
  exact congrArg ByteArray.mk arrays

/-- Type blocks give a total order for assigning ranks. Comparing ranks
from different blocks is useful for disequality only. -/
def key : Value → List Nat ×ₗ Int
  | .symbol s => toLex (0 :: SymbolOrder.bytes s, 0)
  | .number i => toLex ([1], i)
  | .unsigned n => toLex ([2], Int.ofNat n)
  | .floating w => toLex ([3], Int.ofNat w.toNat)

private theorem key_injective : Function.Injective key := by
  intro a b same
  cases a <;> cases b <;> simp [key] at same ⊢
  · exact bytes_injective same
  · exact same
  · exact Int.ofNat_inj.mp same
  · exact UInt64.toNat_inj.mp (Int.ofNat_inj.mp same)

def ascending (x y : Value) : Bool := decide (key x ≤ key y)

private theorem asc_trans (a b c : Value)
    (ab : ascending a b = true) (bc : ascending b c = true) : ascending a c = true := by
  simp only [ascending, decide_eq_true_eq] at ab bc ⊢
  exact le_trans ab bc

private theorem asc_total (a b : Value) : (ascending a b || ascending b a) = true := by
  simp [ascending, le_total]

theorem sorted (values : List Value) :
    (values.mergeSort ascending).Pairwise (fun a b => key a ≤ key b) := by
  simpa only [ascending, decide_eq_true_eq] using List.pairwise_mergeSort asc_trans asc_total values

private theorem id_iff {table : List Value} {a b : Value}
    (ha : a ∈ table) (hb : b ∈ table) :
    table.idxOf a = table.idxOf b ↔ a = b := by
  constructor
  · intro same
    have read := congrArg (fun index => table[index]?) same
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha),
        List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hb),
        List.getElem_idxOf, List.getElem_idxOf] at read
    exact Option.some.inj read
  · exact congrArg (fun x => table.idxOf x)

private theorem position_mono {table : List Value} {a b : Value}
    (ordered : table.Pairwise fun x y => key x ≤ key y)
    (ha : a ∈ table) (hb : b ∈ table) (before : table.idxOf a < table.idxOf b) :
    key a ≤ key b := by
  have pair := List.pairwise_iff_getElem.mp ordered _ _
    (List.idxOf_lt_length_iff.mpr ha) (List.idxOf_lt_length_iff.mpr hb) before
  simpa only [List.getElem_idxOf] using pair

theorem position_strict {table : List Value} {a b : Value}
    (ordered : table.Pairwise fun x y => key x ≤ key y)
    (ha : a ∈ table) (hb : b ∈ table) :
    table.idxOf a < table.idxOf b ↔ key a < key b := by
  constructor
  · intro before
    exact lt_of_le_of_ne (position_mono ordered ha hb before)
      (fun same => before.ne ((id_iff ha hb).mpr (key_injective same)))
  · intro lt
    rcases lt_trichotomy (table.idxOf a) (table.idxOf b) with h | h | h
    · exact h
    · exact (lt.ne (congrArg key ((id_iff ha hb).mp h))).elim
    · exact (lt.not_ge (position_mono ordered hb ha h)).elim

/-- An independent sorting pass preserves the original identifiers. -/
def word (pool : List Value) (x : Value) :=
  digits (width pool.length) ((pool.mergeSort ascending).idxOf x)

theorem before_word {pool : List Value} {a b : Value} (ha : a ∈ pool) (hb : b ∈ pool) :
    Before (word pool a) (word pool b) ↔ key a < key b := by
  have left : a ∈ pool.mergeSort ascending := List.mem_mergeSort.mpr ha
  have right : b ∈ pool.mergeSort ascending := List.mem_mergeSort.mpr hb
  have fits : (pool.mergeSort ascending).length ≤ 2 ^ width pool.length := by
    rw [List.length_mergeSort]
    exact capacity _
  exact (before_digits (lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr left) fits)
    (lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr right) fits)).trans
      (position_strict (sorted pool) left right)

/-- Unify the kind before the order test. Disequality instead accepts a
first difference in either direction, including across kind boundaries. -/
def less (pool : List Value) (a b : Value) : Prop :=
  a.type = b.type ∧ Before (word pool a) (word pool b)

def guard (pool : List Value) (op : ComparisonOperator) (a b : Value) : Prop :=
  match op with
  | .equal => pool.idxOf a = pool.idxOf b
  | .different => Before (word pool a) (word pool b) ∨ Before (word pool b) (word pool a)
  | .less => less pool a b
  | .lessEqual => less pool a b ∨ pool.idxOf a = pool.idxOf b
  | .greater => less pool b a
  | .greaterEqual => less pool b a ∨ pool.idxOf a = pool.idxOf b

private theorem symbol_key (a b : String) :
    key (.symbol a) < key (.symbol b) ↔ SymbolOrder.Less a b := by
  simp [key, Prod.Lex.toLex_lt_toLex, SymbolOrder.Less]

private theorem less_exact {pool : List Value} {a b : Value}
    (ha : a ∈ pool) (hb : b ∈ pool) (sa : a.type ≠ .floating) :
    less pool a b ↔ Executable.policy.Holds .less a b := by
  rw [less, before_word ha hb]
  cases a <;> cases b <;> simp [Value.type, Executable.policy, symbol_key] at sa ⊢
  all_goals simp [key, Prod.Lex.toLex_lt_toLex]

theorem guard_exact {pool : List Value} {a b : Value} (op : ComparisonOperator)
    (ha : a ∈ pool) (hb : b ∈ pool) (sa : a.type ≠ .floating) (sb : b.type ≠ .floating) :
    guard pool op a b ↔ Executable.policy.Holds op a b := by
  cases op with
  | equal => exact id_iff ha hb
  | different =>
    rw [guard, before_word ha hb, before_word hb ha, ← ne_iff_lt_or_gt]
    exact key_injective.ne_iff
  | less => exact less_exact ha hb sa
  | greater =>
    rw [guard, less_exact hb ha sb]
    cases a <;> cases b <;> rfl
  | lessEqual =>
    rw [guard, less_exact ha hb sa, id_iff ha hb]
    cases a <;> cases b <;> simp [Value.type, Executable.policy, le_iff_lt_or_eq] at sa ⊢
  | greaterEqual =>
    rw [guard, less_exact hb ha sb, id_iff ha hb]
    cases a <;> cases b <;> simp [Value.type, Executable.policy, ge_iff_le, le_iff_lt_or_eq, eq_comm] at sb ⊢

/-- The order alone determines the ranks. An implementation can merge
adjacent sorted runs in a different order from Lean's merge sort. -/
theorem order_unique {pool table : List Value} (permutation : table.Perm pool)
    (ordered : table.Pairwise fun x y => key x ≤ key y) :
    table = pool.mergeSort ascending :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ ab ba => key_injective (le_antisymm ab ba))
    ordered (sorted pool) (permutation.trans (List.mergeSort_perm pool ascending).symm)

/-- The left item is taken only on strict inequality. The library merge
takes its first argument on a tie, so supply the right run first. -/
def mergeValues (left right : List Value) := right.merge left ascending

theorem merge_step (a b : Value) (left right : List Value) :
    mergeValues (a :: left) (b :: right) =
      if key a < key b then a :: mergeValues left (b :: right)
      else b :: mergeValues (a :: left) right := by
  simp only [mergeValues, List.merge, ascending, decide_eq_true_eq]
  by_cases earlier : key a < key b
  · simp [earlier, not_le.mpr earlier]
  · simp [earlier, le_of_not_gt earlier]

def pass : List (List Value) → List (List Value)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: rest => mergeValues xs ys :: pass rest

private theorem pass_length : ∀ blocks, (pass blocks).length ≤ blocks.length
  | [] | [_] => by simp [pass]
  | _ :: _ :: rest => by
    have := pass_length rest
    simp only [pass, List.length_cons]
    omega

private theorem pass_perm : ∀ blocks, (pass blocks).flatten.Perm blocks.flatten
  | [] | [_] => by simp [pass]
  | xs :: ys :: rest => by
    have head : (mergeValues xs ys).Perm (xs ++ ys) :=
      (List.merge_perm_append ascending).trans List.perm_append_comm
    simpa only [pass, List.flatten_cons, List.append_assoc] using head.append (pass_perm rest)

private def runsOrdered (blocks : List (List Value)) : Prop :=
  ∀ xs ∈ blocks, xs.Pairwise (fun a b => ascending a b = true)

private theorem pass_sorted : ∀ blocks, runsOrdered blocks → runsOrdered (pass blocks)
  | [], _ => by simp [pass, runsOrdered]
  | [_], h => h
  | xs :: ys :: rest, h => by
    intro run member
    rcases List.mem_cons.mp member with rfl | later
    · exact List.pairwise_merge asc_trans asc_total ys xs (h ys (by simp)) (h xs (by simp))
    · exact pass_sorted rest (fun zs hz => h zs (by simp [hz])) run later

def mergeRuns : List (List Value) → List Value
  | [] => []
  | [xs] => xs
  | xs :: ys :: rest => mergeRuns (pass (xs :: ys :: rest))
termination_by blocks => blocks.length
decreasing_by
  have := pass_length rest
  simp only [pass, List.length_cons]
  omega

private theorem merge_spec (blocks : List (List Value)) (good : runsOrdered blocks) :
    (mergeRuns blocks).Perm blocks.flatten ∧
    (mergeRuns blocks).Pairwise (fun a b => ascending a b = true) := by
  induction blocks using mergeRuns.induct with
  | case1 => simp [mergeRuns]
  | case2 xs => simpa [mergeRuns] using good xs (by simp)
  | case3 xs ys rest ih =>
    rw [mergeRuns]
    obtain ⟨perm, ordered⟩ := ih (pass_sorted _ good)
    exact ⟨perm.trans (pass_perm _), ordered⟩

def rankOrder (pool : List Value) := mergeRuns (pool.map fun x => [x])

theorem rankOrder_eq (pool : List Value) : rankOrder pool = pool.mergeSort ascending := by
  have flat : (pool.map (fun x => [x])).flatten = pool := by
    induction pool <;> simp_all
  have good : runsOrdered (pool.map fun x => [x]) := by
    intro xs member
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp member
    simp
  obtain ⟨perm, ordered⟩ := merge_spec _ good
  rw [flat] at perm
  unfold rankOrder
  exact order_unique perm (by simpa only [ascending, decide_eq_true_eq] using ordered)

structure Entry where
  id : Nat
  kind : AttributeType
  bits : List Bool

/-- Each rank is assigned by position in the sorted view. Its identifier
is the position in the original dictionary, which need not be sorted. -/
def emit (pool table : List Value) : List Entry :=
  table.zipIdx.map fun (x, i) => ⟨pool.idxOf x, x.type, digits (width pool.length) i⟩

theorem storage {pool table : List Value} (permutation : table.Perm pool) :
    (emit pool table).length = pool.length ∧
    ((emit pool table).map fun row => row.bits.length).sum = pool.length * width pool.length := by
  simp [emit, permutation.length_eq, Function.comp_def, digits_length, List.map_const']

theorem key_fact {pool : List Value} {a : Value} (distinct : pool.Nodup)
    (ha : a ∈ pool) (k : AttributeType) (bits : List Bool) :
    Entry.mk (pool.idxOf a) k bits ∈ emit pool (pool.mergeSort ascending) ↔
      k = a.type ∧ bits = word pool a := by
  have inside := List.idxOf_lt_length_iff.mpr ((List.mem_mergeSort (le := ascending)).mpr ha)
  have unique := (List.mergeSort_perm pool ascending).nodup_iff.mpr distinct
  rw [emit, List.mem_map]
  constructor
  · rintro ⟨⟨x, i⟩, atIndex, same⟩
    obtain ⟨bound, hx⟩ := List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp atIndex)
    change i < (pool.mergeSort ascending).length at bound
    change (pool.mergeSort ascending)[i] = x at hx
    have member : x ∈ pool := List.mem_mergeSort.mp (hx ▸ List.getElem_mem bound)
    have eq : x = a := (id_iff member ha).mp (congrArg Entry.id same)
    have pos := unique.idxOf_getElem i bound
    rw [hx, eq] at pos
    change Entry.mk _ x.type (digits (width pool.length) i) = _ at same
    rw [eq, ← pos] at same
    exact ⟨(congrArg Entry.kind same).symm, (congrArg Entry.bits same).symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨(a, (pool.mergeSort ascending).idxOf a), ?_, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.mpr
      ((List.getElem?_eq_getElem inside).trans (congrArg some (List.getElem_idxOf inside)))

/-- Two positive lookups followed by a ground rank comparison. The
ordered operators share a kind variable. Disequality leaves the kinds free. -/
def lookupBefore (facts : List Entry) (sameKind : Bool) (x y : Nat) : Prop :=
  ∃ k l xs ys, Entry.mk x k xs ∈ facts ∧ Entry.mk y l ys ∈ facts ∧
    (sameKind = true → k = l) ∧ Before xs ys

def derives (facts : List Entry) (op : ComparisonOperator) (x y : Nat) : Prop :=
  match op with
  | .equal => x = y
  | .different => lookupBefore facts false x y ∨ lookupBefore facts false y x
  | .less => lookupBefore facts true x y
  | .lessEqual => lookupBefore facts true x y ∨ x = y
  | .greater => lookupBefore facts true y x
  | .greaterEqual => lookupBefore facts true y x ∨ x = y

/-- Exact for the six D0 comparison judgments after both arguments have
been supplied by positive premises or literals in the finite vocabulary. -/
theorem derives_iff {pool table : List Value} {a b : Value} (op : ComparisonOperator)
    (distinct : pool.Nodup) (permutation : table.Perm pool)
    (ordered : table.Pairwise fun x y => key x ≤ key y)
    (ha : a ∈ pool) (hb : b ∈ pool) (sa : a.type ≠ .floating) (sb : b.type ≠ .floating) :
    derives (emit pool table) op (pool.idxOf a) (pool.idxOf b) ↔
      Executable.compare op a b = true := by
  rw [order_unique permutation ordered]
  refine Iff.trans ?_ ((guard_exact op ha hb sa sb).trans (Executable.policy.exact op a b).symm)
  cases op <;> simp [derives, guard, lookupBefore, less, key_fact distinct ha, key_fact distinct hb]

/-- The bottom-up preparation has no sorting premise. The remaining
hypotheses describe D0's dictionary and the two already-bound operands. -/
theorem prepared_iff {pool : List Value} {a b : Value} (op : ComparisonOperator)
    (distinct : pool.Nodup) (ha : a ∈ pool) (hb : b ∈ pool)
    (sa : a.type ≠ .floating) (sb : b.type ≠ .floating) :
    derives (emit pool (rankOrder pool)) op (pool.idxOf a) (pool.idxOf b) ↔
      Executable.policy.Holds op a b := by
  rw [rankOrder_eq, derives_iff op distinct (List.mergeSort_perm pool ascending) (sorted pool) ha hb sa sb]
  exact Executable.policy.exact op a b

/-- Shortening the word can hide a strict inequality. -/
example : (1 : Nat) < 2 ∧ ¬ Before (digits 1 1) (digits 1 2) := by
  refine ⟨by decide, fun bad => ?_⟩
  cases bad with | high rest => cases rest

/-- A rank difference between types witnesses disequality but does not
license a numeric comparison between a signed and an unsigned value. -/
example : let pool := [Value.unsigned 0, Value.number 1]
    guard pool .different (.number 1) (.unsigned 0) ∧
    ¬ guard pool .less (.number 1) (.unsigned 0) := by
  dsimp only
  constructor
  · apply (guard_exact _ (by simp) (by simp) (by decide) (by decide)).mpr
    simp [Executable.policy]
  · intro h
    exact (by decide : Value.type (.number 1) ≠ Value.type (.unsigned 0)) h.1

end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogIR.Ranked
