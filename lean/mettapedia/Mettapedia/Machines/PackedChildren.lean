module

public import Mettapedia.Machines.ParentSiblings
public import Mettapedia.Machines.SmallTupleView

/-!
# Short expressions stored inside the node

The first child shares its word with a weak parent and the overflow
hint. When the remaining children fit, the two words otherwise used
as an offset and a cached head can contain them. The high bits record
a symbolic first child and the choice of representation.

The observable interface is an ordered list of ordinary references,
its symbolic head and the parent information. An offset into an item
array is deliberately outside that interface.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PackedChildren

open ParentIndex (word label parent)
open ParentIndex.Siblings (pack layout)
open SmallTupleView (Request ordinary Key code)

structure Expression where
  args : Request
  symbol : Bool
  weak : Nat
  overflow : Bool
  deriving DecidableEq

structure Row where
  length : Nat
  payload : Nat
  start : Nat
  head : Nat
  deriving DecidableEq

def Expression.valid (x : Expression) : Prop :=
  (∀ a ∈ x.args, ordinary a) ∧ x.weak < 2^31 ∧ (x.args = [] → x.symbol = false)

def Expression.head (x : Expression) := if x.symbol then x.args.headD 0 else 0

def packed (x : Expression) (key : Key) : Row :=
  ⟨x.args.length,pack key.x.val x.weak x.overflow,
    word 31 x.symbol.toNat key.y.val,word 31 1 key.z.val⟩

def spread (x : Expression) (base : Nat) : Row :=
  ⟨x.args.length,pack (x.args.headD 0) x.weak x.overflow,base,x.head⟩

def choose (enabled : Bool) (x : Expression) : Option Key :=
  if enabled then code x.args else none

def row (enabled : Bool) (x : Expression) (base : Nat) :=
  match choose enabled x with
  | none => spread x base
  | some k => packed x k

def spill (enabled : Bool) (x : Expression) :=
  if (choose enabled x).isSome then [] else x.args

def Row.localData (r : Row) := decide (r.head ≥ 2^31)

def Row.children (r : Row) (pool : List Nat) :=
  if r.localData then [r.payload / 2^32,r.start % 2^31,r.head % 2^31].take r.length
  else (pool.drop r.start).take r.length

def Row.symbol (r : Row) : Bool :=
  if r.localData then decide (r.start ≥ 2^31) else decide (r.head ≠ 0)

def Row.observe (r : Row) (pool : List Nat) : Expression :=
  ⟨r.children pool,r.symbol,r.payload % 2^32 % 2^31,decide (r.payload % 2^32 ≥ 2^31)⟩

def Row.headSymbol (r : Row) :=
  if r.localData then if r.symbol then r.payload / 2^32 else 0 else r.head

theorem bit (x : Nat) (fits : x < 2^31) (b : Bool) :
    word 31 b.toNat x < 2^32 ∧ (decide (word 31 b.toNat x ≥ 2^31)) = b := by
  cases b <;> simp [word] <;> omega

theorem first_small {x : Expression} (good : x.valid) :
    x.args.headD 0 < 2^31 ∧ (x.args ≠ [] → 0 < x.args.headD 0) := by
  obtain ⟨args,s,w,b⟩ := x
  cases args with
  | nil => exact ⟨by simp,fun h => (h rfl).elim⟩
  | cons a xs =>
    have ok := of_decide_eq_true (good.1 a List.mem_cons_self)
    exact ⟨ok.2,fun _ => ok.1⟩

theorem head_ok {x : Expression} (good : x.valid) :
    x.head < 2^31 ∧ decide (x.head ≠ 0) = x.symbol := by
  have bound := first_small good
  unfold Expression.head
  cases h : x.symbol with
  | false => simp
  | true =>
    have nonempty : x.args ≠ [] := by
      intro nil
      cases h.symm.trans (good.2.2 nil)
    exact ⟨bound.1,decide_eq_true (Nat.ne_of_gt (bound.2 nonempty))⟩

theorem unpack {xs : Request} {k : Key} (made : code xs = some k) :
    k.x.val < 2^31 ∧ k.y.val < 2^31 ∧ k.z.val < 2^31 ∧
    k.x.val = xs.headD 0 ∧ [k.x.val,k.y.val,k.z.val].take xs.length = xs := by
  match xs with
  | [] => cases made; decide
  | [x] =>
    rw [SmallTupleView.code] at made
    split at made
    · rename_i ok
      cases made
      simp [SmallTupleView.word_exact ok,(of_decide_eq_true ok).2]
    · contradiction
  | [x,y] =>
    rw [SmallTupleView.code] at made
    split at made
    · rename_i ok
      cases made
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      simp [SmallTupleView.word_exact a,SmallTupleView.word_exact b,
        (of_decide_eq_true a).2,(of_decide_eq_true b).2]
    · contradiction
  | [x,y,z] =>
    rw [SmallTupleView.code] at made
    split at made
    · rename_i ok
      cases made
      obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
      simp [SmallTupleView.word_exact a,SmallTupleView.word_exact b,SmallTupleView.word_exact c,
        (of_decide_eq_true a).2,(of_decide_eq_true b).2,(of_decide_eq_true c).2]
    · contradiction
  | _ :: _ :: _ :: _ :: _ => cases made

theorem link {a w : Nat} (first : a < 2^31) (weak : w < 2^31) (b : Bool) :
    pack a w b < 2^63 ∧ pack a w b / 2^32 = a ∧ pack a w b % 2^32 % 2^31 = w ∧
      decide (pack a w b % 2^32 ≥ 2^31) = b := by
  obtain ⟨_,hi,lo,_⟩ := layout (first := a) (by omega) weak b
  have bits := bit w weak b
  refine ⟨?_,hi,lo,?_⟩
  · calc
      _ < a * 2^32 + 2^32 := Nat.add_lt_add_left bits.1 _
      _ = (a+1)*2^32 := (Nat.succ_mul a _).symm
      _ ≤ 2^31 * 2^32 := Nat.mul_le_mul_right _ first
      _ = 2^63 := by decide
  · rw [pack,parent _ _ _ bits.1]
    exact bits.2

theorem direct {x : Expression} {k : Key} (good : x.valid) (made : code x.args = some k)
    (pool : List Nat) :
    (packed x k).localData = true ∧ (packed x k).observe pool = x ∧
    (packed x k).headSymbol = x.head := by
  obtain ⟨a,b,c,first,contents⟩ := unpack made
  obtain ⟨_,hi,lo,tag⟩ := link a good.2.1 x.overflow
  have marker : (packed x k).localData = true := (bit _ c true).2
  have sym : (packed x k).symbol = x.symbol := by
    rw [Row.symbol,marker,ite_eq_left rfl]
    exact (bit _ b _).2
  refine ⟨marker,?_,?_⟩
  · rw [Row.observe,sym,Row.children,marker,ite_eq_left rfl]
    simp only [packed,hi,lo,parent 31 _ _ b,parent 31 _ _ c,contents]
    erw [tag]
  · rw [Row.headSymbol,marker,ite_eq_left rfl,sym,Expression.head]
    simp only [packed,hi]
    rw [first]

theorem indirect {x : Expression} (good : x.valid) (before after : List Nat) :
    (spread x before.length).localData = false ∧
    (spread x before.length).observe (before ++ x.args ++ after) = x ∧
    (spread x before.length).headSymbol = x.head := by
  obtain ⟨_,_,lo,tag⟩ := link (first_small good).1 good.2.1 x.overflow
  obtain ⟨size,symbol⟩ := head_ok good
  have marker : (spread x before.length).localData = false := decide_eq_false (Nat.not_le_of_lt size)
  refine ⟨marker,?_,?_⟩
  · rw [Row.observe,Row.children,Row.symbol,marker,ite_eq_right (by decide),ite_eq_right (by decide)]
    simp only [spread,lo,List.append_assoc,List.drop_left,List.take_left]
    erw [tag,symbol]
  · rw [Row.headSymbol,marker,ite_eq_right (by decide)]
    rfl
theorem correct (enable : Bool) {x : Expression} (good : x.valid) (before after : List Nat) :
    let r := row enable x before.length
    r.observe (before ++ spill enable x ++ after) = x ∧ r.headSymbol = x.head := by
  dsimp only [row,spill]
  cases chosen : choose enable x with
  | none => exact (indirect good before after).2
  | some k =>
    have made : code x.args = some k := by
      cases enable with
      | false => cases chosen
      | true => exact chosen
    exact (direct good made _).2

def Row.fits (r : Row) : Prop :=
  r.length < 2^32 ∧ r.payload < 2^63 ∧ r.start < 2^32 ∧ r.head < 2^32

theorem bounded (enable : Bool) {x : Expression} (good : x.valid)
    (len : x.args.length < 2^32) (base : Nat) (room : base < 2^32) :
    (row enable x base).fits := by
  rw [row]
  cases chosen : choose enable x with
  | none =>
    have sym := (head_ok good).1
    exact ⟨len,(link (first_small good).1 good.2.1 _).1,room,Nat.lt_trans sym (by decide)⟩
  | some k =>
    have made : code x.args = some k := by
      cases enable with
      | false => cases chosen
      | true => exact chosen
    obtain ⟨a,b,c,_⟩ := unpack made
    exact ⟨len,(link a good.2.1 _).1,(bit _ b _).1,(bit _ c true).1⟩

theorem selected (enable : Bool) {x : Expression} (good : x.valid) (base : Nat) :
    (row enable x base).localData = true ↔ enable = true ∧ x.args.length ≤ 3 := by
  have allowed : (choose enable x).isSome = true ↔ enable = true ∧ x.args.length ≤ 3 := by
    cases enable <;> simp [choose,SmallTupleView.eligible]
    exact fun _ => good.1
  rw [← allowed,row]
  cases chosen : choose enable x with
  | none =>
    have nope : (spread x base).localData = false := decide_eq_false (Nat.not_le_of_lt (head_ok good).1)
    simp [nope]
  | some k =>
    have entry : code x.args = some k := by
      cases enable with
      | false => cases chosen
      | true => exact chosen
    simp [(direct good entry []).1]

/-- A list of rows can mix clients and policies. Neither offsets nor
the extent of the backing array are inferred from the number of nodes. -/
abbrev Policy := Expression → Bool

def items (policy : Policy) (xs : List Expression) :=
  xs.flatMap fun x => spill (policy x) x

def rows (policy : Policy) : Nat → List Expression → List Row
  | _, [] => []
  | start, x :: xs =>
    row (policy x) x start :: rows policy (start + (spill (policy x) x).length) xs

theorem read_all (policy : Policy) (before after : List Nat) {xs : List Expression}
    (good : ∀ x ∈ xs, x.valid) :
    (rows policy before.length xs).map
      (fun r => r.observe (before ++ items policy xs ++ after)) = xs := by
  induction xs generalizing before with
  | nil => rfl
  | cons x xs ih =>
    rw [rows,List.map_cons]
    have first := (correct (policy x) (good x List.mem_cons_self) before (items policy xs ++ after)).1
    have rest := ih (before ++ spill (policy x) x) (fun u m => good u (List.mem_cons_of_mem _ m))
    rw [List.length_append] at rest
    simp only [items,List.flatMap_cons,List.append_assoc] at first rest ⊢
    rw [first,rest]

theorem relocate (fromPolicy toPolicy : Policy) (old fresh : List Nat) {xs : List Expression}
    (good : ∀ x ∈ xs, x.valid) :
    (rows fromPolicy old.length xs).map (fun r => r.observe (old ++ items fromPolicy xs ++ [])) =
      (rows toPolicy fresh.length xs).map (fun r => r.observe (fresh ++ items toPolicy xs ++ [])) :=
  (read_all fromPolicy old [] good).trans (read_all toPolicy fresh [] good).symm

/-- Only references stored outside the node contribute to this
part of the store. The formula says nothing about total memory. -/
theorem space (policy : Policy) {xs : List Expression} (good : ∀ x ∈ xs, x.valid) :
    (items policy xs).length =
      (xs.map fun x => if policy x ∧ x.args.length ≤ 3 then 0 else x.args.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have shorter := ih (fun u m => good u (List.mem_cons_of_mem _ m))
    have valid := (good x List.mem_cons_self).1
    rw [show items policy (x :: xs) = spill (policy x) x ++ items policy xs from rfl,
      List.length_append,shorter,List.map_cons,List.sum_cons]
    cases how : policy x <;> simp [spill,choose,SmallTupleView.eligible]
    by_cases small : x.args.length ≤ 3
    · rw [ite_eq_left ⟨small,valid⟩,ite_eq_left small]
      rfl
    · simp [small]

namespace Examples

def short : Expression := ⟨[3,5,7],true,11,true⟩
def long : Expression := ⟨[2,4,6,8],false,0,false⟩

theorem boundary :
    items (fun _ => true) [short,long] = long.args ∧
    (row true short 0).observe long.args = short ∧
    (row true long 0).observe long.args = long ∧
    (row true short 0).headSymbol = 3 ∧ (row true long 0).headSymbol = 0 := by decide

/-- A consumer of raw offsets cannot be silently moved into this
region. It may read an entirely different list. -/
theorem raw_offset :
    let r := row true short 0
    (long.args.drop r.start).take r.length ≠ short.args ∧
    r.children long.args = short.args := by decide

/-- Trying to store the high bit of a child as a tag loses identity. -/
theorem truncated :
    let special : Expression := ⟨[1,2^31],false,0,false⟩
    choose true special = none ∧ (word 31 0 (2^31) % 2^31) = 0 := by decide

end Examples


/-! ## Comparing expressions in a multiset

A key contains the symbolic head and arity. The comparison of equal
keys may depend on additional information such as a term number and
a shape. These belong to the occurrence, independently of storage.
Positions in a request can repeat. A missing position blocks the
whole request.
-/

abbrev HeadArity := Nat × Nat

def Expression.orderKey (x : Expression) : HeadArity := (x.head,x.args.length)

def Row.orderKey (r : Row) : HeadArity := (r.headSymbol,r.length)

theorem order_key (enable : Bool) {x : Expression} (good : x.valid) (start : Nat) :
    (row enable x start).orderKey = x.orderKey := by
  have head : (row enable x start).headSymbol = x.head := by
    simpa using (correct enable good (List.replicate start 0) []).2
  apply Prod.ext head
  simp only [Row.orderKey, Expression.orderKey, row]
  split <;> rfl

theorem order_keys (policy : Policy) (start : Nat) {xs : List Expression}
    (good : ∀ x ∈ xs, x.valid) :
    (rows policy start xs).map Row.orderKey = xs.map Expression.orderKey := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [rows,List.map_cons,List.map_cons,order_key _ (good x List.mem_cons_self),
      ih _ (fun y h => good y (List.mem_cons_of_mem _ h))]

def precedes {α : Type} (tie : α → α → Bool) (x y : HeadArity × α) : Bool :=
  if x.1.1 != y.1.1 then x.1.1 < y.1.1
  else if x.1.2 != y.1.2 then x.1.2 < y.1.2
  else tie x.2 y.2

def ordered {α : Type} (keys : List HeadArity) (atRow : α → Nat)
    (tie : α → α → Bool) (occurrences : List α) : Option (List α) := do
  let entries ← occurrences.mapM fun a => keys[atRow a]?.map fun key => (key,a)
  return (entries.mergeSort (precedes tie)).map Prod.snd

theorem order_preserved {α : Type} (policy : Policy) (start : Nat)
    {xs : List Expression} (good : ∀ x ∈ xs, x.valid)
    (atRow : α → Nat) (tie : α → α → Bool) (occurrences : List α) :
    ordered ((rows policy start xs).map Row.orderKey) atRow tie occurrences =
      ordered (xs.map Expression.orderKey) atRow tie occurrences := by
  rw [order_keys _ _ good]

namespace Examples

def reversed : List Expression := [⟨[2,1],true,0,false⟩,⟨[1,2],true,0,false⟩]

theorem repeated :
    ordered ((rows (fun _ => true) 0 reversed).map Row.orderKey) id Nat.ble [0,1,0] =
      some [1,0,0] ∧
    ordered ((rows (fun _ => true) 0 reversed).map Row.orderKey) id Nat.ble [0,2] =
      none := by
  constructor
  · let a : HeadArity × Nat := ((2,2),0)
    let b : HeadArity × Nat := ((1,2),1)
    change some ((([a,b] ++ [a]).mergeSort (precedes Nat.ble)).map Prod.snd) = _
    rw [List.mergeSort_append [a,b] [a] (by decide) (by decide),
      List.mergeSort_pair,List.mergeSort_singleton,ite_eq_right (by decide +revert)]
    rw [List.cons_merge_cons,ite_eq_left (by decide +revert),List.cons_merge_cons,ite_eq_left (by decide +revert),List.nil_merge]
    rfl
  · rfl

/-- Two packed applications of arity two have the same head word.
Comparing that word exposes allocation order instead of symbol order. -/
theorem reversed_raw :
    let rs := rows (fun _ => true) 0 reversed
    ordered (rs.map fun r => (r.head,r.length)) id Nat.ble [0,1] = some [0,1] ∧
    ordered (rs.map Row.orderKey) id Nat.ble [0,1] = some [1,0] := by
  let a : HeadArity × Nat := ((2,2),0)
  let b : HeadArity × Nat := ((1,2),1)
  let c : HeadArity × Nat := ((2^31,2),0)
  let d : HeadArity × Nat := ((2^31,2),1)
  change some (([c,d].mergeSort (precedes Nat.ble)).map Prod.snd) = _ ∧
    some (([a,b].mergeSort (precedes Nat.ble)).map Prod.snd) = _
  rw [List.mergeSort_pair,List.mergeSort_pair]
  decide +revert

end Examples

end Mettapedia.Machines.PackedChildren
