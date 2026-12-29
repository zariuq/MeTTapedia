module

public import Mettapedia.Machines.CollectionPages

/-!
# An exact forwarding map with optional dense pages

A dense page stores one offset and image per position. A distinct byte
address at an occupied position still fits in the ordinary map. A
failure to reserve a page has the same effect as choosing a sparse
representation there. Insertion never displaces a different address.

The final bound is for page count. The ordinary map still accounts for
the addresses that did not enter these pages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForwardingPages

open CollectionPages (Key Table)

variable {V : Type}

structure Map (V : Type) where
  dense : Table (Nat × V)
  ordinary : Nat → Option V

def position (a : Nat) : Key := (0, a / 64)

theorem coordinates {a b : Nat} :
    position a = position b ∧ a % 64 = b % 64 ↔ a = b := by
  simp only [position,Prod.mk.injEq,true_and]
  omega

def slot (m : Map V) (a : Nat) :=
  CollectionPages.read 64 m.dense (position a)

def observe (m : Map V) (a : Nat) : Option V :=
  match slot m a with
  | none => m.ordinary a
  | some (tag,v) => if tag = a % 64 then some v else m.ordinary a

def put (available : Bool) (m : Map V) (a : Nat) (v : V) : Map V :=
  let fits := match slot m a with
    | none => available
    | some (tag,_) => tag == a % 64
  if fits then
    {m with dense := CollectionPages.write 64 m.dense (position a) (a % 64,v)}
  else {m with ordinary := Function.update m.ordinary a (some v)}

theorem observe_put (available : Bool) (m : Map V) (a b : Nat) (v : V) :
    observe (put available m a v) b =
      if a = b then some v else observe m b := by
  have filled :
      slot ⟨CollectionPages.write 64 m.dense (position a) (a % 64,v),m.ordinary⟩ b =
        if position a = position b then some (a%64,v) else slot m b :=
    CollectionPages.read_write (by decide : 0 < 64) _ _ _ _
  have saved :
      slot ⟨m.dense,Function.update m.ordinary a (some v)⟩ b = slot m b := rfl
  by_cases same : position a = position b
  · have eq : a = b ↔ a % 64 = b % 64 :=
      ⟨fun h => h ▸ rfl, fun h => coordinates.mp ⟨same,h⟩⟩
    rw [ite_eq_left same] at filled
    have atB : slot m b = slot m a := by simp [slot,same]
    by_cases identical : a = b
    · subst b
      cases h : slot m a with
      | none => cases available <;> simp [put,h,observe,filled,saved]
      | some pair =>
        obtain ⟨tag,u⟩ := pair
        by_cases hit : tag = a % 64 <;> simp [put,h,hit,observe,filled,saved]
    · have off := mt eq.mpr identical
      have spill : (Function.update m.ordinary a (some v)) b = m.ordinary b :=
        Function.update_of_ne (Ne.symm identical) _ _
      cases h : slot m a with
      | none =>
        cases available <;> simp [put,h,observe,filled,saved,atB,off,identical,spill]
      | some pair =>
        obtain ⟨tag,u⟩ := pair
        by_cases hit : tag = a % 64 <;>
          simp [put,h,hit,observe,filled,saved,atB,off,identical,spill]
  · have ne : a ≠ b := fun e => same (congrArg position e)
    rw [ite_eq_right same] at filled
    dsimp only [put]
    rw [ite_eq_right ne]
    split_ifs <;> simp only [observe,filled,saved,Function.update_of_ne (Ne.symm ne)]

theorem observations (m : Map V) (writes : List (Bool × Nat × V)) :
    observe (writes.foldl (fun t x => put x.1 t x.2.1 x.2.2) m) =
      writes.foldl (fun (t : Nat → Option V) x => Function.update t x.2.1 (some x.2.2)) (observe m) := by
  induction writes generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    have step : observe (put x.1 m x.2.1 x.2.2) =
        Function.update (observe m) x.2.1 (some x.2.2) := by
      funext a
      rw [observe_put]
      simp [Function.update_apply,eq_comm]
    rw [step]

def empty : Map V := ⟨fun _ => .empty, fun _ => none⟩

theorem small_collision :
    let m := put true (put true empty 8 10) 16 20
    observe m 8 = some 10 ∧ observe m 16 = some 20 ∧ observe m 24 = none := by
  simp only [observe_put]
  simp [empty,observe,slot,CollectionPages.read,CollectionPages.get]

theorem full_identity :
    let m := put false (put true empty 8 10) 8 12
    observe m 8 = some 12 ∧ observe m 4104 = none := by
  simp only [observe_put]
  simp [empty,observe,slot,CollectionPages.read,CollectionPages.get]

/-- Every distinct dense insertion pays one unit. A page may be
reserved only after its full price is available. -/
inductive Funded (initial price : Nat) : Nat → Nat → Nat → Prop
  | start : Funded initial price 0 0 initial
  | reserve {n k c} : Funded initial price n k c → price ≤ c →
      Funded initial price (n+1) k (c-price)
  | occupy {n k c} : Funded initial price n k c →
      Funded initial price n (k+1) (c+1)

theorem budget_kept {initial price n k c : Nat} (h : Funded initial price n k c) :
    price*n + c = initial + k := by
  induction h with
  | start => simp
  | reserve _ _ ih => rw [Nat.mul_succ]; omega
  | occupy _ ih => omega

theorem page_bound {n k c : Nat} (h : Funded 384 24 n k c) :
    n ≤ 16 + k / 24 := by
  have := budget_kept h
  omega

/-- Pages are reserved in whole batches of 256. At most the tail of
the last batch remains unused, even for an irregular source. -/
theorem reserved_bound {n k c : Nat} (h : Funded 384 24 n k c) :
    let reserved := ((n + 255) / 256) * 256
    n ≤ reserved ∧ reserved ≤ 16 + k / 24 + 255 := by
  have := page_bound h
  dsimp only
  omega

/-! ## Copy a repeated constructor without one general frame per cell

Each pending record keeps the key and the finished payload. The
constructor is common to the run. The completion operation can
both build a new root and publish its address in the forwarding map.
A previous tail or an ordinary copy supplies the final state.
-/

variable {K A S : Type}

def rebuild (finish : K → A → S → Option S) : List (K × A) → Option S → Option S
  | [], tail => tail
  | (key,item) :: rest, tail => (rebuild finish rest tail).bind (finish key item)

def unwind (finish : K → A → S → Option S) : List (K × A) → Option S → Option S
  | [], state => state
  | (key,item) :: stack, state => unwind finish stack (state.bind (finish key item))

theorem stack_append (finish : K → A → S → Option S) (xs ys : List (K × A))
    (state : Option S) :
    unwind finish (xs ++ ys) state = unwind finish ys (unwind finish xs state) := by
  induction xs generalizing state with
  | nil => simp [unwind]
  | cons pair xs ih => cases pair; simp [unwind,ih]

theorem stack_exact (finish : K → A → S → Option S) (xs : List (K × A))
    (tail : Option S) : unwind finish xs.reverse tail = rebuild finish xs tail := by
  induction xs with
  | nil => rfl
  | cons pair xs ih => cases pair; simp [List.reverse_cons,stack_append,ih,rebuild,unwind]

theorem incomplete_tail (finish : K → A → S → Option S) (xs : List (K × A)) :
    unwind finish xs none = none := by
  induction xs with
  | nil => rfl
  | cons pair xs ih => cases pair; simp [unwind,ih]

theorem order_matters :
    let prepend := fun (_ : Nat) (x : Nat) (s : List Nat) => some (x :: s)
    unwind prepend [(0,1),(1,2)] (some []) ≠
      rebuild prepend [(0,1),(1,2)] (some []) := by decide

end Mettapedia.Machines.ForwardingPages
