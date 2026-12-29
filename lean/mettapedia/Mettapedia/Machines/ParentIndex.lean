module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Indexing an expression at a child

A selected child can hold the first parent that names it. Other parents
of that child go into the ordinary table. After a collection the first
parent may be gone while a sibling is still live. The child then carries
a tombstone. A genuinely unused cell, on the other hand, lets a client
skip even a separate memo probe.

Only the routing function must be fixed in the region. Symbols, frozen
children and representations with their own canonicalization can opt
out. No test on the location of a child decides equality of its parents.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ParentIndex

universe u v w

inductive Cell (K : Type u) (V : Type v)
  | unused
  | tombstone
  | occupied (key : K) (value : V)

structure Index (K : Type u) (V : Type v) (S : Type w) where
  child : S → Cell K V
  overflow : K → Option V

variable {K : Type u} {V : Type v} {S : Type w}
  (route : K → Option S) (t : Index K V S)

def empty : Index K V S := ⟨fun _ => .unused,fun _ => none⟩

def Vacant (k : K) : Prop := ∃ i, route k = some i ∧ t.child i = .unused

def Sound : Prop := ∀ k, Vacant route t k → t.overflow k = none

theorem empty_sound : Sound route (empty : Index K V S) := fun _ _ => rfl

variable [DecidableEq K]

/-- Search independently of the shortcut. -/
def lookup (k : K) : Option V :=
  match route k with
  | some i =>
    match t.child i with
    | .occupied q x => if q = k then some x else t.overflow k
    | _ => t.overflow k
  | none => t.overflow k

variable [DecidableEq S]

def put (k : K) (x : V) : Index K V S :=
  let store := {t with overflow := Function.update t.overflow k (some x)}
  match route k with
  | none => store
  | some i =>
    let direct := {t with child := Function.update t.child i (.occupied k x)}
    match t.child i with
    | .unused => direct
    | .tombstone => store
    | .occupied q _ => if q = k then direct else store

def remove (k : K) : Index K V S :=
  let cleared := {t with overflow := Function.update t.overflow k none}
  match route k with
  | none => cleared
  | some i =>
    match t.child i with
    | .occupied q _ =>
      if q = k then {cleared with child := Function.update t.child i .tombstone} else cleared
    | _ => cleared

theorem lookup_put (k : K) (x : V) (q : K) :
    lookup route (put route t k x) q = if k = q then some x else lookup route t q := by
  by_cases same : k = q
  · subst q
    cases h : route k with
    | none => simp [lookup,put,h]
    | some i =>
      cases c : t.child i with
      | occupied a b =>
        by_cases hit : a = k <;> simp [lookup,put,h,c,hit]
      | _ => simp [lookup,put,h,c]
  · have ne := Ne.symm same
    cases h : route k with
    | none => simp [lookup,put,h,ne,same]
    | some i =>
      cases h' : route q with
      | none =>
        cases c : t.child i <;> simp [lookup,put,h,h',c,same,ne]
        split <;> simp [ne]
      | some j =>
        by_cases addr : j = i
        · subst j
          cases c : t.child i with
          | occupied a b =>
            by_cases hit : a = k
            · subst a; simp [lookup,put,h,h',c,same]
            · simp [lookup,put,h,h',c,same,ne,hit]
          | _ => simp [lookup,put,h,h',c,same,ne]
        · cases c : t.child i with
          | occupied a b =>
            by_cases hit : a = k <;> simp [lookup,put,h,h',c,hit,ne,same,addr]
          | _ => simp [lookup,put,h,h',c,ne,same,addr]

theorem lookup_remove (k q : K) :
    lookup route (remove route t k) q = if k = q then none else lookup route t q := by
  by_cases same : k = q
  · subst q
    cases h : route k with
    | none => simp [lookup,remove,h]
    | some i =>
      cases c : t.child i with
      | occupied a b =>
        by_cases hit : a = k <;> simp [lookup,remove,h,c,hit]
      | _ => simp [lookup,remove,h,c]
  · have ne := Ne.symm same
    cases h : route k with
    | none => simp [lookup,remove,h,ne,same]
    | some i =>
      cases c : t.child i with
      | occupied a b =>
        by_cases hit : a = k
        · subst a
          cases h' : route q with
          | none => simp [lookup,remove,h,h',c,same,ne]
          | some j =>
            by_cases addr : j = i
            · subst j; simp [lookup,remove,h,h',c,same,ne]
            · simp [lookup,remove,h,h',c,same,ne,addr]
        · simp [lookup,remove,h,c,same,ne,hit]
      | _ => simp [lookup,remove,h,c,same,ne]


theorem Sound.put (valid : Sound route t) (k : K) (x : V) :
    Sound route (ParentIndex.put route t k x) := by
  rintro q ⟨j,rj,free⟩

  cases h : route k with
  | none =>
    have ne : q ≠ k := by rintro rfl; rw [h] at rj; contradiction
    simp only [ParentIndex.put,h] at free ⊢
    rw [Function.update_of_ne ne]
    exact valid q ⟨j,rj,free⟩
  | some i =>
    have stored (used : t.child i ≠ .unused) (vacant : t.child j = .unused) :
        Function.update t.overflow k (some x) q = none := by
      have ne : q ≠ k := by
        rintro rfl
        have eq := Option.some.inj (rj.symm.trans h)
        exact used (eq ▸ vacant)
      rw [Function.update_of_ne ne]
      exact valid q ⟨j,rj,vacant⟩
    have direct (vacant : Function.update t.child i (.occupied k x) j = .unused) : t.overflow q = none := by
      by_cases eq : j = i
      · simp [eq] at vacant
      · exact valid q ⟨j,rj,by simpa [eq] using vacant⟩
    cases c : t.child i with
    | unused => simp only [ParentIndex.put,h,c] at free ⊢; exact direct free
    | tombstone =>
      simp only [ParentIndex.put,h,c] at free ⊢
      exact stored (by simp [c]) free
    | occupied a b =>
      by_cases eq : a = k <;> simp [ParentIndex.put,h,c,eq] at free ⊢
      · exact direct free
      · exact stored (by simp [c]) free

theorem Sound.remove (valid : Sound route t) (k : K) :
    Sound route (ParentIndex.remove route t k) := by
  rintro q ⟨j,rj,free⟩
  have old : t.child j = .unused := by
    cases h : route k with
    | none => simpa [ParentIndex.remove,h] using free
    | some i =>
      cases c : t.child i with
      | occupied a b =>
        by_cases hit : a = k
        · by_cases eq : j = i <;> simp [ParentIndex.remove,h,c,hit,eq] at free
          exact free
        · simpa [ParentIndex.remove,h,c,hit] using free
      | _ => simpa [ParentIndex.remove,h,c] using free
  have update : Function.update t.overflow k none q = none := by
    by_cases eq : q = k
    · simp [eq]
    · rw [Function.update_of_ne eq]; exact valid q ⟨j,rj,old⟩
  unfold ParentIndex.remove
  split
  · exact update
  · split
    · split <;> exact update
    · exact update


/-- Overwriting or removing a key is specified by point update on a
partial function. The index maintains a separate distinguished parent. -/
abbrev Edit (K : Type u) (V : Type v) := K × Option V

def change (op : Edit K V) : Index K V S :=
  match op.2 with
  | none => remove route t op.1
  | some value => put route t op.1 value

def build (ops : List (Edit K V)) : Index K V S :=
  ops.foldl (fun idx op => change route idx op) empty

def contents (ops : List (Edit K V)) : K → Option V :=
  ops.foldl (fun m op => Function.update m op.1 op.2) (fun _ => none)

theorem apply_edits (valid : Sound route t) (ops : List (Edit K V)) :
    let updated := ops.foldl (fun idx op => change route idx op) t
    Sound route updated ∧ lookup route updated =
      ops.foldl (fun m op => Function.update m op.1 op.2) (lookup route t) := by
  induction ops generalizing t with
  | nil => exact ⟨valid,rfl⟩
  | cons h ops ih =>
    obtain ⟨k,value⟩ := h
    have sound : Sound route (change route t (k,value)) := by
      cases value with
      | none => exact Sound.remove _ _ valid _
      | some x => exact Sound.put _ _ valid _ _
    have found : lookup route (change route t (k,value)) =
        Function.update (lookup route t) k value := by
      funext q
      cases value with
      | none => simp [change,lookup_remove,Function.update_apply,eq_comm]
      | some x => simp [change,lookup_put,Function.update_apply,eq_comm]
    have answer := ih _ sound
    rw [found] at answer
    exact answer

theorem build_exact (ops : List (Edit K V)) :
    Sound route (build route ops) ∧ lookup route (build route ops) = contents ops := by
  have result := apply_edits route (empty : Index K V S) (empty_sound route) ops
  have start : lookup route (empty : Index K V S) = fun _ => none := by
    funext k
    cases h : route k <;> simp [lookup,h,empty]
  rw [start] at result
  exact result

omit [DecidableEq S] in
theorem vacant_miss (valid : Sound route t) {k : K} (unused : Vacant route t k) :
    lookup route t k = none := by
  obtain ⟨i,loc,atChild⟩ := unused
  simp [lookup,loc,atChild,valid k ⟨i,loc,atChild⟩]

/-- A direct-mapped hint can forget results or collide. Correct
entries must agree with the live table on the entire key. -/
def Accurately (memo : K → Option V) : Prop :=
  ∀ k v, memo k = some v → lookup route t k = some v

omit [DecidableEq S] in
theorem skip (valid : Sound route t) {memo : K → Option V} (good : Accurately route t memo)
    {k : K} (unused : Vacant route t k) : memo k = none := by
  cases h : memo k with
  | none => rfl
  | some v => cases (vacant_miss route t valid unused).symm.trans (good k v h)

omit [DecidableEq S] in
theorem prefer (k : K) {memo : K → Option V} (good : Accurately route t memo) (skipProbe : Bool) :
    (if skipProbe then lookup route t k else (memo k).or (lookup route t k)) =
      lookup route t k := by
  cases skipProbe
  · cases h : memo k with
    | none => rfl
    | some v => exact (good k v h).symm
  · rfl

section Expressions

/-- Only mutable expression cells may acquire a weak parent.
A frozen prefix can still have parents in the separate directory. -/
def owned (base : Nat) (expression : Nat → Bool) (xs : List Nat) : Option Nat :=
  let anchor := xs.foldl max 0
  if base ≤ anchor ∧ expression anchor then some anchor else none

/-- The selected child is at least every item, including the operator. -/
theorem largest (xs : List Nat) (start : Nat) :
    start ≤ xs.foldl max start ∧ ∀ k ∈ xs, k ≤ xs.foldl max start := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,all⟩ := ih (max start x)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h,?_⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact Nat.le_trans (Nat.le_max_right _ _) h
    · exact all _ inTail

theorem frozen {xs : List Nat} {base : Nat} (expression : Nat → Bool) (positive : 0 < base)
    (small : ∀ i ∈ xs, i < base) : owned base expression xs = none := by
  suffices ∀ n < base, xs.foldl max n < base by
    have h := this 0 positive
    simp [owned, Nat.not_le.mpr h]
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro n bound
    exact ih (fun i inside => small i (List.mem_cons_of_mem _ inside)) _
      (show max n x < base from by have hx := small x List.mem_cons_self; omega)

/-- The header stores a first child and an independent parent field.
The empty vector has no meaningful label. -/
def word (width first parent : Nat) := first * 2^width + parent

theorem label (width first parent : Nat) (fits : parent < 2^width) :
    word width first parent / 2^width = first := by
  have pos : 0 < 2^width := by omega
  rw [word,Nat.add_comm,Nat.mul_comm first,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt fits,Nat.zero_add]

theorem parent (width first weak : Nat) (fits : weak < 2^width) :
    word width first weak % 2^width = weak := by
  rw [word,Nat.add_comm,Nat.mul_comm first,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fits]

def compare (width header : Nat) (stored query : List Nat) : Bool :=
  if stored.length != query.length then false else
  match query with
  | [] => true
  | x :: xs => header / 2^width == x && stored.tail == xs

theorem compare_iff (width weak : Nat) (fits : weak < 2^width) (xs ys : List Nat) :
    compare width (word width (xs.headD 0) weak) xs ys = true ↔ xs = ys := by
  cases xs <;> cases ys <;> simp [compare,label _ _ _ fits]
  exact fun _ h => congrArg List.length h

end Expressions


section Overlay

variable {base : Nat} {expression : Nat → Bool}

/-- An ordinary parent stored in the frozen prefix cannot mention
a private child. Rule out both places before omitting a memo probe. -/
theorem local_miss (before : List Nat → Option V)
    (visible : ∀ k v, before k = some v → ∀ i ∈ k, i < base)
    (positive : 0 < base) (rows : Index (List Nat) V Nat)
    (valid : Sound (owned base expression) rows) {k : List Nat}
    (vacant : Vacant (owned base expression) rows k) :
    (before k).or (lookup (owned base expression) rows k) = none := by
  cases h : before k with
  | none => exact vacant_miss _ _ valid vacant
  | some v =>
    obtain ⟨i,atIndex,_⟩ := vacant
    rw [frozen expression positive (visible k v h)] at atIndex
    contradiction

end Overlay

namespace Examples

def home := owned 2 (fun n => decide (n = 9))
def left : List Nat := [3,9]
def right : List Nat := [4,9]
def pair : List (Edit (List Nat) Nat) := [(left,some 10),(right,some 11)]
def kept := build home (pair ++ [(left,none)])

/-- Two parents share the selected child. Only the second survives. -/
theorem sibling :
    kept.child 9 = .tombstone ∧ lookup home kept left = none ∧
    lookup home kept right = some 11 ∧ ¬ Vacant home kept right := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro wrong
  have bad := vacant_miss _ _ (build_exact home (pair ++ [(left,none)])).1 wrong
  cases bad

theorem bad_clear :
    let lost := {kept with child := fun _ => .unused}
    Vacant home lost right ∧ lost.overflow right = some 11 ∧ ¬ Sound home lost := by
  refine ⟨⟨9,rfl,rfl⟩,rfl,?_⟩
  intro invariant
  have bad := invariant right ⟨9,rfl,rfl⟩
  cases bad

theorem separate_storage :
    let x := build home [([1],some 4)]
    home [1] = none ∧ lookup home x [1] = some 4 ∧ ¬ Vacant home x [1] := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨_,bad,_⟩
  cases bad

theorem mixed :
    lookup home (build home (pair ++ [(left,none),(left,some 22)])) left = some 22 ∧
    lookup home (build home (pair ++ [(left,none),(left,some 22)])) right = some 11 := by
  constructor <;> decide

theorem header :
    compare 32 (word 32 9 4294967295) [9,1,1] [9,1,1] = true ∧
    compare 32 (word 32 9 0) [9,1,1] [8,1,1] = false ∧
    compare 32 (word 32 9 6) [9,1,1] [9,1] = false ∧
    compare 32 (word 32 0 7) [] [] = true := by decide

end Examples

end Mettapedia.Machines.ParentIndex
