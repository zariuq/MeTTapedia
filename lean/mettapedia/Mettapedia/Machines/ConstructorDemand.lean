module

public import Mathlib.Data.List.Basic

/-!
# Passing result demand through recursive constructor contexts

A production chooses a terminal answer relation or a transition wrapped
in a constructor. Its inverse pattern can reject the demanded result,
or expose a smaller demand together with the reconstruction of a witness.
Paths are generated without looking at the result. The second evaluator
moves the observations inside the search. Both count derivations, not
just distinct values. Only the finite answer observer is compared; early
failure may be observable to a scheduler, effect handler or cost meter.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.ConstructorDemand

variable {Q V R : Type}

abbrev Layer (V R : Type) := V → Option (V × (R → R))

structure Rules (Q V R : Type) where
  stop : Q → V → List R
  step : Q → List (Layer V R × Q)

structure Path (Q V R : Type) where
  context : List (Layer V R)
  leaf : Q

def Path.wrap (l : Layer V R) (p : Path Q V R) : Path Q V R :=
  ⟨l :: p.context, p.leaf⟩

namespace Rules

variable (d : Rules Q V R)

/-- Expand independently of any requested value. The budget counts
recursive edges; a terminal production is available at depth zero. -/
def paths : ℕ → Q → List (Path Q V R)
  | 0, q => [⟨[],q⟩]
  | n+1, q => ⟨[],q⟩ :: (d.step q).flatMap fun e =>
      (paths n e.2).map (Path.wrap e.1)

def inspect (v : V) : Path Q V R → List R
  | ⟨[],q⟩ => d.stop q v
  | ⟨l::ls,q⟩ =>
    match l v with
    | none => []
    | some (w,lift) => (inspect w ⟨ls,q⟩).map lift
termination_by p => p.context.length

/-- Only a matching layer schedules a child. -/
def push : ℕ → Q → V → List R
  | 0, q, v => d.stop q v
  | n+1, q, v => d.stop q v ++ (d.step q).flatMap fun e =>
      match e.1 v with
      | none => []
      | some (w,lift) => (push n e.2 w).map lift

theorem push_eq (n : ℕ) (q : Q) (v : V) :
    d.push n q v = (d.paths n q).flatMap (d.inspect v) := by
  induction n generalizing q v with
  | zero => simp [paths, inspect, push]
  | succ n ih =>
    simp only [paths, push, List.flatMap_cons, inspect, List.flatMap_assoc]
    congr 1
    congr 1
    funext ⟨l,y⟩
    cases h : l v with
    | none => simp [List.flatMap_map,Path.wrap,inspect,h]
    | some pair =>
      obtain ⟨w,lift⟩ := pair
      simp [ih,List.map_flatMap,List.flatMap_map,Path.wrap,inspect,h]

def Descends (rank : V → ℕ) : Prop :=
  ∀ q e, e ∈ d.step q → ∀ v w lift, e.1 v = some (w,lift) → rank w < rank v

private theorem expand_congr {α β : Type} (xs : List α) (f g : α → List β)
    (eq : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, eq a (by simp), ih (fun x hx => eq x (by simp [hx]))]

private theorem pad {rank : V → ℕ} (decreases : d.Descends rank) (q : Q) (v : V)
    (n k : ℕ) (large : rank v ≤ n) : d.push n q v = d.push (n+k) q v := by
  induction n generalizing q v with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.zero_add, push, push]
      symm
      suffices h : (d.step q).flatMap (fun e => match e.1 v with
          | none => []
          | some (w,lift) => (d.push k e.2 w).map lift) = [] by
        rw [h, List.append_nil]
      apply List.flatMap_eq_nil_iff.mpr
      intro e he
      cases eq : e.1 v with
      | none => rfl
      | some x =>
        obtain ⟨w,lift⟩ := x
        have := decreases q e he v w lift eq
        omega
  | succ n ih =>
    rw [Nat.succ_add, push, push]
    congr 1
    apply expand_congr
    intro e he
    cases eq : e.1 v with
    | none => rfl
    | some x =>
      obtain ⟨w,lift⟩ := x
      have := decreases q e he v w lift eq
      simp only [ih e.2 w (by omega)]

/-- The order and multiplicity of the entire answer list have stabilized.
The same bound need not exhaust the source's question-blind enumeration. -/
theorem stable {rank : V → ℕ} (decreases : d.Descends rank) (q : Q) (v : V)
    (n m : ℕ) (large : rank v ≤ n) (larger : rank v ≤ m) :
    d.push n q v = d.push m q v := by
  rw [d.pad decreases q v n m large, d.pad decreases q v m n larger, Nat.add_comm n m]

theorem full {rank : V → ℕ} (decreases : d.Descends rank) (q : Q) (v : V)
    (n : ℕ) (large : rank v ≤ n) :
    (d.paths n q).flatMap (d.inspect v) = d.push (rank v) q v := by
  rw [← push_eq]
  exact d.stable decreases q v _ _ large (Nat.le_refl _)

end Rules

section Lists

variable {α : Type}

/-- The free prefix is built on return; stopping leaves the demanded
suffix intact. There is no enumeration of the alphabet. -/
def split : Rules Unit (List α) (List α × List α) where
  stop _ xs := [([],xs)]
  step _ := [(fun xs => match xs with
    | [] => none
    | x::rest => some (rest, fun pair => (x::pair.1,pair.2)), ())]

theorem split_descends :
    (split (α := α)).Descends List.length := by
  intro _ e member v w lift eq
  obtain rfl := List.mem_singleton.mp member
  cases v with
  | nil => cases eq
  | cons x xs =>
    simp at eq
    simp [← eq.1]

def splits (xs : List α) := split.push xs.length () xs

@[simp] theorem splits_cons (x : α) (xs : List α) :
    splits (x::xs) = ([],x::xs) :: (splits xs).map (fun p => (x::p.1,p.2)) := by
  simp [splits, Rules.push, split]

@[simp] theorem splits_nil : splits ([] : List α) = [([],[])] := by
  simp [splits, Rules.push, split]

theorem length_splits (xs : List α) : (splits xs).length = xs.length + 1 := by
  induction xs <;> simp_all

theorem mem_splits (xs ys zs : List α) :
    (xs,ys) ∈ splits zs ↔ xs ++ ys = zs := by
  induction zs generalizing xs with
  | nil => simp
  | cons z zs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [splits_cons, List.mem_cons, Prod.mk.injEq, List.cons_ne_nil,
        false_and, false_or, List.mem_map, List.cons.injEq, List.cons_append]
      constructor
      · rintro ⟨⟨a,b⟩,mem,⟨rfl,rfl⟩,rfl⟩
        exact ⟨rfl,(ih a).mp mem⟩
      · rintro ⟨rfl,eq⟩
        exact ⟨(xs,ys), (ih xs).mpr eq, ⟨rfl,rfl⟩,rfl⟩

theorem distinct_splits (zs : List α) : (splits zs).Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [splits_cons, List.nodup_cons]
    refine ⟨by simp, List.Pairwise.map _ ?_ ih⟩
    rintro ⟨a,b⟩ ⟨x,y⟩ ne eq
    exact ne (by simpa using eq)

end Lists

/-- Without descent a single possible value can have arbitrarily many
different derivations. Seeing all the values does not close the bag. -/
def repeatable : Rules Unit Bool Bool where
  stop _ v := [v]
  step _ := [(fun v => some (v,id), ())]

theorem repeatable_count (n : ℕ) (b : Bool) :
    (repeatable.push n () b).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Rules.push]
    simpa [repeatable] using ih

end Mettapedia.Machines.ConstructorDemand
