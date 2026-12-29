module

public import Mathlib.Logic.Relation
public import Mathlib.Data.List.Basic

/-!
# Shared questions with scoped producers

An observer may read a prefix of its own fixed-point computation.
An independent observer waits for publication. A claim belongs to
one generation, so cleanup from an older attempt cannot replace the
answer of a later owner. Keeping an ordered list permits distinct
occurrences of equal answers, including their separate obligations.

The wait relation is independent of the question language. An owner
can release its unfinished work before waiting if adding an edge
would create a cycle. The final section identifies the private
premises that must remain reachable after a producer leaves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariantPublication

open Relation

variable {K A I : Type}

inductive Visibility (I : Type) where
  | shared
  | localTo (owner : I)
  deriving DecidableEq

def address (k : K) (owner : I) (share pinned : Bool) : K × Visibility I :=
  (k, if share && !pinned then .shared else .localTo owner)

theorem common_address (k : K) (a b : I) :
    address k a true false = address k b true false := by simp [address]

theorem separated (k : K) (a b : I) (different : a ≠ b) :
    address k a false false ≠ address k b false false ∧
    address k a true true ≠ address k b true false ∧
    address k a true true ≠ address k b true true := by
  simp [address, different]

inductive Slot (I A : Type) where
  | vacant (generation : Nat)
  | building (generation : Nat) (owner : I) (rows : List A)
  | published (generation : Nat) (rows : List A)

inductive View (I A : Type) where
  | missing
  | waitFor (owner : I)
  | partialRows (rows : List A)
  | complete (rows : List A)
  deriving DecidableEq

inductive Update (A : Type) where
  | offer (rows : List A)
  | publish
  | cancel

def applyUpdate (generation : Nat) (owner : I) (rows : List A) : Update A → Slot I A
  | .offer more => .building generation owner (rows ++ more)
  | .publish => .published generation rows
  | .cancel => .vacant (generation + 1)

variable [DecidableEq I]

def observe (reader : I) : Slot I A → View I A
  | .vacant _ => .missing
  | .building _ owner rows => if reader = owner then .partialRows rows else .waitFor owner
  | .published _ rows => .complete rows

def update (writer : I) (ticket : Nat) (change : Update A) : Slot I A → Slot I A
  | .building generation owner rows =>
    if writer = owner ∧ ticket = generation then applyUpdate generation owner rows change
    else .building generation owner rows
  | other => other

def offerAll (writer : I) (ticket : Nat) (s : Slot I A) : List (List A) → Slot I A
  | [] => s
  | batch :: more => offerAll writer ticket (update writer ticket (.offer batch) s) more

theorem offerAll_rows (writer : I) (ticket : Nat) (beginning : List A)
    (batches : List (List A)) :
    offerAll writer ticket (.building ticket writer beginning) batches =
      .building ticket writer (beginning ++ batches.flatten) := by
  induction batches generalizing beginning with
  | nil => simp [offerAll]
  | cons batch more ih =>
    simp [offerAll, update, applyUpdate, ih, List.append_assoc]

theorem foreign_update (writer owner : I) (different : writer ≠ owner)
    (ticket generation : Nat) (change : Update A) (rows : List A) :
    update writer ticket change (.building generation owner rows) =
      .building generation owner rows := by
  simp [update, different]

theorem late_cleanup (owner : I) (ticket : Nat) (rows : List A) :
    update owner ticket .cancel (.building (ticket + 1) owner rows) =
      .building (ticket + 1) owner rows := by
  simp [update]

theorem all_readers (owner reader : I) (ticket : Nat)
    (batches : List (List A)) (other : reader ≠ owner) :
    let s := offerAll owner ticket (.building ticket owner []) batches
    observe reader s = .waitFor owner ∧
    observe owner s = .partialRows batches.flatten ∧
    observe reader (update owner ticket .publish s) = .complete batches.flatten ∧
    observe reader (update owner ticket .cancel s) = .missing := by
  simp [offerAll_rows, observe, other, update, applyUpdate]

theorem completion_is_stable (reader writer : I) (ticket generation : Nat)
    (rows : List A) (changes : List (Update A)) :
    observe reader (changes.foldl (fun s u => update writer ticket u s)
      (.published generation rows)) = .complete rows := by
  induction changes with
  | nil => rfl
  | cons u us ih => exact ih

section Waits

omit [DecidableEq I]

def Safe (waits : I → I → Prop) : Prop :=
  ∀ a b, waits a b → ¬ReflTransGen waits b a

def add (waits : I → I → Prop) (a b : I) : I → I → Prop :=
  fun i j => waits i j ∨ i = a ∧ j = b

def release (waits : I → I → Prop) (owner : I) : I → I → Prop :=
  fun i j => waits i j ∧ i ≠ owner ∧ j ≠ owner

theorem weaken {r q : I → I → Prop} (h : ∀ i j, r i j → q i j)
    {x y : I} (path : ReflTransGen r x y) : ReflTransGen q x y := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (h _ _ step)

theorem split_walk (r : I → I → Prop) (a b : I) {x y : I}
    (walk : ReflTransGen (add r a b) x y) :
    ReflTransGen r x y ∨ (ReflTransGen r x a ∧ ReflTransGen r b y) := by
  induction walk with
  | refl => exact .inl .refl
  | tail _ step ih =>
    rcases step with prev | ⟨rfl, rfl⟩
    · rcases ih with old | ⟨first,last⟩
      · exact .inl (old.tail prev)
      · exact .inr ⟨first,last.tail prev⟩
    · exact .inr ⟨ih.elim id And.left, .refl⟩

theorem exact_deadlock_test {r : I → I → Prop} (safe : Safe r) (a b : I) :
    Safe (add r a b) ↔ ¬ReflTransGen r b a := by
  constructor
  · intro acyclic path
    exact acyclic a b (.inr ⟨rfl,rfl⟩) (weaken (fun _ _ h => .inl h) path)
  · intro noPath i j edge path
    rcases edge with old | ⟨rfl,rfl⟩
    · rcases split_walk r a b path with back | ⟨first,last⟩
      · exact safe i j old back
      · exact noPath ((last.tail old).trans first)
    · exact noPath ((split_walk r i j path).elim id And.left)

theorem release_safe {r : I → I → Prop} (safe : Safe r) (a : I) :
    Safe (release r a) := by
  intro i j step back
  exact safe i j step.1 (weaken (fun _ _ h => h.1) back)

/-- Releasing the claims incident to the blocked owner lets it
subscribe to a different producer without closing a cycle. -/
theorem wait_after_release {r : I → I → Prop} (safe : Safe r)
    {a b : I} (different : a ≠ b) : Safe (add (release r a) a b) := by
  apply (exact_deadlock_test (release_safe safe a) a b).mpr
  intro path
  rcases path.cases_tail with same | ⟨i, _, step⟩
  · exact different same
  · exact step.2.2 rfl

theorem opposite_waits (a b : I) (r : I → I → Prop) :
    ¬Safe (add (add r a b) b a) := by
  intro safe
  exact safe b a (.inr ⟨rfl, rfl⟩) (.single (.inl (.inr ⟨rfl, rfl⟩)))

end Waits

/-- A published answer can still require an unexported premise. -/
def needed (reads : K → K → Prop) (root : K → Prop) (k : K) : Prop :=
  ∃ x, root x ∧ ReflTransGen reads x k

theorem least_retained (reads : K → K → Prop) (root keep : K → Prop) :
    (∀ k, needed reads root k → keep k) ↔
      ∀ x y, root x → ReflTransGen reads x y → keep y := by
  constructor
  · exact fun safe x y hx path => safe y ⟨x,hx,path⟩
  · rintro safe y ⟨x,hx,path⟩
    exact safe x y hx path

theorem retention_closure (reads : K → K → Prop) (root : K → Prop) :
    (∀ k, root k → needed reads root k) ∧
    (∀ x y, needed reads root x → reads x y → needed reads root y) ∧
    (∀ keep : K → Prop, (∀ k, root k → keep k) →
      (∀ x y, keep x → reads x y → keep y) → ∀ k, needed reads root k → keep k) := by
  refine ⟨fun k hk => ⟨k, hk, .refl⟩, ?_, ?_⟩
  · rintro x y ⟨i, hi, before⟩ edge
    exact ⟨i, hi, before.tail edge⟩
  · intro keep start step
    apply (least_retained reads root keep).mpr
    intro x y hx path
    induction path with
    | refl => exact start _ hx
    | tail _ edge ih => exact step _ _ ih edge

end Mettapedia.Machines.VariantPublication
