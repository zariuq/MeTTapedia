module

public import Mettapedia.Machines.ContextVisibility
public import Mettapedia.Machines.BindingTreeSupport

/-!
# Consecutive and sparse reads of a binding tree

The order of a local environment is newest first. A subtree reads a
subset of those positions. Replacing a complete initial segment of the
indices by its length saves space on deep terms. In particular a direct
projection from one such segment can be the child's own positions.

This optimization concerns the address list. The corresponding values
can repeat. The two roles of a local and an external parameter remain
different, even when the integers naming them happen to agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BinderReads

open CellHeapPacking ContextVisibility

universe u

variable {α : Type u} {a b c : Finset Nat} {n i j : Nat}

/-- A sorted list without duplicates whose last entry is k has k+1
entries exactly when it contains every position through k. -/
theorem initial_iff (nonempty : a.Nonempty) :
    a = Finset.range a.card ↔ a.max' nonempty + 1 = a.card := by
  constructor
  · intro eq
    have inRange : a.max' nonempty ∈ Finset.range a.card := eq ▸ a.max'_mem nonempty
    have small := Finset.mem_range.mp inRange
    have bound : a ⊆ Finset.range (a.max' nonempty + 1) :=
      fun x h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' a x h))
    have large := Finset.card_le_card bound
    rw [Finset.card_range] at large
    omega
  · intro eq
    refine Finset.eq_of_subset_of_card_le ?_ (by simp)
    exact fun x h => Finset.mem_range.mpr (eq ▸ Nat.lt_succ_of_le (Finset.le_max' a x h))

inductive Layout
  | first (n : Nat)
  | sparse (s : Finset Nat)

def keys : Layout → Finset Nat
  | .first n => Finset.range n
  | .sparse s => s

def compress (a : Finset Nat) : Layout :=
  if h : a.Nonempty then
    if a.max' h + 1 = a.card then .first a.card else .sparse a
  else .sparse a

@[simp] theorem exact_keys (a : Finset Nat) : keys (compress a) = a := by
  unfold compress
  split
  · rename_i h
    split
    · exact ((initial_iff h).mpr (by assumption)).symm
    · rfl
  · rfl

/-- An isolated element either belongs to an initial segment, grows
it by one, or leaves at least one gap. -/
def add (n i : Nat) : Layout :=
  if i < n then .first n
  else if i = n then .first (n+1)
  else .sparse (insert i (Finset.range n))

theorem add_keys (n i : Nat) : keys (add n i) = insert i (Finset.range n) := by
  unfold add
  split
  · rename_i h
    exact (Finset.insert_eq_of_mem (Finset.mem_range.mpr h)).symm
  split
  · rename_i eq
    subst i
    exact Finset.range_add_one
  rfl

theorem join_first (m n : Nat) :
    keys (.first (max m n)) = keys (.first m) ∪ keys (.first n) := by
  ext i
  simp [keys,lt_max_iff]

def enter (s : Finset Nat) := insert 0 (s.image Nat.succ)
def leave (s : Finset Nat) := (s.erase 0).image Nat.pred

theorem shifted : i+1 ∈ enter a ↔ i ∈ a := by simp [enter]

theorem outside : i ∈ leave a ↔ i+1 ∈ a := by
  simp only [leave,Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨k,⟨nonzero,used⟩,rfl⟩
    rwa [show k.pred + 1 = k from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero nonzero)]
  · exact fun present => ⟨i+1,⟨Nat.succ_ne_zero _,present⟩,rfl⟩

@[simp] theorem leave_enter (a : Finset Nat) : leave (enter a) = a := by
  ext i
  exact outside.trans shifted

theorem enter_leave (a : Finset Nat) : enter (leave a) = insert 0 a := by
  ext i
  cases i with
  | zero => simp [enter]
  | succ i => simp [shifted,outside]

theorem enter_first (n : Nat) : enter (Finset.range n) = Finset.range (n+1) := by
  ext i
  cases i with
  | zero => simp [enter]
  | succ i => simp [shifted]

theorem leave_first (n : Nat) : leave (Finset.range (n+1)) = Finset.range n := by
  rw [← enter_first,leave_enter]

theorem enter_rank (a : Finset Nat) (i : Nat) : rank (enter a) (i+1) = rank a i + 1 := by
  have split : (enter a).filter (· < i+1) = enter (a.filter (· < i)) := by
    ext x
    cases x with
    | zero => simp [enter]
    | succ x => simp [shifted]
  rw [rank, split, enter, Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ Nat.succ_injective]
  rfl


/-- The order embedding supplies the actual old address of each
position. Its inverse, computed by counting smaller keys, sends a
retained name back to its original position. -/
def address (h : i ∈ a) : Fin a.card :=
  ⟨rank a i,by
    obtain ⟨j,rfl⟩ := original_address_exists h
    rw [rank_original_address]
    exact j.isLt⟩

theorem at_address (h : i ∈ a) : originalAddress a (address h) = i := by
  obtain ⟨j,rfl⟩ := original_address_exists h
  have eq : address h = j := Fin.ext (rank_original_address a j)
  rw [eq]

def select (a : Finset Nat) (env : Nat → α) : Fin a.card → α := env ∘ originalAddress a

def route (sub : a ⊆ b) (i : Fin a.card) : Fin b.card :=
  address (sub (original_kept a i))

/-- The route between two views is itself an order embedding. -/
theorem route_strict (sub : a ⊆ b) : StrictMono (route sub) := by
  intro x y lt
  exact retained_rank_lt_of_lt (sub (original_kept a x)) ((originalAddress a).strictMono lt)

theorem compose (ab : a ⊆ b) (bc : b ⊆ c) :
    route bc ∘ route ab = route (Finset.Subset.trans ab bc) := by
  funext k
  apply Fin.ext
  change rank c (originalAddress b (address (ab (original_kept a k)))) =
    rank c (originalAddress a k)
  rw [at_address]

theorem project (sub : a ⊆ b) (env : Nat → α) : select b env ∘ route sub = select a env := by
  funext k
  exact congrArg env (at_address (sub (original_kept a k)))

/-- Every variable in the child's request retains its actual index
when the parent is an initial segment. The child may itself be sparse. -/
theorem direct_iff (sub : a ⊆ b) :
    (∀ i, (route sub i).val = originalAddress a i) ↔ ∀ i ∈ a, Fixed b i := by
  constructor
  · intro same i mem
    obtain ⟨j,rfl⟩ := original_address_exists mem
    exact fixed_iff.mpr ⟨sub mem,same j⟩
  · exact fun usable k => (fixed_iff.mp (usable _ (original_kept a k))).2

theorem direct (sub : a ⊆ Finset.range n) (i : Fin a.card) :
    (route sub i).val = originalAddress a i := by
  apply (direct_iff sub).mpr _ i
  exact fun _ h _ lt => Finset.mem_range.mpr (lt.trans_lt (Finset.mem_range.mp (sub h)))

/-- A position in the local list and an identically numbered external
parameter are distinct slots in the simultaneous substitution. -/
def place (locals parameters : Finset Nat) : Nat ⊕ Nat → Nat
  | .inl i => rank locals i
  | .inr j => locals.card + rank parameters j

theorem separate (h : i ∈ a) (b : Finset Nat) (j : Nat) :
    place a b (.inl i) < place a b (.inr j) :=
  Nat.lt_of_lt_of_le (address h).isLt (Nat.le_add_right _ _)

theorem pushed (a b : Finset Nat) (x : Nat ⊕ Nat) :
    place (enter a) b (x.map Nat.succ id) = place a b x + 1 := by
  cases x with
  | inl i => exact enter_rank a i
  | inr j =>
    change (enter a).card + rank b j = a.card + rank b j + 1
    rw [enter,Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective _ Nat.succ_injective]
    omega


/-- Drop d innermost variables when entering the caller from a field
with d binders. Cutting a variable below d cannot capture index zero. -/
def dropBound (d : Nat) (s : Finset Nat) : Finset Nat :=
  (s.filter (d ≤ ·)).image (· - d)

theorem dropped (d : Nat) : i ∈ dropBound d a ↔ i + d ∈ a := by
  simp only [dropBound,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨used,le⟩,rfl⟩
    rwa [Nat.sub_add_cancel le]
  · exact fun present => ⟨i+d,⟨present,by omega⟩,by omega⟩

theorem drop_one (a : Finset Nat) : dropBound 1 a = leave a := by
  ext i
  exact (dropped 1).trans outside.symm

theorem drop_more (m n : Nat) (a : Finset Nat) :
    dropBound n (dropBound m a) = dropBound (n+m) a := by
  ext i
  rw [dropped,dropped,dropped,Nat.add_assoc]

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Machines.Delayed.BindingTrees
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {H : Type}

mutual
def needed : Term H → Finset Nat
  | .idx i => {i}
  | .node _ fields => neededFields fields

def neededFields : Fields H → Finset Nat
  | .nil => ∅
  | .cons d x xs => dropBound d (needed x) ∪ neededFields xs
end

mutual
theorem needed_iff (i : Nat) : ∀ t : Term H, i ∈ needed t ↔ uses i t = true
  | .idx j => by simp [needed,uses]
  | .node _ fs => neededFields_iff i fs

theorem neededFields_iff (i : Nat) : ∀ fs : Fields H, i ∈ neededFields fs ↔ usesFields i fs = true
  | .nil => by simp [neededFields,usesFields]
  | .cons d x xs => by
    rw [neededFields,Finset.mem_union,dropped,needed_iff,neededFields_iff,usesFields,Bool.or_eq_true]
end

/-- A compact closure only contains values of the selected variables.
A variable outside the view remains free. -/
def supply (a : Finset Nat) (env : Fin a.card → Term H) (i : Nat) : Term H :=
  if h : i ∈ a then env (address h) else .idx i

theorem exact_at (env : Nat → Term H) (live : i ∈ a) :
    supply a (select a env) i = env i := by
  rw [supply,dite_eq_left live,select,Function.comp_apply,at_address]

theorem same_body (t : Term H) (env : Nat → Term H) (live : needed t ⊆ a) :
    t.substituteMany (supply a (select a env)) = t.substituteMany env := by
  exact agree _ _ _ (fun i used => exact_at env (live ((needed_iff i t).mpr used)))

/-- A shared child may be read from its parent's compact view under
arbitrary binders, including the fields of an inert constructor. -/
theorem nested (t : Term H) (env : Nat → Term H) (sub : needed t ⊆ a) :
    t.substituteMany (supply (needed t) (select a env ∘ route sub)) = t.substituteMany env := by
  rw [project]
  exact same_body t env (Finset.Subset.refl _)

/-- Substitution depends only on the captured values. The captured
list can therefore serve as an exact key for this observation. -/
theorem reuse (t : Term H) {env other : Nat → Term H}
    (same : select (needed t) env = select (needed t) other) :
    t.substituteMany env = t.substituteMany other := by
  have all := Finset.Subset.refl (needed t)
  rw [← same_body t env all,same,same_body _ other all]

namespace Examples

def outer : Term Nat := .node 7 (.cons 1 (.idx 1) (.cons 2 (.idx 0) .nil))

theorem shadow : needed outer = {0} := by decide

theorem capture :
    outer.substituteMany (fun _ => .idx 0) ≠ outer.substituteMany (fun _ => .idx 1) := by
  decide

theorem repeats : select ({0,1} : Finset Nat) (fun _ => 4) =
    (fun _ => (4 : Nat)) ∧ (address (show 0 ∈ ({0,1} : Finset Nat) by decide)) ≠
      address (show 1 ∈ ({0,1} : Finset Nat) by decide) := by
  refine ⟨rfl,fun equal => ?_⟩
  have bad := congrArg (originalAddress {0,1}) equal
  rw [at_address,at_address] at bad
  contradiction

theorem gap : rank {0,2} 2 = 1 ∧ rank (Finset.range 3) 2 = 2 := by decide

end Examples

end Mettapedia.Machines.BinderReads
