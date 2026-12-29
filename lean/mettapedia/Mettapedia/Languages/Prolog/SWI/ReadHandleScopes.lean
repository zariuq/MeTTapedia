module

public import Mettapedia.Languages.Prolog.SWI.SnapshotContracts
public import Mathlib.Data.List.Basic

/-!
# Ownership and lifetime of a saved read

A handle records who opened it and at which nesting depth. Its
revision is independent of both. An inner commit can promote it to
its parent. An abort of the parent still invalidates it. A caller
that has already acquired a cursor needs the old reader roots even
after the handle is closed.

The ordered read theorem allows a rule to produce a list of results
in the world at use. Only the selection of clauses is frozen.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Prolog.SWI.ReadHandleScopes

open SnapshotContracts

variable {I A W B : Type}

structure View (I : Type) where
  owner : I
  depth : Nat
  key : Nat
  revision : Nat
  deriving DecidableEq

structure Exit (I : Type) where
  owner : I
  depth : Nat
  commit : Bool

section Lifetimes

variable [DecidableEq I]

def finish (e : Exit I) (v : View I) : Option (View I) :=
  if v.owner = e.owner ∧ e.depth ≤ v.depth then
    if e.commit && decide (1 < e.depth) then some {v with depth := e.depth - 1}
    else none
  else some v

theorem same_world {e : Exit I} {v u : View I} (survives : finish e v = some u) :
    u.owner = v.owner ∧ u.key = v.key ∧ u.revision = v.revision ∧ u.depth ≤ v.depth := by
  unfold finish at survives
  split at survives
  · next h =>
      split at survives
      · cases Option.some.inj survives
        exact ⟨rfl,rfl,rfl,Nat.le_trans (Nat.sub_le _ _) h.2⟩
      · contradiction
  · cases Option.some.inj survives
    exact ⟨rfl,rfl,rfl,Nat.le_refl _⟩

theorem separate (e d : Exit I) (v : View I) (other : v.owner ≠ d.owner) :
    (finish e v).bind (finish d) = finish e v := by
  cases h : finish e v with
  | none => rfl
  | some u =>
    have diff : u.owner ≠ d.owner := (same_world h).1.symm ▸ other
    simp [finish,diff]

theorem commute_one (e d : Exit I) (different : e.owner ≠ d.owner) (v : View I) :
    (finish e v).bind (finish d) = (finish d v).bind (finish e) := by
  by_cases a : v.owner = e.owner
  · have b : v.owner ≠ d.owner := a ▸ different
    rw [separate e d v b,show finish d v = some v by simp [finish,b]]
    rfl
  · rw [separate d e v a,show finish e v = some v by simp [finish,a]]
    rfl

def settle (e : Exit I) (openViews : List (View I)) : List (View I) :=
  openViews.filterMap (finish e)

theorem independent (e d : Exit I) (different : e.owner ≠ d.owner) (views : List (View I)) :
    settle d (settle e views) = settle e (settle d views) := by
  simp only [settle, List.filterMap_filterMap]
  exact List.filterMap_congr fun v _ => commute_one e d different v

def abandon (owner : I) (depth : Nat) : Exit I := ⟨owner,depth,false⟩

theorem absorb_one (e : Exit I) (d : Nat) (inside : d < e.depth) (v : View I) :
    (finish e v).bind (finish (abandon e.owner d)) = finish (abandon e.owner d) v := by
  by_cases h : v.owner = e.owner ∧ e.depth ≤ v.depth
  · have past : d ≤ v.depth := Nat.le_trans (Nat.le_of_lt inside) h.2
    have parent : d ≤ e.depth - 1 := Nat.le_sub_one_of_lt inside
    unfold finish
    rw [ite_eq_left h]
    split <;> simp [abandon,h.1,past,parent]
  · simp [finish,h]

theorem absorb (e : Exit I) (d : Nat) (inside : d < e.depth) (views : List (View I)) :
    settle (abandon e.owner d) (settle e views) = settle (abandon e.owner d) views := by
  simp only [settle, List.filterMap_filterMap]
  exact List.filterMap_congr fun v _ => absorb_one e d inside v

def discharge (events : List (Exit I)) (views : List (View I)) : List (View I) :=
  events.foldl (fun vs e => settle e vs) views

/-- Drop every inner exit of this owner, keeping the other owners'
exits in their original order. This remains sound even when a nested
commit had already transferred its handles to an intermediate scope. -/
theorem rollback (events : List (Exit I)) (owner : I) (depth : Nat)
    (nested : ∀ e ∈ events, e.owner = owner → depth < e.depth) (views : List (View I)) :
    settle (abandon owner depth) (discharge events views) =
      discharge (events.filter fun e => decide (e.owner ≠ owner))
        (settle (abandon owner depth) views) := by
  induction events generalizing views with
  | nil => rfl
  | cons e events ih =>
    have rest := ih (fun z hz => nested z (List.mem_cons_of_mem _ hz)) (settle e views)
    change settle _ (discharge events (settle e views)) = _
    rw [rest]
    by_cases same : e.owner = owner
    · subst owner
      rw [absorb e depth (nested e (by simp) rfl)]
      simp
    · rw [independent e (abandon owner depth) same]
      simp [discharge,same]

theorem unchanged_generation_is_insufficient :
    let a : View Nat := ⟨3,1,7,5⟩
    let b : View Nat := ⟨3,2,8,5⟩
    settle (abandon 3 2) [a,b] = [a] ∧
    settle ⟨3,2,true⟩ [a,b] = [a,{b with depth := 1}] ∧
    settle ⟨3,1,true⟩ [a,b] = [] := by decide

end Lifetimes

def retains (handles cursors : List (View I)) (g : Nat) : Prop :=
  ∃ v ∈ handles ++ cursors, v.revision = g

def read (visible : Nat → A → Bool) (atEntry : Nat) (runBody : W → A → List B)
    (rows : List A) (now : W) : List B :=
  (rows.filter (visible atEntry)).flatMap (runBody now)

/-- Each issued cursor is a root independently of its public handle.
The body may examine newer data and return repeated answers. -/
theorem cursor_survives_close (visible : Nat → A → Bool) (keep : A → Bool)
    (remaining cursors : List (View I)) (v : View I) (active : v ∈ cursors)
    (enough : safe (fun g a => visible g a = true) (retains remaining cursors)
      (fun a => keep a = true))
    (runBody : W → A → List B) (rows : List A) (now : W) :
    read visible v.revision runBody (rows.filter keep) now =
      read visible v.revision runBody rows now := by
  unfold read
  rw [filtering_complete keep _ rows]
  exact fun a _ seen => enough _ a ⟨v,List.mem_append_right _ active,rfl⟩ seen

theorem dropping_cursor_loses_duplicates :
    let access := fun (g n : Nat) => decide (n ≤ g)
    let applyNow := fun (w n : Nat) => [w+n]
    read access 2 applyNow [1,2,2,3] 5 = [6,7,7] ∧
    read access 2 applyNow [1,3] 5 = [6] ∧
    read access 2 applyNow [1,2,2,3] 8 = [9,10,10] := by decide

end Mettapedia.Languages.Prolog.SWI.ReadHandleScopes
