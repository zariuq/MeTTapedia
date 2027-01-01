module

public import Mettapedia.Languages.MeTTa.TypedSpacePlan

/-!
# The extra closure condition for typed maps

A map operation can construct a third row from the stored and the
incoming one. Keeping the same key is necessary for the map laws but
does not by itself preserve the admitted type. The exact additional
test ranges over collisions of admitted rows only.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.TypedSpacePlan

open SpaceKindEngine SpaceKindRefinement SpaceKindTheories SpacePlanBasis

universe u v w i j
variable {α : Type u} {T U : α → Prop} {xs ys : List α} {x : α}
  {P R : Plan α} {cmd : Command α} {E : Engine.{u,v} α}

variable {K : Type*} {key : α → K} {ρ σ : Resolution key}

def CollisionClosed (T : α → Prop) (ρ : Resolution key) : Prop :=
  ∀ old x, T old → T x → key old = key x → T (ρ.resolve old x)

def AgreeOn (T : α → Prop) (ρ σ : Resolution key) : Prop :=
  ∀ old x, T old → T x → key old = key x → ρ.resolve old x = σ.resolve old x

theorem keep_closed (T : α → Prop) (key : α → K) : CollisionClosed T (.refuse key) :=
  fun _ _ held _ _ => held

theorem replace_closed (T : α → Prop) (key : α → K) : CollisionClosed T (.replace key) :=
  fun _ _ _ incoming _ => incoming

theorem CollisionClosed.transport (closed : CollisionClosed T ρ)
    (same : AgreeOn T ρ σ) : CollisionClosed T σ := by
  intro old x held incoming collision
  rw [← same _ _ held incoming collision]
  exact closed _ _ held incoming collision

variable [DecidableEq α] [DecidableEq K]

theorem CollisionClosed.ordered (closed : CollisionClosed T ρ) :
    SafeWrites T (mapPlan key ρ) := by
  intro rows valid c accepted
  cases accepted with
  | remove => simp [Writes, deltas, mapPlan]
  | @add x incoming =>
    change Writes T (mapDeltas key ρ.resolve rows x)
    unfold mapDeltas
    cases found : rows.find? (fun y => decide (key y = key x)) with
    | none => simpa [Writes] using incoming
    | some held =>
      have old := find?_key_eq_some found
      have typed := closed _ _ (valid _ old.1) incoming old.2
      have afterValid : Valid T (after rows held) := by
        intro a present
        exact valid a (((List.drop_sublist 1 _).trans (List.dropWhile_sublist _)).subset present)
      simp only
      split
      · simp [Writes]
      · intro a written
        simp at written
        rcases written with rfl | inTail
        · exact typed
        · exact afterValid _ inTail

theorem CollisionClosed.unordered (closed : CollisionClosed T ρ) :
    SafeWrites T (unorderedMapPlan key ρ) := by
  intro rows valid c accepted
  cases accepted with
  | remove => simp [Writes, deltas, unorderedMapPlan]
  | @add x incoming =>
    change Writes T (resolveDeltas ρ.resolve
      (rows.find? fun y => decide (key y = key x)) x)
    cases found : rows.find? (fun y => decide (key y = key x)) with
    | none => simpa [Writes, resolveDeltas] using incoming
    | some held =>
      have old := find?_key_eq_some found
      have typed := closed _ _ (valid _ old.1) incoming old.2
      by_cases keeps : ρ.resolve held x = held <;> simp [Writes, resolveDeltas, keeps, typed]

theorem ordered_singleton (ρ : Resolution key) (old x : α) (same : key old = key x) :
    edit (mapPlan key ρ) [old] (.add x) = [ρ.resolve old x] := by
  change (mapDeltas key ρ.resolve [old] x).foldl Delta.onList [old] = _
  rw [foldl_mapDeltas ρ.resolve (by simp), mapAdd_of_held _ (by simp) List.mem_cons_self same]
  simp

theorem unordered_singleton (ρ : Resolution key) (old x : α) (same : key old = key x) :
    edit (unorderedMapPlan key ρ) [old] (.add x) = [ρ.resolve old x] := by
  by_cases keeps : ρ.resolve old x = old <;>
    simp [edit, deltas, unorderedMapPlan, List.find?, resolveDeltas, same, keeps, Delta.onList]

theorem ordered_map_iff (T : α → Prop) (ρ : Resolution key) :
    Closed T (mapPlan key ρ) ↔ CollisionClosed T ρ := by
  constructor
  · intro h old x held incoming same
    have result := h [old] ((valid_single ..).mpr held) _ (.add incoming)
    rw [ordered_singleton _ _ _ same, valid_single] at result
    exact result
  · exact fun safe => safe.ordered.closed

theorem unordered_map_iff (T : α → Prop) (ρ : Resolution key) :
    Closed T (unorderedMapPlan key ρ) ↔ CollisionClosed T ρ := by
  constructor
  · intro h old x held incoming same
    have result := h [old] ((valid_single ..).mpr held) _ (.add incoming)
    rw [unordered_singleton _ _ _ same, valid_single] at result
    exact result
  · exact fun safe => safe.unordered.closed

/-- Two implementations of the collision rule may differ outside the
admitted type. Even their physical changes agree on admitted edits
when they share the unordered map algorithm. -/
theorem AgreeOn.deltas (same : AgreeOn T ρ σ) (valid : Valid T xs) (accepted : Allowed T cmd) :
    SpacePlanBasis.deltas (unorderedMapPlan key ρ) xs cmd =
      SpacePlanBasis.deltas (unorderedMapPlan key σ) xs cmd := by
  cases accepted with
  | remove => rfl
  | @add x incoming =>
    simp only [SpacePlanBasis.deltas, unorderedMapPlan]
    cases found : xs.find? (fun y => decide (key y = key x)) with
    | none => rfl
    | some old =>
      have held := find?_key_eq_some found
      simp only [resolveDeltas, same old x (valid _ held.1) incoming held.2]

end Mettapedia.Languages.MeTTa.TypedSpacePlan
