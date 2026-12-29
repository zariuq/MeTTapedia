module

public import Init.Data.List.Perm
public import Lean.Elab.Tactic.Omega

/-!
# Size obstructions to a labelled predecessor

A rule writes a fixed family of members and a possibly empty tail.
Substitution acts inside each member. Bags and vectors preserve each
occurrence. For a set only membership survives normalization. A unit
that can disappear or an equation that flattens a member into an empty
collection calls for a different hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.CollectionPredecessors

inductive Carrier
  | vector | bag | set

variable {α β σ : Type}

/-- What the result of normalization must retain. Lists here present
the result, with no particular ordering imposed on bags or sets. -/
def Presents (k : Carrier) (written shown : List α) : Prop :=
  match k with
  | .vector => written = shown
  | .bag => written.Perm shown
  | .set => ∀ x, x ∈ shown ↔ x ∈ written

def lower : Carrier → Nat → Nat
  | .set, n => min n 1
  | _, n => n

theorem minSize {k : Carrier} {sub : β → α} {items : List β} {tail result : List α}
    (image : Presents k (items.map sub ++ tail) result) :
    lower k items.length ≤ result.length := by
  cases k with
  | vector =>
    change _ = result at image
    rw [← image]
    simp [lower]
  | bag =>
    change List.Perm _ _ at image
    rw [← image.length_eq]
    simp [lower]
  | set =>
    cases items with
    | nil => simp [lower]
    | cons x xs =>
      have mem : sub x ∈ result := (image (sub x)).mpr (by simp)
      cases result with
      | nil => simp at mem
      | cons => simp [lower]

/-- Sources may be infinite in number and may be subject to additional
side conditions. Only the output is used for rejection. -/
def Produces (k : Carrier) (items : List β) (allows : σ → (β → α) → List α → Prop)
    (source : σ) (result : List α) : Prop :=
  ∃ sub tail, allows source sub tail ∧ Presents k (items.map sub ++ tail) result

theorem no_predecessor {k : Carrier} {items : List β} {result : List α}
    (short : result.length < lower k items.length)
    (allows : σ → (β → α) → List α → Prop) (s : σ) :
    ¬ Produces k items allows s result := by
  rintro ⟨_,_,_,image⟩
  exact Nat.not_lt_of_le (minSize image) short

theorem modalities {k : Carrier} {items : List β} {result : List α}
    (short : result.length < lower k items.length)
    (allows : σ → (β → α) → List α → Prop) (property : σ → Prop) :
    (¬ ∃ s, Produces k items allows s result ∧ property s) ∧
    (∀ s, Produces k items allows s result → property s) := by
  constructor
  · rintro ⟨s,h,_⟩
    exact no_predecessor short allows s h
  · exact fun s h => (no_predecessor short allows s h).elim

theorem deduplicated :
    Presents .set ([0,1].map (fun _ : Nat => 3) ++ []) [3] ∧
    ¬ Presents .bag [3,3] [3] := by
  constructor
  · intro x
    simp
  · intro h
    have := List.Perm.length_eq h
    simp at this

theorem tail_alone_can_be_empty : Presents .vector ([] : List Nat) [] := by
  simp [Presents]

theorem permutation_counts_twice :
    Presents .bag [1,2,1] [2,1,1] ∧ ¬ Presents .vector [1,2,1] [2,1,1] := by
  exact ⟨List.Perm.swap _ _ _, by simp [Presents]⟩

theorem unit_removal_breaks_the_bound :
    ([0].filter (· != 0)).length < lower .bag 1 := by decide

end Mettapedia.Machines.Cursor.CollectionPredecessors
