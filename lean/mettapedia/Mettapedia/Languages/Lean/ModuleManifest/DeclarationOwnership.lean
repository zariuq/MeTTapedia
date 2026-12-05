module

public import Init.Data.List.Find
public import Init.Data.List.Perm

/-!
# Declaration ownership in a selected artifact view

An import observer supplies the claims visible for one global Lean name.
Several import paths can read the same artifact. A different provider or
commitment for that declaration requires a coherent artifact selection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.DeclarationOwnership

structure Owner where
  provider : String
  commitment : List UInt8
  deriving DecidableEq, Repr

inductive Resolution where
  | missing
  | owned (owner : Owner)
  | conflict (first second : Owner)
  deriving DecidableEq, Repr

/-- Compare owners already selected for the same global declaration. -/
def resolve : List Owner → Resolution
  | [] => .missing
  | first :: rest =>
      match rest.find? (fun next => decide (next ≠ first)) with
      | none => .owned first
      | some next => .conflict first next

/-- A unique answer accounts for every selected occurrence. -/
theorem resolve_owned_iff (claims : List Owner) (owner : Owner) :
    resolve claims = .owned owner ↔ owner ∈ claims ∧ ∀ other ∈ claims, other = owner := by
  cases claims with
  | nil => simp [resolve]
  | cons first rest =>
      cases found : rest.find? (fun next => decide (next ≠ first)) with
      | none =>
          have restAgrees : ∀ other ∈ rest, other = first := by
            intro other member
            by_cases same : other = first
            · exact same
            · exact ((List.find?_eq_none.mp found) other member (decide_eq_true same)).elim
          simp only [resolve, found, Resolution.owned.injEq]
          constructor
          · rintro rfl
            refine ⟨List.mem_cons_self, ?_⟩
            intro other member
            rcases List.mem_cons.mp member with rfl | inRest
            · rfl
            · exact restAgrees other inRest
          · intro agrees
            exact agrees.2 first List.mem_cons_self
      | some next =>
          have detected := List.find?_some found
          have different : next ≠ first := of_decide_eq_true detected
          have member := List.mem_of_find?_eq_some found
          simp only [resolve, found, reduceCtorEq, false_iff]
          intro agrees
          exact different ((agrees.2 next (List.mem_cons_of_mem _ member)).trans
            (agrees.2 first List.mem_cons_self).symm)

theorem conflict_has_witness {claims : List Owner} {first second : Owner}
    (reported : resolve claims = .conflict first second) :
    first ∈ claims ∧ second ∈ claims ∧ first ≠ second := by
  cases claims with
  | nil => simp [resolve] at reported
  | cons head rest =>
      cases found : rest.find? (fun next => decide (next ≠ head)) with
      | none => simp only [resolve, found, reduceCtorEq] at reported
      | some next =>
          simp only [resolve, found, Resolution.conflict.injEq] at reported
          obtain ⟨rfl, rfl⟩ := reported
          have detected := List.find?_some found
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_of_find?_eq_some found),
            Ne.symm (of_decide_eq_true detected)⟩

theorem resolve_missing_iff (claims : List Owner) : resolve claims = .missing ↔ claims = [] := by
  cases claims with
  | nil => simp [resolve]
  | cons first rest =>
      cases found : rest.find? (fun next => decide (next ≠ first)) <;>
        simp only [resolve, found, reduceCtorEq]

/-- A reported conflict exists exactly when two selected owners differ. -/
theorem resolve_conflicts_iff (claims : List Owner) :
    (∃ first second, resolve claims = .conflict first second) ↔
      ∃ first ∈ claims, ∃ second ∈ claims, first ≠ second := by
  constructor
  · rintro ⟨first, second, result⟩
    obtain ⟨firstPresent, secondPresent, distinct⟩ := conflict_has_witness result
    exact ⟨first, firstPresent, second, secondPresent, distinct⟩
  · rintro ⟨first, firstPresent, second, secondPresent, distinct⟩
    cases result : resolve claims with
    | missing =>
        rw [(resolve_missing_iff claims).1 result] at firstPresent
        exact (List.not_mem_nil firstPresent).elim
    | owned owner =>
        have agrees := ((resolve_owned_iff claims owner).1 result).2
        exact (distinct ((agrees first firstPresent).trans (agrees second secondPresent).symm)).elim
    | conflict earlier later => exact ⟨earlier, later, rfl⟩

/-- Ordering can change the first diagnostic witness, while the sole owner
of a successful observation is independent of import order. -/
theorem resolve_owned_of_perm {left right : List Owner} (permutation : left.Perm right)
    (owner : Owner) : resolve left = .owned owner ↔ resolve right = .owned owner := by
  simp only [resolve_owned_iff, permutation.mem_iff]

private def firstArtifact : Owner := ⟨"First", [1]⟩
private def secondArtifact : Owner := ⟨"Second", [2]⟩

example : resolve [firstArtifact, firstArtifact] = .owned firstArtifact := by decide
example : resolve [firstArtifact, secondArtifact] = .conflict firstArtifact secondArtifact := by decide
example : resolve [firstArtifact, ⟨"First", [2]⟩] = .conflict firstArtifact ⟨"First", [2]⟩ := by decide

end Mettapedia.Languages.Lean.ModuleManifest.DeclarationOwnership
