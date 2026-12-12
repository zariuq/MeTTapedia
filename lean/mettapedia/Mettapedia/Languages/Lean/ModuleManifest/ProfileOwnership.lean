module

public import Mettapedia.Languages.Lean.ModuleManifest.DeclarationOwnership

/-! # Declaration ownership across package profiles

The same Lean name can have different providers or compiled commitments in different
workspace profiles. An ownership query first selects a profile, then checks agreement
among the claims in that profile.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.DeclarationOwnership

universe u

structure ProfiledClaim (Profile : Type u) where
  profile : Profile
  owner : Owner

variable {Profile : Type u} [DecidableEq Profile]

def claimsAt (profile : Profile) (claims : List (ProfiledClaim Profile)) : List Owner :=
  claims.filterMap fun claim => if claim.profile = profile then some claim.owner else none

def resolveAt (profile : Profile) (claims : List (ProfiledClaim Profile)) : Resolution :=
  resolve (claimsAt profile claims)

theorem mem_claimsAt_iff (profile : Profile) (claims : List (ProfiledClaim Profile)) (owner : Owner) :
    owner ∈ claimsAt profile claims ↔
      ∃ claim ∈ claims, claim.profile = profile ∧ claim.owner = owner := by
  rw [claimsAt, List.mem_filterMap]
  constructor
  · rintro ⟨claim, member, found⟩
    by_cases selected : claim.profile = profile
    · exact ⟨claim, member, selected, by simpa [selected] using found⟩
    · simp [selected] at found
  · rintro ⟨claim, member, selected, same⟩
    exact ⟨claim, member, by simp [selected, same]⟩

theorem resolveAt_owned_iff (profile : Profile) (claims : List (ProfiledClaim Profile)) (owner : Owner) :
    resolveAt profile claims = .owned owner ↔
      (∃ claim ∈ claims, claim.profile = profile ∧ claim.owner = owner) ∧
      ∀ claim ∈ claims, claim.profile = profile → claim.owner = owner := by
  rw [resolveAt, resolve_owned_iff, mem_claimsAt_iff]
  constructor
  · rintro ⟨present, agrees⟩
    exact ⟨present, fun claim member selected =>
      agrees claim.owner ((mem_claimsAt_iff ..).2 ⟨claim, member, selected, rfl⟩)⟩
  · rintro ⟨present, agrees⟩
    refine ⟨present, ?_⟩
    intro other member
    rcases (mem_claimsAt_iff ..).1 member with ⟨claim, observed, selected, rfl⟩
    exact agrees claim observed selected

theorem claimsAt_append (profile : Profile) (left right : List (ProfiledClaim Profile)) :
    claimsAt profile (left ++ right) = claimsAt profile left ++ claimsAt profile right := by
  simp [claimsAt]

/-- Publishing another profile leaves the existing profile's query unchanged. -/
theorem resolveAt_append_foreign (profile : Profile) (left right : List (ProfiledClaim Profile))
    (foreign : ∀ claim ∈ right, claim.profile ≠ profile) :
    resolveAt profile (left ++ right) = resolveAt profile left := by
  have empty : claimsAt profile right = [] := by
    cases found : claimsAt profile right with
    | nil => rfl
    | cons owner rest =>
      have member : owner ∈ claimsAt profile right := by rw [found]; exact List.mem_cons_self
      obtain ⟨claim, observed, selected, _⟩ := (mem_claimsAt_iff ..).1 member
      exact (foreign claim observed selected).elim
  simp [resolveAt, claimsAt_append, empty]

private def ordinary : Owner := ⟨"Workspace.Theory", [1]⟩
private def optional : Owner := ⟨"Workspace.Theory", [2]⟩
private def observations : List (ProfiledClaim Bool) := [⟨false, ordinary⟩, ⟨true, optional⟩]

example : resolveAt false observations = .owned ordinary := by decide
example : resolveAt true observations = .owned optional := by decide
example : resolve (observations.map ProfiledClaim.owner) = .conflict ordinary optional := by decide
example : resolveAt true [⟨false, ordinary⟩] = .missing := by decide

end Mettapedia.Languages.Lean.ModuleManifest.DeclarationOwnership
