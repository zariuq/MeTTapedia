module

public import Mettapedia.Languages.Lean.Spec.NestedChecks
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# The restored check detects a bad parameter ignored by every field
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean Block

namespace Phantom

/-- A fieldless constructor whose type parameter occurs only in the result. -/
def family : InductDecl where
  uvars := 0
  params := [.sort (.succ .zero)]
  types := [⟨`P, .forallE (.sort (.succ .zero)) (.sort (.succ .zero)), [], .succ .zero,
    [⟨`P.mk, [.sort (.succ .zero)], [], []⟩], none⟩]

def base := published Env.empty family
def equations := blockEqns family false

def target : Expr := .const `T []
def applied (A : Expr) : Expr := .app (.const `P []) A

/-- The nested parameter is the only difference between the two sources. -/
def source (A : Expr) : InductDecl where
  uvars := 0
  params := []
  types := [⟨`T, .sort (.succ .zero), [], .succ .zero,
    [⟨`T.node, [], [⟨applied A, applied A, .succ .zero, .nonrecursive⟩], []⟩], none⟩]

/-- `T` has type `Type`, so the self-application is not well typed. -/
def malformed : Expr := .app target target

def fuel : Nat := 16

/-- Even when specialized to a bad argument, P's constructor brings
no field into the auxiliary check. -/
def applications (p : Expansion) :=
  let d := restore p
  let later := Check.sortOf true .strictNeverZero (headers base d) equations .safe fuel
  allClaims (applicationClaims (inEnvOfB base equations .safe) [family] later d)
    (d.types.drop d.norig)

def badClaim : Claim := (0, [], applied malformed, applied malformed, .sort (.succ .zero))

def trial (A : Expr) := expand base fuel (source A) true .safe equations .strictNeverZero

def ordinary (p : Expansion) :=
  Check.verdict true .strictNeverZero {} base equations [] fuel (.inductDecl false p.auxiliary)

theorem installed : Check.verdict true .strictNeverZero {} Env.empty [] [] fuel
    (.inductDecl false family) = .ok () := by rfl

/-- An empty field vector hides the entire difference from the ordinary
declaration. This compares the two computed blocks, with no supplied copy. -/
theorem same_auxiliary :
    (trial target).map Expansion.auxiliary = (trial malformed).map Expansion.auxiliary := by rfl

/-- The good source is admitted through the same complete entry point. -/
theorem good : ∃ p, check base equations [family] (source target) fuel = .ok (.ok p) := by
  have passed : (match check base equations [family] (source target) fuel with
    | .ok r => r.isOk
    | .error _ => false) = true := by decide +kernel
  split at passed
  · next r ok =>
    obtain ⟨p, hp⟩ := Check.Res.isOk_eq_true passed
    exact ⟨p, hp ▸ ok⟩
  · contradiction

/-- The auxiliary block passes, its public names are fresh, and the
restored parameter check specifically rejects the erased application. -/
theorem hidden :
    ∃ p, trial malformed = .ok p ∧ ordinary p = .ok () ∧ freshB base (restore p) = true ∧
      applications p = .ok [badClaim] ∧
      Check.claimRes true .strictNeverZero (headers base (restore p)) equations .safe fuel
        badClaim = .no ∧
      checkStaged true .strictNeverZero base equations [family] fuel (restore p) = .no := by
  have checked : (trial malformed).map ordinary = .ok (.ok ()) := by rfl
  have fresh : (trial malformed).map (fun p => freshB base (restore p)) = .ok true := by rfl
  have issued : (trial malformed).map applications = .ok (.ok [badClaim]) := by rfl
  have failed : (trial malformed).map (fun p => Check.claimRes true .strictNeverZero
      (headers base (restore p)) equations .safe fuel badClaim) = .ok .no := by rfl
  have staged : (trial malformed).map (fun p =>
      checkStaged true .strictNeverZero base equations [family] fuel (restore p)) =
      .ok .no := by rfl
  cases h : trial malformed with
  | error err => rw [h] at checked; cases checked
  | ok p =>
    rw [h] at checked fresh issued failed staged
    exact ⟨p, rfl, Except.ok.inj checked, Except.ok.inj fresh, Except.ok.inj issued,
      Except.ok.inj failed, Except.ok.inj staged⟩

theorem bad : check base equations [family] (source malformed) fuel = .ok .no := by
  have refused : (match check base equations [family] (source malformed) fuel with
    | .ok r => r.isNo
    | .error _ => false) = true := by decide +kernel
  split at refused
  · next r result => exact result.trans (congrArg Except.ok (Check.Res.isNo_eq_true refused))
  · contradiction

end Phantom

end Mettapedia.Languages.Lean.Spec.Nested
