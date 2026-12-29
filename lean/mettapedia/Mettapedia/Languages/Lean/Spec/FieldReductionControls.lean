module

public import Mettapedia.Languages.Lean.Spec.CheckCache

/-!
# An erased family occurrence and its visible consequences

The example uses a beta redex and no imported constants. The argument
disappears from the witness for positivity. The written field still
makes the record recursive for structure eta. The candidate must be
checked even when its free names pass the syntactic restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FieldReductionControls

open Lean4Lean Block

def ty : Expr := .sort (.succ .zero)
def family : Expr := .const `Wrap []
def erased : Expr := .app (.lam ty (.sort .zero)) family

def field (A : Expr) : Field := ⟨A, A, .succ .zero, .nonrecursive⟩
def wrap (A : Expr) : InductDecl :=
  ⟨0, [], [⟨`Wrap, ty, [], .succ .zero, [⟨`Wrap.mk, [], [field A], []⟩], none⟩]⟩

def policy : AxiomPolicy := { allowedAxioms := some [] }
def request (A : Expr) := Check.Decl.inductDecl false (wrap A)

def header := (typeInfos (wrap erased) false).foldl Check.extendN Env.empty
def ask := Check.fieldOracle false .semEqZero header [] .safe 16

theorem erased_witness :
    fieldClaims ask (wrap erased) [] (field erased) =
      .ok [(0, [], erased, erased, ty), (0, [], erased, .sort .zero, ty)] := by
  rfl

theorem flag_and_minor :
    isRecB (wrap erased) = true ∧ InductDecl.recFields [field erased] = [] ∧
      isRecB (wrap (.sort .zero)) = false := by decide +kernel

theorem admitted :
    Check.checkDecl false .semEqZero policy Env.empty [] [] 16 (request erased) = true := by
  decide +kernel

theorem installed :
    TypedDeclStep false .semEqZero policy (Env.empty, fun _ => False)
      ((request erased).env Env.empty, (request erased).eqs (fun _ => False)) :=
  Check.checkDecl_sound (by simp) (by simp) admitted rfl

theorem cached :
    Check.checkDeclC false .semEqZero policy Env.empty [] [] 16 (request erased) = true := by
  rw [Check.checkDeclC_eq]
  exact admitted

/-- Under a product the representative is obtained in the extended context. -/
theorem below_binder :
    let A := Expr.forallE (.sort .zero) erased
    let B := Expr.forallE (.sort .zero) (.sort .zero)
    fieldClaims ask (wrap A) [] (field A) =
      .ok [(0, [], A, A, ty), (0, [], A, B, ty)] ∧
    Check.checkDecl false .semEqZero policy Env.empty [] [] 16 (request A) = true := by
  exact ⟨rfl, by decide +kernel⟩

theorem negative :
    Check.checkDecl false .semEqZero policy Env.empty [] [] 16
      (request (.forallE family erased)) = false := by decide +kernel

theorem written_alone :
    fieldClaims (.written ask.levels) (wrap erased) [] (field erased) = .no := by rfl

theorem exhausted :
    fieldClaims (Check.fieldOracle false .semEqZero header [] .safe 0)
      (wrap erased) [] (field erased) = .out := by rfl

/-- A false proposal can erase a real negative occurrence on paper.
The second claim exposes the error to the typed checker. -/
theorem forged :
    let A := Expr.forallE family erased
    let o : FieldOracle := { ask with expose := fun _ _ _ => .ok (.sort .zero) }
    let test : Claim := (0, [], A, .sort .zero, ty)
    fieldClaims o (wrap A) [] (field A) = .ok [(0, [], A, A, ty), test] ∧
      Check.checkClaim false .semEqZero header [] .safe 16 test = false := by
  exact ⟨rfl, by decide +kernel⟩

end Mettapedia.Languages.Lean.Spec.FieldReductionControls
