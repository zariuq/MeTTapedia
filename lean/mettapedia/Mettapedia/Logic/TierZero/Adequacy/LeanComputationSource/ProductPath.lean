module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProductSoundness

/-!
# Inverting a path of dependent products

Fit the original context by interpreting each assumption with
no requests and each definition by the observations of its value.
The identity substitution then recovers the written domain and
open codomain as a single request. A path preserves this request
at every step, giving typed paths between both components.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatWeakHead (Subst esubst TypePath)

namespace ProductObservation

open NatWeakHead
open ShapeLogRelCore (SubstCongr SafeSubstSelf)
open ProjectionShapes (Constant)
variable {w : Target} {A B : Expr} {i : Nat}
  {p q r : Probe} {I J K : Inputs} {s : Side} {X Y Z : Data}
variable {C : Interpretation} {ρ : Environment} {σ : Subst}
variable {Γ : List LocalDecl} {c : Constant} {A' B' : Expr}

def tail (σ : Subst) : Subst := fun i => σ (i+1)

theorem tail_cons (σ : Subst) : (tail σ).cons (σ 0) = σ := by
  funext i
  cases i <;> rfl

theorem shift (σ : Subst) (A : Expr) : esubst σ A.lift = esubst (tail σ) A := by
  have move := lift_esubst_cons A (σ 0) (tail σ)
  rwa [tail_cons] at move

theorem previous {d : LocalDecl} (given : SafeSubstSelf w.theory w.levels w.locals σ (d :: Γ)) :
    SafeSubstSelf w.theory w.levels w.locals (tail σ) Γ where
  bvar h := by
    have read := given.bvar (.succ h)
    rw [shift] at read
    exact read
  bvarZeta h := by
    have read := given.bvarZeta (.succ h)
    rw [shift,shift] at read
    exact read

variable (language : Language w c C)
include language

theorem Language.fitted (ctx : w.safe Γ)
    (given : SafeSubstSelf w.theory w.levels w.locals σ Γ) : ∃ ρ, Pair w C Γ ρ σ σ := by
  have model := language.structural
  induction ctx generalizing σ with
  | nil =>
    have fit : Fits w C [] (fun _ => silent) σ := ⟨by nofun,by nofun⟩
    exact ⟨_,fun _ _ _ _ bad => False.elim bad,fit,fit,SubstCongr.of_self model .nil given⟩
  | cdecl _ dom ih =>
    obtain ⟨ρ,pair⟩ := ih (previous (w := w) given)
    have typed := given.bvar .zeroC
    rw [shift] at typed
    have quiet : Closed w silent := fun _ _ _ bad => False.elim bad
    have emptyAt : ∀ X, Realizes w silent X := fun _ _ bad => False.elim bad
    have next := pair.assume model dom typed quiet (emptyAt _) (emptyAt _)
    rw [tail_cons] at next
    exact ⟨_,next⟩
  | ldecl _ dom value ih =>
    obtain ⟨ρ,pair⟩ := ih (previous (w := w) given)
    have typed := given.bvarZeta .zero
    rw [shift,shift] at typed
    have use := (language.sound value pair).2
    have next := pair.define model dom value typed typed
      (Read.closed language.stable pair.sealed _ _) use use rfl rfl
    rw [tail_cons] at next
    exact ⟨_,next⟩

theorem Language.along (pair : Pair w C Γ ρ σ σ) (path : TypePath w.theory w.levels .safe Γ A B) :
    Read w C ρ σ A = Read w C ρ σ B := by
  induction path with
  | same => rfl
  | next _ step ih => exact ih.trans (language.sound step pair).1

theorem Language.split (ctx : w.safe w.locals)
    (path : w.path (.forallE A B) (.forallE A' B')) : Parts w A B A' B' := by
  obtain ⟨_,pair⟩ := language.fitted ctx SafeSubstSelf.id
  have seen := language.along pair path
  have back := congrFun seen (.product A' B')
  simp only [Read,Product,Subst.lift_id,esubst_id] at back
  exact back.mpr (Parts.refl w A' B')

end ProductObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
