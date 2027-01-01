module

public import Mettapedia.Machines.Places.DeduktiStrengthening

/-!
# Separating examples for context removal

A type at the checking site can mention a variable ignored by the
term. The offset of a local variable inside a binder is separate
from the offset of that binder in the calling context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.Dedukti.Controls

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift)
open Mettapedia.GSLT.Dedukti

def Q := Term.con "Q"
def target := Term.app (.lam Q Q) (.var 0)
def locals : Ctx := [Q, Q]

theorem fresh_result :
    lift 1 0 (shrink 0 1 (.var 1)) = .var 1 ∧
    (¬ ∃ A, lift 1 0 A = target) ∧
    LambdaPiModulo Example.withRule [Q] (.var 0) Q ∧
    LambdaPiModulo Example.withRule locals (.var 1) target := by
  have call : LambdaPiModulo Example.withRule locals (.lam Q Q) (.pi Q (.srt .type)) :=
    .lam (Example.type_Q _) (.sort (target := .kind) rfl)
      (by decide : (⟨.type, .kind, .kind⟩ : LFProfile.ProductRule) ∈ LFProfile.standardLF.products)
      (Example.type_Q _)
  have sort : LambdaPiModulo Example.withRule locals target (.srt .type) :=
    .app call (.var rfl)
  have reduced : Conv Example.withRule target Q := Conv.beta _ _ _
  refine ⟨rfl,?_,.var rfl,.conv (.var rfl) (.symm _ _ reduced) sort⟩
  rintro ⟨A,h⟩
  have round := ((peeled _ _ _).mp h).2.symm
  rw [round] at h
  have same : lift 1 0 (shrink 0 1 target) = Term.app (.lam Q Q) (.var 1) := rfl
  rw [same] at h
  cases h

theorem internal_binder :
    shrink 0 2 (.lam (.var 2) (.app (.var 0) (.var 3))) =
      .lam (.var 0) (.app (.var 0) (.var 1)) ∧
    lift 2 0 (.lam (.var 0) (.app (.var 0) (.var 1))) =
      .lam (.var 2) (.app (.var 0) (.var 3)) ∧
    lift 2 0 (shrink 0 2 (.lam Q (.var 1))) ≠ .lam Q (.var 1) := by
  exact ⟨rfl,rfl,by decide⟩

theorem residue_collision :
    ResidueSupport.depth 32 33 (ResidueSupport.exactMask 32 [32]) = 0 ∧
    32 ≤ ContextRemoval.maximum 32 (encode (.var 32)) ∧
    lift 32 0 (shrink 0 32 (.var 32)) = .var 32 := by
  exact ⟨rfl,(greatest _ _ _).mpr ⟨le_rfl,rfl⟩,rfl⟩

/-- A missing domain cannot be repaired by erasing the binder.
No sort can be assigned to Kind even in an arbitrarily large context. -/
theorem invalid_application (Γ : Ctx) (theory : Theory) (A : Term) :
    ¬ LambdaPiModulo theory Γ (.app (.srt .kind) (.var 3)) A := by
  intro typed
  obtain ⟨_,_,fn,_⟩ := typed.app_inv
  obtain ⟨_,impossible,_⟩ := fn.sort_inv
  cases impossible

end Mettapedia.Machines.Places.Dedukti.Controls
