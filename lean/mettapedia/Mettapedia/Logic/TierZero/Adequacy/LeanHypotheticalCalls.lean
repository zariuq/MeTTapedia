module

public import Mettapedia.GSLT.Compilation.Correctness.TelescopeCalls
public import Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalAdequacy

/-!
# Lean's hypothetical equality judgments on Transform calls

The inference declarations take their premise order directly from the
authored lists. The environment contributes one premise per level
argument of a constant or definitional equation. Both use the same
call compiler. The statement concerns the base declaration values in
LeanHypothetical and the indicated environment. Source parsing, search
for instances and extensions of the logic are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalCalls

open Lean4Lean
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.GSLT.Compilation.Correctness
open LeanHypothetical

variable (env : VEnv) (U : ℕ)

def levelCount : EnvOp → Nat
  | .const _ n | .defeq n => n
  | .level => 0

def levelPorts (o : EnvOp) : Fin (levelCount o) ≃ o.Slot := by
  cases o with
  | const _ _ | defeq _ => exact Equiv.refl _
  | level => exact TelescopeCalls.emptyPorts _

def envOrder : TelescopeCalls.Order (envSignature env U) where
  count := levelCount
  port := levelPorts

def order : TelescopeCalls.Order (leanSignature env U) :=
  (TelescopeCalls.Authored.order model leanDecls leanRows).sum (envOrder env U)

def layout := TelescopeCalls.layout weakening (order env U)

def Answer (p : Sequent (judgments model leanDecls)) :=
  ∃ t, JudgmentCalls.returns (layout env U) p t

theorem derivable (p : Sequent (judgments model leanDecls)) :
    Answer env U p ↔ Nonempty (Derives env U p) :=
  JudgmentCalls.answers_iff (layout env U) p

theorem typed_equality (closed : LeanCore.EnvClosed env) (Γ : List VExpr) (e e' A : VExpr) :
    Answer env U ⟨Γ.length,hyps Γ,eqJ e e' A⟩ ↔ env.IsDefEq U Γ e e' A :=
  (derivable env U _).trans (derives_iff_isDefEq closed Γ e e' A)

theorem identity :
    Answer env U ⟨(0 : ℕ),[],eqJ (.lam (.sort .zero) (.bvar 0))
      (.lam (.sort .zero) (.bvar 0)) (.forallE (.sort .zero) (VExpr.sort .zero).lift)⟩ :=
  (derivable env U _).mpr Controls.identity_derivable

theorem outside (depth : Nat) (x A : VExpr) :
    ¬ Answer env U ⟨depth,[],lookupJ x A⟩ :=
  fun hit => (Controls.lookup_not_derivable depth x A).false ((derivable env U _).mp hit).some

theorem wrong_level (depth : Nat) : ¬ Answer env U ⟨depth,[],levelJ .zero (.succ .zero)⟩ :=
  fun hit => (Controls.level_not_derivable depth).false ((derivable env U _).mp hit).some

#print axioms typed_equality
#print axioms identity
#print axioms outside
#print axioms wrong_level

end Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalCalls
