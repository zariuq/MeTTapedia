module

public import Mettapedia.Logic.TierZero.Adequacy.SystemPrograms
public import Mettapedia.GSLT.ProofPlans.ProofStrategy

/-!
# Strategies for the proof programs of Dedukti and Lean

The tactics and operation supply are parameters. The existence of a
successful round depends on the judgment alone under eventual coverage
of each operation. In Lean this is relative to the available environment
facts. No search for those facts is assumed to terminate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.SystemStrategies

open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.ProofPlans
open ScopedProposals ProofStrategy

structure Schedule (S : Signature) (Γ : Ctx S) (s : S.Srt) where
  hints : Nat → List (Term S Γ s)
  supply : Nat → Heads S

variable {S : Signature} {Γ : Ctx S} {s : S.Srt}

abbrev For (_ : Term S Γ s → Bool) := Schedule S Γ s

def Schedule.Fair (plan : Schedule S Γ s) := Covers plan.supply

def Finds [DecidableEq S.Srt] (check : Term S Γ s → Bool) (plan : For check) :=
  ∃ n, (attempt check plan.hints plan.supply n).2.isSome = true

theorem finds [DecidableEq S.Srt] {check : Term S Γ s → Bool}
    {plan : For check} (fair : plan.Fair) :
    Finds check plan ↔ ∃ p, check p = true :=
  finds_iff check plan.hints plan.supply fair

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness
open JudgmentsWithProofs

namespace Dedukti
open DeduktiLogicSource (scopeOf InScope simpleTypes)
open DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.Dedukti (LambdaPiModulo)

variable {Δ : LFTyping.Ctx} {t A : LF.Term}

def test (V : Type) [DecidableEq V] (Δ : LFTyping.Ctx) (t A : LF.Term) :=
  approvesInSteps (d := signature) (V := V) (B := names String) no_proofs
    ⟨scopeOf Δ,hypotheses some Δ,typed (encode some (variableAt Δ) t) (encode some (variableAt Δ) A)⟩

theorem typed_iff (V : Type) [DecidableEq V] (context : InScope Δ) (term : LF.WellScoped Δ.length t)
    (type : LF.WellScoped Δ.length A) {plan : For (test V Δ t A)} (fair : plan.Fair) :
    LambdaPiModulo simpleTypes Δ t A ↔ Finds (test V Δ t A) plan :=
  (typed_iff_approved (V := V) context term type).trans (finds fair).symm

end Dedukti

namespace LeanCoreSearch
open LeanPages.Core
open Lean4Lean (VExpr VEnv CtxClosed)

def test (V : Type) [DecidableEq V] (Δ : List VExpr) (e f A : VExpr)
    (used : List (ClosedJudgment Judged (names (V := V)))) :=
  fun proof => approves (d := signature) no_proofs ⟨scopeOf Δ,
    hypotheses Δ ++ used.map (everywhere (scopeOf Δ)),
    equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩ proof

theorem comparison_iff (V : Type) [DecidableEq V] {env : VEnv} {U : Nat} (closed : LeanCore.EnvClosed env)
    {Δ : List VExpr} (context : CtxClosed Δ) {e f A : VExpr} (left : e.ClosedN Δ.length)
    (right : f.ClosedN Δ.length) (type : A.ClosedN Δ.length)
    (plan : ∀ used, For (test V Δ e f A used)) (fair : ∀ used, (plan used).Fair) :
    env.IsDefEq U Δ e f A ↔
      ∃ used, (∀ a ∈ used, Line env U a) ∧ Finds (test V Δ e f A used) (plan used) :=
  (isDefEq_iff_approved (V := V) (U := U) closed context left right type).trans
    (exists_congr fun used => and_congr_right fun _ => (finds (fair used)).symm)

end LeanCoreSearch
end Mettapedia.Logic.TierZero.Adequacy.SystemStrategies
