module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RoundsReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueIterations
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An auxiliary judgment for a bounded worker

The wrapper, worker, and two-argument proof family are retained at
their own expressions. The operation performed by the worker is only
identified in a later rule. The equality test used at entry remains
local to the proof of the initial bound.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation
open FamilyFormation.WrittenOut (noSorts T)
open Articles (Judged)
open UnseenValues (expr head)
open GuardedPremises (Query Facts)
open Files (Names Issued)
open Ordinary (From)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open CoreReadback (Book)
open ValueWords (Word Route reading)
open ValueNumbers (Family)
open Spec (Expr LocalDecl Revision)
open LoopJudgments (rounds)
open LoopTerms (scopeAt)
open NumeralHeader (named)
open CodedDerivations
open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace ValueOperations

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω} {h : T (Names N) Ω head}
    {f g : TermAt N Ω} {Q : TermAt N (scopeAt 2 Ω)} {Γ : List LocalDecl} {env : Scope (Names N) Ω}

structure Coherent (R : Book N U) : Prop where
  introduced : R.rule = .introduced
  signature : TypedSpine.Signature R.theory R.safety
  closed : Spec.EnvClosed R.theory.visible R.theory.equations
  types : TypeFormation.Signature R.theory R.safety
  typing : CommonCalls.Agreement R.theory U R.safety R.names

theorem Coherent.stable (ok : Coherent R) : Stable R :=
  ⟨ok.introduced,ok.signature,fun Γ issued => ok.typing.imp_left fun unique =>
    (TypedSpine.coherent ok.closed ok.types issued (unique Γ issued)).natural⟩

theorem Coherent.entered (ok : Coherent R) (ctx : R.Context env hs Γ (reading R other)) :
    ReadbackTerms.Entered .introduced U R.names R.theory R.safety Γ := by
  rw [← ok.introduced]
  exact ctx.entered

theorem Coherent.current (ok : Coherent R) (ctx : R.Context env hs Γ (reading R other)) :
    TypedSpine.Coherence R.theory U R.safety Γ ∨ CommonCalls.ShapeSupport R.theory U R.safety R.names :=
  ok.typing.imp_left fun unique =>
    TypedSpine.coherent ok.closed ok.types (ok.entered ctx) (unique Γ (ok.entered ctx))

def Starts (R : Book N U) (other : Nat) (i : N)
    (hs : Facts Judged (Names N) Ω) (h : T (Names N) Ω head) (f g : TermAt N Ω)
    (Q : TermAt N (scopeAt 2 Ω)) :=
  ∀ ⦃env : Scope (Names N) Ω⦄ ⦃Γ⦄,
    Route R.places other U R.names R.root env hs Γ → R.Context env hs Γ (reading R other) →
    h = named i ∧ ∃ F G B, Word R.places other U R.names env f F ∧
      Word R.places other U R.names env g G ∧ Word R.places other U R.names env.push.push Q B ∧
      ∃ e A yes no W, ConditionalRounds.Entry R.theory U R.safety Γ F G B e A yes no W

def Rounds (R : Book N U) (other : Nat) (i : N) (q : Query Judged (Names N)) :=
  ∀ h f g Q, q.conclusion = rounds h f g Q → Starts R other i q.hypotheses h f g Q

abbrev Running (R : Book N U) (other : Nat) (i : N) (q : Query Judged (Names N)) :=
  Evidence R other i q ∧ Rounds R other i q

theorem rounds_elsewhere (q : Query Judged (Names N))
    (different : q.conclusion.head.index ≠ .inl (judgment% "rounds")) : Rounds R other i q := by
  intro h f g Q eq
  exact (different (by rw [eq];rfl)).elim

theorem rounds_given {j : Articles.J (Names N) Ω} (mem : j ∈ hs) : Rounds R other i ⟨Ω,hs,j⟩ := by
  intro h f g Q eq env Γ path ctx
  cases ctx.locals _ mem <;> cases eq

theorem running (source : From (Issued R.old) ⟨Ω,hs,rounds h f g Q⟩)
    (law : Starts R other i hs h f g Q) :
    Running R other i ⟨Ω,hs,rounds h f g Q⟩ := by
  refine ⟨⟨⟨source,R.elsewhere _ (by nofun)⟩,unrelated _ (by nofun)⟩,?_⟩
  intro k a b q eq
  cases eq
  exact law

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
