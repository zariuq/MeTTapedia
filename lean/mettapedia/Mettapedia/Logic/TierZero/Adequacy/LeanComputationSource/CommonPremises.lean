module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CommonCalls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackTerms

/-!
# Common signatures as higher-order comparison premises

A signature can be read from one ordinary typed comparison. All
arguments then pass through the existing application rule at the
recorded domains. Lifting a remaining signature into the binder is
cancelled by substitution, including for open result types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open TypedSpine (Replaces Coherence Signature)
open ReadbackTerms (Entered)
open NatLitArith (natE)
open _root_.Lean (DefinitionSafety Name)

namespace CommonCalls

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f g x y z A B R : Expr} {P : Name → Prop} {As xs ys : List Expr}

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Files (Names)
open GuardedPremises (Facts)
open Articles (Judged Terms)
open FieldIndices (Scope)
open SelectedSpine (TermAt)
open ReadbackTerms (Pair)
open AppliedFamily (field appAt)
open ContainerInstance (applyArgs substitute)
open FamilyFormation.WrittenOut (noSorts)
open Elimination (under)
open ReadbackScope (Reader)

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {M : Places N} {env : Scope (Names N) Ω}
    {hs : Facts Judged (Names N) Ω} {D : Reader N U P}
    {ds l r : List (TermAt N Ω)} {a b w v : TermAt N Ω}

def signature : List (TermAt N Ω) → TermAt N Ω → TermAt N Ω
  | [], w => w
  | d :: ds, w => field d (under (signature ds w))

inductive Premises (D : Reader N U P) (t : Theory) (s : DefinitionSafety)
    (env : Scope (Names N) Ω) (Γ : List LocalDecl) :
    List (TermAt N Ω) → List (TermAt N Ω) → List (TermAt N Ω) → Prop
  | nil : Premises D t s env Γ [] [] []
  | next {a b w : TermAt N Ω} {ds l r : List (TermAt N Ω)} :
      Pair U P t s env Γ a b w D → Premises D t s env Γ ds l r →
      Premises D t s env Γ (w :: ds) (a :: l) (b :: r)

theorem read (domains : List.Forall₂ (D.term env) ds As) (result : D.term env w R) :
    D.term env (signature ds w) (arrows As R) := by
  induction domains with
  | nil => exact result
  | cons first _ ih => exact D.product first (D.lift ih)

variable (ctx : ReadbackScope.State M U P env hs Γ D)
include ctx

theorem worker (domains : List.Forall₂ (D.term env) ds As) (result : D.term env w R)
    (fn : D.term env a f) (declared : Pair U P t s env Γ a a (signature ds w) D) :
    Worker t U s Γ f As R :=
  .typed (ReadbackTerms.interpret ctx declared fn fn (read domains result))

theorem Premises.call (inputs : Premises D t s env Γ ds l r)
    (declared : Pair U P t s env Γ a b (signature ds w) D) :
    Pair U P t s env Γ (applyArgs a l) (applyArgs b r) w D := by
  induction inputs generalizing a b with
  | nil => exact declared
  | @next x y u ds l r arg _ ih =>
    rw [signature] at declared
    have next := ReadbackTerms.apply ctx declared arg
    have body : substitute (under (signature ds w)) x = signature ds w :=
      Mettapedia.OSLF.Binding.inst_weaken (S := ParametricSource.ParameterTerms Terms (Names N)) _ _
    rw [body] at next
    exact ih next

theorem Premises.change (inputs : Premises D t s env Γ ds l r)
    (declared : Pair U P t s env Γ a b (signature ds w) D)
    (prior : Pair U P t s env Γ (applyArgs b r) v w D) :
    Pair U P t s env Γ (applyArgs a l) v w D :=
  ReadbackTerms.transitive ctx (inputs.call ctx declared) prior

end
end CommonCalls
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
