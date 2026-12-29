module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.AdditionImport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Checking the helper of subtraction

The zero case is closed relative to the caller. The successor case returns the distinguished fresh variable.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace PredecessorReading

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Introductions (Predicate)
open UnseenValues (head convert convertAt)
open Arithmetic (operation)
open AppliedFamily (appAt)
open NumericReading (numeralsAt computesAt)
open Elimination (inside bindsAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def predAt (τ : Parameter [] → Ty H V) : T B Ω operation :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Pred"),τ⟩,rfl⟩) .nil

def nextAt (τ : Parameter [] → Ty H V) (f S N : T B (expr::Ω) expr) : J B (expr::Ω) :=
  convertAt τ (appAt τ f (appAt τ S (.var .zero))) (.var .zero) N

def sites : List Nat := evaluated% [names.idxOf "Predecessor"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let f {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (convert (appAt noSorts f Z) Z N),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],nextAt noSorts f S N⟩],
    computesAt noSorts h (predAt noSorts) f)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 5)
    let f : T B Ω expr := kernel! θ (1 : Fin 5)
    let N : T B Ω expr := kernel! θ (2 : Fin 5)
    let Z : T B Ω expr := kernel! θ (3 : Fin 5)
    let S : T B Ω expr := kernel! θ (4 : Fin 5)
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧ D ⟨Ω,hs,convert (appAt noSorts f Z) Z N⟩ ∧
        D ⟨expr::Ω,inside hs N,nextAt noSorts (under f) (under S) (under N)⟩ →
        D ⟨Ω,hs,computesAt noSorts h (predAt noSorts) f⟩) := by
  intro h f N Z S
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
      convertAt (image σ) (appAt (image σ) (written f) (written Z)) (written Z) (written N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      nextAt (image σ) (writtenBelow expr f) (writtenBelow expr S) (writtenBelow expr N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := computesAt (image σ) (written h) (predAt (image σ)) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def five {P : Fin 5 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) : ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

theorem derive {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {f N Z S : T B Ω expr}
    (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩)
    (base : From A ⟨Ω,hs,convert (appAt noSorts f Z) Z N⟩)
    (more : From A ⟨expr::Ω,inside hs N,nextAt noSorts (under f) (under S) (under N)⟩) :
    From A ⟨Ω,hs,computesAt noSorts h (predAt noSorts) f⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I clause List.mem_cons_self
  exact (use hs noSorts (five (kernel! h) (kernel! f) (kernel! N) (kernel! Z) (kernel! S))).mp
    (hold _ _ _ hs) ⟨family,base,more⟩

open Files (Names Issued)
open IndependentWitnesses (Piece)
open MixedAnswers (Aligned)
open NumericImport (Family natural zero successor)
open Spec (Revision LocalDecl Expr)
open Spec.NatLitArith (zeroE natE succE)
open DeclarationOrder (Library)

variable {N : Type} {M : Places N} {t : Revision.Theory} {U : Nat} {s : _root_.Lean.DefinitionSafety}
    {old : Library N} {Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Δ}
    {env : Scope (Names N) Δ} {Γ : List LocalDecl} {f : Expr} {h : T (Names N) Δ head}

structure Plan (M : Places N) (old : Library N) (t : Revision.Theory) (U : Nat)
    (s : _root_.Lean.DefinitionSafety) (env : Scope (Names N) Δ)
    (hs : Facts Judged (Names N) Δ) (Γ : List LocalDecl) (f : Expr) : Prop where
  signature : Piece M old t U s env hs Γ f f (.forallE natE natE)
  zero : Piece M old t U s env hs Γ (.app f zeroE) zeroE natE
  next : Piece M old t U s env.push (inside hs (natural env))
    (.cdecl natE::Γ) (.app f.lift (succE (.bvar 0))) (.bvar 0) natE

theorem formation (plan : Plan M old t U s env hs Γ f) (ok : Aligned N env hs Γ)
    (family : Family old env hs h) :
    ∃ fn, env.write f = some fn ∧ From (Issued old) ⟨Δ,hs,computesAt noSorts h (predAt noSorts) fn⟩ ∧
      Revision.LiteralFunctions.Predecessor t U s Γ f := by
  obtain ⟨⟨fn,_,_,mapped,_⟩,typed⟩ := plan.signature.assemble ok
  obtain ⟨base,low⟩ := plan.zero.assemble ok
  obtain ⟨next,high⟩ := plan.next.assemble (ok.bind (A := natE) (a := natural env) rfl)
  refine ⟨fn,mapped,derive (family.natural_numbers M ok.locals) ?_ ?_,typed,low,high⟩
  · refine AdditionImport.at_terms base ?_ rfl rfl
    rw [Scope.write,mapped]
    rfl
  · refine AdditionImport.at_terms next ?_ rfl rfl
    rw [Scope.write,ScopeShift.push_write,mapped]
    rfl

end

end PredecessorReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
