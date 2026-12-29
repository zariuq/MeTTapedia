module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericImport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadIntroductions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From a published recursive family to the meaning of its literals

The zero and successor names have different positions inside a common block. A matching constant name by itself is insufficient.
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

namespace NumeralHeader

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
open UnseenValues (head const constAt headSays saysAt declared sortAt)
open Articles (scheme)
open Elimination (oneAt closedAt singleAt)
open DeclaredFeatures (recTy)
open EquationPermission (elimination)
open ConstructorLookup (seqTy)
open InductiveAdmission (firstAt declarationAt)
open QuotientMembers (member memberAt constructorOf constructorOfAt)
open NumericReading (numeralsAt)
open Files (Names Issued)
open DeclarationOrder (Library)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)
def recursiveAt : T B Ω recTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Recursive"),τ⟩,rfl⟩) .nil

def pairAt : T B (expr::Ω) seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Constructor"),τ⟩,rfl⟩)
    (.cons (.var .zero) (.cons (singleAt τ (Returned.fieldAt τ (.var .zero) (.var (.succ .zero)))) .nil))

def formAt (e : T B Ω elimination) : T B Ω scheme :=
  declarationAt τ (oneAt τ) e (recursiveAt τ) (closedAt τ (sortAt τ (oneAt τ)) (pairAt τ))

def conclusionAt (h : T B Ω head) :=
  let n := memberAt τ h (firstAt τ)
  numeralsAt τ h (constAt τ n) (constAt τ (constructorOfAt τ n (firstAt τ)))
    (constAt τ (constructorOfAt τ n (CopiedConstructors.nextAt τ (firstAt τ))))
end

def sites : List Nat := evaluated% [names.idxOf "Numerals"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("E",elimination)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 2))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (headSays h (formAt noSorts e))],conclusionAt noSorts h)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 2)
    let e : T B Ω elimination := kernel! θ (1 : Fin 2)
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,headSays h (formAt noSorts e)⟩ → D ⟨Ω,hs,conclusionAt noSorts h⟩) := by
  intro h e
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,saysAt (image σ) (written h) (formAt (image σ) (written e))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := conclusionAt (image σ) (written h))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem derive {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {e : T B Ω elimination}
    (seen : From A ⟨Ω,hs,headSays h (formAt noSorts e)⟩) :
    From A ⟨Ω,hs,conclusionAt noSorts h⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I clause List.mem_cons_self
  exact (use hs noSorts (two (kernel! h) (kernel! e))).mp (hold _ _ _ hs) seen

variable {N : Type} {Δ : List (Ty H Empty)} {facts : Facts Judged (Names N) Δ}
  {old : Library N} {i : N} {env : Scope (Names N) Δ}

abbrev named (i : N) : T (Names N) Δ head := declared (QuotientAdmission.nameConst i)

/-- The only information about the arithmetic implementation here is
the declaration and the positions of its two constructors. -/
structure Layout (i : N) (env : Scope (Names N) Δ) : Prop where
  typeOf : env.constantAt Spec.natName [] = member (named i) first
  zero : env.constantAt Spec.natZeroName [] = constructorOf (member (named i) first) first
  succ : env.constantAt Spec.natSuccName [] = constructorOf (member (named i) first) (following first)
  digits : ∀ k, env.literalAt (.natVal k) = LiteralSyntax.number (named i) (Arithmetic.numeral k)

theorem from_library (M : Places N) (layout : Layout i env) (ordered : (old.map Prod.fst).Nodup)
    {e : T (Names N) [] elimination} (present : (i,formAt noSorts e) ∈ old) :
    NumericImport.Family old env facts (named i) := by
  obtain ⟨_,seen⟩ := HeadIntroductions.seen (facts := facts) present
  have data := derive (h := named i)
    (e := rename (S := ParametricSource.ParameterTerms Terms (Names N))
      (fun _ (v : Var [] _) => nomatch v) e) seen
  refine ⟨layout.digits, MixedAnswers.observe M ordered (fun _ h => h) ?_⟩
  rw [NumericImport.natural,NumericImport.zero,NumericImport.successor,
    layout.typeOf,layout.zero,layout.succ]
  exact data

end

end NumeralHeader
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
