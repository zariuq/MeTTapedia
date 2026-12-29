module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackAgreement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalConversion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Literal spelling is a genuine boundary for raw readback

The number rule gives a type to every string of digits under the
authorized family. In particular zero can have an extra even digit.
Such a spelling has a unique numerical interpretation, although it
is outside the image of the reference printer.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open SelectedSpine (Answer Host)
open CoreReadback (Book)
open MixedAnswers (Compared)

open Mettapedia.GSLT.LanguageDef
open NumericReading (numeralAt numeralsAt)
open Arithmetic (digits numeral evenTerm zeroTerm)
open UnseenValues (convertAt)
open Spec.NatLitArith (litE natE)

namespace LiteralBoundary

noncomputable section

def sites : List Nat := evaluated% [names.idxOf "Number"]

def number : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("n",digits),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let n : T (unknowns E) [] digits := .op (.inr (.mk (1 : Fin 5))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S)],
    convert (numeralAt noSorts h n) (numeralAt noSorts h n) N)

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [number] :=
  by kernel_reflexivity

variable {N : Type} {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {M : Places N} {P : Name → Prop}
    {old : Library N} {owner : T (Names N) Ω head} {d : T (Names N) Ω digits}
    {C : GuardedPremises.Interpretation (Names N)} {D : Query Judged (Names N) → Prop}

theorem use (hs : Facts Judged (Names N) Ω) (σ : Parameter [] → Ty H Empty)
    (θ : Given number σ (Names N) Ω) :
    let h : T (Names N) Ω head := kernel! θ (0 : Fin 5)
    let n : T (Names N) Ω digits := kernel! θ (1 : Fin 5)
    let t : TermAt N Ω := kernel! θ (2 : Fin 5)
    let z : TermAt N Ω := kernel! θ (3 : Fin 5)
    let s : TermAt N Ω := kernel! θ (4 : Fin 5)
    Goes C D hs number σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h t z s⟩ →
       D ⟨Ω,hs,convert (numeralAt noSorts h n) (numeralAt noSorts h n) t⟩) := by
  intro h n t z s
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written t) (written z) (written s)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := convertAt (image σ) (numeralAt (image σ) (written h) (written n))
      (numeralAt (image σ) (written h) (written n)) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem typed (M : Places N) (locals : Locals hs) (ok : NumericImport.Family old env hs owner)
    (d : T (Names N) Ω digits) :
    From (Issued old) ⟨Ω,hs,convert (numeralAt noSorts owner d) (numeralAt noSorts owner d)
      (NumericImport.natural env)⟩ := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have holds := LocalBinding.included (D := From (Issued old)) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I number List.mem_cons_self
  exact (use hs noSorts (Fin.cons (kernel! owner) (four (kernel! d) (kernel! (NumericImport.natural env))
    (kernel! (NumericImport.zero env)) (kernel! (NumericImport.successor env))))).mp
    (holds _ _ _ hs) (ok.natural_numbers M locals)

theorem interpreted {i : Nat} {t : Revision.Theory} {s : DefinitionSafety}
    (visible : NumericImport.Installed t) (value : Arithmetic.Written d i) :
    ∃! n, Arithmetic.Written d n ∧ Revision.Derives t U s Γ (litE n) (litE n) natE := by
  have cmp : Revision.Derives t U s Γ (litE i) (Spec.natLitToConstructor i) natE :=
    visible.basis.constructor i
  exact ⟨i,⟨value,.trans cmp (.symm cmp)⟩,fun _ h => NumericAnswers.single h.1 value⟩

theorem digits_injective {h k : T (Names N) Ω head} {a b : T (Names N) Ω digits}
    (same : LiteralSyntax.number h a = LiteralSyntax.number k b) : a = b := by
  cases same
  rfl

theorem outside {x : Expr} {n t : T (Names N) Ω head} (slots : Slots env)
    (code : env.literalAt = LiteralSyntax.encode n t) (k : T (Names N) Ω head) :
    ¬ Reads U P env (numeralAt noSorts k (evenTerm zeroTerm)) x := by
  intro h
  have render := ScopeReflection.render slots h.levels h.names h.word
  change ScopeReflection.Rendered U P env x (Scope.literal (LiteralSyntax.number k (evenTerm zeroTerm))) at render
  cases render with
  | @value _ _ lit _ eq =>
    rw [code] at eq
    cases lit with
    | natVal i => exact Arithmetic.even_zero_term.2 i (digits_injective eq)
    | strVal => cases eq

open ThreeFamilies (Symbol M Base)
open NaturalEquations (library theory scope)
open NaturalAddition (numerals)

def alternate : TermAt Symbol [] := numeralAt noSorts (NumeralHeader.named 0) (evenTerm zeroTerm)

theorem distinct (P : Name → Prop) (F : Host Symbol) :
    ContextualAnswer.Selected F (Issued library)
      ⟨[],[],convert alternate alternate (NumericImport.natural scope)⟩ ∧
    ¬ ReadbackTerms.Pair 0 P theory .safe scope [] alternate alternate (NumericImport.natural scope) := by
  refine ⟨ContextualAnswer.run M F (typed M (by intro _ h; cases h) numerals _),?_⟩
  rintro ⟨x,_,_,ok,_⟩
  have slots : Slots scope := by intro _ _ bad; cases bad
  exact outside slots rfl (NumeralHeader.named 0) ok

end
end LiteralBoundary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
