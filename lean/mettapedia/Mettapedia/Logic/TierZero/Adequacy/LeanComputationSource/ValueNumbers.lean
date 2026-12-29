module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralAuthorization
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the owner and value of a numeral

The accepted family is identified from the issued declarations,
before interpreting the digits or applying a numeric operation.
This works for any placement of the family in the library and any
number of open expression binders.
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

open ValueWords (Word Route reading)
open NumeralHeader (Layout named)
open Arithmetic (digits numeral Statement)
open NumericReading (numeralsAt numeralAt)
open Spec.NatLitArith (litE natE zeroE succC)

namespace ValueNumbers

noncomputable section

variable {N : Type} {M : Places N} {U other : Nat} {P : Name → Prop}
    {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {Γ : List LocalDecl}
    {root : Scope (Names N) (params U)} {hs : Facts Judged (Names N) Ω}
    {t z s : TermAt N Ω} {i : N} {h : T (Names N) Ω head} {d : T (Names N) Ω digits}
    {R : Book N U}

theorem layout_push (ok : Layout i env) : Layout i env.push where
  typeOf := congrArg under ok.typeOf
  zero := congrArg under ok.zero
  succ := congrArg under ok.succ
  digits n := (congrArg under (ok.digits n)).trans (ValueWords.number_fixed _ _ _)

theorem layout_at (ok : Layout i root) (path : Route M other U P root env hs Γ) :
    Layout i env := by
  induction path with
  | start => exact ok
  | next _ _ ih | assign _ _ ih | guarded _ _ ih | guardedBinder _ _ ih | letE _ _ _ ih => exact layout_push ih

structure Family (R : Book N U) (i : N) : Prop where
  installed : NumericImport.Installed R.theory
  active : R.names Spec.natName
  zero : R.names Spec.natZeroName
  succ : R.names Spec.natSuccName
  layout : Layout i R.root
  owner : NumeralAuthorization.Recognized i R.old

structure Display (R : Book N U) (other : Nat) (env : Scope (Names N) Ω)
    (h : T (Names N) Ω head) (t z s : TermAt N Ω) : Prop where
  literals : ∀ n, env.literalAt (.natVal n) = LiteralSyntax.number h (numeral n)
  natural : Word R.places other U R.names env t natE
  zero : Word R.places other U R.names env z zeroE
  succ : Word R.places other U R.names env s succC

theorem Family.resolve (ok : Family R i)
    (path : Route R.places other U R.names R.root env hs Γ) (locals : Locals hs)
    (seen : From (Issued R.old) ⟨Ω,hs,numeralsAt noSorts h t z s⟩) :
    Display R other env h t z s := by
  have layout := layout_at ok.layout path
  obtain ⟨rfl,eq⟩ := ok.owner.resolve locals seen
  obtain ⟨_,rfl,rfl,rfl⟩ := NumeralAuthorization.arguments eq
  exact ⟨layout.digits, .name ok.active (by simp) (.exact layout.typeOf),
    .name ok.zero (by simp) (.exact layout.zero),.name ok.succ (by simp) (.exact layout.succ)⟩

abbrev value (M : Places N) (other : Nat) (d : T (Names N) Ω digits) :=
  DigitSubstitution.number M other d

theorem Display.number (display : Display R other env h t z s) (d : T (Names N) Ω digits) :
    Word R.places other U R.names env (numeralAt noSorts h d) (litE (value R.places other d)) :=
  .numeric rfl (display.literals _)

theorem Display.first (display : Display R other env h t z s) :
    Word R.places other U R.names env (numeralAt noSorts h Arithmetic.zeroTerm) (litE 0) :=
  .numeric (DigitSubstitution.definite _ _ .zero) (display.literals _)

abbrev Pair (R : Book N U) (other : Nat) (env : Scope (Names N) Ω)
    (Γ : List LocalDecl) (a b w : TermAt N Ω) :=
  ReadbackTerms.Pair U R.names R.theory R.safety env Γ a b w (reading R other)

variable (C : GuardedPremises.Interpretation (Names N))

theorem Family.number (ok : Family R i) :
    R.Steps C LiteralBoundary.sites (reading R other) := by
  unfold Book.Steps
  rw [Introductions.selected LiteralBoundary.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (LiteralBoundary.use hs σ θ).mpr fun family => R.keep ?_ ?_
  · have stands := LocalBinding.included LiteralBoundary.read (by kernel_reflexivity)
      R.closed C LiteralBoundary.number List.mem_cons_self
    exact (LiteralBoundary.use hs σ θ).mp (stands _ _ _ hs) family.1
  · intro env Γ path ctx
    have showAt := ok.resolve path ctx.locals family.1
    exact ⟨_,_,_,showAt.number _,showAt.number _,showAt.natural,ok.installed.basis.numeral _⟩

theorem Family.constructors (ok : Family R i) :
    R.Steps C NumeralSteps.sites (reading R other) := by
  unfold Book.Steps
  rw [Introductions.selected NumeralSteps.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · intro Ω σ θ hs
    refine (NumeralSteps.first_use hs σ θ).mpr fun family =>
      R.keep (NumeralSteps.expose family.1).1 ?_
    intro env Γ path ctx
    have showAt := ok.resolve path ctx.locals family.1
    exact ⟨_,_,_,showAt.first,showAt.zero,showAt.natural,ok.installed.basis.constructor 0⟩
  · intro Ω σ θ hs
    refine (NumeralSteps.next_use hs σ θ).mpr fun ⟨family,next⟩ =>
      R.keep ((NumeralSteps.expose family.1).2 _ _ next.1) ?_
    intro env Γ path ctx
    have showAt := ok.resolve path ctx.locals family.1
    have step {a b : T (Names N) Ω digits}
        (seen : From (Issued R.old) ⟨Ω,hs,NumeralSteps.nextAt noSorts a b⟩) :
        value R.places other b = value R.places other a + 1 :=
      DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.next a b) seen
    refine ⟨_,_,_,showAt.number _,Word.app showAt.succ (showAt.number _),showAt.natural,?_⟩
    rw [step next.1]
    exact ok.installed.basis.constructor _

theorem Family.steps (ok : Family R i) :
    R.Steps C (LiteralBoundary.sites ++ NumeralSteps.sites) (reading R other) :=
  R.append C (ok.number C) (ok.constructors C)

open ThreeFamilies (Symbol M)
open NaturalEquations (library theory scope)
open NaturalPublication (mode)

theorem issued : NumeralAuthorization.Recognized 0 library := by
  rw [NaturalEquations.same_library]
  intro a s present
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp present)
  exact .inl ⟨rfl,mode .large,rfl⟩

theorem published : Layout 0 scope :=
  ⟨NaturalMembers.layout.1,NaturalMembers.layout.2.1,NaturalMembers.layout.2.2,fun _ => rfl⟩

theorem padded (P : Name → Prop) (other : Nat) :
    Word ThreeFamilies.M other 0 P scope LiteralBoundary.alternate (litE 0) ∧
      ¬ Reads 0 P scope LiteralBoundary.alternate (litE 0) :=
  ⟨.numeric (DigitSubstitution.definite _ _ Arithmetic.even_zero_term.1) (published.digits _),
    LiteralBoundary.outside (by intro i w bad; cases bad) rfl (named 0)⟩

end
end ValueNumbers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
