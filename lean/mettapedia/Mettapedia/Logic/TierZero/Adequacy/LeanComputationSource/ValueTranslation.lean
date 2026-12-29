module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TranslationReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueAddition
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueComputation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueDecisions
public import Mettapedia.Languages.Lean.Spec.IteratedAddition
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading the iterated translation in the revised theory

The reference induction works for both editions, an arbitrary local
telescope, and any function satisfying the two open equations. The
source clause supplies the typed function and both equations. The
digit evidence identifies the offset after doubling and the sum.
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

open Arithmetic (Operation operation)
open Spec.Revision (Theory Derives)
open Spec.Revision.LiteralFunctions
open Spec.Revision.IterationPermission (Halving)
open RelationReading (Relation test)
open NumericReading (computesAt)
open ValueNumbers (Family Display Pair value)
open PredecessorReading (predAt)
open ResidueReading (logOp)

namespace ValueOperations

noncomputable section

open Spec.NatLitArith (succE)

variable {N : Type} {U other : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {t : Theory} {f x y : Expr}

open Spec.IteratedAddition (offset initial double)
open Spec.NatLitArith (binTy)

/-- The induction hypothesis is used at the original seed and then
at the result of the inner call. -/
theorem translated {g : Expr} {d n m : Nat} (ok : Basis t U s Γ)
    (fn : HasBinary t U s Γ g Spec.natName) (add : NumericEquations.Addition t U s Γ f)
    (base : Revision.Derives t U s (.cdecl natE :: Γ) (apply₂ g.lift zeroE (.bvar 0))
      (apply₂ f.lift (.bvar 0) (litE d)) natE)
    (step : Revision.Derives t U s (.cdecl natE :: .cdecl natE :: Γ)
      (apply₂ g.lift.lift (succE (.bvar 1)) (.bvar 0))
      (apply₂ g.lift.lift (.bvar 1) (current g)) natE)
    (first : Revision.Derives t U s Γ x (litE n) natE)
    (second : Revision.Derives t U s Γ y (litE m) natE) :
    Revision.Derives t U s Γ (apply₂ g x y) (litE (m + offset d n)) natE := by
  refine .trans (congruence fn first second) ?_
  clear first second
  induction n generalizing m with
  | zero =>
    rw [initial]
    have start := base.inst_cdecl ok.closed (ok.numeral m)
    change Revision.Derives _ _ _ _ (apply₂ (g.lift.inst (litE m)) zeroE (litE m))
      (apply₂ (f.lift.inst (litE m)) (litE m) (litE d)) natE at start
    rw [Expr.inst_lift_self,Expr.inst_lift_self] at start
    exact .trans (congruence fn (ok.constructor 0) (ok.numeral m)) (.trans start ((NumericEquations.addition ok add).value m d))
  | succ n ih =>
    rw [double,← Nat.add_assoc]
    have next := ok.two step n m
    change Revision.Derives _ _ _ _ (apply₂ (supply g.lift.lift n m) (succE (litE n)) (litE m))
      (apply₂ (supply g.lift.lift n m) (litE n) (supply (current g) n m)) natE at next
    rw [supply_lifted,supply_call] at next
    exact .trans (congruence fn (ok.constructor (n+1)) (ok.numeral m))
      (.trans next (.trans (congruence fn (ok.numeral n) (ih (m := m))) (ih (m := m + offset d n))))

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {R : Book N U} {h : T (Names N) Ω head} {i : N}
    {j k d m q : T (Names N) Ω digits} {T₁ Z S g a n w : TermAt N Ω}

theorem extend_nat (ok : Family R i) (ctx : R.Context env hs Γ (reading R other))
    (ty : Word R.places other U R.names env T₁ natE) :
    R.Context env.push (inside hs T₁) (.cdecl natE :: Γ) (reading R other) :=
  ⟨ctx.toState.bind ty,.inhabited ctx.entered (ok.installed.basis.numeral 0),ctx.guards.inside ctx.locals _ _⟩

theorem at_number (ctx : R.Context env hs Γ (reading R other))
    (display : Display R other env h T₁ Z S)
    (arg : Pair R other env Γ n (numeralAt noSorts h j) T₁) :
    ∃ x, Word R.places other U R.names env n x ∧
      Revision.Derives R.theory U R.safety Γ x (litE (ValueNumbers.value R.places other j)) natE := by
  obtain ⟨x,v,B,left,right,ty,d⟩ := arg
  obtain rfl := Word.unique right (display.number j) ctx.distinct
  obtain rfl := Word.unique ty display.natural ctx.distinct
  exact ⟨_,left,d⟩

theorem at_binary (ctx : R.Context env hs Γ (reading R other))
    (ty : Word R.places other U R.names env T₁ natE)
    (arg : Pair R other env Γ g g (TranslationReading.signature T₁)) :
    ∃ y, Word R.places other U R.names env g y ∧
      HasBinary R.theory U R.safety Γ y Spec.natName := by
  obtain ⟨y,B,word,domain,d⟩ := ReadbackTerms.diagonal ctx.toState arg
  have expected : Word R.places other U R.names env (TranslationReading.signature T₁) (binTy natE) :=
    .product ty (.product ty.lift ty.lift.lift)
  obtain rfl := Word.unique domain expected ctx.distinct
  exact ⟨_,word,d⟩

variable (ok : Family R i)
include ok

theorem evaluate_translation (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other)) (display : Display R other env h T₁ Z S)
    (method : Evidence R other i ⟨Ω,hs,computesAt noSorts h (AdditionReading.addAt noSorts) a⟩)
    (typed : Pair R other env Γ g g (TranslationReading.signature T₁))
    (first : Pair R other env Γ n (numeralAt noSorts h j) T₁)
    (second : Pair R other env Γ w (numeralAt noSorts h k) T₁)
    (base : R.Strong (reading R other) ⟨expr::Ω,inside hs T₁,TranslationReading.base h g a T₁ Z d⟩)
    (step : R.Strong (reading R other) ⟨expr::expr::Ω,inside (inside hs T₁) (under T₁),
       TranslationReading.step g T₁ S⟩)
    (shift : From (Issued R.old) ⟨Ω,hs,(Statement.gives .shiftLeft d j q).judgment⟩)
    (sum : From (Issued R.old) ⟨Ω,hs,(Statement.sum k q m).judgment⟩) :
    Pair R other env Γ (appAt noSorts (appAt noSorts g n) w) (numeralAt noSorts h m) T₁ := by
  obtain ⟨f,add,law⟩ := addition path ctx method
  obtain ⟨G,callable,fn⟩ := at_binary ctx display.natural typed
  obtain ⟨x,left,dx⟩ := at_number ctx display first
  obtain ⟨y,right,dy⟩ := at_number ctx display second
  have p := path.next display.natural
  have p' := p.next display.natural.lift
  have one := extend_nat ok ctx display.natural
  have two := extend_nat ok one display.natural.lift
  have fresh : Word R.places other U R.names env.push (.var .zero) (.bvar 0) := .slot rfl
  have outer : Word R.places other U R.names env.push.push (.var (.succ .zero)) (.bvar 1) := .slot rfl
  have inner : Word R.places other U R.names env.push.push (.var .zero) (.bvar 0) := .slot rfl
  have start := ReadbackTerms.interpret one.toState (R.use base p one)
    (Word.app (Word.app callable.lift display.zero.lift) fresh)
    (Word.app (Word.app add.lift fresh) (display.number d).lift) display.natural.lift
  have recur := ReadbackTerms.interpret two.toState (R.use step p' two)
    (Word.app (Word.app callable.lift.lift (Word.app display.succ.lift.lift outer)) inner)
    (Word.app (Word.app callable.lift.lift outer) (Word.app (Word.app callable.lift.lift outer) inner))
    display.natural.lift.lift
  have shifted : ValueNumbers.value R.places other q =
      offset (ValueNumbers.value R.places other d) (ValueNumbers.value R.places other j) :=
    DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.gives .shiftLeft d j q) shift
  have added : ValueNumbers.value R.places other m =
      ValueNumbers.value R.places other k + ValueNumbers.value R.places other q :=
    DigitInterpretation.arithmetic R.places ctx.locals (fun _ => other) (.sum k q m) sum
  refine ⟨_,_,_,Word.app (Word.app callable left) right,display.number m,display.natural,?_⟩
  rw [added,shifted]
  exact translated ok.installed.basis fn law start recur dx dy

variable (C : GuardedPremises.Interpretation (Names N))

theorem translation : Steps R other i C TranslationReading.sites := by
  have holds := LocalBinding.included TranslationReading.read (by kernel_reflexivity) R.closed C
    TranslationReading.clause List.mem_cons_self
  unfold Steps
  rw [Introductions.selected TranslationReading.read (by kernel_reflexivity) C]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]
  intro Ω σ θ hs
  refine (TranslationReading.use hs σ θ).mpr fun ⟨family,method,fn,n,x,base,step,shift,sum⟩ =>
    keep ((TranslationReading.use hs σ θ).mp (holds _ _ _ hs)
      ⟨family.1.1,method.1.1,fn.1.1,n.1.1,x.1.1,base.1.1,step.1.1,shift.1.1,sum.1.1⟩) ?_
  intro env Γ path ctx
  exact evaluate_translation ok path ctx (ok.resolve path ctx.locals family.1.1) method
    (R.use fn.1 path ctx) (R.use n.1 path ctx) (R.use x.1 path ctx) base.1 step.1 shift.1.1 sum.1.1

def operationSites := ArithmeticUse.predecessors ++ NumericReading.sites ++ ResidueReading.sites ++
  DecisionReading.sites ++ ArithmeticUse.additions ++ TranslationReading.sites

theorem operationSteps : Steps R other i C operationSites :=
  (((((predecessors ok C).append (compute ok C)).append (nested ok C)).append (decisions ok C)).append
    (additions ok C)).append (translation ok C)

theorem arithmetic (directory : Directory R other i) :
    R.Steps C CoreReadback.arithmetic (reading R other) :=
  R.append C (ok.steps C) (directory.discharge (operationSteps ok C))

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
