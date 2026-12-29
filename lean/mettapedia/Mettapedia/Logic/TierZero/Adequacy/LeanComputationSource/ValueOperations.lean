module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BinaryInputs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueNumbers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.GuardedCalls
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalBits
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Equations licensing arithmetic operations in an open context

The head and function are matched before any numeral arguments are
supplied. An arithmetic method is specified by its open equations
and the methods it actually calls. Each resulting application is a
theorem in the reference theory.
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

open IterationReading (Shape)
open NumericEquations (Addition Iteration Prior Evaluation Comparison)
open Spec.NatLitArith (succE)

def seed : Shape → Expr
  | .mul => zeroE
  | .pow => succE zeroE
  | _ => .bvar 0

def advance (q : Shape) (f g : Expr) : Expr :=
  match q with
  | .sub => .app g.lift.lift (current f)
  | .mul | .pow => apply₂ g.lift.lift (current f) (.bvar 1)
  | .left => apply₂ f.lift.lift (apply₂ g.lift.lift (twice zeroE) (.bvar 1)) (.bvar 0)
  | .right => apply₂ g.lift.lift (current f) (twice zeroE)

inductive Algorithm (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) :
    Operation → Expr → Prop where
  | add {f} : Addition t U s Γ f → Algorithm t U s Γ .add f
  | sub {f g} : Iteration t U s Γ f (seed .sub) (advance .sub f g) → Prior t U s Γ g → Algorithm t U s Γ .sub f
  | mul {f g} : Iteration t U s Γ f (seed .mul) (advance .mul f g) → Algorithm t U s Γ .add g → Algorithm t U s Γ .mul f
  | pow {f g} : Iteration t U s Γ f (seed .pow) (advance .pow f g) → Algorithm t U s Γ .mul g → Algorithm t U s Γ .pow f
  | left {f g} : Iteration t U s Γ f (seed .left) (advance .left f g) → Algorithm t U s Γ .mul g → Algorithm t U s Γ .shiftLeft f
  | right {f g} : Iteration t U s Γ f (seed .right) (advance .right f g) → Algorithm t U s Γ .div g → Algorithm t U s Γ .shiftRight f
  | division {f g e u R yes no P Q} :
      ConditionalNumbers.Repetition t U s Γ .count f g e u R yes no P Q → Algorithm t U s Γ .div f
  | remainder {f g e u R yes no P Q} :
      ConditionalNumbers.Repetition t U s Γ .rest f g e u R yes no P Q → Algorithm t U s Γ .mod f
  | shortcut {f g e R yes no} :
      ConditionalNumbers.Shortcut t U s Γ f g e R yes no → Algorithm t U s Γ .mod f
  | euclid {f g Q e R yes no W r} :
      ConditionalRounds.Entry t U s Γ f g Q e R yes no W →
      ConditionalRounds.Euclid t U s Γ g Q r → Algorithm t U s Γ .gcd f
  | bits {f g Q e₀ R₀ yes₀ no₀ W R yes no op c a b d e l r E H u} :
      ConditionalRounds.Entry t U s Γ f g Q e₀ R₀ yes₀ no₀ W →
      ConditionalRounds.Table t U s Γ R yes no op c a b d →
      ConditionalRounds.Split t U s Γ R yes no e l r E H →
      ConditionalRounds.Halves t U s Γ g Q op c yes no u E H →
      Algorithm t U s Γ (.digitwise a b d) f
  | loop {o f} : NumericLoops.Law t U s Γ o f → Algorithm t U s Γ o f

variable {N : Type} {U other : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {t : Theory} {f : Expr} {o : Operation}

theorem Algorithm.function (law : Algorithm t U s Γ o f) (ok : NumericImport.Installed t) :
    Evaluation t U s Γ f o.apply := by
  induction law with
  | add a => exact NumericEquations.addition ok.basis a
  | sub a g => exact NumericEquations.subtraction ok.basis a g
  | mul a _ ih => exact NumericEquations.multiplication ok.basis a ih
  | pow a _ ih => exact NumericEquations.power ok.basis a ih
  | left a _ ih => exact NumericEquations.shiftLeft ok.basis a ih
  | right a _ ih => exact NumericEquations.shiftRight ok.basis a ih
  | division a | remainder a => exact ConditionalNumbers.reduction ok.basis a
  | shortcut a => exact ConditionalNumbers.remainder ok.basis a
  | euclid entry law => exact ConditionalRounds.gcd ok.basis entry law
  | bits entry cells split law => exact ConditionalRounds.bitwise ok.basis entry cells split law
  | loop a => exact .of_function (NumericLoops.typed ok a)

theorem Algorithm.addition (law : Algorithm t U s Γ .add f) : Addition t U s Γ f := by
  cases law with
  | add a => exact a
  | loop a => cases a

def Logarithm (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (f : Expr) :=
  ∃ g e u R yes no, ConditionalNumbers.Halvings t U s Γ f g e u R yes no

variable {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {R : Book N U} {op : T (Names N) Ω operation} {h : T (Names N) Ω head} {i : N}
    {r : Relation} {b yes no fn : TermAt N Ω}

def Decision (R : Book N U) (other : Nat) (env : Scope (Names N) Ω) (Γ : List LocalDecl)
    (r : Relation) (b yes no : TermAt N Ω) (f : Expr) :=
  ∃ B x y, Word R.places other U R.names env b B ∧ Word R.places other U R.names env yes x ∧
    Word R.places other U R.names env no y ∧ Comparison R.theory U R.safety Γ f B x (r.atZero x y) y

inductive Contract (R : Book N U) (other : Nat) (env : Scope (Names N) Ω) (Γ : List LocalDecl) :
    T (Names N) Ω operation → Expr → Prop where
  | binary {o : Operation} {f : Expr} :
      Algorithm R.theory U R.safety Γ o f → Contract R other env Γ o.term f
  | prior {f : Expr} :
      Prior R.theory U R.safety Γ f → Contract R other env Γ (predAt noSorts) f
  | log {f : Expr} :
      Logarithm R.theory U R.safety Γ f → Contract R other env Γ (logOp noSorts) f
  | comparison {r : Relation} {b yes no : TermAt N Ω} {f : Expr} :
      Decision R other env Γ r b yes no f → Contract R other env Γ (test r b yes no) f

theorem known (o : Operation) : BinaryInputs.Recognized (o.term : T (Names N) Ω operation) := by
  cases o <;> rfl

theorem Contract.of_binary (law : Contract R other env Γ op f) (kind : BinaryInputs.Recognized op) :
    ∃ o : Operation, op = o.term ∧ Algorithm R.theory U R.safety Γ o f := by
  cases law with
  | binary alg => exact ⟨_,rfl,alg⟩
  | prior => exact (BinaryInputs.no_predecessor kind).elim
  | log => exact (BinaryInputs.no_logarithm kind).elim
  | comparison => exact (BinaryInputs.no_decision _ _ _ _ kind).elim

theorem Contract.algorithm (law : Contract R other env Γ o.term f) :
    Algorithm R.theory U R.safety Γ o f := by
  obtain ⟨_,eq,alg⟩ := law.of_binary (known _)
  obtain rfl := BinaryInputs.injective eq
  exact alg

theorem Contract.predecessor (law : Contract R other env Γ op f) (eq : op = predAt noSorts) :
    Prior R.theory U R.safety Γ f := by
  cases law with
  | binary => exact (BinaryInputs.no_predecessor (eq ▸ known _)).elim
  | prior given => exact given
  | log => cases eq
  | @comparison r => cases r <;> cases eq

theorem Contract.logarithm (law : Contract R other env Γ op f) (eq : op = logOp noSorts) :
    Logarithm R.theory U R.safety Γ f := by
  cases law with
  | binary => exact (BinaryInputs.no_logarithm (eq ▸ known _)).elim
  | log given => exact given
  | prior => cases eq
  | @comparison r => cases r <;> cases eq

theorem tests_injective {q : Relation} {a x y : TermAt N Ω} (eq : test q a x y = test r b yes no) :
    q = r ∧ a = b ∧ x = yes ∧ y = no := by
  cases q <;> cases r <;> cases eq <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Contract.decision (law : Contract R other env Γ op f) (eq : op = test r b yes no) :
    Decision R other env Γ r b yes no f := by
  cases law with
  | binary => exact (BinaryInputs.no_decision r b yes no (eq ▸ known _)).elim
  | prior | log => cases r <;> cases eq
  | comparison given =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := tests_injective eq
    exact given

/-- The arithmetic clauses supply an operation with its defining
equations. Its arguments and result are determined later. -/
def Licensed (R : Book N U) (other : Nat) (i : N) (hs : Facts Judged (Names N) Ω)
    (h : T (Names N) Ω head) (op : T (Names N) Ω operation) (fn : TermAt N Ω) :=
  ∀ ⦃env : Scope (Names N) Ω⦄ ⦃Γ⦄,
    Route R.places other U R.names R.root env hs Γ → R.Context env hs Γ (reading R other) →
    h = named i ∧ ∃ f, Word R.places other U R.names env fn f ∧ Contract R other env Γ op f

def Directory (R : Book N U) (other : Nat) (i : N) :=
  ∀ ⦃Ω⦄ ⦃hs : Facts Judged (Names N) Ω⦄ ⦃h op fn⦄,
    From (Issued R.old) ⟨Ω,hs,computesAt noSorts h op fn⟩ → Licensed R other i hs h op fn

/-- This second induction hypothesis belongs to the premises of a
particular inference. It can be recovered by simultaneous induction
instead of requesting a separate directory. -/
def Methods (R : Book N U) (other : Nat) (i : N) (q : Query Judged (Names N)) :=
  ∀ h op fn, q.conclusion = computesAt noSorts h op fn → Licensed R other i q.hypotheses h op fn

abbrev Evidence (R : Book N U) (other : Nat) (i : N) (q : Query Judged (Names N)) :=
  R.Strong (reading R other) q ∧ Methods R other i q

theorem resolve (path : Route R.places other U R.names R.root env hs Γ)
    (ctx : R.Context env hs Γ (reading R other))
    (seen : Evidence R other i ⟨Ω,hs,computesAt noSorts h op fn⟩) :
    h = named i ∧ ∃ f, Word R.places other U R.names env fn f ∧ Contract R other env Γ op f :=
  seen.2 _ _ _ rfl path ctx

theorem keep {a b w : TermAt N Ω}
    (proof : From (Issued R.old) ⟨Ω,hs,convert a b w⟩)
    (read : ReadbackTerms.Valid R.places U R.names R.theory R.safety R.rule R.root hs a b w
      (reading R other)) : Evidence R other i ⟨Ω,hs,convert a b w⟩ :=
  ⟨R.keep proof read,by intro h op fn eq; cases eq⟩

def Steps (R : Book N U) (other : Nat) (i : N) (C : GuardedPremises.Interpretation (Names N))
    (sites : List Nat) :=
  ∀ r ∈ part (found logicText) sites, r.Holds (Names N) C (Evidence R other i)

variable {C : GuardedPremises.Interpretation (Names N)} {sites : List Nat}

theorem Steps.append {left right : List Nat} (first : Steps R other i C left)
    (second : Steps R other i C right) : Steps R other i C (left ++ right) := by
  unfold Steps part
  rw [List.filterMap_append,List.forall_mem_append]
  exact ⟨first,second⟩

theorem Directory.supply (directory : Directory R other i) {q : Query Judged (Names N)}
    (seen : R.Strong (reading R other) q) : Evidence R other i q := by
  refine ⟨seen,?_⟩
  intro h op fn eq
  apply directory
  rw [← eq]
  exact seen.1

theorem Directory.discharge (directory : Directory R other i) (steps : Steps R other i C sites) :
    R.Steps C sites (reading R other) := by
  intro r mem Γ σ θ hs ps
  refine (steps r mem Γ σ θ hs ?_).1
  intro p h
  obtain ⟨q,rfl⟩ := claims_of_fitting (fitting_found fits_logic r (mem_of_part mem)) p h
  exact (requires_claim C σ θ _ hs q).mpr (directory.supply ((requires_claim C σ θ _ hs q).mp (ps _ h)))

variable (path : Route R.places other U R.names R.root env hs Γ) (ctx : R.Context env hs Γ (reading R other))
include path ctx

theorem methodAt (o : Operation)
    (seen : Evidence R other i ⟨Ω,hs,computesAt noSorts h o.term fn⟩) :
    ∃ f, Word R.places other U R.names env fn f ∧ Algorithm R.theory U R.safety Γ o f := by
  obtain ⟨_,_,word,law⟩ := resolve path ctx seen
  exact ⟨_,word,law.algorithm⟩

theorem addition (seen : Evidence R other i ⟨Ω,hs,computesAt noSorts h (AdditionReading.addAt noSorts) fn⟩) :
    ∃ f, Word R.places other U R.names env fn f ∧ Addition R.theory U R.safety Γ f := by
  obtain ⟨_,word,alg⟩ := methodAt path ctx .add seen
  exact ⟨_,word,alg.addition⟩

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
