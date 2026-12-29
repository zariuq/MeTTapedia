module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ValueTranslation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Simultaneous induction for conversions and arithmetic methods

A function is recognized by comparisons in fresh contexts. Those
comparisons may use arithmetic methods themselves. Reading both
judgments in one induction makes the interpretation of a method
available precisely when it occurs as an earlier premise.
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

open Mettapedia.GSLT.LanguageDef
open UnseenValues (operationOf secondOf)

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}
    {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}

def ordinarySites := CoreReadback.localRules ++ CoreReadback.constants ++ CoreReadback.equations ++
  CoreReadback.records ++ CoreReadback.quotient ++
  (LiteralBoundary.sites ++ NumeralSteps.sites) ++ CoreReadback.strings

def methodSites := PredecessorReading.sites ++ AdditionReading.sites ++ IterationReading.sites ++
  RelationReading.sites

def loopSites : List Nat := evaluated%
  (["Division","Remainder","RemainderFirst","Euclid","Halves","Halvings"].map names.idxOf)

def loopHeads : List Nat := evaluated%
  (["Div","Mod","Gcd","Digitwise","Log"].map operationNames.idxOf)

theorem comparisons : Focus.Covers (judgment% "eq") (ordinarySites ++ operationSites) [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

theorem introductions : Focus.Covers (judgment% "computes") methodSites loopSites
    (ReadbackOwnerGuards.asks loopHeads) where
  all := by kernel_reflexivity
  other := by
    have result : (List.range loopSites.length).all
        (Focus.testAt (ReadbackOwnerGuards.asks loopHeads) loopSites) = true := by kernel_reflexivity
    exact fun i h => List.all_eq_true.mp result i (List.mem_range.mpr h)

/-- The six loop introductions are disjoint from the nine introductions
whose open equations have no hypothetical comparison premises. -/
def Loops (R : Book N U) (other : Nat) (i : N) :=
  ∀ ⦃Ω⦄ ⦃hs : Facts Judged (Names N) Ω⦄ ⦃h op fn⦄,
    (∃ n ∈ loopHeads, operationOf (shapeOf LogicRange.numbers op) = some n) →
    From (Issued R.old) ⟨Ω,hs,computesAt noSorts h op fn⟩ → Licensed R other i hs h op fn

theorem Directory.loops (all : Directory R other i) : Loops R other i :=
  fun ⦃_ _ _ _ _⦄ _ seen => all seen

theorem Loops.license (loops : Loops R other i) {q : Query Judged (Names N)}
    (seen : From (Issued R.old) q) {t : SchemeTree} (sig : ReadbackOwnerGuards.asks loopHeads t = true)
    (ss : List SortCode) (vs : List Tree)
    (eq : shape LogicRange.numbers (plain q.conclusion) = instanceOf ss vs 0 t) :
    Methods R other i q := by
  intro h op fn line
  apply loops
  · have hits := ReadbackOwnerGuards.visible sig ss vs
    rw [← eq,line] at hits
    exact hits
  · rw [← line]
    exact seen

theorem unrelated (q : Query Judged (Names N))
    (different : q.conclusion.head.index ≠ .inl (judgment% "computes")) : Methods R other i q := by
  intro h op fn eq
  exact (different (by rw [eq]; rfl)).elim

theorem given {j : J (Names N) Ω} (mem : j ∈ hs) : Methods R other i ⟨Ω,hs,j⟩ := by
  intro h op fn eq env Γ path ctx
  cases ctx.locals _ mem <;> cases eq

variable (C : GuardedPremises.Interpretation (Names N))
    (regular : R.Steps C ordinarySites (reading R other))
    (uses : Steps R other i C operationSites) (functions : Steps R other i C methodSites)
    (loops : Loops R other i)
include regular uses functions loops

theorem closed : (pageOf logicText).Closed (Names N) (Evidence R other i) := by
  have old := (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
    (((pageOf logicText).closed_logic (Names N) C _).mpr R.closed)
  refine ((pageOf logicText).closed_logic _ C _).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) _).mpr
      ⟨fun mem => ⟨⟨old.hypothesis mem,R.under_assumptions mem⟩,given mem⟩,?_⟩)
  intro s Γ _ σ θ facts ps
  have source := old.rule s Γ trivial σ θ facts (fun a mem => by
    obtain ⟨q,rfl⟩ := ofClaims_of_fits fits_logic s a mem
    exact (ps _ mem).1.1)
  by_cases target : ((pageOf logicText).conclusion s).head.index = .inl (judgment% "eq")
  · rcases comparisons.cases s target with chosen | impossible
    · unfold part at chosen
      rw [List.filterMap_append,List.mem_append] at chosen
      rcases chosen with ordinary | call
      · refine ⟨regular _ ordinary Γ σ θ facts ?_,unrelated _ ?_⟩
        · intro a mem
          obtain ⟨q,rfl⟩ := ofClaims_of_fits fits_logic s a mem
          exact (ps _ mem).1
        · change ((pageOf logicText).conclusion s).head.index ≠ _
          rw [target]
          nofun
      · exact uses _ call Γ σ θ facts ps
    · cases impossible
  by_cases method : ((pageOf logicText).conclusion s).head.index = .inl (judgment% "computes")
  · rcases introductions.cases s method with chosen | loop
    · exact functions _ chosen Γ σ θ facts ps
    · obtain ⟨ss,vs,shape⟩ := Focus.instance_shape (B := Names N) (Ω := Γ) s σ θ
      exact ⟨⟨source,R.elsewhere _ target⟩,loops.license source loop ss vs shape⟩
  · exact ⟨⟨source,R.elsewhere _ target⟩,unrelated _ method⟩

theorem derive {q : Query Judged (Names N)} (seen : From (Issued R.old) q) : Evidence R other i q := by
  refine seen _ (closed C regular uses functions loops) ?_
  intro ps goal law all
  refine ⟨⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1.1),
    R.elsewhere goal ?_⟩,unrelated _ ?_⟩
  all_goals
    rcases law with test | line
    · cases test; nofun
    · cases line with
      | line _ hit => obtain ⟨_,_,rfl⟩ := hit; nofun

theorem directory : Directory R other i := by
  intro Ω hs h op fn seen
  exact (derive C regular uses functions loops seen).2 _ _ _ rfl

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
