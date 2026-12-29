module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticUse
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackDependencies
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ResidueReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DecisionReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Which operations can return a number from two numeral arguments?

The first argument of gives is introduced by an explicit binary
operation even when the remaining digits are open. Some bitwise
clauses leave unused truth-table entries free. The first-argument
test deliberately leaves those entries unexamined.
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

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open Arithmetic (operation digits Operation givesJudgment)
open UnseenValues (firstOf)
open RelationReading (Relation test)

namespace BinaryInputs

noncomputable section

variable {N : Type} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {old : Library N} {op : T (Names N) Ω operation} {a b d : T (Names N) Ω digits}

def sites : List Nat := evaluated%
  (["GivesSum","GivesDifference","GivesNothing","GivesProduct","GivesPower",
    "GivesQuotient","GivesRemainder","GivesShiftedZero","GivesShifted","GivesBehind",
    "GivesDivisor","GivesSmaller","GivesSecond","GivesNoSecond","GivesFirst","GivesNoFirst",
    "GivesEvenEven","GivesEvenOdd","GivesOddEven","GivesOddOdd"].map names.idxOf)

def heads : List Nat := evaluated%
  (["Add","Sub","Mul","Pow","Div","Mod","ShiftLeft","ShiftRight","Gcd","Digitwise"].map operationNames.idxOf)

def binary : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ (.node (.inl (.operation i _)) _) _) => heads.contains i
  | _ => false

theorem cover : Focus.Covers (judgment% "gives") [] sites binary where
  all := by kernel_reflexivity
  other := by
    have result : (List.range sites.length).all (Focus.testAt binary sites) = true := by kernel_reflexivity
    exact fun i h => List.all_eq_true.mp result i (List.mem_range.mpr h)

def Recognized (op : T (Names N) Ω operation) :=
  (operationOf (shapeOf LogicRange.numbers op)).any heads.contains = true

def Good (q : Query Judged (Names N)) :=
  Locals q.hypotheses → q.conclusion.head.index = .inl (judgment% "gives") →
  ((firstOf (shape LogicRange.numbers (plain q.conclusion))).bind operationOf).any heads.contains = true

theorem visible {t : SchemeTree} (sig : binary t = true)
    (ss : List SortCode) (vs : List Tree) :
    ((firstOf (instanceOf ss vs 0 t)).bind operationOf).any heads.contains = true := by
  match t,sig with
  | .node (.inl (.judgment i js)) (.cons b (.node (.inl (.operation k ls)) fs) rest),sig => exact sig

theorem recognized (locals : Locals hs) (seen : From (Issued old) ⟨Ω,hs,givesJudgment op a b d⟩) :
    Recognized op := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have clear : ∀ q : Query Judged (Names N),
      q.conclusion.head.index ≠ .inl (judgment% "gives") → Good q :=
    fun _ outside _ idx => (outside idx).elim
  have supported := cover.closed (D := From (Issued old)) (E := Good) C
    (pageOf logicText).derivesBy_closed (by
      intro Γ facts j mem localFacts eq
      cases localFacts j mem <;> cases eq) clear (by
      intro t ok ss vs q shapeEq _ _
      rw [shapeEq]
      exact visible ok _ _) (by simp [part])
  refine (seen _ supported ?_).2 locals rfl
  intro ps goal law all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),clear goal ?_⟩
  rcases law with test | line
  · cases test; nofun
  · cases line with
    | line _ hit => obtain ⟨_,_,rfl⟩ := hit; nofun

theorem read (o : Operation) :
    Arithmetic.operationOf (shapeOf LogicRange.numbers (o.term : T (Names N) Ω operation)) = some o := by
  cases o <;> try rfl
  case digitwise i j k => cases i <;> cases j <;> cases k <;> rfl

theorem injective {x y : Operation} (eq : (x.term : T (Names N) Ω operation) = y.term) : x = y := by
  have hit := read (N := N) (Ω := Ω) x
  rw [eq,read] at hit
  exact Option.some.inj hit.symm

theorem no_predecessor : ¬ Recognized (PredecessorReading.predAt noSorts : T (Names N) Ω operation) := by
  change ¬ (some (operationNames.idxOf "Pred")).any heads.contains = true
  decide +kernel

theorem no_logarithm : ¬ Recognized (ResidueReading.logOp noSorts : T (Names N) Ω operation) := by
  change ¬ (some (operationNames.idxOf "Log")).any heads.contains = true
  decide +kernel

theorem no_decision (r : Relation) (R yes no : TermAt N Ω) :
    ¬ Recognized (test r R yes no) := by
  cases r
  · change ¬ (some (operationNames.idxOf "Equal")).any heads.contains = true
    decide +kernel
  · change ¬ (some (operationNames.idxOf "AtMost")).any heads.contains = true
    decide +kernel

end
end BinaryInputs
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
