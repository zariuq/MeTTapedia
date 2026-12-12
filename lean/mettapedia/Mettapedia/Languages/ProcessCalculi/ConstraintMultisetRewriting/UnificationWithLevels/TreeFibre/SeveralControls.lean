module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.SeveralGroups
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.TrueMeetControls

public import Mettapedia.Tools.KernelReflexivity
import all Mettapedia.TypeTheory.UniverseLevel.Syntax
import all Mettapedia.TypeTheory.UniverseLevel.Order
import all Mettapedia.TypeTheory.UniverseLevel.Offsets
import all Mettapedia.TypeTheory.UniverseLevel.Algebra.Core
import all Mettapedia.TypeTheory.UniverseLevel.Algebra
import all Mettapedia.TypeTheory.ScopedIdentity
import all Mettapedia.TypeTheory.JudgmentalEquality
import all Mettapedia.TypeTheory.JudgmentalComputation
import all Mettapedia.TypeTheory.JudgmentDerivation
import all Mettapedia.TypeTheory.IndexedPolynomial
import all Mettapedia.TypeTheory.IdentityRouteCapabilities
import all Mettapedia.TypeTheory.IdentityEliminationCapabilities
import all Mettapedia.TypeTheory.DependencyExtensionalityOrthogonality
import all Mettapedia.TypeTheory.ContextualTypeOperations
import all Mettapedia.TypeTheory.ContextualSumComparison
import all Mettapedia.TypeTheory.ContextualProductComparison
import all Mettapedia.TypeTheory.ContextualIdentityTypes
import all Mettapedia.TypeTheory.ContextualIdentitySubstitution
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Syntax
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Substitution
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Renaming
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Regular.Typing
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Regular.NormalizationBoundary
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Regular.DefEq
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Reduction
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Permissive.Typing
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Parallel
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.DefEq
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Context
import all Mettapedia.TypeTheory.Calculi.TwoSortPiSigmaId.Confluence
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypingGeneration
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedSubstitution
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Structural
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Renaming
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Realizers
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Kripke
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.StrongNormalization.Candidates
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Weakening
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WeakHeadNormalization
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WeakHead
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Views
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Validity
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Uniqueness
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.TypedReduction
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.TypeInclusion
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Transitivity
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Synthesis
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Spines
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Rules
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Reduction
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Recursor
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.RecursiveDefinitions
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.RecursionComputation
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Preservation
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.PatternTelescopes
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.PartialApplications
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Pairs
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.NeutralSubstitution
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Neutral
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Irrelevance
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.IotaComputation
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Injectivity
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.InductiveSemantics
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.InductivePacks
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.InductiveDeclarations
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.InductiveConsequences
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Identity
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Generic
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Fundamental
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Functions
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Formation
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Facts
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableReduction
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableConversion
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableChecking
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Escape
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Eliminator
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Definitions
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DefinitionConsequences
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Definition
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.Repr
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

@[expose] public section

/-!
# Controls for several parameters, in the tree's tower

The solver of meet groups with several parameters at the tower's facts (`meetTowerSolverK`); membership, readings
and runs evaluated by the kernel.

* **Two parameters, raised** (`binFit_inside`, `binFit_unread`, `binFit_committed`, `binFit_principal`): over
  `X : U0 → U0 → U1` and `Y : U1 → U1 → U0`, `λ x y. X x y ≐ λ x y. Y x y`. `Y` fits `X`; the unary reader does
  not read the equation; the solver raises `X := λ x y. Y x y` and commits.
* **Two parameters, the true meet** (`binMeet_*`): `X : U0 → U0 → U2`, `Y : U1 → U1 → U3`. Neither fits; they meet at
  `U1 → U1 → U2`; the solver lowers `Y` and raises `X`, and commits.
* **Mixed domains** (`binMixed_*`): `X : U0 → U1 → U2`, `Y : U1 → U1 → U3`, at `Π (x : U0) (y : U1). U3`.
* **One parameter is the special case** (`meet_insideK`, `meet_committedK`): the unary store of the true meet is in
  the fragment and decided by the same solver.
* **Just outside: the crossing** (`cross_not_meet_insideK`, `cross_meet_stuckK`, `cross_postponed_by_meetK`): the
  cross store fails only the crossing, has no principal answer (`crossing_needed`), lies outside, the solver is
  stuck, and every run stops postponed.
* **Just outside: domains not pointwise comparable** (`twist_*`): `X : U0 → U1 → U1`, `Y : U1 → U0 → U1`. The store is
  solvable, lies outside, and the solver is stuck on it; whether it has a principal answer is not decided here.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels

namespace TreeFibre

namespace Controls

open CategoryTheory Interface
open Mettapedia.TypeTheory
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation TypedEquality TypedEquality.Normalization TypedContextual
open ContextualDependentEta ContextualDependentUpdate ContextualDependentWorklist
open ContextualDependentPatternFiring.Controls ContextualDependentSweep.Witnesses

/-- The solver of meet groups with several parameters at the tower's facts. -/
def meetTowerSolverK : ContextualDependentWorklist.Solver setting.levels :=
  meetGroupSolverK (S := setting) TowerModel.facts TowerModel.roots TowerModel.heads TowerModel.algebra
    ContextualDependentPiSpine.Controls.rigid TowerModel.complete

/-- `Π (x : a) (y : b). c`. -/
abbrev bin {n : Nat} (a b c : Tower.Head) : Tm Tower.Head n := .pi (.head a) (.pi (.head b) (.head c))

/-- `λ x y. Z x y`, for the unknown `Z` at index `i` under the two binders. -/
abbrev etaBin {n : Nat} (i : Fin (n + 2)) : Tm Tower.Head n := .lam (.lam (.app (.app (.var i) (.var 1)) (.var 0)))

/-! ## Two parameters, raised -/

def binFitX : TypeOver (empty setting.R) := formIn (empty setting.R) (bin U0 U0 U1) (by kernel_reflexivity)
abbrev ctxBinFit1 := extend (empty setting.R) binFitX
def binFitY : TypeOver ctxBinFit1 := formIn ctxBinFit1 (bin U1 U1 U0) (by kernel_reflexivity)
/-- `X : U0 → U0 → U1, Y : U1 → U1 → U0`. -/
abbrev ctxBinFit := extend ctxBinFit1 binFitY
def binFitType : TypeOver ctxBinFit := formIn ctxBinFit (bin U0 U0 U1) (by kernel_reflexivity)

/-- `λ x y. X x y ≐ λ x y. Y x y` at `Π (x y : U0). U1`. -/
def binFitEquation : Equation (TotalTerm ctxBinFit) :=
  (termIn ctxBinFit binFitType (etaBin 3) (by kernel_reflexivity),
    termIn ctxBinFit binFitType (etaBin 2) (by kernel_reflexivity))

def binFitStore : EquationStore (TotalTerm ctxBinFit) := [binFitEquation]

theorem binFit_inside : InMeetFragmentK binFitStore := inMeetFragmentK_of_B (by kernel_reflexivity)

/-- **The unary reader does not read it.** -/
theorem binFit_unread : (readFitData (S := setting) binFitEquation).isNone = true := by kernel_reflexivity

/-- **The solver commits**: `X := λ x y. Y x y`. -/
theorem binFit_committed : (run meetTowerSolverK binFitStore 2).readout = .commit := by kernel_reflexivity

theorem binFit_principal :
    ∃ (Δ : Context setting.R) (answer : Δ ⟶ ctxBinFit), (frames setting.levels).Principal binFitStore answer :=
  principal_of_inMeetFragmentK TowerModel.facts TowerModel.roots TowerModel.heads TowerModel.algebra
    ContextualDependentPiSpine.Controls.rigid TowerModel.complete binFit_inside

/-! ## Two parameters, the true meet -/

def binMeetX : TypeOver (empty setting.R) := formIn (empty setting.R) (bin U0 U0 U2) (by kernel_reflexivity)
abbrev ctxBinMeet1 := extend (empty setting.R) binMeetX
def binMeetY : TypeOver ctxBinMeet1 := formIn ctxBinMeet1 (bin U1 U1 U3) (by kernel_reflexivity)
/-- `X : U0 → U0 → U2, Y : U1 → U1 → U3`. -/
abbrev ctxBinMeet := extend ctxBinMeet1 binMeetY
def binMeetType : TypeOver ctxBinMeet := formIn ctxBinMeet (bin U0 U0 U3) (by kernel_reflexivity)

/-- `λ x y. X x y ≐ λ x y. Y x y` at `Π (x y : U0). U3`. -/
def binMeetEquation : Equation (TotalTerm ctxBinMeet) :=
  (termIn ctxBinMeet binMeetType (etaBin 3) (by kernel_reflexivity),
    termIn ctxBinMeet binMeetType (etaBin 2) (by kernel_reflexivity))

def binMeetStore : EquationStore (TotalTerm ctxBinMeet) := [binMeetEquation]

theorem binMeet_inside : InMeetFragmentK binMeetStore := inMeetFragmentK_of_B (by kernel_reflexivity)

/-- **Neither unknown fits the other**: `Y`'s codomain `U3` does not lie below `X`'s `U2`, and `Y`'s domains `U1`
do not lie below `X`'s `U0`. -/
theorem binMeet_no_fit : ¬ setting.R.cumulative U3 U2 ∧ ¬ setting.R.cumulative U1 U0 := by decide

/-- **The solver commits**: `Y` lowered to `U1 → U1 → U2`, then `X := λ x y. Y x y`. -/
theorem binMeet_committed : (run meetTowerSolverK binMeetStore 2).readout = .commit := by kernel_reflexivity

theorem binMeet_principal :
    ∃ (Δ : Context setting.R) (answer : Δ ⟶ ctxBinMeet), (frames setting.levels).Principal binMeetStore answer :=
  principal_of_inMeetFragmentK TowerModel.facts TowerModel.roots TowerModel.heads TowerModel.algebra
    ContextualDependentPiSpine.Controls.rigid TowerModel.complete binMeet_inside

/-! ## Mixed domains -/

def binMixedX : TypeOver (empty setting.R) := formIn (empty setting.R) (bin U0 U1 U2) (by kernel_reflexivity)
abbrev ctxBinMixed1 := extend (empty setting.R) binMixedX
def binMixedY : TypeOver ctxBinMixed1 := formIn ctxBinMixed1 (bin U1 U1 U3) (by kernel_reflexivity)
/-- `X : U0 → U1 → U2, Y : U1 → U1 → U3`. -/
abbrev ctxBinMixed := extend ctxBinMixed1 binMixedY
def binMixedType : TypeOver ctxBinMixed := formIn ctxBinMixed (bin U0 U1 U3) (by kernel_reflexivity)

/-- `λ x y. X x y ≐ λ x y. Y x y` at `Π (x : U0) (y : U1). U3`. -/
def binMixedStore : EquationStore (TotalTerm ctxBinMixed) :=
  [(termIn ctxBinMixed binMixedType (etaBin 3) (by kernel_reflexivity),
    termIn ctxBinMixed binMixedType (etaBin 2) (by kernel_reflexivity))]

theorem binMixed_inside : InMeetFragmentK binMixedStore := inMeetFragmentK_of_B (by kernel_reflexivity)

/-- **The solver commits**: `Y` lowered to `U1 → U1 → U2`, then `X := λ x y. Y x y`. -/
theorem binMixed_committed : (run meetTowerSolverK binMixedStore 2).readout = .commit := by kernel_reflexivity

theorem binMixed_principal :
    ∃ (Δ : Context setting.R) (answer : Δ ⟶ ctxBinMixed), (frames setting.levels).Principal binMixedStore answer :=
  principal_of_inMeetFragmentK TowerModel.facts TowerModel.roots TowerModel.heads TowerModel.algebra
    ContextualDependentPiSpine.Controls.rigid TowerModel.complete binMixed_inside

/-! ## One parameter is the special case -/

theorem meet_insideK : InMeetFragmentK meetStore := inMeetFragmentK_of_B (by kernel_reflexivity)

theorem meet_committedK : (run meetTowerSolverK meetStore 2).readout = .commit := by kernel_reflexivity

theorem chain_committedK : (run meetTowerSolverK chainStore 3).readout = .commit := by kernel_reflexivity

/-! ## Just outside: the crossing -/

theorem crossAnnotation_code : crossEquation.1.1.code = famCode [U0] U1 := by kernel_reflexivity

/-- **The cross store lies outside the fragment with several parameters.** -/
theorem cross_not_meet_insideK : ¬ InMeetFragmentK crossStore := by
  intro inside
  obtain ⟨group, grouped, comparable⟩ := inside.grouped
  obtain ⟨v⟩ := inside.shapes crossEquation List.mem_cons_self
  have together := grouped crossEquation List.mem_cons_self v
  obtain ⟨hps, _⟩ := famCode_inj (v.annotation_left.symm.trans crossAnnotation_code)
  have sl := v.side_left.symm.trans crossLeft_code
  have sr := v.side_right.symm.trans crossRight_code
  rw [hps] at sl sr
  have hl : v.left = 1 := Tm.var.inj (etaExp_inj _ sl)
  have hr : v.right = 0 := Tm.var.inj (etaExp_inj _ sr)
  have dl : Ctx.lookup ctxCross.raw v.left = famCode [U0] U0 := by rw [hl]; exact crossX_declared
  have dr : Ctx.lookup ctxCross.raw v.right = famCode [U1] U1 := by rw [hr]; exact crossY_declared
  have different : v.left ≠ v.right := by rw [hl, hr]; decide
  have compatible := comparable v.left v.right different together [U0] U0 [U1] U1 dl dr
  exact absurd compatible (by decide)

theorem cross_meet_stuckK : isStuck (run meetTowerSolverK crossStore 1) = true := by kernel_reflexivity

theorem cross_postponed_by_meetK :
    ∃ fuel, ∀ larger, fuel ≤ larger →
      run meetTowerSolverK crossStore larger = run meetTowerSolverK crossStore fuel ∧
      ∃ state, run meetTowerSolverK crossStore larger = .stuck state ∧ state.remaining ≠ [] ∧
        Exact (frames setting.levels) crossStore state.answer state.remaining ∧
        DependentFibre.NoPrincipal setting.levels state.remaining :=
  DependentFibre.cross_run_postponed meetTowerSolverK

/-! ## Just outside: domains not pointwise comparable -/

def twistX : TypeOver (empty setting.R) := formIn (empty setting.R) (bin U0 U1 U1) (by kernel_reflexivity)
abbrev ctxTwist1 := extend (empty setting.R) twistX
def twistY : TypeOver ctxTwist1 := formIn ctxTwist1 (bin U1 U0 U1) (by kernel_reflexivity)
/-- `X : U0 → U1 → U1, Y : U1 → U0 → U1`. -/
abbrev ctxTwist := extend ctxTwist1 twistY
def twistType : TypeOver ctxTwist := formIn ctxTwist (bin U0 U0 U1) (by kernel_reflexivity)

/-- `λ x y. X x y ≐ λ x y. Y x y` at `Π (x y : U0). U1`. -/
def twistEquation : Equation (TotalTerm ctxTwist) :=
  (termIn ctxTwist twistType (etaBin 3) (by kernel_reflexivity),
    termIn ctxTwist twistType (etaBin 2) (by kernel_reflexivity))

def twistStore : EquationStore (TotalTerm ctxTwist) := [twistEquation]

/-- `X := λ x y. x, Y := λ x y. x`. -/
def twistFirst : empty setting.R ⟶ ctxTwist :=
  Elimination.instantiate (empty setting.R) (termIn (empty setting.R) twistX (.lam (.lam (.var 1))) (by kernel_reflexivity)).2 ≫
    Elimination.instantiate ctxTwist1 (termIn ctxTwist1 twistY (.lam (.lam (.var 1))) (by kernel_reflexivity)).2

/-- **It is solvable**, by the first projections. -/
theorem twist_solvable : (frames setting.levels).Solvable twistStore :=
  solvable_by twistFirst twistEquation.1.2 twistEquation.2.2 (by kernel_reflexivity)

theorem twistAnnotation_code : twistEquation.1.1.code = famCode [U0, U0] U1 := by kernel_reflexivity
theorem twistLeft_code : twistEquation.1.2.code = etaExp 2 (.var (1 : Fin ctxTwist.arity)) := by kernel_reflexivity
theorem twistRight_code : twistEquation.2.2.code = etaExp 2 (.var (0 : Fin ctxTwist.arity)) := by kernel_reflexivity
theorem twistX_declared : Ctx.lookup ctxTwist.raw 1 = famCode [U0, U1] U1 := by kernel_reflexivity
theorem twistY_declared : Ctx.lookup ctxTwist.raw 0 = famCode [U1, U0] U1 := by kernel_reflexivity

/-- **It lies outside the fragment**: the domains `U0, U1` and `U1, U0` are not pointwise comparable. -/
theorem twist_not_inside : ¬ InMeetFragmentK twistStore := by
  intro inside
  obtain ⟨group, grouped, comparable⟩ := inside.grouped
  obtain ⟨v⟩ := inside.shapes twistEquation List.mem_cons_self
  have together := grouped twistEquation List.mem_cons_self v
  obtain ⟨hps, _⟩ := famCode_inj (v.annotation_left.symm.trans twistAnnotation_code)
  have sl := v.side_left.symm.trans twistLeft_code
  have sr := v.side_right.symm.trans twistRight_code
  rw [hps] at sl sr
  have hl : v.left = 1 := Tm.var.inj (etaExp_inj _ sl)
  have hr : v.right = 0 := Tm.var.inj (etaExp_inj _ sr)
  have dl : Ctx.lookup ctxTwist.raw v.left = famCode [U0, U1] U1 := by rw [hl]; exact twistX_declared
  have dr : Ctx.lookup ctxTwist.raw v.right = famCode [U1, U0] U1 := by rw [hr]; exact twistY_declared
  have different : v.left ≠ v.right := by rw [hl, hr]; decide
  have compatible := comparable v.left v.right different together [U0, U1] U1 [U1, U0] U1 dl dr
  exact absurd compatible (by decide)

/-- **The solver is stuck on it.** -/
theorem twist_stuck : isStuck (run meetTowerSolverK twistStore 1) = true := by kernel_reflexivity

end Controls

end TreeFibre

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels

end
