module

public import Mettapedia.GSLT.Compilation.Correctness.BehavioralSearch
public import Mettapedia.GSLT.Core.CoveredObservations
public import Mettapedia.GSLT.Core.IndOperational

/-!
# Growth need not preserve bisimilarity or step coverage

Adding a single rewrite rule along a step-preserving operational translation
can split a stage-0 bisimilarity class and break a stage-0 step cover. The
four-state system `G` (`A ~> Z`, `B ~> Z`, `W ~> Z`, extended by `A ~> W`)
shows that:

1. `A` and `B` are strongly bisimilar at stage `0`, yet not bisimilar at stage `1`
   nor in the filtered operational colimit of the growth chain.
2. The stage inclusion is a valid step-preserving `OperationalTranslation`, yet
   neither preserves bisimilarity nor forms a `StepCover` / `CoveredTranslation`,
   and fails the `allNext` pullback equivalence of `CoveredObservations`.
3. By contrast, a quiet extension (`G_quiet`) adding an unreachable state preserves
   bisimilarity, forms a `CoveredTranslation`, and lifts stage-0 bisimilarity and
   step coverage to the operational colimit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.GrowthBehaviorBoundary

open _root_.CategoryTheory
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT EquationPredicate)
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits
open Mettapedia.GSLT.Ultrainfinite (StepCover)

inductive State where
  | a
  | b
  | w
  | z
  deriving DecidableEq

inductive Step0 : State → State → Prop where
  | stepA : Step0 .a .z
  | stepB : Step0 .b .z
  | stepW : Step0 .w .z

inductive Step1 : State → State → Prop where
  | stepA : Step1 .a .z
  | stepB : Step1 .b .z
  | stepW : Step1 .w .z
  | breakA : Step1 .a .w

def stage0 : GSLT.{0} := equalityGSLT State Step0
def stage1 : GSLT.{0} := equalityGSLT State Step1

/-- The growth map `Stage0 -> Split(Stage0)` is a valid step-preserving
operational translation. -/
def grow : OperationalTranslation stage0 stage1 where
  mapTerm := id
  mapEquiv := id
  mapStep := by
    intro x y h
    cases h with
    | stepA => exact .stepA
    | stepB => exact .stepB
    | stepW => exact .stepW

/-- At stage 0, `A` and `B` both step exclusively to `Z`, hence are bisimilar. -/
theorem stage0_bisimilar : stage0.Bisimilar State.a State.b := by
  refine ⟨fun x y => x = y ∨ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a), ⟨?_, ?_⟩, .inr (.inl ⟨rfl, rfl⟩)⟩
  · intro x y rel x' step
    rcases rel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x', step, .inl rfl⟩
    · cases step
      exact ⟨.z, .stepB, .inl rfl⟩
    · cases step
      exact ⟨.z, .stepA, .inl rfl⟩
  · intro x y rel y' step
    rcases rel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨y', step, .inl rfl⟩
    · cases step
      exact ⟨.z, .stepA, .inl rfl⟩
    · cases step
      exact ⟨.z, .stepB, .inl rfl⟩

/-- At stage 1, `Break : A ~> W` distinguishes `A` from `B`, because `W` can
still step to `Z` whereas `B`'s sole successor `Z` is deadlocked. -/
theorem stage1_not_bisimilar : ¬ stage1.Bisimilar State.a State.b := by
  rintro ⟨R, ⟨forth, _⟩, rab⟩
  obtain ⟨y, hb, rwy⟩ := forth rab (t' := State.w) .breakA
  cases hb
  obtain ⟨u, hz, _⟩ := forth rwy (t' := State.z) .stepW
  cases hz

/-- The step-preserving operational map `grow` does not preserve bisimilarity,
so it cannot define a morphism in the behavioral category `GSLT`. -/
theorem grow_not_preserves_bisim :
    ¬ (∀ x y, stage0.Bisimilar x y → stage1.Bisimilar (grow.mapTerm x) (grow.mapTerm y)) :=
  fun h => stage1_not_bisimilar (h State.a State.b stage0_bisimilar)

/-- The growth map `grow` fails `StepCover`: the new target move `A ~> W` has
no source lift in `stage0`. -/
theorem grow_not_stepCover : ¬ StepCover stage0 stage1 grow.mapTerm := by
  intro cov
  obtain ⟨s, h0, eq⟩ := cov.liftStep (sourceTerm := State.a) (targetTerm := State.w) .breakA
  cases h0
  cases eq

/-- Consequently, `CoveredObservations.allNext_iff` fails on `grow`. -/
theorem grow_fails_allNext_iff :
    ∃ P : EquationPredicate stage1,
      allNext (grow.equationMap.pullback P) State.a ∧
        ¬ grow.equationMap.pullback (allNext P) State.a := by
  let P : EquationPredicate stage1 := ⟨fun x => x = State.z, fun {x y} h => by cases h; exact Iff.rfl⟩
  refine ⟨P, ?_, ?_⟩
  · intro y step
    cases step
    rfl
  · intro h
    have hw : State.w = State.z := h State.w .breakA
    cases hw

/-- Filtered operational growth chain: stage `0` is `stage0`, all later stages
are `stage1`, transitioning along `grow`. -/
def growthObj : Nat → OperationalTheory.{0}
  | 0 => ⟨stage0⟩
  | _ + 1 => ⟨stage1⟩

def growthMap : {i j : Nat} → i ≤ j → (growthObj i ⟶ growthObj j)
  | 0, 0, _ => OperationalTranslation.id stage0
  | 0, _ + 1, _ => grow
  | _ + 1, _ + 1, _ => OperationalTranslation.id stage1
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)

def growthChain : Nat ⥤ OperationalTheory.{0} where
  obj := growthObj
  map {i j} f := growthMap (leOfHom f)
  map_id i := by
    cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    cases i with
    | zero =>
      cases j with
      | zero => cases k <;> rfl
      | succ j =>
        cases k with
        | zero => omega
        | succ k => rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k => rfl

/-- Stage-0 terms injected into the operational colimit of `growthChain` retain
their underlying state identity. -/
private def stateOf : StageTerm growthChain → State
  | ⟨0, x⟩ => x
  | ⟨_ + 1, x⟩ => x

private def readState : OperationalColimits.Term growthChain → State :=
  Quot.lift stateOf fun _ _ h => by
    cases h with
    | along route term =>
      rename_i i j
      have hij : i ≤ j := leOfHom route
      cases i with
      | zero =>
        cases j <;> rfl
      | succ i =>
        cases j with
        | zero => omega
        | succ j => rfl

private theorem readState_inject (n : Nat) (x : (growthChain.obj n).theory.Term) :
    readState (inject growthChain n x) = stateOf ⟨n, x⟩ := rfl

def at0 (x : State) : OperationalColimits.Term growthChain :=
  inject growthChain 0 x

private theorem step_z_impossible (u : OperationalColimits.Term growthChain) :
    ¬ (OperationalColimits.theory growthChain).Step (at0 .z) u := by
  intro h
  obtain ⟨k, route, after, step, _⟩ := (reduction_from_stage_iff growthChain (site := 0) State.z u).mp h
  cases k with
  | zero => cases step
  | succ k => cases step

private theorem step_b_eq_z (u : OperationalColimits.Term growthChain)
    (h : (OperationalColimits.theory growthChain).Step (at0 .b) u) :
    u = at0 .z := by
  obtain ⟨k, route, after, step, rfl⟩ := (reduction_from_stage_iff growthChain (site := 0) State.b u).mp h
  cases k with
  | zero =>
    cases step
    rfl
  | succ k =>
    cases step
    exact (inject_along growthChain (homOfLE (Nat.zero_le (k + 1))) (State.z : (growthChain.obj 0).theory.Term)).symm

private theorem colimit_step_aw :
    (OperationalColimits.theory growthChain).Step (at0 .a) (at0 .w) := by
  apply (reduction_from_stage_iff growthChain (site := 0) State.a (at0 .w)).mpr
  refine ⟨1, homOfLE (by decide : 0 ≤ 1), (State.w : (growthChain.obj 1).theory.Term), Step1.breakA, ?_⟩
  exact (inject_along growthChain (homOfLE (by decide : 0 ≤ 1)) (State.w : (growthChain.obj 0).theory.Term)).symm

/-- Stage-0 bisimilarity does NOT lift to the operational colimit of `growthChain`:
`A ~ B` at stage 0, yet `inject 0 A ≁ inject 0 B` in the colimit. -/
theorem colimit_not_bisimilar :
    stage0.Bisimilar State.a State.b ∧
      ¬ (OperationalColimits.theory growthChain).Bisimilar (at0 .a) (at0 .b) := by
  refine ⟨stage0_bisimilar, ?_⟩
  rintro ⟨R, ⟨forth, _⟩, rab⟩
  obtain ⟨y, hb, rwy⟩ := forth rab colimit_step_aw
  have hy : y = at0 .z := step_b_eq_z y hb
  subst hy
  have stepWZ : (OperationalColimits.theory growthChain).Step (at0 .w) (at0 .z) :=
    (inclusion growthChain 0).mapStep Step0.stepW
  obtain ⟨u, hz, _⟩ := forth rwy stepWZ
  exact step_z_impossible u hz

/-- Stage-0 step coverage also fails to lift to the operational colimit of
`growthChain`. -/
theorem colimit_injection_not_stepCover :
    ¬ StepCover stage0 (OperationalColimits.theory growthChain) (inject growthChain 0) := by
  intro cov
  obtain ⟨s, h0, eq⟩ := cov.liftStep (sourceTerm := State.a) (targetTerm := at0 .w) colimit_step_aw
  cases h0
  have hzw : State.z = State.w := congrArg readState eq
  cases hzw

/-! ### Positive contrast: quiet bisimulation-preserving and covered growth -/

inductive QuietState where
  | a
  | b
  | w
  | z
  | idle
  deriving DecidableEq

inductive QuietStep : QuietState → QuietState → Prop where
  | stepA : QuietStep .a .z
  | stepB : QuietStep .b .z
  | stepW : QuietStep .w .z

def stageQuiet : GSLT.{0} := equalityGSLT QuietState QuietStep

def embedQuiet : State → QuietState
  | .a => .a
  | .b => .b
  | .w => .w
  | .z => .z

def quietCovered : CoveredTranslation stage0 stageQuiet where
  mapTerm := embedQuiet
  mapEquiv := congrArg embedQuiet
  cover :=
    { mapStep := by
        intro x y h
        cases h with
        | stepA => exact .stepA
        | stepB => exact .stepB
        | stepW => exact .stepW
      liftStep := by
        intro x q h
        cases x <;> cases h
        · exact ⟨.z, .stepA, rfl⟩
        · exact ⟨.z, .stepB, rfl⟩
        · exact ⟨.z, .stepW, rfl⟩ }

def quietMorphism : stage0 ⟶ stageQuiet where
  toFun := embedQuiet
  preserves_bisim := by
    intro x y ⟨R, ⟨forth, back⟩, hxy⟩
    refine ⟨fun p q => ∃ x' y', embedQuiet x' = p ∧ embedQuiet y' = q ∧ R x' y',
      ⟨?_, ?_⟩, ⟨x, y, rfl, rfl, hxy⟩⟩
    · rintro p q ⟨x', y', rfl, rfl, rxy⟩ p' step
      obtain ⟨x'', hx'', rfl⟩ := quietCovered.cover.liftStep step
      obtain ⟨y'', hy'', r''⟩ := forth rxy hx''
      exact ⟨embedQuiet y'', quietCovered.cover.mapStep hy'', ⟨x'', y'', rfl, rfl, r''⟩⟩
    · rintro p q ⟨x', y', rfl, rfl, rxy⟩ q' step
      obtain ⟨y'', hy'', rfl⟩ := quietCovered.cover.liftStep step
      obtain ⟨x'', hx'', r''⟩ := back rxy hy''
      exact ⟨embedQuiet x'', quietCovered.cover.mapStep hx'', ⟨x'', y'', rfl, rfl, r''⟩⟩

def quietObj : Nat → GSLT.{0}
  | 0 => stage0
  | _ + 1 => stageQuiet

def quietMap : {i j : Nat} → i ≤ j → (quietObj i ⟶ quietObj j)
  | 0, 0, _ => 𝟙 stage0
  | 0, _ + 1, _ => quietMorphism
  | _ + 1, _ + 1, _ => 𝟙 stageQuiet
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)

def quietChain : Nat ⥤ GSLT.{0} where
  obj := quietObj
  map {i j} f := quietMap (leOfHom f)
  map_id i := by
    cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    cases i with
    | zero =>
      cases j with
      | zero => cases k <;> rfl
      | succ j =>
        cases k with
        | zero => omega
        | succ k => rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k => rfl

/-- Along the bisimulation-preserving quiet chain, stage-0 bisimilarity DOES
identify `A` and `B` in the behavioral colimit of `BehavioralSearch`. -/
theorem quiet_behavioral_colimit :
    BehavioralSearch.atStage quietChain 0 State.a = BehavioralSearch.atStage quietChain 0 State.b :=
  (BehavioralSearch.atStage_eq quietChain (i := 0) (j := 0) State.a State.b).mpr
    ⟨0, 𝟙 0, 𝟙 0, stage0_bisimilar⟩

def quietCoveredObj : Nat → CoveredTheory.{0}
  | 0 => ⟨stage0⟩
  | _ + 1 => ⟨stageQuiet⟩

def quietCoveredMap : {i j : Nat} → i ≤ j → (quietCoveredObj i ⟶ quietCoveredObj j)
  | 0, 0, _ => CoveredTranslation.id stage0
  | 0, _ + 1, _ => quietCovered
  | _ + 1, _ + 1, _ => CoveredTranslation.id stageQuiet
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)

/-- Along the covered quiet chain, stage-0 step coverage lifts to the colimit
by `OperationalColimits.injection_cover`. -/
def quietCoveredChain : Nat ⥤ CoveredTheory.{0} where
  obj := quietCoveredObj
  map {i j} f := quietCoveredMap (leOfHom f)
  map_id i := by
    cases i <;> rfl
  map_comp {i j k} f g := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom g
    cases i with
    | zero =>
      cases j with
      | zero => cases k <;> rfl
      | succ j =>
        cases k with
        | zero => omega
        | succ k => rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k => rfl

theorem quiet_colimit_stepCover :
    StepCover stage0 (OperationalColimits.theory (quietCoveredChain ⋙ forgetCoverage))
      (inject (quietCoveredChain ⋙ forgetCoverage) 0) :=
  OperationalColimits.injection_cover quietCoveredChain 0

#print axioms stage0_bisimilar
#print axioms stage1_not_bisimilar
#print axioms grow_not_preserves_bisim
#print axioms grow_not_stepCover
#print axioms grow_fails_allNext_iff
#print axioms colimit_not_bisimilar
#print axioms colimit_injection_not_stepCover
#print axioms quiet_behavioral_colimit
#print axioms quiet_colimit_stepCover

end Mettapedia.GSLT.Compilation.Correctness.GrowthBehaviorBoundary
