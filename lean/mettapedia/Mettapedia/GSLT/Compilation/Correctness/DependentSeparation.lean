module

public import Mettapedia.GSLT.Compilation.Correctness.DependentExecution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativeConversion

/-!
# Separating rigid family indices

An application tree built only from constants and variables has no
reduction involving built-in products or pairs. When there are no
declared computation rules, Church–Rosser therefore separates any two
different such trees. Universe cumulativity cannot change this result.

An observed application of a declared constant recovers its dependent
substitution and the adjustment from its principal result sort. This
gives a negative answer at unequal rigid indices, independently of
whether synthesis finds a typing certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConversionCoherence

variable {H : Type} {n : Nat} {R : Rules H}

def rigid : Tm H n → Bool
  | .var _ | .const _ => true
  | .app f x => rigid f && rigid x
  | _ => false

theorem rigid_normal (empty : R.computation = RootComputation.empty)
    {x : Tm H n} (fixed : rigid x) :
    ∀ {y}, ¬ StepCore R.computation R.headEq x y := by
  intro y step
  rw [empty] at step
  induction step with
  | root h => exact h
  | congAppFun _ ih => exact ih (Bool.and_eq_true_iff.mp fixed).1
  | congAppArg _ ih => exact ih (Bool.and_eq_true_iff.mp fixed).2
  | _ => simp [rigid] at fixed

theorem rigid_result (empty : R.computation = RootComputation.empty)
    {x y : Tm H n} (fixed : rigid x) (steps : StepStar R x y) : x = y := by
  induction steps with
  | refl => rfl
  | tail _ step eq => subst eq; exact absurd step (rigid_normal empty fixed)

theorem no_rigid_head (empty : R.computation = RootComputation.empty) (join : ChurchRosser R)
    {x : Tm H n} {u} (fixed : rigid x) : ¬ Conv R.headEq x (.head u) R.computation := by
  intro equal
  obtain ⟨mid,left,right⟩ := join equal
  obtain rfl := rigid_result empty fixed left
  obtain ⟨_,eq⟩ := stepStar_head_shape (EmptyRootConversion.rootPiHeadNeutral R empty) right
  subst x
  contradiction

theorem rigid_adjustment (empty : R.computation = RootComputation.empty) (join : ChurchRosser R)
    {x y z : Tm H n} (fixed : rigid x) (adjust : TypeAdjustment R y z) :
    Conv R.headEq x y R.computation → Conv R.headEq x z R.computation := by
  induction adjust with
  | refl _ => exact id
  | conversion equal => exact fun h => .trans _ _ _ h equal
  | cumulative _ => exact fun h => False.elim (no_rigid_head empty join fixed h)
  | trans _ _ left right => exact fun h => right (left h)

theorem rigid_equality (empty : R.computation = RootComputation.empty) (join : ChurchRosser R)
    {x y : Tm H n} (fixed : rigid x) (other : rigid y) (adjust : TypeAdjustment R x y) :
    x = y := by
  obtain ⟨_,l,r⟩ := join (rigid_adjustment empty join fixed adjust (.refl _))
  exact (rigid_result empty fixed l).trans (rigid_result empty other r).symm

def arguments : Tm H n → List (Tm H n) → Option (DeclName × List (Tm H n))
  | .const h,xs => some (h,xs)
  | .app f a,xs => arguments f (a :: xs)
  | _,_ => none

def assignment {k : Nat} (xs : List (Tm H n)) (size : xs.length = k) : Sub H k n :=
  fun i => xs.get ⟨i.rev.val,by rw [size]; exact i.rev.isLt⟩

/-- Only a fully saturated declaration can supply a principal index. -/
def principal [DecidableEq H] (P : Program H) (x : Tm H n) : Option (Tm H n) := do
  let (head,xs) ← arguments x []
  let p ← P.profiles.lookup head
  if len : xs.length = p.arity then
    let σ := assignment xs len
    if p.apply (.const head) σ = x then return subst σ p.result
  none

theorem principal_adjusts [DecidableEq H] (P : Program H)
    (regular : FormationSensitive.UniverseRegularity P.rules)
    (boundary : PiConversionBoundary P.rules)
    {Γ : Ctx H n} {x a b : Tm H n} (found : principal P x = some a)
    (typed : FormationSensitive.Judgment P.rules Γ x b) : TypeAdjustment P.rules a b := by
  obtain ⟨⟨head,xs⟩,_,check⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨p,lookup,check⟩ := Option.bind_eq_some_iff.mp check
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
  have membership : (head,p) ∈ P.profiles := by rw [eq]; simp
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp membership
  have known := P.registered i
  rw [hi] at known
  dsimp only at check known
  split at check
  · rename_i len
    split at check
    · rename_i same
      obtain rfl := Option.some.inj check
      rw [←same] at typed
      have headTyped := FormationSensitive.DeclarationSpine.ofObservedTelescope
        p.arguments p.result (assignment xs len) known typed.typing
      exact (FormationSensitive.DeclarationSpine.recoverTelescope regular boundary
        typed.context p.arguments p.result (assignment xs len) headTyped typed.typing).2.2.1
    · contradiction
  · contradiction

theorem regular (e : Registration Tower.rules) : FormationSensitive.UniverseRegularity e.program.rules where
  head_target := FormationSensitive.towerUniverseRegularity.head_target
  join_target := FormationSensitive.towerUniverseRegularity.join_target
  cumulative_target := FormationSensitive.towerUniverseRegularity.cumulative_target
  universe_typed := FormationSensitive.towerUniverseRegularity.universe_typed

/-- Failure of a rigid index test is independent of the ambient
context. This includes open arguments of an operation declaration. -/
def mismatchAt (e : Registration Tower.rules) (x a : Tower.Tm n) : Bool :=
  match principal e.program x with
  | some b => rigid a && rigid b && a != b
  | none => false

theorem mismatchAt_refutes {e : Registration Tower.rules} {x a : Tower.Tm n}
    (different : mismatchAt e x a) (Γ : Tower.Ctx n) :
    ¬ FormationSensitive.Judgment e.program.rules Γ x a := by
  intro typed
  unfold mismatchAt at different
  cases h : principal e.program x with
  | none => rw [h] at different; contradiction
  | some b =>
    rw [h] at different
    obtain ⟨⟨ha,hb⟩,diff⟩ := by simpa only [Bool.and_eq_true,bne_iff_ne] using different
    have boundary := EmptyRootConversion.piConversionBoundary e.program.rules rfl LevelTower.headEq_symmetric
    have comparison := principal_adjusts e.program (regular e) boundary h typed
    have join : ChurchRosser e.program.rules := EmptyRootConversion.churchRosser e.program.rules rfl LevelTower.headEq_symmetric
    exact diff (rigid_equality rfl join hb ha comparison).symm

namespace Standard

open Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax (Term)

def mismatch (e : Entry) (subject type : Term) : Bool :=
  match e.read subject, e.read type with
  | some x,some a => mismatchAt e.registration x a
  | _,_ => false

theorem mismatch_refutes {e : Entry} {subject type : Term}
    (different : mismatch e subject type) : ¬ Holds e subject type := by
  rintro ⟨x,a,readX,readA,yes⟩
  simp only [mismatch,readX,readA] at different
  exact mismatchAt_refutes different .nil ((formation _ _).mp yes)

inductive Verdict where
  | proved (certificate : Evidence 0)
  | unequalIndices
  | unresolved
  | unknownSymbol

def ask (e : Entry) (fuel : Nat) (subject type : Term) : Verdict :=
  if (e.read subject).isNone || (e.read type).isNone then .unknownSymbol
  else if mismatch e subject type then .unequalIndices
  else match propose e fuel subject type with
    | some proof => .proved proof
    | none => .unresolved

theorem ask_correct (e : Entry) (fuel : Nat) (x a : Term) :
    (∀ proof, ask e fuel x a = .proved proof → Holds e x a) ∧
    (ask e fuel x a = .unequalIndices → ¬ Holds e x a) := by
  unfold ask
  split
  · constructor <;> intros <;> contradiction
  · split
    · rename_i diff
      exact ⟨(fun _ h => nomatch h),fun _ => mismatch_refutes diff⟩
    · cases h : propose e fuel x a with
      | none => constructor <;> intros <;> contradiction
      | some code => exact ⟨fun _ _ => proposed e h,fun h => nomatch h⟩

end Standard

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.principal_adjusts
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.mismatch_refutes
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Standard.ask_correct
