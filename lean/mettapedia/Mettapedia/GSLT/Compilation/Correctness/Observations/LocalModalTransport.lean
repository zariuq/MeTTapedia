module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.SuccessorCoverage
public import Mettapedia.GSLT.Compilation.Correctness.Observations.PositiveMovements

/-!
# Localized polarity-sensitive modal formula transport

This module develops localized, polarity-sensitive transport for modal formulas
over arbitrary Graph-Structured Lambda Theories (`GSLT`), without assuming
finite branching, global step preservation, global outgoing coverage, or global
equation preservation/reflection.

## Main components

1. `LocalFormula` and `PointFormula`: modal formulas with atomic predicates
   (specialized to `is(point(t))` via `PointFormula.is`), `top`, `bot`, `and`,
   `or`, `not`, `dia` (existential outgoing step), and `box` (universal
   outgoing step), with satisfaction respected up to the theory's equations.
2. `PreservesStepsAt` and `CoversOutgoingAt`: pointwise local step preservation
   and local outgoing coverage up to target equations, with exact pointwise
   characterizations against `EquationPredicate` lifting (`liftPred`, `allNext`,
   `semanticDiamond`).
3. Polarity-sensitive obligation cones (`NeedsAtomPos`, `NeedsAtomNeg`,
   `NeedsStepPres`, `NeedsOutCover`, and point specializations `NeedsEqPres`,
   `NeedsEqRefl`), bounded-depth successor cones (`StepIn`, `StepWithin`,
   `StepStrictWithin`), polarity duality, and fragment elimination theorems.
4. Main transport theorems (`transport`, `transport_pos`, `transport_neg`,
   `transport_iff`, `transport_point`, `transport_point_positive`,
   `transport_point_existentialPositive`, `transport_point_universalPositive`,
   `transport_point_ofCone`, `transport_point_ofStepClosed`).
5. Exact semantic and obligation bridges to `HennessyMilner.Formula` /
   `ModalReceipts.Question` and `IndexedOperational.logic`.
6. Direct instantiations for contextual GSLT compilation: local state maps
   (`Program.coverage`, `preservesStepsAt_of_local_edges`), `Positive.Preserves`
   (including `PositiveImages`, `Positive.Route`, and `Family` arrows),
   `Projection`, and `CoverageCertificate`.
7. Concrete separation and locality control witnesses (`Controls`):
   erasure / missing step preservation, missing local outgoing coverage,
   missing equation reflection, and an infinitely branching positive locality
   witness (with a non-reflexive in-cone equation) where all global hypotheses
   fail outside the required cone.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.LocalModal

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational (allNext logic)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
  (EquationPredicate semanticDiamond gsltDiamond_spec)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
  (Program Submission Projection)
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Receiving
  (ActionOf PositiveImages)
open Mettapedia.GSLT.FamilyInterpretation

universe u v uA uB uC

/-! ## Section 1: Polarity, formulas, and equation-invariant satisfaction -/

/-- Polarity tracks transport direction across negation. -/
inductive Polarity : Type where
  | pos : Polarity
  | neg : Polarity
  deriving DecidableEq, Repr

namespace Polarity

/-- Negating a formula flips its polarity. -/
def flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

@[simp]
theorem flip_pos : Polarity.pos.flip = .neg := rfl

@[simp]
theorem flip_neg : Polarity.neg.flip = .pos := rfl

@[simp]
theorem flip_flip (pol : Polarity) : pol.flip.flip = pol := by
  cases pol <;> rfl

/-- Transport direction associated with a polarity:
`.pos` transports forward (`P → Q`), `.neg` transports backward (`Q → P`). -/
def implies (pol : Polarity) (P Q : Prop) : Prop :=
  match pol with
  | .pos => P → Q
  | .neg => Q → P

@[simp]
theorem implies_pos (P Q : Prop) : Polarity.pos.implies P Q = (P → Q) := rfl

@[simp]
theorem implies_neg (P Q : Prop) : Polarity.neg.implies P Q = (Q → P) := rfl

theorem implies_not {pol : Polarity} {P Q : Prop}
    (h : pol.flip.implies P Q) : pol.implies (¬ P) (¬ Q) := by
  cases pol with
  | pos => exact fun hnp hq => hnp (h hq)
  | neg => exact fun hnq hp => hnq (h hp)

end Polarity

/-- Modal formulas with explicit atoms, Boolean connectives, negation, and
forward existential (`dia`) and universal (`box`) step modalities. -/
inductive LocalFormula (Atom : Type uA) : Type uA where
  | atom (a : Atom) : LocalFormula Atom
  | top : LocalFormula Atom
  | bot : LocalFormula Atom
  | and (left right : LocalFormula Atom) : LocalFormula Atom
  | or (left right : LocalFormula Atom) : LocalFormula Atom
  | not (inner : LocalFormula Atom) : LocalFormula Atom
  | dia (inner : LocalFormula Atom) : LocalFormula Atom
  | box (inner : LocalFormula Atom) : LocalFormula Atom

/-- Atomic point / predicate test shorthand (`is(point(t))` on `PointFormula`). -/
abbrev LocalFormula.is {Atom : Type uA} (a : Atom) : LocalFormula Atom := .atom a

/-- Formulas whose atomic tests are point equalities `is(point(t))` in `S`. -/
abbrev PointFormula (S : GSLT.{u}) : Type u := LocalFormula S.Term

/-- Atomic point equality test `is(point(t))`. -/
abbrev PointFormula.is {S : GSLT.{u}} (t : S.Term) : PointFormula S := .atom t

namespace LocalFormula

/-- Functorial action on atoms (for point formulas, mapping along `f : S.Term → T.Term`). -/
def map {Atom₁ : Type uA} {Atom₂ : Type uB} (g : Atom₁ → Atom₂) :
    LocalFormula Atom₁ → LocalFormula Atom₂
  | .atom a => .atom (g a)
  | .top => .top
  | .bot => .bot
  | .and φ ψ => .and (φ.map g) (ψ.map g)
  | .or φ ψ => .or (φ.map g) (ψ.map g)
  | .not φ => .not (φ.map g)
  | .dia φ => .dia (φ.map g)
  | .box φ => .box (φ.map g)

@[simp]
theorem map_id {Atom : Type uA} (φ : LocalFormula Atom) : φ.map id = φ := by
  induction φ with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | not _ ih => simp [map, ih]
  | dia _ ih => simp [map, ih]
  | box _ ih => simp [map, ih]

theorem map_comp {Atom₁ : Type uA} {Atom₂ : Type uB} {Atom₃ : Type uC}
    (g : Atom₁ → Atom₂) (h : Atom₂ → Atom₃) (φ : LocalFormula Atom₁) :
    (φ.map g).map h = φ.map (h ∘ g) := by
  induction φ with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | not _ ih => simp [map, ih]
  | dia _ ih => simp [map, ih]
  | box _ ih => simp [map, ih]

/-- Maximum modal nesting depth of a formula. -/
def modalDepth {Atom : Type uA} : LocalFormula Atom → Nat
  | .atom _ | .top | .bot => 0
  | .and φ ψ | .or φ ψ => max φ.modalDepth ψ.modalDepth
  | .not φ => φ.modalDepth
  | .dia φ | .box φ => φ.modalDepth + 1

/-- Whether an atom `a` occurs syntactically anywhere in `φ`. -/
def OccursAtom {Atom : Type uA} (a : Atom) : LocalFormula Atom → Prop
  | .atom b => a = b
  | .top | .bot => False
  | .and φ ψ | .or φ ψ => φ.OccursAtom a ∨ ψ.OccursAtom a
  | .not φ | .dia φ | .box φ => φ.OccursAtom a

/-- Positive (negation-free) fragment: `atom`, `top`, `bot`, `and`, `or`, `dia`, `box`. -/
def isPositive {Atom : Type uA} : LocalFormula Atom → Bool
  | .atom _ | .top | .bot => true
  | .and φ ψ | .or φ ψ => φ.isPositive && ψ.isPositive
  | .not _ => false
  | .dia φ | .box φ => φ.isPositive

/-- Existential-positive fragment: negation-free and box-free (`atom`, `top`, `bot`, `and`, `or`, `dia`). -/
def isExistentialPositive {Atom : Type uA} : LocalFormula Atom → Bool
  | .atom _ | .top | .bot => true
  | .and φ ψ | .or φ ψ => φ.isExistentialPositive && ψ.isExistentialPositive
  | .not _ | .box _ => false
  | .dia φ => φ.isExistentialPositive

/-- Universal-positive fragment: negation-free and diamond-free (`atom`, `top`, `bot`, `and`, `or`, `box`). -/
def isUniversalPositive {Atom : Type uA} : LocalFormula Atom → Bool
  | .atom _ | .top | .bot => true
  | .and φ ψ | .or φ ψ => φ.isUniversalPositive && ψ.isUniversalPositive
  | .not _ | .dia _ => false
  | .box φ => φ.isUniversalPositive

theorem isPositive_of_existentialPositive {Atom : Type uA} {φ : LocalFormula Atom}
    (h : φ.isExistentialPositive = true) : φ.isPositive = true := by
  induction φ with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [isExistentialPositive, isPositive, Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [isExistentialPositive, isPositive, Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | not _ | box _ => simp [isExistentialPositive] at h
  | dia _ ih => exact ih h

theorem isPositive_of_universalPositive {Atom : Type uA} {φ : LocalFormula Atom}
    (h : φ.isUniversalPositive = true) : φ.isPositive = true := by
  induction φ with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [isUniversalPositive, isPositive, Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ =>
    simp only [isUniversalPositive, isPositive, Bool.and_eq_true] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | not _ | dia _ => simp [isUniversalPositive] at h
  | box _ ih => exact ih h

end LocalFormula

/-- Universe-polymorphic point predicate `x ≈ t` as an `EquationPredicate S`. -/
def pointValuation (S : GSLT.{u}) (t : S.Term) : EquationPredicate S where
  val x := S.Equiv x t
  property := fun {_ _} h =>
    ⟨S.equations.iseqv.trans (S.equations.iseqv.symm h), S.equations.iseqv.trans h⟩

/-- On `GSLT.{0}`, `pointValuation` coincides definitionally with `ModalReceipts.point`. -/
theorem pointValuation_eq_point (S : GSLT.{0}) :
    pointValuation S = ModalReceipts.point S := rfl

/-- Satisfaction of a `LocalFormula` in a `GSLT` relative to an equation-invariant
atomic valuation `V`. -/
def sat (S : GSLT.{u}) {Atom : Type uA} (V : Atom → EquationPredicate S) :
    LocalFormula Atom → S.Term → Prop
  | .atom a, x => V a x
  | .top, _ => True
  | .bot, _ => False
  | .and φ ψ, x => sat S V φ x ∧ sat S V ψ x
  | .or φ ψ, x => sat S V φ x ∨ sat S V ψ x
  | .not φ, x => ¬ sat S V φ x
  | .dia φ, x => ∃ y, S.Step x y ∧ sat S V φ y
  | .box φ, x => ∀ y, S.Step x y → sat S V φ y

/-- Satisfaction of a point formula `PointFormula S` (atomic tests `is(point(t))`). -/
abbrev satPoint (S : GSLT.{u}) (φ : PointFormula S) (s : S.Term) : Prop :=
  sat S (pointValuation S) φ s

/-- Modal satisfaction is always invariant under the theory's equations `S.Equiv`. -/
theorem sat_resp (S : GSLT.{u}) {Atom : Type uA} (V : Atom → EquationPredicate S)
    (φ : LocalFormula Atom) {x y : S.Term} (h : S.Equiv x y) :
    sat S V φ x ↔ sat S V φ y := by
  induction φ generalizing x y with
  | atom a => exact (V a).property h
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ h) (ih₂ h)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ h) (ih₂ h)
  | not _ ih => exact not_congr (ih h)
  | dia _ ih =>
    constructor
    · rintro ⟨z, hxz, hz⟩
      obtain ⟨w, hyw, hzw⟩ := S.rewrites_resp_left h hxz
      exact ⟨w, hyw, (ih hzw).mp hz⟩
    · rintro ⟨w, hyw, hw⟩
      obtain ⟨z, hxz, hwz⟩ := S.rewrites_resp_left (S.equations.iseqv.symm h) hyw
      exact ⟨z, hxz, (ih hwz).mp hw⟩
  | box _ ih =>
    constructor
    · intro hx w hyw
      obtain ⟨z, hxz, hwz⟩ := S.rewrites_resp_left (S.equations.iseqv.symm h) hyw
      exact (ih hwz).mpr (hx z hxz)
    · intro hy z hxz
      obtain ⟨w, hyw, hzw⟩ := S.rewrites_resp_left h hxz
      exact (ih hzw).mpr (hy w hyw)

theorem satPoint_resp (S : GSLT.{u}) (φ : PointFormula S) {x y : S.Term} (h : S.Equiv x y) :
    satPoint S φ x ↔ satPoint S φ y :=
  sat_resp S (pointValuation S) φ h

/-- Package modal satisfaction as an `EquationPredicate S`. -/
def formulaPred (S : GSLT.{u}) {Atom : Type uA} (V : Atom → EquationPredicate S)
    (φ : LocalFormula Atom) : EquationPredicate S where
  val := sat S V φ
  property := fun {_ _} h => sat_resp S V φ h

theorem sat_dia_iff_semanticDiamond (S : GSLT.{u}) {Atom : Type uA}
    (V : Atom → EquationPredicate S) (φ : LocalFormula Atom) (x : S.Term) :
    sat S V (.dia φ) x ↔ semanticDiamond S (formulaPred S V φ) x :=
  (gsltDiamond_spec S (formulaPred S V φ).val x).symm

theorem sat_box_iff_allNext (S : GSLT.{u}) {Atom : Type uA}
    (V : Atom → EquationPredicate S) (φ : LocalFormula Atom) (x : S.Term) :
    sat S V (.box φ) x ↔ allNext (formulaPred S V φ) x :=
  Iff.rfl

/-! ## Section 2: Local step preservation, local outgoing coverage, and lifted predicates -/

/-- Local step preservation at a single source state `x`:
every outgoing source step from `x` maps to a target step from `f x`. -/
def PreservesStepsAt (S : GSLT.{u}) (T : GSLT.{v}) (f : S.Term → T.Term) (x : S.Term) : Prop :=
  ∀ y, S.Step x y → T.Step (f x) (f y)

/-- Local outgoing coverage at a single source state `x` up to target equations:
every target step leaving `f x` is matched by a source step leaving `x` whose image
is equivalent in `T` to the target successor. No finite branching is assumed. -/
def CoversOutgoingAt (S : GSLT.{u}) (T : GSLT.{v}) (f : S.Term → T.Term) (x : S.Term) : Prop :=
  ∀ y', T.Step (f x) y' → ∃ y, S.Step x y ∧ T.Equiv (f y) y'

/-- Lift a source-side predicate `P` along `f` by saturating its image under
target equations `T.Equiv`. -/
def liftPred (T : GSLT.{v}) {α : Type u} (f : α → T.Term) (P : α → Prop) :
    EquationPredicate T where
  val y' := ∃ y, P y ∧ T.Equiv (f y) y'
  property := by
    intro a b hab
    constructor
    · rintro ⟨y, hy, hya⟩
      exact ⟨y, hy, T.equations.iseqv.trans hya hab⟩
    · rintro ⟨y, hy, hyb⟩
      exact ⟨y, hy, T.equations.iseqv.trans hyb (T.equations.iseqv.symm hab)⟩

/-- Local outgoing coverage at `x` says precisely that every target successor of `f x`
lies in the target-equation-lifted successor predicate of `x`. -/
theorem coversOutgoingAt_iff_liftPred (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (x : S.Term) :
    CoversOutgoingAt S T f x ↔ ∀ y', T.Step (f x) y' → liftPred T f (S.Step x) y' :=
  Iff.rfl

/-- Exact forward characterization of `CoversOutgoingAt` on target-equation-lifted source
predicates: `allNext (liftPred T f P) (f x)` follows from `∀ y, S.Step x y → P y`
for every `P : S.Term → Prop` iff `CoversOutgoingAt S T f x`. -/
theorem coversOutgoingAt_iff_allNext_liftPred (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (x : S.Term) :
    CoversOutgoingAt S T f x ↔
      ∀ P : S.Term → Prop, (∀ y, S.Step x y → P y) → allNext (liftPred T f P) (f x) := by
  constructor
  · intro hcov P hP y' hstep
    obtain ⟨y, hxy, heq⟩ := hcov y' hstep
    exact ⟨y, hP y hxy, heq⟩
  · intro hall y' hstep
    exact hall (S.Step x) (fun _ hxy => hxy) y' hstep

/-- Exact pointwise characterization of `CoversOutgoingAt`: it is necessary and
sufficient to preserve `allNext` forward for all equation-invariant target predicates. -/
theorem coversOutgoingAt_iff_allNext (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (x : S.Term) :
    CoversOutgoingAt S T f x ↔
      ∀ P : EquationPredicate T, (∀ y, S.Step x y → P (f y)) → allNext P (f x) := by
  constructor
  · intro hcov P hP y' hstep
    obtain ⟨y, hxy, heq⟩ := hcov y' hstep
    exact (P.property heq).mp (hP y hxy)
  · intro hall y' hstep
    exact hall (liftPred T f (S.Step x))
      (fun y hxy => ⟨y, hxy, T.equations.iseqv.refl _⟩) y' hstep

/-- Exact pointwise dual characterization of `CoversOutgoingAt`: it is necessary and
sufficient to reflect `semanticDiamond` backward for all equation-invariant target predicates. -/
theorem coversOutgoingAt_iff_diamond (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (x : S.Term) :
    CoversOutgoingAt S T f x ↔
      ∀ P : EquationPredicate T, semanticDiamond T P (f x) → ∃ y, S.Step x y ∧ P (f y) := by
  constructor
  · intro hcov P hdia
    obtain ⟨y', hstep, hP⟩ := (gsltDiamond_spec T P.val (f x)).mp hdia
    obtain ⟨y, hxy, heq⟩ := hcov y' hstep
    exact ⟨y, hxy, (P.property heq).mpr hP⟩
  · intro hdia y' hstep
    exact hdia (pointValuation T y')
      ((gsltDiamond_spec T (pointValuation T y').val (f x)).mpr
        ⟨y', hstep, T.equations.iseqv.refl _⟩)

/-- Exact forward characterization of `PreservesStepsAt` on target-equation-lifted source
predicates: `semanticDiamond T (liftPred T f P) (f x)` follows from `∃ y, S.Step x y ∧ P y`
for every `P : S.Term → Prop` iff `PreservesStepsAt S T f x`. -/
theorem preservesStepsAt_iff_diamond_liftPred (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (x : S.Term) :
    PreservesStepsAt S T f x ↔
      ∀ P : S.Term → Prop, (∃ y, S.Step x y ∧ P y) → semanticDiamond T (liftPred T f P) (f x) := by
  constructor
  · intro hstep P ⟨y, hxy, hP⟩
    exact (gsltDiamond_spec T (liftPred T f P).val (f x)).mpr
      ⟨f y, hstep y hxy, ⟨y, hP, T.equations.iseqv.refl _⟩⟩
  · intro hdia y hxy
    have h := hdia (fun z => z = y) ⟨y, hxy, rfl⟩
    obtain ⟨y', hfy', z, rfl, heq⟩ :=
      (gsltDiamond_spec T (liftPred T f (fun z => z = y)).val (f x)).mp h
    exact T.rewrites_resp_right hfy' (T.equations.iseqv.symm heq)

/-- Exact pointwise characterization of `PreservesStepsAt`: it is necessary and
sufficient to preserve `semanticDiamond` forward for all equation-invariant target predicates. -/
theorem preservesStepsAt_iff_diamond (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (x : S.Term) :
    PreservesStepsAt S T f x ↔
      ∀ P : EquationPredicate T, (∃ y, S.Step x y ∧ P (f y)) → semanticDiamond T P (f x) := by
  constructor
  · intro hstep P ⟨y, hxy, hP⟩
    exact (gsltDiamond_spec T P.val (f x)).mpr ⟨f y, hstep y hxy, hP⟩
  · intro hdia y hxy
    have h := hdia (pointValuation T (f y)) ⟨y, hxy, T.equations.iseqv.refl _⟩
    obtain ⟨y', hfy', heq⟩ := (gsltDiamond_spec T (pointValuation T (f y)).val (f x)).mp h
    exact T.rewrites_resp_right hfy' heq

/-- Exact pointwise dual characterization of `PreservesStepsAt`: it is necessary and
sufficient to reflect `allNext` backward for all equation-invariant target predicates. -/
theorem preservesStepsAt_iff_allNext (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (x : S.Term) :
    PreservesStepsAt S T f x ↔
      ∀ P : EquationPredicate T, allNext P (f x) → ∀ y, S.Step x y → P (f y) := by
  constructor
  · intro hstep P hall y hxy
    exact hall (f y) (hstep y hxy)
  · intro hall y hxy
    let P : EquationPredicate T :=
      ⟨fun y' => T.Step (f x) y', fun {_ _} heq =>
        ⟨fun h => T.rewrites_resp_right h heq,
         fun h => T.rewrites_resp_right h (T.equations.iseqv.symm heq)⟩⟩
    exact hall P (fun _ h => h) y hxy

/-! ## Section 3: Exact polarity-sensitive obligation cones and depth-bounded cones -/

/-- Exact `k`-step reachability along `S.Step` from `s` to `x`. -/
def StepIn (S : GSLT.{u}) : Nat → S.Term → S.Term → Prop
  | 0, s, x => x = s
  | k + 1, s, x => ∃ y, S.Step s y ∧ StepIn S k y x

/-- Bounded-depth successor cone: states reachable from `s` in at most `n` steps of `S.Step`. -/
def StepWithin (S : GSLT.{u}) (n : Nat) (s x : S.Term) : Prop :=
  ∃ k ≤ n, StepIn S k s x

/-- Strictly bounded successor cone: states reachable from `s` in strictly fewer than `n` steps. -/
def StepStrictWithin (S : GSLT.{u}) (n : Nat) (s x : S.Term) : Prop :=
  ∃ k < n, StepIn S k s x

theorem stepWithin_mono {S : GSLT.{u}} {m n : Nat} {s x : S.Term}
    (hmn : m ≤ n) (hx : StepWithin S m s x) : StepWithin S n s x := by
  rcases hx with ⟨k, hkm, hstep⟩
  exact ⟨k, Nat.le_trans hkm hmn, hstep⟩

theorem stepStrictWithin_mono {S : GSLT.{u}} {m n : Nat} {s x : S.Term}
    (hmn : m ≤ n) (hx : StepStrictWithin S m s x) : StepStrictWithin S n s x := by
  rcases hx with ⟨k, hkm, hstep⟩
  exact ⟨k, Nat.lt_of_lt_of_le hkm hmn, hstep⟩

theorem stepWithin_step {S : GSLT.{u}} {n : Nat} {s y x : S.Term}
    (hsy : S.Step s y) (hyx : StepWithin S n y x) : StepWithin S (n + 1) s x := by
  rcases hyx with ⟨k, hkn, hstep⟩
  exact ⟨k + 1, Nat.add_le_add_right hkn 1, ⟨y, hsy, hstep⟩⟩

theorem stepStrictWithin_step {S : GSLT.{u}} {n : Nat} {s y x : S.Term}
    (hsy : S.Step s y) (hyx : StepStrictWithin S n y x) : StepStrictWithin S (n + 1) s x := by
  rcases hyx with ⟨k, hkn, hstep⟩
  exact ⟨k + 1, Nat.add_lt_add_right hkn 1, ⟨y, hsy, hstep⟩⟩

theorem stepStrictWithin_self {S : GSLT.{u}} {n : Nat} {s : S.Term} :
    StepStrictWithin S (n + 1) s s :=
  ⟨0, Nat.zero_lt_succ n, rfl⟩

theorem stepIn_of_stepClosed {S : GSLT.{u}} {R : S.Term → Prop}
    (closed : ∀ x y, R x → S.Step x y → R y) :
    ∀ {k : Nat} {s x : S.Term}, R s → StepIn S k s x → R x
  | 0, _, _, hs, h => h ▸ hs
  | _ + 1, _, _, hs, ⟨_, hsy, hrest⟩ =>
    stepIn_of_stepClosed closed (closed _ _ hs hsy) hrest

theorem stepWithin_of_stepClosed {S : GSLT.{u}} {R : S.Term → Prop}
    (closed : ∀ x y, R x → S.Step x y → R y) {n : Nat} {s x : S.Term}
    (hs : R s) (hx : StepWithin S n s x) : R x := by
  rcases hx with ⟨_, _, hstep⟩
  exact stepIn_of_stepClosed closed hs hstep

theorem stepStrictWithin_of_stepClosed {S : GSLT.{u}} {R : S.Term → Prop}
    (closed : ∀ x y, R x → S.Step x y → R y) {n : Nat} {s x : S.Term}
    (hs : R s) (hx : StepStrictWithin S n s x) : R x := by
  rcases hx with ⟨_, _, hstep⟩
  exact stepIn_of_stepClosed closed hs hstep

/-- Exact `(state, atom)` pairs where positive atomic preservation (`V₁ a x → V₂ (g a) (f x)`)
is required to transport `(φ, pol)` starting at `s`. -/
def NeedsAtomPos (S : GSLT.{u}) {Atom : Type uA} :
    LocalFormula Atom → Polarity → S.Term → S.Term → Atom → Prop
  | .atom a, .pos, s, x, b => x = s ∧ b = a
  | .atom _, .neg, _, _, _ => False
  | .top, _, _, _, _ => False
  | .bot, _, _, _, _ => False
  | .and φ ψ, pol, s, x, b => NeedsAtomPos S φ pol s x b ∨ NeedsAtomPos S ψ pol s x b
  | .or φ ψ, pol, s, x, b => NeedsAtomPos S φ pol s x b ∨ NeedsAtomPos S ψ pol s x b
  | .not φ, pol, s, x, b => NeedsAtomPos S φ pol.flip s x b
  | .dia φ, pol, s, x, b => ∃ y, S.Step s y ∧ NeedsAtomPos S φ pol y x b
  | .box φ, pol, s, x, b => ∃ y, S.Step s y ∧ NeedsAtomPos S φ pol y x b

/-- Exact `(state, atom)` pairs where negative atomic reflection (`V₂ (g a) (f x) → V₁ a x`)
is required to transport `(φ, pol)` starting at `s`. -/
def NeedsAtomNeg (S : GSLT.{u}) {Atom : Type uA} :
    LocalFormula Atom → Polarity → S.Term → S.Term → Atom → Prop
  | .atom a, .neg, s, x, b => x = s ∧ b = a
  | .atom _, .pos, _, _, _ => False
  | .top, _, _, _, _ => False
  | .bot, _, _, _, _ => False
  | .and φ ψ, pol, s, x, b => NeedsAtomNeg S φ pol s x b ∨ NeedsAtomNeg S ψ pol s x b
  | .or φ ψ, pol, s, x, b => NeedsAtomNeg S φ pol s x b ∨ NeedsAtomNeg S ψ pol s x b
  | .not φ, pol, s, x, b => NeedsAtomNeg S φ pol.flip s x b
  | .dia φ, pol, s, x, b => ∃ y, S.Step s y ∧ NeedsAtomNeg S φ pol y x b
  | .box φ, pol, s, x, b => ∃ y, S.Step s y ∧ NeedsAtomNeg S φ pol y x b

/-- Exact states `x` where local step preservation (`PreservesStepsAt S T f x`) is required:
exactly the reachable states where positive `dia` or negative `box` is evaluated. -/
def NeedsStepPres (S : GSLT.{u}) {Atom : Type uA} :
    LocalFormula Atom → Polarity → S.Term → S.Term → Prop
  | .atom _, _, _, _ => False
  | .top, _, _, _ => False
  | .bot, _, _, _ => False
  | .and φ ψ, pol, s, x => NeedsStepPres S φ pol s x ∨ NeedsStepPres S ψ pol s x
  | .or φ ψ, pol, s, x => NeedsStepPres S φ pol s x ∨ NeedsStepPres S ψ pol s x
  | .not φ, pol, s, x => NeedsStepPres S φ pol.flip s x
  | .dia φ, .pos, s, x => x = s ∨ ∃ y, S.Step s y ∧ NeedsStepPres S φ .pos y x
  | .dia φ, .neg, s, x => ∃ y, S.Step s y ∧ NeedsStepPres S φ .neg y x
  | .box φ, .pos, s, x => ∃ y, S.Step s y ∧ NeedsStepPres S φ .pos y x
  | .box φ, .neg, s, x => x = s ∨ ∃ y, S.Step s y ∧ NeedsStepPres S φ .neg y x

/-- Exact states `x` where local outgoing coverage (`CoversOutgoingAt S T f x`) is required:
exactly the reachable states where positive `box` or negative `dia` is evaluated. -/
def NeedsOutCover (S : GSLT.{u}) {Atom : Type uA} :
    LocalFormula Atom → Polarity → S.Term → S.Term → Prop
  | .atom _, _, _, _ => False
  | .top, _, _, _ => False
  | .bot, _, _, _ => False
  | .and φ ψ, pol, s, x => NeedsOutCover S φ pol s x ∨ NeedsOutCover S ψ pol s x
  | .or φ ψ, pol, s, x => NeedsOutCover S φ pol s x ∨ NeedsOutCover S ψ pol s x
  | .not φ, pol, s, x => NeedsOutCover S φ pol.flip s x
  | .dia φ, .pos, s, x => ∃ y, S.Step s y ∧ NeedsOutCover S φ .pos y x
  | .dia φ, .neg, s, x => x = s ∨ ∃ y, S.Step s y ∧ NeedsOutCover S φ .neg y x
  | .box φ, .pos, s, x => x = s ∨ ∃ y, S.Step s y ∧ NeedsOutCover S φ .pos y x
  | .box φ, .neg, s, x => ∃ y, S.Step s y ∧ NeedsOutCover S φ .neg y x

/-- Point-formula alias: exact pairs `(x, t)` needing local equation preservation. -/
abbrev NeedsEqPres (S : GSLT.{u}) (φ : PointFormula S) (pol : Polarity) (s x t : S.Term) : Prop :=
  NeedsAtomPos S φ pol s x t

/-- Point-formula alias: exact pairs `(x, t)` needing local equation reflection. -/
abbrev NeedsEqRefl (S : GSLT.{u}) (φ : PointFormula S) (pol : Polarity) (s x t : S.Term) : Prop :=
  NeedsAtomNeg S φ pol s x t

/-- Polarity duality: negative atomic obligations are positive obligations at the flipped polarity. -/
theorem needsAtomNeg_iff_flip (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) (a : Atom) :
    NeedsAtomNeg S φ pol s x a ↔ NeedsAtomPos S φ pol.flip s x a := by
  induction φ generalizing pol s with
  | atom b => cases pol <;> rfl
  | top | bot => rfl
  | and _ _ ih₁ ih₂ => exact or_congr (ih₁ pol s) (ih₂ pol s)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ pol s) (ih₂ pol s)
  | not _ ih => exact ih pol.flip s
  | dia _ ih => exact exists_congr fun y => and_congr_right fun _ => ih pol y
  | box _ ih => exact exists_congr fun y => and_congr_right fun _ => ih pol y

/-- Polarity duality: outgoing coverage obligations are step preservation obligations at the flipped polarity. -/
theorem needsOutCover_iff_flip (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) :
    NeedsOutCover S φ pol s x ↔ NeedsStepPres S φ pol.flip s x := by
  induction φ generalizing pol s with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => exact or_congr (ih₁ pol s) (ih₂ pol s)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ pol s) (ih₂ pol s)
  | not _ ih => exact ih pol.flip s
  | dia _ ih =>
    cases pol
    · exact exists_congr fun y => and_congr_right fun _ => ih .pos y
    · exact or_congr_right (exists_congr fun y => and_congr_right fun _ => ih .neg y)
  | box _ ih =>
    cases pol
    · exact or_congr_right (exists_congr fun y => and_congr_right fun _ => ih .pos y)
    · exact exists_congr fun y => and_congr_right fun _ => ih .neg y

/-- Positive (negation-free) formulas have no negative atomic obligations at `.pos` polarity. -/
theorem isPositive_no_atomNeg (S : GSLT.{u}) {Atom : Type uA}
    {φ : LocalFormula Atom} (hpos : φ.isPositive = true) (s x : S.Term) (a : Atom) :
    ¬ NeedsAtomNeg S φ .pos s x a := by
  induction φ generalizing s with
  | atom _ | top | bot => exact id
  | and _ _ ih₁ ih₂ =>
    simp only [LocalFormula.isPositive, Bool.and_eq_true] at hpos
    rintro (h | h)
    · exact ih₁ hpos.1 s h
    · exact ih₂ hpos.2 s h
  | or _ _ ih₁ ih₂ =>
    simp only [LocalFormula.isPositive, Bool.and_eq_true] at hpos
    rintro (h | h)
    · exact ih₁ hpos.1 s h
    · exact ih₂ hpos.2 s h
  | not _ => simp [LocalFormula.isPositive] at hpos
  | dia _ ih =>
    rintro ⟨y, _, hy⟩
    exact ih hpos y hy
  | box _ ih =>
    rintro ⟨y, _, hy⟩
    exact ih hpos y hy

/-- Existential-positive (negation-free, box-free) formulas have no outgoing coverage obligations. -/
theorem isExistentialPositive_no_outCover (S : GSLT.{u}) {Atom : Type uA}
    {φ : LocalFormula Atom} (hex : φ.isExistentialPositive = true) (s x : S.Term) :
    ¬ NeedsOutCover S φ .pos s x := by
  induction φ generalizing s with
  | atom _ | top | bot => exact id
  | and _ _ ih₁ ih₂ =>
    simp only [LocalFormula.isExistentialPositive, Bool.and_eq_true] at hex
    rintro (h | h)
    · exact ih₁ hex.1 s h
    · exact ih₂ hex.2 s h
  | or _ _ ih₁ ih₂ =>
    simp only [LocalFormula.isExistentialPositive, Bool.and_eq_true] at hex
    rintro (h | h)
    · exact ih₁ hex.1 s h
    · exact ih₂ hex.2 s h
  | not _ | box _ => simp [LocalFormula.isExistentialPositive] at hex
  | dia _ ih =>
    rintro ⟨y, _, hy⟩
    exact ih hex y hy

/-- Universal-positive (negation-free, diamond-free) formulas have no step preservation obligations. -/
theorem isUniversalPositive_no_stepPres (S : GSLT.{u}) {Atom : Type uA}
    {φ : LocalFormula Atom} (huniv : φ.isUniversalPositive = true) (s x : S.Term) :
    ¬ NeedsStepPres S φ .pos s x := by
  induction φ generalizing s with
  | atom _ | top | bot => exact id
  | and _ _ ih₁ ih₂ =>
    simp only [LocalFormula.isUniversalPositive, Bool.and_eq_true] at huniv
    rintro (h | h)
    · exact ih₁ huniv.1 s h
    · exact ih₂ huniv.2 s h
  | or _ _ ih₁ ih₂ =>
    simp only [LocalFormula.isUniversalPositive, Bool.and_eq_true] at huniv
    rintro (h | h)
    · exact ih₁ huniv.1 s h
    · exact ih₂ huniv.2 s h
  | not _ | dia _ => simp [LocalFormula.isUniversalPositive] at huniv
  | box _ ih =>
    rintro ⟨y, _, hy⟩
    exact ih huniv y hy

/-- Every atom in `NeedsAtomPos` occurs syntactically in `φ`. -/
theorem needsAtomPos_occurs (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) (a : Atom)
    (h : NeedsAtomPos S φ pol s x a) : φ.OccursAtom a := by
  induction φ generalizing pol s with
  | atom _ =>
    cases pol
    · exact h.2
    · exact False.elim h
  | top | bot => exact False.elim h
  | and _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact .inl (ih₁ pol s h)
    · exact .inr (ih₂ pol s h)
  | or _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact .inl (ih₁ pol s h)
    · exact .inr (ih₂ pol s h)
  | not _ ih => exact ih pol.flip s h
  | dia _ ih =>
    obtain ⟨y, _, hy⟩ := h
    exact ih pol y hy
  | box _ ih =>
    obtain ⟨y, _, hy⟩ := h
    exact ih pol y hy

/-- Every atom in `NeedsAtomNeg` occurs syntactically in `φ`. -/
theorem needsAtomNeg_occurs (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) (a : Atom)
    (h : NeedsAtomNeg S φ pol s x a) : φ.OccursAtom a :=
  needsAtomPos_occurs S φ pol.flip s x a ((needsAtomNeg_iff_flip S φ pol s x a).mp h)

/-- Every state in `NeedsAtomPos` lies in the bounded-depth successor cone of `(φ, s)`. -/
theorem needsAtomPos_in_cone (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) (a : Atom)
    (h : NeedsAtomPos S φ pol s x a) : StepWithin S φ.modalDepth s x := by
  induction φ generalizing pol s with
  | atom _ =>
    cases pol
    · exact ⟨0, Nat.le_refl 0, h.1⟩
    · exact False.elim h
  | top | bot => exact False.elim h
  | and φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact stepWithin_mono (Nat.le_max_left _ _) (ih₁ pol s h)
    · exact stepWithin_mono (Nat.le_max_right _ _) (ih₂ pol s h)
  | or φ ψ ih₁ ih₂ =>
    rcases h with h | h
    · exact stepWithin_mono (Nat.le_max_left _ _) (ih₁ pol s h)
    · exact stepWithin_mono (Nat.le_max_right _ _) (ih₂ pol s h)
  | not _ ih => exact ih pol.flip s h
  | dia _ ih =>
    obtain ⟨y, hsy, hy⟩ := h
    exact stepWithin_step hsy (ih pol y hy)
  | box _ ih =>
    obtain ⟨y, hsy, hy⟩ := h
    exact stepWithin_step hsy (ih pol y hy)

/-- Every state in `NeedsAtomNeg` lies in the bounded-depth successor cone of `(φ, s)`. -/
theorem needsAtomNeg_in_cone (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) (a : Atom)
    (h : NeedsAtomNeg S φ pol s x a) : StepWithin S φ.modalDepth s x :=
  needsAtomPos_in_cone S φ pol.flip s x a ((needsAtomNeg_iff_flip S φ pol s x a).mp h)

/-- Every state in `NeedsStepPres` lies strictly inside the modal-depth cone of `(φ, s)`. -/
theorem needsStepPres_in_strictCone (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term)
    (h : NeedsStepPres S φ pol s x) : StepStrictWithin S φ.modalDepth s x := by
  induction φ generalizing pol s with
  | atom _ | top | bot => exact False.elim h
  | and _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact stepStrictWithin_mono (Nat.le_max_left _ _) (ih₁ pol s h)
    · exact stepStrictWithin_mono (Nat.le_max_right _ _) (ih₂ pol s h)
  | or _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact stepStrictWithin_mono (Nat.le_max_left _ _) (ih₁ pol s h)
    · exact stepStrictWithin_mono (Nat.le_max_right _ _) (ih₂ pol s h)
  | not _ ih => exact ih pol.flip s h
  | dia _ ih =>
    cases pol
    · rcases h with rfl | ⟨y, hsy, hy⟩
      · exact stepStrictWithin_self
      · exact stepStrictWithin_step hsy (ih .pos y hy)
    · obtain ⟨y, hsy, hy⟩ := h
      exact stepStrictWithin_step hsy (ih .neg y hy)
  | box _ ih =>
    cases pol
    · obtain ⟨y, hsy, hy⟩ := h
      exact stepStrictWithin_step hsy (ih .pos y hy)
    · rcases h with rfl | ⟨y, hsy, hy⟩
      · exact stepStrictWithin_self
      · exact stepStrictWithin_step hsy (ih .neg y hy)

/-- Every state in `NeedsOutCover` lies strictly inside the modal-depth cone of `(φ, s)`. -/
theorem needsOutCover_in_strictCone (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term)
    (h : NeedsOutCover S φ pol s x) : StepStrictWithin S φ.modalDepth s x :=
  needsStepPres_in_strictCone S φ pol.flip s x ((needsOutCover_iff_flip S φ pol s x).mp h)

/-! ## Section 4: Localized polarity-sensitive transport theorems -/

/-- Exact localized polarity-sensitive hypotheses for transporting `(φ, pol)` at `s`
between arbitrary GSLTs `S` and `T` along a term map `f` and atom map `g`. -/
structure LocalObligations (S : GSLT.{u}) (T : GSLT.{v})
    {Atom₁ : Type uA} {Atom₂ : Type uB}
    (V₁ : Atom₁ → EquationPredicate S) (V₂ : Atom₂ → EquationPredicate T)
    (f : S.Term → T.Term) (g : Atom₁ → Atom₂)
    (pol : Polarity) (φ : LocalFormula Atom₁) (s : S.Term) : Prop where
  atomPos : ∀ x a, NeedsAtomPos S φ pol s x a → V₁ a x → V₂ (g a) (f x)
  atomNeg : ∀ x a, NeedsAtomNeg S φ pol s x a → V₂ (g a) (f x) → V₁ a x
  stepPres : ∀ x, NeedsStepPres S φ pol s x → PreservesStepsAt S T f x
  outCover : ∀ x, NeedsOutCover S φ pol s x → CoversOutgoingAt S T f x

/-- Main unified polarity-sensitive local modal transport theorem.
No finite branching and no global preservation, coverage, or reflection assumptions are used. -/
theorem transport {S : GSLT.{u}} {T : GSLT.{v}}
    {Atom₁ : Type uA} {Atom₂ : Type uB}
    {V₁ : Atom₁ → EquationPredicate S} {V₂ : Atom₂ → EquationPredicate T}
    {f : S.Term → T.Term} {g : Atom₁ → Atom₂}
    {pol : Polarity} {φ : LocalFormula Atom₁} {s : S.Term}
    (h : LocalObligations S T V₁ V₂ f g pol φ s) :
    pol.implies (sat S V₁ φ s) (sat T V₂ (φ.map g) (f s)) := by
  induction φ generalizing pol s with
  | atom a =>
    cases pol with
    | pos => exact h.atomPos s a ⟨rfl, rfl⟩
    | neg => exact h.atomNeg s a ⟨rfl, rfl⟩
  | top =>
    cases pol <;> exact fun _ => trivial
  | bot =>
    cases pol <;> exact False.elim
  | and φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ (pol := pol) (s := s)
      ⟨fun x a hx => h.atomPos x a (.inl hx),
       fun x a hx => h.atomNeg x a (.inl hx),
       fun x hx => h.stepPres x (.inl hx),
       fun x hx => h.outCover x (.inl hx)⟩
    have h₂ := ih₂ (pol := pol) (s := s)
      ⟨fun x a hx => h.atomPos x a (.inr hx),
       fun x a hx => h.atomNeg x a (.inr hx),
       fun x hx => h.stepPres x (.inr hx),
       fun x hx => h.outCover x (.inr hx)⟩
    cases pol with
    | pos => exact fun ⟨hl, hr⟩ => ⟨h₁ hl, h₂ hr⟩
    | neg => exact fun ⟨hl, hr⟩ => ⟨h₁ hl, h₂ hr⟩
  | or φ ψ ih₁ ih₂ =>
    have h₁ := ih₁ (pol := pol) (s := s)
      ⟨fun x a hx => h.atomPos x a (.inl hx),
       fun x a hx => h.atomNeg x a (.inl hx),
       fun x hx => h.stepPres x (.inl hx),
       fun x hx => h.outCover x (.inl hx)⟩
    have h₂ := ih₂ (pol := pol) (s := s)
      ⟨fun x a hx => h.atomPos x a (.inr hx),
       fun x a hx => h.atomNeg x a (.inr hx),
       fun x hx => h.stepPres x (.inr hx),
       fun x hx => h.outCover x (.inr hx)⟩
    cases pol with
    | pos => exact fun hsat => hsat.elim (fun hl => .inl (h₁ hl)) (fun hr => .inr (h₂ hr))
    | neg => exact fun hsat => hsat.elim (fun hl => .inl (h₁ hl)) (fun hr => .inr (h₂ hr))
  | not φ ih =>
    exact Polarity.implies_not (ih (pol := pol.flip) (s := s)
      ⟨h.atomPos, h.atomNeg, h.stepPres, h.outCover⟩)
  | dia φ ih =>
    cases pol with
    | pos =>
      rintro ⟨y, hsy, hy⟩
      refine ⟨f y, h.stepPres s (.inl rfl) y hsy, ?_⟩
      exact ih (pol := .pos) (s := y)
        ⟨fun x a hx => h.atomPos x a ⟨y, hsy, hx⟩,
         fun x a hx => h.atomNeg x a ⟨y, hsy, hx⟩,
         fun x hx => h.stepPres x (.inr ⟨y, hsy, hx⟩),
         fun x hx => h.outCover x ⟨y, hsy, hx⟩⟩ hy
    | neg =>
      rintro ⟨y', hfy', hy'⟩
      obtain ⟨y, hsy, heq⟩ := h.outCover s (.inl rfl) y' hfy'
      have hy_img : sat T V₂ (φ.map g) (f y) :=
        (sat_resp T V₂ (φ.map g) (T.equations.iseqv.symm heq)).mp hy'
      refine ⟨y, hsy, ?_⟩
      exact ih (pol := .neg) (s := y)
        ⟨fun x a hx => h.atomPos x a ⟨y, hsy, hx⟩,
         fun x a hx => h.atomNeg x a ⟨y, hsy, hx⟩,
         fun x hx => h.stepPres x ⟨y, hsy, hx⟩,
         fun x hx => h.outCover x (.inr ⟨y, hsy, hx⟩)⟩ hy_img
  | box φ ih =>
    cases pol with
    | pos =>
      intro hs y' hfy'
      obtain ⟨y, hsy, heq⟩ := h.outCover s (.inl rfl) y' hfy'
      have hy_img : sat T V₂ (φ.map g) (f y) :=
        ih (pol := .pos) (s := y)
          ⟨fun x a hx => h.atomPos x a ⟨y, hsy, hx⟩,
           fun x a hx => h.atomNeg x a ⟨y, hsy, hx⟩,
           fun x hx => h.stepPres x ⟨y, hsy, hx⟩,
           fun x hx => h.outCover x (.inr ⟨y, hsy, hx⟩)⟩ (hs y hsy)
      exact (sat_resp T V₂ (φ.map g) heq).mp hy_img
    | neg =>
      intro hfs y hsy
      have hfy : sat T V₂ (φ.map g) (f y) := hfs (f y) (h.stepPres s (.inl rfl) y hsy)
      exact ih (pol := .neg) (s := y)
        ⟨fun x a hx => h.atomPos x a ⟨y, hsy, hx⟩,
         fun x a hx => h.atomNeg x a ⟨y, hsy, hx⟩,
         fun x hx => h.stepPres x (.inr ⟨y, hsy, hx⟩),
         fun x hx => h.outCover x ⟨y, hsy, hx⟩⟩ hfy

/-- Forward (positive polarity) localized transport. -/
theorem transport_pos {S : GSLT.{u}} {T : GSLT.{v}}
    {Atom₁ : Type uA} {Atom₂ : Type uB}
    {V₁ : Atom₁ → EquationPredicate S} {V₂ : Atom₂ → EquationPredicate T}
    {f : S.Term → T.Term} {g : Atom₁ → Atom₂}
    {φ : LocalFormula Atom₁} {s : S.Term}
    (h : LocalObligations S T V₁ V₂ f g .pos φ s) :
    sat S V₁ φ s → sat T V₂ (φ.map g) (f s) :=
  transport h

/-- Backward (negative polarity) localized transport. -/
theorem transport_neg {S : GSLT.{u}} {T : GSLT.{v}}
    {Atom₁ : Type uA} {Atom₂ : Type uB}
    {V₁ : Atom₁ → EquationPredicate S} {V₂ : Atom₂ → EquationPredicate T}
    {f : S.Term → T.Term} {g : Atom₁ → Atom₂}
    {φ : LocalFormula Atom₁} {s : S.Term}
    (h : LocalObligations S T V₁ V₂ f g .neg φ s) :
    sat T V₂ (φ.map g) (f s) → sat S V₁ φ s :=
  transport h

/-- Full bidirectional localized equivalence when both polarity obligations hold. -/
theorem transport_iff {S : GSLT.{u}} {T : GSLT.{v}}
    {Atom₁ : Type uA} {Atom₂ : Type uB}
    {V₁ : Atom₁ → EquationPredicate S} {V₂ : Atom₂ → EquationPredicate T}
    {f : S.Term → T.Term} {g : Atom₁ → Atom₂}
    {φ : LocalFormula Atom₁} {s : S.Term}
    (hpos : LocalObligations S T V₁ V₂ f g .pos φ s)
    (hneg : LocalObligations S T V₁ V₂ f g .neg φ s) :
    sat S V₁ φ s ↔ sat T V₂ (φ.map g) (f s) :=
  ⟨transport_pos hpos, transport_neg hneg⟩

/-- Exact localized polarity-sensitive hypotheses for point formulas (`is(point(t))`):
positive `is(point(t))` requires only local equation preservation, negative `is(point(t))`
requires only local equation reflection, positive `dia`/negative `box` require only
local step preservation, and positive `box`/negative `dia` require only local outgoing
coverage up to target equations. -/
structure PointObligations (S : GSLT.{u}) (T : GSLT.{v})
    (f : S.Term → T.Term) (pol : Polarity) (φ : PointFormula S) (s : S.Term) : Prop where
  eqPres : ∀ x t, NeedsEqPres S φ pol s x t → S.Equiv x t → T.Equiv (f x) (f t)
  eqRefl : ∀ x t, NeedsEqRefl S φ pol s x t → T.Equiv (f x) (f t) → S.Equiv x t
  stepPres : ∀ x, NeedsStepPres S φ pol s x → PreservesStepsAt S T f x
  outCover : ∀ x, NeedsOutCover S φ pol s x → CoversOutgoingAt S T f x

theorem PointObligations.toLocal {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {pol : Polarity} {φ : PointFormula S} {s : S.Term}
    (h : PointObligations S T f pol φ s) :
    LocalObligations S T (pointValuation S) (pointValuation T) f f pol φ s :=
  ⟨h.eqPres, h.eqRefl, h.stepPres, h.outCover⟩

/-- Unified polarity-sensitive localized transport for point formulas (`is(point(t))`). -/
theorem transport_point {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {pol : Polarity} {φ : PointFormula S} {s : S.Term}
    (h : PointObligations S T f pol φ s) :
    pol.implies (satPoint S φ s) (satPoint T (φ.map f) (f s)) :=
  transport h.toLocal

theorem transport_point_pos {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {φ : PointFormula S} {s : S.Term}
    (h : PointObligations S T f .pos φ s) :
    satPoint S φ s → satPoint T (φ.map f) (f s) :=
  transport_point h

theorem transport_point_neg {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {φ : PointFormula S} {s : S.Term}
    (h : PointObligations S T f .neg φ s) :
    satPoint T (φ.map f) (f s) → satPoint S φ s :=
  transport_point h

/-- Full bidirectional point-formula equivalence (including `not`, `dia`, `box`, `and`, `or`, `is`). -/
theorem transport_point_iff {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {φ : PointFormula S} {s : S.Term}
    (hpos : PointObligations S T f .pos φ s)
    (hneg : PointObligations S T f .neg φ s) :
    satPoint S φ s ↔ satPoint T (φ.map f) (f s) :=
  ⟨transport_point_pos hpos, transport_point_neg hneg⟩

/-- Direct corollary for the positive (negation-free) fragment
(`is(point(t))`, `top`, `bot`, `and`, `or`, `dia`, `box`):
NO equation reflection is required anywhere. -/
theorem transport_point_positive {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {φ : PointFormula S} {s : S.Term}
    (hpos : φ.isPositive = true)
    (heqPres : ∀ x t, NeedsEqPres S φ .pos s x t → S.Equiv x t → T.Equiv (f x) (f t))
    (hstepPres : ∀ x, NeedsStepPres S φ .pos s x → PreservesStepsAt S T f x)
    (houtCover : ∀ x, NeedsOutCover S φ .pos s x → CoversOutgoingAt S T f x) :
    satPoint S φ s → satPoint T (φ.map f) (f s) :=
  transport_point_pos
    ⟨heqPres,
     fun x t hx => False.elim (isPositive_no_atomNeg S hpos s x t hx),
     hstepPres,
     houtCover⟩

/-- Direct corollary for the existential-positive fragment (`is`, `top`, `bot`, `and`, `or`, `dia`):
requires ONLY local equation preservation and local step preservation (no reflection, no coverage). -/
theorem transport_point_existentialPositive {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {φ : PointFormula S} {s : S.Term}
    (hex : φ.isExistentialPositive = true)
    (heqPres : ∀ x t, NeedsEqPres S φ .pos s x t → S.Equiv x t → T.Equiv (f x) (f t))
    (hstepPres : ∀ x, NeedsStepPres S φ .pos s x → PreservesStepsAt S T f x) :
    satPoint S φ s → satPoint T (φ.map f) (f s) :=
  transport_point_positive (LocalFormula.isPositive_of_existentialPositive hex) heqPres hstepPres
    (fun x hx => False.elim (isExistentialPositive_no_outCover S hex s x hx))

/-- Direct corollary for the universal-positive fragment (`is`, `top`, `bot`, `and`, `or`, `box`):
requires ONLY local equation preservation and local outgoing coverage (no reflection, no step preservation). -/
theorem transport_point_universalPositive {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {φ : PointFormula S} {s : S.Term}
    (huniv : φ.isUniversalPositive = true)
    (heqPres : ∀ x t, NeedsEqPres S φ .pos s x t → S.Equiv x t → T.Equiv (f x) (f t))
    (houtCover : ∀ x, NeedsOutCover S φ .pos s x → CoversOutgoingAt S T f x) :
    satPoint S φ s → satPoint T (φ.map f) (f s) :=
  transport_point_positive (LocalFormula.isPositive_of_universalPositive huniv) heqPres
    (fun x hx => False.elim (isUniversalPositive_no_stepPres S huniv s x hx)) houtCover

/-- Bounded-cone bidirectional equivalence: if equation preservation and reflection hold
between every state in the `modalDepth`-bounded successor cone from `s` and every point
atom `t` occurring in `φ`, and step preservation and outgoing coverage hold strictly
inside that cone, then `(φ, s)` transports in both directions (including arbitrary `not`). -/
theorem transport_point_ofCone {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {φ : PointFormula S} {s : S.Term}
    (heq : ∀ x, StepWithin S φ.modalDepth s x → ∀ t, φ.OccursAtom t →
      (S.Equiv x t ↔ T.Equiv (f x) (f t)))
    (hstep : ∀ x, StepStrictWithin S φ.modalDepth s x → PreservesStepsAt S T f x)
    (hcov : ∀ x, StepStrictWithin S φ.modalDepth s x → CoversOutgoingAt S T f x) :
    satPoint S φ s ↔ satPoint T (φ.map f) (f s) :=
  transport_point_iff
    ⟨fun x t hx => (heq x (needsAtomPos_in_cone S φ .pos s x t hx) t
       (needsAtomPos_occurs S φ .pos s x t hx)).mp,
     fun x t hx => (heq x (needsAtomNeg_in_cone S φ .pos s x t hx) t
       (needsAtomNeg_occurs S φ .pos s x t hx)).mpr,
     fun x hx => hstep x (needsStepPres_in_strictCone S φ .pos s x hx),
     fun x hx => hcov x (needsOutCover_in_strictCone S φ .pos s x hx)⟩
    ⟨fun x t hx => (heq x (needsAtomPos_in_cone S φ .neg s x t hx) t
       (needsAtomPos_occurs S φ .neg s x t hx)).mp,
     fun x t hx => (heq x (needsAtomNeg_in_cone S φ .neg s x t hx) t
       (needsAtomNeg_occurs S φ .neg s x t hx)).mpr,
     fun x hx => hstep x (needsStepPres_in_strictCone S φ .neg s x hx),
     fun x hx => hcov x (needsOutCover_in_strictCone S φ .neg s x hx)⟩

/-- Step-closed region corollary: on any step-closed region `R` containing `s` where equations
against all terms `t` are preserved and reflected and steps are preserved and covered,
EVERY point formula transports bidirectionally at `s`. -/
theorem transport_point_ofStepClosed {S : GSLT.{u}} {T : GSLT.{v}} {f : S.Term → T.Term}
    {R : S.Term → Prop} {s : S.Term} (hs : R s) (closed : ∀ x y, R x → S.Step x y → R y)
    (heq : ∀ x, R x → ∀ t, S.Equiv x t ↔ T.Equiv (f x) (f t))
    (hstep : ∀ x, R x → PreservesStepsAt S T f x)
    (hcov : ∀ x, R x → CoversOutgoingAt S T f x)
    (φ : PointFormula S) :
    satPoint S φ s ↔ satPoint T (φ.map f) (f s) :=
  transport_point_ofCone
    (fun x hx t _ => heq x (stepWithin_of_stepClosed closed hs hx) t)
    (fun x hx => hstep x (stepStrictWithin_of_stepClosed closed hs hx))
    (fun x hx => hcov x (stepStrictWithin_of_stepClosed closed hs hx))

/-! ## Section 5: Exact bridges to `HennessyMilner.Formula` and `ModalReceipts.Question` -/

/-- Embed a `ModalReceipts.Question` (`HennessyMilner.Formula Atom Unit`) into `LocalFormula`. -/
def ofQuestion {Atom : Type uA} : ModalReceipts.Question Atom → LocalFormula Atom
  | .top => .top
  | .atom a => .atom a
  | .conj p q => .and (ofQuestion p) (ofQuestion q)
  | .neg p => .not (ofQuestion p)
  | .dia () p => .dia (ofQuestion p)

/-- Translate a `LocalFormula` into `ModalReceipts.Question` via the existing De Morgan
macros `ModalReceipts.either` and `ModalReceipts.every`. -/
def toQuestion {Atom : Type uA} : LocalFormula Atom → ModalReceipts.Question Atom
  | .atom a => .atom a
  | .top => .top
  | .bot => .neg .top
  | .and φ ψ => .conj (toQuestion φ) (toQuestion ψ)
  | .or φ ψ => ModalReceipts.either (toQuestion φ) (toQuestion ψ)
  | .not φ => .neg (toQuestion φ)
  | .dia φ => .dia () (toQuestion φ)
  | .box φ => ModalReceipts.every (toQuestion φ)

theorem ofQuestion_map {Atom₁ : Type uA} {Atom₂ : Type uB} (g : Atom₁ → Atom₂)
    (q : ModalReceipts.Question Atom₁) :
    ofQuestion (q.map g id) = (ofQuestion q).map g := by
  induction q with
  | top | atom _ => rfl
  | conj _ _ ih₁ ih₂ => simp [HennessyMilner.Formula.map, ofQuestion, LocalFormula.map, ih₁, ih₂]
  | neg _ ih => simp [HennessyMilner.Formula.map, ofQuestion, LocalFormula.map, ih]
  | dia u _ ih =>
    cases u
    simp [HennessyMilner.Formula.map, ofQuestion, LocalFormula.map, ih]

theorem toQuestion_map {Atom₁ : Type uA} {Atom₂ : Type uB} (g : Atom₁ → Atom₂)
    (φ : LocalFormula Atom₁) :
    (toQuestion φ).map g id = toQuestion (φ.map g) := by
  induction φ with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [toQuestion, LocalFormula.map, HennessyMilner.Formula.map, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    simp [toQuestion, LocalFormula.map, ModalReceipts.either, HennessyMilner.Formula.map, ih₁, ih₂]
  | not _ ih => simp [toQuestion, LocalFormula.map, HennessyMilner.Formula.map, ih]
  | dia _ ih => simp [toQuestion, LocalFormula.map, HennessyMilner.Formula.map, ih]
  | box _ ih =>
    simp [toQuestion, LocalFormula.map, ModalReceipts.every, HennessyMilner.Formula.map, ih]

/-- Constructive semantic agreement between `LocalFormula.sat` and `IndexedOperational.logic`. -/
theorem sat_ofQuestion_iff (S : GSLT.{u}) {Atom : Type uA} (V : Atom → EquationPredicate S)
    (q : ModalReceipts.Question Atom) (x : S.Term) :
    sat S V (ofQuestion q) x ↔ (logic V).sat q x := by
  induction q generalizing x with
  | top | atom _ => exact Iff.rfl
  | conj _ _ ih₁ ih₂ => exact and_congr (ih₁ x) (ih₂ x)
  | neg _ ih => exact not_congr (ih x)
  | dia u _ ih =>
    cases u
    exact exists_congr fun y => and_congr_right fun _ => ih y

/-- Semantic agreement between `LocalFormula.sat` and `ModalReceipts.Question`
(`either`/`every` De Morgan encodings), universe-polymorphic over any `S : GSLT.{u}`. -/
theorem sat_toQuestion_iff (S : GSLT.{u}) {Atom : Type uA} (V : Atom → EquationPredicate S)
    (φ : LocalFormula Atom) (x : S.Term) :
    sat S V φ x ↔ (logic V).sat (toQuestion φ) x := by
  induction φ generalizing x with
  | atom _ | top => exact Iff.rfl
  | bot => simp [sat, toQuestion, HennessyMilner.System.sat]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ x) (ih₂ x)
  | or _ _ ih₁ ih₂ =>
    simp only [sat, toQuestion, ModalReceipts.either, HennessyMilner.System.sat, ih₁ x, ih₂ x]
    tauto
  | not _ ih => exact not_congr (ih x)
  | dia _ ih => exact exists_congr fun y => and_congr_right fun _ => ih y
  | box φ ih =>
    change (∀ y, S.Step x y → sat S V φ y) ↔ ¬ ∃ y, S.Step x y ∧ ¬ (logic V).sat (toQuestion φ) y
    simp only [ih, not_exists, not_and, Classical.not_not]

/-- `toQuestion` followed by `ofQuestion` preserves exact positive atomic obligations. -/
theorem needsAtomPos_ofQuestion_toQuestion (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) (a : Atom) :
    NeedsAtomPos S (ofQuestion (toQuestion φ)) pol s x a ↔ NeedsAtomPos S φ pol s x a := by
  induction φ generalizing pol s with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => exact or_congr (ih₁ pol s) (ih₂ pol s)
  | or _ _ ih₁ ih₂ =>
    change NeedsAtomPos S (ofQuestion (toQuestion _)) pol.flip.flip s x a ∨
        NeedsAtomPos S (ofQuestion (toQuestion _)) pol.flip.flip s x a ↔ _
    rw [Polarity.flip_flip]
    exact or_congr (ih₁ pol s) (ih₂ pol s)
  | not _ ih => exact ih pol.flip s
  | dia _ ih => exact exists_congr fun y => and_congr_right fun _ => ih pol y
  | box _ ih =>
    change (∃ y, S.Step s y ∧ NeedsAtomPos S (ofQuestion (toQuestion _)) pol.flip.flip y x a) ↔ _
    rw [Polarity.flip_flip]
    exact exists_congr fun y => and_congr_right fun _ => ih pol y

/-- `toQuestion` followed by `ofQuestion` preserves exact negative atomic obligations. -/
theorem needsAtomNeg_ofQuestion_toQuestion (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) (a : Atom) :
    NeedsAtomNeg S (ofQuestion (toQuestion φ)) pol s x a ↔ NeedsAtomNeg S φ pol s x a :=
  (needsAtomNeg_iff_flip ..).trans <|
    (needsAtomPos_ofQuestion_toQuestion S φ pol.flip s x a).trans (needsAtomNeg_iff_flip ..).symm

/-- `toQuestion` followed by `ofQuestion` preserves exact step-preservation obligations. -/
theorem needsStepPres_ofQuestion_toQuestion (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) :
    NeedsStepPres S (ofQuestion (toQuestion φ)) pol s x ↔ NeedsStepPres S φ pol s x := by
  induction φ generalizing pol s with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => exact or_congr (ih₁ pol s) (ih₂ pol s)
  | or _ _ ih₁ ih₂ =>
    change NeedsStepPres S (ofQuestion (toQuestion _)) pol.flip.flip s x ∨
        NeedsStepPres S (ofQuestion (toQuestion _)) pol.flip.flip s x ↔ _
    rw [Polarity.flip_flip]
    exact or_congr (ih₁ pol s) (ih₂ pol s)
  | not _ ih => exact ih pol.flip s
  | dia _ ih =>
    cases pol
    · exact or_congr_right (exists_congr fun y => and_congr_right fun _ => ih .pos y)
    · exact exists_congr fun y => and_congr_right fun _ => ih .neg y
  | box _ ih =>
    cases pol
    · change (∃ y, S.Step s y ∧ NeedsStepPres S (ofQuestion (toQuestion _)) .pos y x) ↔ _
      exact exists_congr fun y => and_congr_right fun _ => ih .pos y
    · change (x = s ∨ ∃ y, S.Step s y ∧ NeedsStepPres S (ofQuestion (toQuestion _)) .neg y x) ↔ _
      exact or_congr_right (exists_congr fun y => and_congr_right fun _ => ih .neg y)

/-- `toQuestion` followed by `ofQuestion` preserves exact outgoing-coverage obligations. -/
theorem needsOutCover_ofQuestion_toQuestion (S : GSLT.{u}) {Atom : Type uA}
    (φ : LocalFormula Atom) (pol : Polarity) (s x : S.Term) :
    NeedsOutCover S (ofQuestion (toQuestion φ)) pol s x ↔ NeedsOutCover S φ pol s x :=
  (needsOutCover_iff_flip ..).trans <|
    (needsStepPres_ofQuestion_toQuestion S φ pol.flip s x).trans (needsOutCover_iff_flip ..).symm

/-- Localized polarity-sensitive transport directly on `ModalReceipts.Question` /
`IndexedOperational.logic`. -/
theorem transport_question {S : GSLT.{u}} {T : GSLT.{v}}
    {Atom₁ : Type uA} {Atom₂ : Type uB}
    {V₁ : Atom₁ → EquationPredicate S} {V₂ : Atom₂ → EquationPredicate T}
    {f : S.Term → T.Term} {g : Atom₁ → Atom₂}
    {pol : Polarity} {q : ModalReceipts.Question Atom₁} {s : S.Term}
    (h : LocalObligations S T V₁ V₂ f g pol (ofQuestion q) s) :
    pol.implies ((logic V₁).sat q s) ((logic V₂).sat (q.map g id) (f s)) := by
  have ht := transport h
  cases pol with
  | pos =>
    intro hs
    exact (sat_ofQuestion_iff T V₂ (q.map g id) (f s)).mp
      (ofQuestion_map g q ▸ ht ((sat_ofQuestion_iff S V₁ q s).mpr hs))
  | neg =>
    intro hfs
    exact (sat_ofQuestion_iff S V₁ q s).mp
      (ht (ofQuestion_map g q ▸ (sat_ofQuestion_iff T V₂ (q.map g id) (f s)).mpr hfs))

/-- Localized polarity-sensitive transport directly on `ModalReceipts.Question S.Term`
with atomic `ModalReceipts.point` tests. -/
theorem transport_question_point {S T : GSLT.{0}} {f : S.Term → T.Term}
    {pol : Polarity} {q : ModalReceipts.Question S.Term} {s : S.Term}
    (h : PointObligations S T f pol (ofQuestion q) s) :
    pol.implies ((logic (ModalReceipts.point S)).sat q s)
      ((logic (ModalReceipts.point T)).sat (q.map f id) (f s)) :=
  transport_question h.toLocal

/-! ## Section 6: Direct instantiations for contextual GSLT compilation -/

/-- Any finite sound source successor list whose image satisfies `B.coverage` yields
local outgoing coverage `CoversOutgoingAt` at `x`. -/
theorem coversOutgoingAt_of_program_coverage {A B : Program} (f : A.State → B.State)
    {x : A.State} (rows : List A.State)
    (sound : ∀ z ∈ rows, A.sourceGraph.Step x z)
    (targetCover : B.coverage (f x) (rows.map f)) :
    CoversOutgoingAt A.sourceGraph B.sourceGraph f x := by
  intro y' hstep
  obtain ⟨w, hmem, heq⟩ := (B.coverage_iff (f x) (rows.map f)).mp targetCover y' hstep
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
  exact ⟨z, sound z hz, B.sourceGraph.equations.iseqv.symm heq⟩

/-- Local step preservation at `x` for an arbitrary state map `f : A.State → B.State`,
requiring only local equation preservation on conversions adjacent to raw edges leaving
states equivalent to `x` and edge-level step preservation on those raw edges. -/
theorem preservesStepsAt_of_local_edges {A B : Program} (f : A.State → B.State)
    {x : A.State}
    (hleft : ∀ l, A.sourceGraph.Equiv x l → B.sourceGraph.Equiv (f x) (f l))
    (hedges : ∀ l r, A.sourceGraph.Equiv x l → PathPremises.Edge A.view A.closed l r →
      B.sourceGraph.Step (f l) (f r))
    (hright : ∀ l r y, A.sourceGraph.Equiv x l → PathPremises.Edge A.view A.closed l r →
      A.sourceGraph.Equiv r y → B.sourceGraph.Equiv (f r) (f y)) :
    PreservesStepsAt A.sourceGraph B.sourceGraph f x :=
  fun y ⟨l, r, before, edge, after⟩ =>
    (Program.Reading.one B).around
      (hleft l before)
      (hedges l r before edge)
      (hright l r y before edge after)

/-- Local step preservation at `x` for a typed `ActionOf A B` carrying `Positive.Preserves a R`,
discharging the adjacent conversions via `hpres.conversion`. -/
theorem preservesStepsAt_of_preserves_local_edges {A B : Program} {a : ActionOf A B}
    {R : Program.Reading B} (hpres : Positive.Preserves a R) {x : A.State}
    (hedges : ∀ l r, A.sourceGraph.Equiv x l → PathPremises.Edge A.view A.closed l r →
      B.sourceGraph.Step (a.state l) (a.state r)) :
    PreservesStepsAt A.sourceGraph B.sourceGraph a.state x :=
  preservesStepsAt_of_local_edges a.state
    (fun _ before => hpres.conversion before)
    hedges
    (fun _ _ _ _ _ after => hpres.conversion after)

/-- A single-step `Positive.Preserves a (.one B)` preserves steps at every source state. -/
theorem preserves_one_preservesStepsAt {A B : Program} {a : ActionOf A B}
    (hpres : Positive.Preserves a (.one B)) (x : A.State) :
    PreservesStepsAt A.sourceGraph B.sourceGraph a.state x :=
  fun _ go => hpres.step go

/-- A single-step `PositiveImages a (.one B)` preserves steps at every source state. -/
theorem positiveImages_one_preservesStepsAt {A B : Program} {a : ActionOf A B}
    (h : PositiveImages a (.one B)) (x : A.State) :
    PreservesStepsAt A.sourceGraph B.sourceGraph a.state x :=
  preserves_one_preservesStepsAt (Positive.atScale h) x

/-- Direct localized polarity-sensitive transport for a typed `ActionOf A B`
carrying `Positive.Preserves a R` (even when `R = .any B` allows erasing or expanding
steps outside the required cone): equation preservation is discharged via `hpres.conversion`. -/
theorem actionOf_transport_point {A B : Program} {a : ActionOf A B}
    {R : Program.Reading B} (hpres : Positive.Preserves a R)
    {pol : Polarity} {φ : PointFormula A.sourceGraph} {s : A.State}
    (heqRefl : ∀ x t, NeedsEqRefl A.sourceGraph φ pol s x t →
      B.sourceGraph.Equiv (a.state x) (a.state t) → A.sourceGraph.Equiv x t)
    (hstepPres : ∀ x, NeedsStepPres A.sourceGraph φ pol s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (houtCover : ∀ x, NeedsOutCover A.sourceGraph φ pol s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x) :
    pol.implies (satPoint A.sourceGraph φ s) (satPoint B.sourceGraph (φ.map a.state) (a.state s)) :=
  transport_point
    ⟨fun _ _ _ => hpres.conversion, heqRefl, hstepPres, houtCover⟩

/-- Localized `ModalReceipts.Question` point-formula transport along a typed `ActionOf A B`
carrying `Positive.Preserves a R`. -/
theorem actionOf_transport_question_point {A B : Program} {a : ActionOf A B}
    {R : Program.Reading B} (hpres : Positive.Preserves a R)
    {pol : Polarity} {q : ModalReceipts.Question A.State} {s : A.State}
    (heqRefl : ∀ x t, NeedsEqRefl A.sourceGraph (ofQuestion q) pol s x t →
      B.sourceGraph.Equiv (a.state x) (a.state t) → A.sourceGraph.Equiv x t)
    (hstepPres : ∀ x, NeedsStepPres A.sourceGraph (ofQuestion q) pol s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (houtCover : ∀ x, NeedsOutCover A.sourceGraph (ofQuestion q) pol s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x) :
    pol.implies
      ((logic (ModalReceipts.point A.sourceGraph)).sat q s)
      ((logic (ModalReceipts.point B.sourceGraph)).sat (q.map a.state id) (a.state s)) :=
  transport_question_point
    ⟨fun _ _ _ => hpres.conversion, heqRefl, hstepPres, houtCover⟩

/-- Positive-fragment transport along `ActionOf A B` with `Positive.Preserves a R`:
requires ONLY local step preservation on positive `dia` sites and local outgoing coverage
on positive `box` sites. -/
theorem actionOf_transport_point_positive {A B : Program} {a : ActionOf A B}
    {R : Program.Reading B} (hpres : Positive.Preserves a R)
    {φ : PointFormula A.sourceGraph} {s : A.State}
    (hpos : φ.isPositive = true)
    (hstepPres : ∀ x, NeedsStepPres A.sourceGraph φ .pos s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (houtCover : ∀ x, NeedsOutCover A.sourceGraph φ .pos s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x) :
    satPoint A.sourceGraph φ s → satPoint B.sourceGraph (φ.map a.state) (a.state s) :=
  transport_point_positive hpos (fun _ _ _ => hpres.conversion) hstepPres houtCover

/-- Bidirectional point-formula equivalence along `ActionOf A B` with `Positive.Preserves a R`. -/
theorem actionOf_transport_point_iff {A B : Program} {a : ActionOf A B}
    {R : Program.Reading B} (hpres : Positive.Preserves a R)
    {φ : PointFormula A.sourceGraph} {s : A.State}
    (heqReflPos : ∀ x t, NeedsEqRefl A.sourceGraph φ .pos s x t →
      B.sourceGraph.Equiv (a.state x) (a.state t) → A.sourceGraph.Equiv x t)
    (heqReflNeg : ∀ x t, NeedsEqRefl A.sourceGraph φ .neg s x t →
      B.sourceGraph.Equiv (a.state x) (a.state t) → A.sourceGraph.Equiv x t)
    (hstepPresPos : ∀ x, NeedsStepPres A.sourceGraph φ .pos s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (hstepPresNeg : ∀ x, NeedsStepPres A.sourceGraph φ .neg s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (houtCoverPos : ∀ x, NeedsOutCover A.sourceGraph φ .pos s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x)
    (houtCoverNeg : ∀ x, NeedsOutCover A.sourceGraph φ .neg s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x) :
    satPoint A.sourceGraph φ s ↔ satPoint B.sourceGraph (φ.map a.state) (a.state s) :=
  ⟨actionOf_transport_point hpres heqReflPos hstepPresPos houtCoverPos,
   actionOf_transport_point hpres heqReflNeg hstepPresNeg houtCoverNeg⟩

/-- Single-hop `PositiveImages a R` corollary via `Positive.atScale`. -/
theorem positiveImages_transport_point {A B : Program} {a : ActionOf A B}
    {R : Program.Reading B} (h : PositiveImages a R)
    {pol : Polarity} {φ : PointFormula A.sourceGraph} {s : A.State}
    (heqRefl : ∀ x t, NeedsEqRefl A.sourceGraph φ pol s x t →
      B.sourceGraph.Equiv (a.state x) (a.state t) → A.sourceGraph.Equiv x t)
    (hstepPres : ∀ x, NeedsStepPres A.sourceGraph φ pol s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (houtCover : ∀ x, NeedsOutCover A.sourceGraph φ pol s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x) :
    pol.implies (satPoint A.sourceGraph φ s) (satPoint B.sourceGraph (φ.map a.state) (a.state s)) :=
  actionOf_transport_point (Positive.atScale h) heqRefl hstepPres houtCover

/-- Multi-hop `Positive.Route a` corollary via `Positive.Route.preserves`. -/
theorem route_transport_point {A B : Program} {a : ActionOf A B}
    (hroute : Positive.Route a)
    {pol : Polarity} {φ : PointFormula A.sourceGraph} {s : A.State}
    (heqRefl : ∀ x t, NeedsEqRefl A.sourceGraph φ pol s x t →
      B.sourceGraph.Equiv (a.state x) (a.state t) → A.sourceGraph.Equiv x t)
    (hstepPres : ∀ x, NeedsStepPres A.sourceGraph φ pol s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (houtCover : ∀ x, NeedsOutCover A.sourceGraph φ pol s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x) :
    pol.implies (satPoint A.sourceGraph φ s) (satPoint B.sourceGraph (φ.map a.state) (a.state s)) :=
  actionOf_transport_point hroute.preserves heqRefl hstepPres houtCover

/-- Positive-fragment multi-hop `Positive.Route a` corollary. -/
theorem route_transport_point_positive {A B : Program} {a : ActionOf A B}
    (hroute : Positive.Route a)
    {φ : PointFormula A.sourceGraph} {s : A.State}
    (hpos : φ.isPositive = true)
    (hstepPres : ∀ x, NeedsStepPres A.sourceGraph φ .pos s x →
      PreservesStepsAt A.sourceGraph B.sourceGraph a.state x)
    (houtCover : ∀ x, NeedsOutCover A.sourceGraph φ .pos s x →
      CoversOutgoingAt A.sourceGraph B.sourceGraph a.state x) :
    satPoint A.sourceGraph φ s → satPoint B.sourceGraph (φ.map a.state) (a.state s) :=
  actionOf_transport_point_positive hroute.preserves hpos hstepPres houtCover

/-- Presented family arrow `F.action u` corollary via `Positive.Family.preserves`. -/
theorem family_transport_point {J : Type} [SmallCategory J] [DecidableEq J]
    {P : PresentedRoutes.Presentation J} (F : Positive.Family P) (free : P.Free)
    {i j : J} (u : i ⟶ j)
    {pol : Polarity} {φ : PointFormula (F.input i).program.sourceGraph}
    {s : (F.input i).program.State}
    (heqRefl : ∀ x t, NeedsEqRefl (F.input i).program.sourceGraph φ pol s x t →
      (F.input j).program.sourceGraph.Equiv ((F.action u).state x) ((F.action u).state t) →
        (F.input i).program.sourceGraph.Equiv x t)
    (hstepPres : ∀ x, NeedsStepPres (F.input i).program.sourceGraph φ pol s x →
      PreservesStepsAt (F.input i).program.sourceGraph (F.input j).program.sourceGraph
        (F.action u).state x)
    (houtCover : ∀ x, NeedsOutCover (F.input i).program.sourceGraph φ pol s x →
      CoversOutgoingAt (F.input i).program.sourceGraph (F.input j).program.sourceGraph
        (F.action u).state x) :
    pol.implies (satPoint (F.input i).program.sourceGraph φ s)
      (satPoint (F.input j).program.sourceGraph (φ.map (F.action u).state)
        ((F.action u).state s)) :=
  actionOf_transport_point (Positive.Family.preserves F free u) heqRefl hstepPres houtCover

/-- Positive-fragment corollary along any composite arrow `F.action u` of a `Positive.Family`. -/
theorem family_transport_point_positive {J : Type} [SmallCategory J] [DecidableEq J]
    {P : PresentedRoutes.Presentation J} (F : Positive.Family P) (free : P.Free)
    {i j : J} (u : i ⟶ j)
    {φ : PointFormula (F.input i).program.sourceGraph}
    {s : (F.input i).program.State}
    (hpos : φ.isPositive = true)
    (hstepPres : ∀ x, NeedsStepPres (F.input i).program.sourceGraph φ .pos s x →
      PreservesStepsAt (F.input i).program.sourceGraph (F.input j).program.sourceGraph
        (F.action u).state x)
    (houtCover : ∀ x, NeedsOutCover (F.input i).program.sourceGraph φ .pos s x →
      CoversOutgoingAt (F.input i).program.sourceGraph (F.input j).program.sourceGraph
        (F.action u).state x) :
    satPoint (F.input i).program.sourceGraph φ s →
      satPoint (F.input j).program.sourceGraph (φ.map (F.action u).state)
        ((F.action u).state s) :=
  actionOf_transport_point_positive (Positive.Family.preserves F free u) hpos hstepPres houtCover

/-- Exact equivalence between `Projection.outgoing x` and `CoversOutgoingAt` at `x`. -/
theorem projection_outgoing_iff_coversOutgoingAt {A B : Submission} (f : Projection A B)
    (x : A.program.State) :
    f.outgoing x ↔ CoversOutgoingAt A.program.sourceGraph B.program.sourceGraph f.point x := by
  constructor
  · intro hout y' hstep
    obtain ⟨w, ok⟩ := (B.program.verifies .contraction (f.point x) y').mpr hstep
    obtain ⟨z, edge, conv⟩ := hout y' w ok
    exact ⟨z, (A.program.verifies .contraction x z).mp edge,
      (B.program.converts_iff (f.point z) y').mp conv⟩
  · intro hcov y' w ok
    obtain ⟨z, step, eqv⟩ := hcov y' ((B.program.verifies .contraction (f.point x) y').mp ⟨w, ok⟩)
    exact ⟨z, (A.program.verifies .contraction x z).mpr step,
      (B.program.converts_iff (f.point z) y').mpr eqv⟩

/-- A global `CoverageCertificate` discharges `CoversOutgoingAt` at every source state. -/
theorem coverageCertificate_coversOutgoingAt {A B : Submission} {f : Projection A B}
    (c : CoverageCertificate f) (x : A.program.State) :
    CoversOutgoingAt A.program.sourceGraph B.program.sourceGraph f.point x :=
  (projection_outgoing_iff_coversOutgoingAt f x).mp (c.outgoing x)

/-- Direct localized polarity-sensitive point-formula transport along a `Projection A B`:
equation preservation is automatically discharged by `f.preserves`. -/
theorem projection_transport_point {A B : Submission} (f : Projection A B)
    {pol : Polarity} {φ : PointFormula A.program.sourceGraph} {s : A.program.State}
    (heqRefl : ∀ x t, NeedsEqRefl A.program.sourceGraph φ pol s x t →
      B.program.sourceGraph.Equiv (f.point x) (f.point t) → A.program.sourceGraph.Equiv x t)
    (hstepPres : ∀ x, NeedsStepPres A.program.sourceGraph φ pol s x →
      PreservesStepsAt A.program.sourceGraph B.program.sourceGraph f.point x)
    (houtCover : ∀ x, NeedsOutCover A.program.sourceGraph φ pol s x →
      CoversOutgoingAt A.program.sourceGraph B.program.sourceGraph f.point x) :
    pol.implies (satPoint A.program.sourceGraph φ s)
      (satPoint B.program.sourceGraph (φ.map f.point) (f.point s)) :=
  transport_point ⟨fun _ _ _ => f.preserves, heqRefl, hstepPres, houtCover⟩

/-- Positive-fragment transport along `Projection A B`. -/
theorem projection_transport_point_positive {A B : Submission} (f : Projection A B)
    {φ : PointFormula A.program.sourceGraph} {s : A.program.State}
    (hpos : φ.isPositive = true)
    (hstepPres : ∀ x, NeedsStepPres A.program.sourceGraph φ .pos s x →
      PreservesStepsAt A.program.sourceGraph B.program.sourceGraph f.point x)
    (houtCover : ∀ x, NeedsOutCover A.program.sourceGraph φ .pos s x →
      CoversOutgoingAt A.program.sourceGraph B.program.sourceGraph f.point x) :
    satPoint A.program.sourceGraph φ s →
      satPoint B.program.sourceGraph (φ.map f.point) (f.point s) :=
  transport_point_positive hpos (fun _ _ _ => f.preserves) hstepPres houtCover

/-- Full bidirectional point-formula transport along a `Projection A B` with
global step preservation (`f.preservesSteps`), `CoverageCertificate`, and `reflectsEquations`. -/
theorem projection_transport_point_iff_of_certificate {A B : Submission} {f : Projection A B}
    (one : f.preservesSteps) (c : CoverageCertificate f) (hrefl : reflectsEquations f)
    (φ : PointFormula A.program.sourceGraph) (s : A.program.State) :
    satPoint A.program.sourceGraph φ s ↔
      satPoint B.program.sourceGraph (φ.map f.point) (f.point s) := by
  have hStep : ∀ x, PreservesStepsAt A.program.sourceGraph B.program.sourceGraph f.point x :=
    fun _ _ h => (f.operational one).mapStep h
  have hCov : ∀ x, CoversOutgoingAt A.program.sourceGraph B.program.sourceGraph f.point x :=
    coverageCertificate_coversOutgoingAt c
  have hRefl : ∀ x t, B.program.sourceGraph.Equiv (f.point x) (f.point t) →
      A.program.sourceGraph.Equiv x t :=
    (reflectsEquations_iff_equiv f).mp hrefl
  exact transport_point_iff
    ⟨fun _ _ _ => f.preserves, fun x t _ => hRefl x t, fun x _ => hStep x, fun x _ => hCov x⟩
    ⟨fun _ _ _ => f.preserves, fun x t _ => hRefl x t, fun x _ => hStep x, fun x _ => hCov x⟩

/-- Localized `ModalReceipts.Question` point-formula transport along a `Projection A B`. -/
theorem projection_transport_question_point {A B : Submission} (f : Projection A B)
    {pol : Polarity} {q : ModalReceipts.Question A.program.State} {s : A.program.State}
    (heqRefl : ∀ x t, NeedsEqRefl A.program.sourceGraph (ofQuestion q) pol s x t →
      B.program.sourceGraph.Equiv (f.point x) (f.point t) → A.program.sourceGraph.Equiv x t)
    (hstepPres : ∀ x, NeedsStepPres A.program.sourceGraph (ofQuestion q) pol s x →
      PreservesStepsAt A.program.sourceGraph B.program.sourceGraph f.point x)
    (houtCover : ∀ x, NeedsOutCover A.program.sourceGraph (ofQuestion q) pol s x →
      CoversOutgoingAt A.program.sourceGraph B.program.sourceGraph f.point x) :
    pol.implies
      ((logic (ModalReceipts.point A.program.sourceGraph)).sat q s)
      ((logic (ModalReceipts.point B.program.sourceGraph)).sat (q.map f.point id) (f.point s)) :=
  transport_question_point ⟨fun _ _ _ => f.preserves, heqRefl, hstepPres, houtCover⟩

/-! ## Section 7: Concrete control and separation witnesses -/

namespace Controls

/-- Construct a `GSLT` whose equivalence is the kernel of `key` and whose rewrite
relation factors through `key`. -/
def mkKernelGSLT {α β : Type} (key : α → β) (rel : β → β → Prop) : GSLT.{0} where
  Term := α
  equations :=
    { r := fun x y => key x = key y
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  rewrites x y := rel (key x) (key y)
  rewrites_resp_left h hstep := ⟨_, h ▸ hstep, rfl⟩
  rewrites_resp_right hstep h := h ▸ hstep

/-- Construct a `GSLT` with discrete equality (`Eq`) and an arbitrary transition relation. -/
def mkDiscreteGSLT {α : Type} (rel : α → α → Prop) : GSLT.{0} where
  Term := α
  equations := ⟨Eq, eq_equivalence⟩
  rewrites := rel
  rewrites_resp_left h hstep := ⟨_, h ▸ hstep, rfl⟩
  rewrites_resp_right hstep h := h ▸ hstep

@[simp]
theorem mkKernelGSLT_equiv {α β : Type} (key : α → β) (rel : β → β → Prop) (x y : α) :
    (mkKernelGSLT key rel).Equiv x y ↔ key x = key y := Iff.rfl

@[simp]
theorem mkKernelGSLT_step {α β : Type} (key : α → β) (rel : β → β → Prop) (x y : α) :
    (mkKernelGSLT key rel).Step x y ↔ rel (key x) (key y) := Iff.rfl

@[simp]
theorem mkDiscreteGSLT_equiv {α : Type} (rel : α → α → Prop) (x y : α) :
    (mkDiscreteGSLT rel).Equiv x y ↔ x = y := Iff.rfl

@[simp]
theorem mkDiscreteGSLT_step {α : Type} (rel : α → α → Prop) (x y : α) :
    (mkDiscreteGSLT rel).Step x y ↔ rel x y := Iff.rfl

/-! ### Control 1: Erasure (missing local step preservation) -/

namespace Erasure

inductive State : Type where
  | a | b | c | d
  deriving DecidableEq

def srcRel : State → State → Prop
  | .a, .b => True
  | .c, .d => True
  | _, _ => False

def dstRel : State → State → Prop
  | .c, .d => True
  | _, _ => False

def src : GSLT.{0} := mkDiscreteGSLT srcRel
def dst : GSLT.{0} := mkDiscreteGSLT dstRel

theorem eq_pres_and_refl (x y : State) : src.Equiv x y ↔ dst.Equiv x y := Iff.rfl

theorem global_outCover (x : State) : CoversOutgoingAt src dst (fun s : State => s) x := by
  intro y' hstep
  cases x <;> cases y' <;> simp [dst, dstRel] at hstep
  exact ⟨.d, trivial, rfl⟩

theorem local_stepPres_at_c : PreservesStepsAt src dst (fun s : State => s) .c := by
  intro y hstep
  cases y <;> simp [src, dst, srcRel, dstRel] at hstep ⊢

theorem missing_stepPres_at_a : ¬ PreservesStepsAt src dst (fun s : State => s) .a := by
  intro h
  exact h .b trivial

theorem positive_dia_fails_at_a :
    satPoint src (.dia (.is .b)) .a ∧
    ¬ satPoint dst ((LocalFormula.dia (.is .b)).map (fun s : State => s)) .a := by
  refine ⟨⟨.b, trivial, rfl⟩, ?_⟩
  rintro ⟨y, hstep, _⟩
  cases y <;> simp [dst, dstRel] at hstep

theorem negative_box_fails_at_a :
    satPoint dst ((LocalFormula.box (.is .c)).map (fun s : State => s)) .a ∧
    ¬ satPoint src (.box (.is .c)) .a := by
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases y <;> simp [dst, dstRel] at hstep
  · intro h
    have hbc : State.b = .c := h .b trivial
    cases hbc

theorem positive_dia_succeeds_at_c :
    satPoint src (.dia (.is .d)) .c ∧
    satPoint dst ((LocalFormula.dia (.is .d)).map (fun s : State => s)) .c := by
  have hs : satPoint src (.dia (.is .d)) .c := ⟨.d, trivial, rfl⟩
  refine ⟨hs, transport_point_existentialPositive (S := src) (T := dst) (f := fun s : State => s)
    (φ := LocalFormula.dia (.is State.d)) rfl (fun _ _ _ h => h) ?_ hs⟩
  rintro x (rfl | ⟨y, _, hy⟩)
  · exact local_stepPres_at_c
  · exact False.elim hy

end Erasure

/-! ### Control 2: Missing local outgoing coverage -/

namespace MissingCoverage

inductive State : Type where
  | a | b | c
  deriving DecidableEq

def srcRel : State → State → Prop
  | .a, .b => True
  | _, _ => False

def dstRel : State → State → Prop
  | .a, .b => True
  | .a, .c => True
  | _, _ => False

def src : GSLT.{0} := mkDiscreteGSLT srcRel
def dst : GSLT.{0} := mkDiscreteGSLT dstRel

theorem eq_pres_and_refl (x y : State) : src.Equiv x y ↔ dst.Equiv x y := Iff.rfl

theorem global_stepPres (x : State) : PreservesStepsAt src dst (fun s : State => s) x := by
  intro y hstep
  cases x <;> cases y <;> simp [src, dst, srcRel, dstRel] at hstep ⊢

theorem missing_outCover_at_a : ¬ CoversOutgoingAt src dst (fun s : State => s) .a := by
  intro h
  obtain ⟨y, hstep, heq⟩ := h .c trivial
  cases y <;> simp [src, dst, srcRel] at hstep heq

theorem positive_box_fails_at_a :
    satPoint src (.box (.is .b)) .a ∧
    ¬ satPoint dst ((LocalFormula.box (.is .b)).map (fun s : State => s)) .a := by
  refine ⟨?_, ?_⟩
  · intro y hstep
    cases y <;> simp [src, srcRel] at hstep
    rfl
  · intro h
    have hcb : State.c = .b := h .c trivial
    cases hcb

theorem negative_dia_fails_at_a :
    satPoint dst ((LocalFormula.dia (.is .c)).map (fun s : State => s)) .a ∧
    ¬ satPoint src (.dia (.is .c)) .a := by
  refine ⟨⟨.c, trivial, rfl⟩, ?_⟩
  rintro ⟨y, hstep, heq⟩
  cases y <;> simp [sat, pointValuation, src, srcRel] at hstep heq

theorem positive_dia_succeeds_at_a :
    satPoint src (.dia (.is .b)) .a ∧
    satPoint dst ((LocalFormula.dia (.is .b)).map (fun s : State => s)) .a := by
  have hs : satPoint src (.dia (.is .b)) .a := ⟨.b, trivial, rfl⟩
  exact ⟨hs, transport_point_existentialPositive (S := src) (T := dst) (f := fun s : State => s)
    (φ := LocalFormula.dia (.is State.b)) rfl (fun _ _ _ h => h)
    (fun x _ => global_stepPres x) hs⟩

end MissingCoverage

/-! ### Control 3: Missing local equation reflection -/

namespace MissingReflection

inductive State : Type where
  | a | b
  deriving DecidableEq

def src : GSLT.{0} := mkDiscreteGSLT (fun x y : State => x = y)
def dst : GSLT.{0} := mkKernelGSLT (fun _ : State => ()) (fun _ _ => True)

theorem global_eqPres (x y : State) : src.Equiv x y → dst.Equiv x y := fun _ => rfl

theorem global_stepPres (x : State) : PreservesStepsAt src dst id x := fun _ _ => trivial

theorem global_outCover (x : State) : CoversOutgoingAt src dst id x :=
  fun _ _ => ⟨x, rfl, rfl⟩

theorem missing_eqRefl_ab : ¬ (dst.Equiv (id .a) (id .b) → src.Equiv .a .b) := by
  intro h
  have hab : State.a = .b := h rfl
  cases hab

theorem negative_point_fails_at_a :
    satPoint src (.not (.is .b)) .a ∧
    ¬ satPoint dst ((LocalFormula.not (.is .b)).map id) (id .a) := by
  refine ⟨?_, ?_⟩
  · intro h
    cases h
  · intro h
    exact h rfl

theorem positive_box_still_transports :
    satPoint src (.box (.is .a)) .a ∧
    satPoint dst ((LocalFormula.box (.is .a)).map id) (id .a) := by
  have hs : satPoint src (.box (.is .a)) .a := fun y hy => hy.symm
  refine ⟨hs, transport_point_universalPositive (φ := LocalFormula.box (.is State.a)) rfl
    (fun _ _ _ => global_eqPres _ _) (fun x _ => global_outCover x) hs⟩

end MissingReflection

/-! ### Control 4: Positive locality witness with infinite branching -/

namespace InfiniteLocality

/-- Source states: `root` has infinitely many pairwise non-equivalent successors `branch n`,
and `(good₁, good₂)` form a non-reflexive source equivalence class inside the required cone. -/
inductive SrcState : Type where
  | root
  | branch (n : Nat)
  | good₁
  | good₂
  | badEraseSrc
  | badEraseDst
  | badMerge1
  | badMerge2
  | badPres1
  | badPres2
  deriving DecidableEq

/-- Source equivalence collapses `(good₁, good₂)` inside the cone (exercising non-reflexive
local equation preservation) and `(badPres1, badPres2)` outside the cone. -/
def srcKey : SrcState → SrcState
  | .good₂ => .good₁
  | .badPres2 => .badPres1
  | x => x

def srcRel : SrcState → SrcState → Prop
  | .root, .branch _ => True
  | .branch _, .good₁ => True
  | .badEraseSrc, .badEraseDst => True
  | _, _ => False

def src : GSLT.{0} := mkKernelGSLT srcKey srcRel

/-- Target base states add `extraDst` (uncovered successor of every `branch n`). -/
inductive DstBase : Type where
  | root
  | branch (n : Nat)
  | good
  | extraDst
  | badEraseSrc
  | badEraseDst
  | badMerge
  | badPres1
  | badPres2
  deriving DecidableEq

/-- Target terms carry a redundant `Bool` tag identified by `dst.Equiv`, so outgoing
coverage and in-cone equation preservation both genuinely operate up to `dst.Equiv`
rather than literal equality. -/
abbrev DstState : Type := DstBase × Bool

def dstKey : DstState → DstBase := Prod.fst

def dstRel : DstBase → DstBase → Prop
  | .root, .branch _ => True
  | .branch _, .good => True
  | .branch _, .extraDst => True
  | _, _ => False

def dst : GSLT.{0} := mkKernelGSLT dstKey dstRel

/-- Term translation: maps `good₁` and `good₂` to distinct equivalent target representatives
`(.good, false)` and `(.good, true)`, merges `badMerge1` and `badMerge2`, and splits
`badPres1` and `badPres2`. -/
def mapTerm : SrcState → DstState
  | .root => (.root, false)
  | .branch n => (.branch n, false)
  | .good₁ => (.good, false)
  | .good₂ => (.good, true)
  | .badEraseSrc => (.badEraseSrc, false)
  | .badEraseDst => (.badEraseDst, false)
  | .badMerge1 => (.badMerge, false)
  | .badMerge2 => (.badMerge, false)
  | .badPres1 => (.badPres1, false)
  | .badPres2 => (.badPres2, false)

/-- Formula tested at `root`: `□(◇(is good₂)) ∧ ¬(is badMerge1)`.
Depth 0 (`root`) needs outgoing coverage and local reflection against `badMerge1`;
depth 1 (`branch n`) needs step preservation (NOT outgoing coverage!);
depth 2 (`good₁`/`good₂`) needs non-reflexive local equation preservation `good₁ ≈₁ good₂`. -/
def witnessFormula : PointFormula src :=
  .and (.box (.dia (.is .good₂))) (.not (.is .badMerge1))

/-- Explicit witness that the in-cone equation `(good₁, good₂)` is non-reflexive in both
`src` and `dst`. -/
theorem non_reflexive_cone_eq :
    SrcState.good₁ ≠ .good₂ ∧ src.Equiv .good₁ .good₂ ∧
    mapTerm .good₁ ≠ mapTerm .good₂ ∧ dst.Equiv (mapTerm .good₁) (mapTerm .good₂) := by
  refine ⟨by decide, rfl, by decide, rfl⟩

/-- True infinite branching at `root`: no finite list of representatives covers `src.Step .root`
modulo `src.Equiv`. -/
theorem infinite_branching_at_root :
    ¬ ∃ rows : List SrcState, ∀ y, src.Step .root y → ∃ z ∈ rows, src.Equiv y z := by
  rintro ⟨rows, hcov⟩
  let maxN : List SrcState → Nat := fun l =>
    l.foldr (fun s acc => match s with | .branch n => max n acc | _ => acc) 0
  have hle : ∀ l : List SrcState, ∀ n, SrcState.branch n ∈ l → n ≤ maxN l := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      intro n hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact Nat.le_max_left n (maxN tl)
      · cases hd with
        | branch m => exact Nat.le_trans (ih n htl) (Nat.le_max_right m (maxN tl))
        | _ => exact ih n htl
  obtain ⟨z, hz, heq⟩ := hcov (.branch (maxN rows + 1)) trivial
  have hzb : z = .branch (maxN rows + 1) := by
    cases z <;> simp [src, srcKey] at heq
    exact congrArg SrcState.branch heq.symm
  subst hzb
  have hbound := hle rows (maxN rows + 1) hz
  omega

/-- Strict literal outgoing lifting fails at `root`: target reaches `(.branch 0, true)`,
which is equivalent to `mapTerm (.branch 0) = (.branch 0, false)` but not equal to it. -/
theorem strict_literal_lifting_fails_at_root :
    ∃ y' : DstState, dst.Step (mapTerm .root) y' ∧
      ¬ ∃ y : SrcState, src.Step .root y ∧ mapTerm y = y' := by
  refine ⟨(.branch 0, true), trivial, ?_⟩
  rintro ⟨y, _, heq⟩
  cases y <;> simp [mapTerm] at heq

/-- Global step preservation fails outside the required cone (`badEraseSrc → badEraseDst` is erased). -/
theorem global_stepPres_fails : ¬ ∀ x, PreservesStepsAt src dst mapTerm x := by
  intro h
  exact h .badEraseSrc .badEraseDst trivial

/-- Global outgoing coverage fails even inside the reachable graph (`branch 0` gains `extraDst`). -/
theorem global_outCover_fails : ¬ ∀ x, CoversOutgoingAt src dst mapTerm x := by
  intro h
  obtain ⟨y, hstep, heq⟩ := h (.branch 0) (.extraDst, false) trivial
  cases y <;> simp [src, dst, srcKey, dstKey, srcRel, mapTerm] at hstep heq

/-- Global equation reflection fails (`badMerge1` and `badMerge2` are merged in `dst`). -/
theorem global_eqRefl_fails :
    ¬ ∀ x y, dst.Equiv (mapTerm x) (mapTerm y) → src.Equiv x y := by
  intro h
  have heq : srcKey .badMerge1 = srcKey .badMerge2 := h .badMerge1 .badMerge2 rfl
  simp [srcKey] at heq

/-- Global equation preservation fails (`badPres1 ≈₁ badPres2` in `src` but split in `dst`). -/
theorem global_eqPres_fails :
    ¬ ∀ x y, src.Equiv x y → dst.Equiv (mapTerm x) (mapTerm y) := by
  intro h
  have heq : dstKey (mapTerm .badPres1) = dstKey (mapTerm .badPres2) := h .badPres1 .badPres2 rfl
  simp [dstKey, mapTerm] at heq

/-- Local outgoing coverage holds at `root` up to `dst.Equiv` despite infinite branching
and redundant target representatives. -/
theorem local_outCover_at_root : CoversOutgoingAt src dst mapTerm .root := by
  rintro ⟨y', b⟩ hstep
  cases y' with
  | branch n => exact ⟨.branch n, trivial, rfl⟩
  | _ => simp [dst, dstKey, dstRel, mapTerm] at hstep

/-- Local step preservation holds at every `branch n`. -/
theorem local_stepPres_at_branch (n : Nat) : PreservesStepsAt src dst mapTerm (.branch n) := by
  intro y hstep
  cases y with
  | good₁ => exact trivial
  | good₂ => exact trivial
  | _ => simp [src, srcKey, srcRel] at hstep

/-- All localized polarity-sensitive obligations for `(witnessFormula, root)` hold despite
infinite branching, a non-reflexive in-cone equation, and failure of all four global hypotheses. -/
theorem witness_obligations : PointObligations src dst mapTerm .pos witnessFormula .root where
  eqPres := by
    intro x t hneed heq
    rcases hneed with ⟨y, hry, z, hyz, rfl, rfl⟩ | hneg
    · cases y <;> simp [src, srcKey, srcRel] at hry
      cases x <;> simp [src, srcKey, srcRel] at hyz <;> rfl
    · exact False.elim hneg
  eqRefl := by
    intro x t hneed heq
    rcases hneed with ⟨_, _, _, _, hfalse⟩ | ⟨rfl, rfl⟩
    · exact False.elim hfalse
    · simp [dst, dstKey, mapTerm] at heq
  stepPres := by
    intro x hneed
    rcases hneed with ⟨y, hry, rfl | ⟨_, _, hfalse⟩⟩ | hneg
    · cases x with
      | branch n => exact local_stepPres_at_branch n
      | _ => simp [src, srcKey, srcRel] at hry
    · exact False.elim hfalse
    · exact False.elim hneg
  outCover := by
    intro x hneed
    rcases hneed with (rfl | ⟨_, _, _, _, hfalse⟩) | hneg
    · exact local_outCover_at_root
    · exact False.elim hfalse
    · exact False.elim hneg

/-- Source satisfaction (witnessed via the non-reflexive equation `good₁ ≈₁ good₂`) holds
and transports to target satisfaction via `transport_point_pos`. -/
theorem witness_transports :
    satPoint src witnessFormula .root ∧
    satPoint dst (witnessFormula.map mapTerm) (mapTerm .root) := by
  have hs : satPoint src witnessFormula .root := by
    refine ⟨?_, ?_⟩
    · intro y hry
      cases y with
      | branch n => exact ⟨.good₁, trivial, rfl⟩
      | _ => simp [src, srcKey, srcRel] at hry
    · intro heq
      simp [sat, pointValuation, src, srcKey] at heq
  exact ⟨hs, transport_point_pos witness_obligations hs⟩

end InfiniteLocality

end Controls

end Mettapedia.GSLT.Compilation.Correctness.Observations.LocalModal
