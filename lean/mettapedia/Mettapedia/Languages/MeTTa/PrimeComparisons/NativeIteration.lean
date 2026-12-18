module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeSimpleFragment
public import Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IterationNormalForms

/-!
# Intensional readings and finite tests of native iterators

Which material graph families are realized? What is lost in going
from the machine's typed results modulo conversion to these families?
Does a higher-order consumer increase finite distinguishing power?
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeIteration

open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC
open IntrinsicSTT ProofByReflection IterationNormalForms
open Mettapedia.Computability.FiniteIteration
open NativeSimpleFragment
open Mettapedia.Logic.HOL.Embedding.ZFSetDependentProducts (Elements)

noncomputable section

universe u

abbrev Point := Readings [] numeralType

def identify (a : Point) := classify a.property.choose

theorem of_program (p : Iteration.Program) : identify (reading p) = classify p :=
  (exact_iff _ _).mp ((classes_iff _ _).mp (reading p).property.choose_spec)

def presentation : Point ≃ Option ℕ where
  toFun := identify
  invFun k := reading (form k)
  left_inv a := by
    obtain ⟨p,rfl⟩ := onto a
    rw [of_program]
    exact (reading_iff ..).mpr (.symm _ _ (reconstruct p))
  right_inv k := (of_program (form k)).trans (right_inverse k)

def amount (a : Point) := (identify a).getD 1

theorem amount_program (p : Iteration.Program) :
    amount (reading p) = Iteration.length p := by
  rw [amount,of_program,count]

def material (a : Point) : MaterialIteration.Family.{u} :=
  fun D => interpret D a (MaterialIteration.vacant D)

theorem material_program (p : Iteration.Program) :
    material.{u} (reading p) = MaterialIteration.program p :=
  funext fun _ => interpret_reading _ p _

theorem image (f : MaterialIteration.Family.{u}) :
    (∃ a : Point, material a = f) ↔ MaterialIteration.Transportable f := by
  rw [MaterialIteration.transportable_iff]
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨p,rfl⟩ := onto a
    exact ⟨p,(material_program p).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,material_program p⟩

theorem finite_test (a : Point) :
    MaterialIteration.observe (material.{u} a) =
      Mettapedia.Computability.FiniteIteration.numeral (amount a) := by
  obtain ⟨p,rfl⟩ := onto a
  rw [material_program,MaterialIteration.observe_program,Iteration.on_finite,amount_program]

theorem material_iff (a b : Point) :
    material.{u} a = material b ↔ amount a = amount b := by
  constructor
  · intro eq
    have same := congrArg MaterialIteration.observe eq
    rw [finite_test,finite_test] at same
    exact numeral_injective same
  obtain ⟨p,rfl⟩ := onto a
  obtain ⟨q,rfl⟩ := onto b
  rw [material_program,material_program,amount_program,amount_program]
  intro eq
  funext D
  change MaterialIteration.evaluator D p = MaterialIteration.evaluator D q
  apply (MaterialIteration.read D numeralType).injective
  rw [MaterialIteration.read_evaluator,MaterialIteration.read_evaluator,eq]

def brief := reading Iteration.identity
def longOne := reading (ProofByReflection.numeral 1 : Iteration.Program)

theorem index_form (k : Option ℕ) :
    identify (reading (form k)) = k := presentation.apply_symm_apply k

theorem different : brief ≠ longOne := eta_distinction.{0}.1

theorem same : material.{u} brief = material longOne := funext eta_distinction.{u}.2

theorem identify_injective : Function.Injective identify := presentation.injective

theorem brief_iff (a : Point) : a = brief ↔ identify a = none :=
  identify_injective.eq_iff.symm.trans (by rw [show identify brief = none from index_form none])

theorem long_iff (a : Point) : a = longOne ↔ identify a = some 1 :=
  identify_injective.eq_iff.symm.trans
    (by rw [show identify longOne = some 1 from index_form (some 1)])

theorem fibre (a b : Point) :
    material.{u} a = material b ↔
      a = b ∨ (a = brief ∧ b = longOne) ∨ (a = longOne ∧ b = brief) := by
  rw [material_iff,brief_iff,brief_iff,long_iff,long_iff,← identify_injective.eq_iff]
  unfold amount
  cases identify a <;> cases identify b <;> simp
  grind

/-- All sufficient side observations, not just a particular syntax tag. -/
theorem sufficient_iff {X : Type*} (extra : Point → X) :
    Function.Injective (fun a => (material.{u} a,extra a)) ↔ extra brief ≠ extra longOne := by
  constructor
  · intro test eq
    exact different (test (Prod.ext same eq))
  · intro sep a b eq
    obtain ⟨graphs,tag⟩ := Prod.mk.inj eq
    rcases (fibre ..).mp graphs with ok|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ok
    · exact (sep tag).elim
    · exact (sep tag.symm).elim

theorem one_bit :
    Function.Injective fun a : Point => (material.{u} a, (identify a).isNone) := by
  apply (sufficient_iff ..).mpr
  rw [(brief_iff _).mp rfl,(long_iff _).mp rfl]
  decide

theorem finite_only :
    (∀ d, ∃ a : Point, ∀ p : Probe, size p ≤ d →
      MaterialIteration.observe (material.{u} a) p = zeroPhase.response p) ∧
    ¬ ∃ a : Point, MaterialIteration.observe (material.{u} a) = zeroPhase.response := by
  obtain ⟨pos,neg⟩ := MaterialIteration.finite_only.{u}
  constructor
  · intro d
    obtain ⟨f,ok,h⟩ := pos d
    obtain ⟨a,rfl⟩ := (image _).mpr ok
    exact ⟨a,h⟩
  · rintro ⟨a,e⟩
    exact neg ⟨_,(image _).mp ⟨a,rfl⟩,e⟩

/-- Bounded base, not bounded total size of the function spaces. -/
def EqualAt (d : ℕ) (a b : Point) : Prop :=
  ∀ D : ZFSet.{u+1}, Finite (Elements D) → Nat.card (Elements D) ≤ d → material a D = material b D

theorem on_probe {p : Probe} {a b : Point}
    (h : material.{u} a (MaterialIteration.domain p) = material b (MaterialIteration.domain p)) :
    run p (amount a) = run p (amount b) := by
  change Mettapedia.Computability.FiniteIteration.numeral (amount a) p =
    Mettapedia.Computability.FiniteIteration.numeral (amount b) p
  rw [← finite_test.{u} a,← finite_test.{u} b]
  unfold MaterialIteration.observe
  rw [h]

theorem test {X : Type*} [Finite X] {d n k : ℕ} (bound : Nat.card X ≤ d) (same : Same d n k)
    (tick : X → X) (x : X) : tick^[n] x = tick^[k] x := by
  let e := Finite.equivFin X
  let p : Probe := ⟨Fin (Nat.card X),inferInstance,fun i => e (tick (e.symm i)),e x⟩
  have move : Function.Semiconj e tick p.tick := by
    intro i
    change e (tick i) = e (tick (e.symm (e i)))
    rw [Equiv.symm_apply_apply]
  apply e.injective
  rw [show e (tick^[n] x) = p.tick^[n] (e x) from move.iterate_right n x,
      show e (tick^[k] x) = p.tick^[k] (e x) from move.iterate_right k x]
  exact same p (by simp [p,size,bound])

theorem bounded_iff (d : ℕ) (a b : Point) :
    EqualAt.{u} d a b ↔ Same d (amount a) (amount b) := by
  constructor
  · intro bound p sizeP
    have e := MaterialIteration.representation.{u} p
    have finite : Finite (Elements (MaterialIteration.domain.{u} p)) :=
      Finite.of_equiv _ e
    exact on_probe (bound _ finite ((Nat.card_congr e).symm.trans_le sizeP))
  obtain ⟨p,rfl⟩ := onto a
  obtain ⟨q,rfl⟩ := onto b
  rw [amount_program,amount_program]
  intro ok D finite le
  rw [material_program,material_program]
  change MaterialIteration.evaluator D p = MaterialIteration.evaluator D q
  apply (MaterialIteration.read D numeralType).injective
  rw [MaterialIteration.read_evaluator,MaterialIteration.read_evaluator]
  funext f x
  exact test le ok f x

/-- A context may contain further parameters of arbitrary simple
type and use its input under binders any number of times. -/
def Contextual (d : ℕ) (a b : Point) : Prop :=
  ∀ D : ZFSet.{u+1}, Finite (Elements D) → Nat.card (Elements D) ≤ d →
    ∀ (Γ : List Ty) (B : Ty) (r : Readings (numeralType :: Γ) B)
      (ρ : MaterialIteration.Assignment D Γ),
      interpret D r (MaterialIteration.extend D ρ (A := numeralType) (material a D)) =
      interpret D r (MaterialIteration.extend D ρ (A := numeralType) (material b D))

def GroundTests (d : ℕ) (a b : Point) : Prop :=
  ∀ D : ZFSet.{u+1}, Finite (Elements D) → Nat.card (Elements D) ≤ d →
    ∀ (Γ : List Ty) (r : Readings (numeralType :: Γ) .atom)
      (ρ : MaterialIteration.Assignment D Γ),
      interpret D r (MaterialIteration.extend D ρ (A := numeralType) (material a D)) =
      interpret D r (MaterialIteration.extend D ρ (A := numeralType) (material b D))

def use : Term [numeralType,Endo,.atom] .atom :=
  .app (.app (.var .zero) (.var (.succ .zero))) (.var (.succ (.succ .zero)))

open MaterialIteration (ends Maps act extend vacant)

def experiment (D : ZFSet.{u+1}) (f : Maps D D) (x : Elements D) :
    MaterialIteration.Assignment D [Endo,.atom] :=
  extend D (A := Endo) (extend D (A := .atom) (vacant D) x) f

theorem experiment_result (a : Point) (D : ZFSet.{u+1}) (f : Maps D D) (x : Elements D) :
    interpret D (reading use)
      (extend D (A := numeralType) (experiment D f x) (material a D)) =
        act (act (A := ends D) (B := ends D) (material a D) f) x := by
  rw [interpret_reading]
  rfl

theorem ground_recovers {d : ℕ} {a b : Point} (h : GroundTests.{u} d a b) :
    EqualAt.{u} d a b := by
  intro D finite sizeD
  apply MaterialIteration.act_injective (A := ends D) (B := ends D)
  funext f
  apply MaterialIteration.act_injective (A := D) (B := D)
  funext x
  exact (experiment_result a D f x).symm.trans
    ((h D finite sizeD _ (reading use) (experiment D f x)).trans (experiment_result b D f x))

theorem all_contexts {d : ℕ} {a b : Point} (same : EqualAt.{u} d a b) :
    Contextual.{u} d a b := by
  intro D finite sizeD Γ B r ρ
  exact congrArg (fun t => interpret D r (extend D ρ (A := numeralType) t)) (same D finite sizeD)

theorem ground_iff (d : ℕ) (a b : Point) :
    GroundTests.{u} d a b ↔ Contextual.{u} d a b :=
  ⟨fun h => all_contexts (ground_recovers h),
   fun h D finite sizeD Γ r ρ => h D finite sizeD Γ .atom r ρ⟩

theorem contextual_iff (d : ℕ) (a b : Point) :
    Contextual.{u} d a b ↔ Same d (amount a) (amount b) :=
  ⟨fun h => (bounded_iff ..).mp (ground_recovers ((ground_iff ..).mpr h)),
   fun h => all_contexts ((bounded_iff ..).mpr h)⟩

def summary (d : ℕ) (a : Point) := key d (amount a)

theorem exact_memory (d : ℕ) (a b : Point) :
    summary d a = summary d b ↔ GroundTests.{u} d a b := by
  rw [ground_iff,contextual_iff]
  exact tight ..

def atCount (n : ℕ) := reading (form (some n))

theorem amount_atCount (n : ℕ) : amount (atCount n) = n := by
  rw [amount,atCount,index_form]
  rfl

theorem lower_bound {M : Type*} [Finite M] (d : ℕ) (save : Point → M)
    (ok : ∀ a b, save a = save b → GroundTests.{u} d a b) :
    width d ≤ Nat.card M := by
  apply capacity d (save ∘ atCount)
  intro n k eq
  have law := (contextual_iff ..).mp ((ground_iff ..).mp (ok _ _ eq))
  rwa [amount_atCount,amount_atCount] at law

theorem four_states_suffice :
    Contextual.{u} 4 (atCount 1000000) (atCount 4) ∧
    ¬ GroundTests.{u} 5 (atCount 1000000) (atCount 4) := by
  rw [contextual_iff,ground_iff,contextual_iff,amount_atCount,amount_atCount,
    ← compress_eq_iff,← compress_eq_iff]
  decide +kernel

end

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeIteration
