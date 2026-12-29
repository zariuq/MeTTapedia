module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationReadings
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the reason for an elimination

A successful elimination with no external elimination facts must
have one of the indicated reasons. The condition on external facts
is necessary because a hypothesis can already answer the question.
The converse needs no such condition.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace Elimination

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

inductive Requires (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (l : T B Ω level) :
    T B Ω block → T B Ω elimination → Prop
  | low (old : Bool) {b} : Requires D hs l b (edition old small)
  | prop (old : Bool) {b} : D ⟨Ω, hs, sameLevel l LevelAgreement.zero⟩ →
      Requires D hs l b (edition old unbounded)
  | high (old : Bool) {b} : D ⟨Ω, hs, sameLevel (FieldLevels.sup (oneAt noSorts) l) l⟩ →
      Requires D hs l b (edition old large)
  | void (old : Bool) {t} : Requires D hs l (closedBlock t (endAt noSorts)) (edition old large)
  | parameter {a b e} : D ⟨expr :: Ω, inside hs a, ask (under l) b (under e)⟩ →
      Requires D hs l (paramAt noSorts a b) e
  | expand {t c} :
      Requires D hs l (closedBlock t (markedAt noSorts (expandAt noSorts) (singleAt noSorts c))) large
  | constant {t c e} : D ⟨Ω,hs,sameLevel l LevelAgreement.zero⟩ → D ⟨Ω,hs,appliedAt noSorts c⟩ →
      Requires D hs l (closedBlock t (singleAt noSorts c)) (withK e)
  | structureK {t w g e} : D ⟨Ω,hs,ask l (closedBlock t g) (withK e)⟩ →
      Requires D hs l (closedBlock t (markedAt noSorts (under w) g)) (withK e)
  | single {t c} : D ⟨expr :: Ω, inside hs t, fixesAt noSorts (.var .zero) c⟩ →
      Requires D hs l (closedBlock t (singleAt noSorts c)) (inferred large)
  | record {t w c} : D ⟨expr :: Ω, inside hs t, fixesAt noSorts (.var .zero) c⟩ →
      Requires D hs l (closedBlock t (markedAt noSorts (under w) (singleAt noSorts c))) (inferred large)

theorem Requires.map {E : Query Judged B → Prop} (weaken : ∀ q, D q → E q)
    {hs : Facts Judged B Ω} {l b e} (h : Requires D hs l b e) : Requires E hs l b e := by
  cases h with
  | low old => exact .low old
  | prop old p => exact .prop old (weaken _ p)
  | high old p => exact .high old (weaken _ p)
  | void old => exact .void old
  | parameter h => exact .parameter (weaken _ h)
  | expand => exact .expand
  | constant h k => exact .constant (weaken _ h) (weaken _ k)
  | structureK h => exact .structureK (weaken _ h)
  | single h => exact .single (weaken _ h)
  | record h => exact .record (weaken _ h)

def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {l b e}, Requires D hs l b e → D ⟨Γ, hs, ask l b e⟩

private def five {P : Fin 5 → Type} (x : P 0) (y : P 1) (z : P 2) (u : P 3) (v : P 4) :
    ∀ i, P i := fun | 0 => x | 1 => y | 2 => z | 3 => u | 4 => v

variable [DecidableEq V]

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ allRules, r.Holds B C D) := by
    rw [present, List.forall_mem_map]
    rfl
  rw [within]
  simp only [allRules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨s,s',p,p',hi,hi',n,n',para,expand,k,unit,one,record⟩ Γ hs l b e req
    cases req with
    | low old =>
      apply (small_use (C := C) hs noSorts old (two (kernel! l) (kernel! b))).mp
      cases old
      · exact s _ _ _ hs
      · exact s' _ _ _ hs
    | prop old h =>
      refine (prop_use (C := C) hs noSorts old (two (kernel! l) (kernel! b))).mp ?_ h
      cases old
      · exact p _ _ _ hs
      · exact p' _ _ _ hs
    | high old h =>
      refine (data_use (C := C) hs noSorts old (two (kernel! l) (kernel! b))).mp ?_ h
      cases old
      · exact hi _ _ _ hs
      · exact hi' _ _ _ hs
    | @void old t =>
      apply (empty_use (C := C) hs noSorts old (two (kernel! l) (kernel! t))).mp
      cases old
      · exact n _ _ _ hs
      · exact n' _ _ _ hs
    | @parameter a b e h =>
      exact (under_use hs noSorts (four (kernel! l) (kernel! a) (kernel! b) (kernel! e))).mp
        (para _ _ _ hs) h
    | @expand t c => exact (eta_use hs noSorts (three (kernel! l) (kernel! t) (kernel! c))).mp (expand _ _ _ hs)
    | @constant t c e h j =>
      exact (k_use hs noSorts (four (kernel! l) (kernel! t) (kernel! c) (kernel! e))).mp
        (k _ _ _ hs) ⟨h,j⟩
    | @structureK t w g e h =>
      exact (unit_use hs noSorts (five (kernel! l) (kernel! t) (kernel! w) (kernel! g) (kernel! e))).mp
        (unit _ _ _ hs) h
    | @single t c h =>
      exact (single_use hs noSorts (three (kernel! l) (kernel! t) (kernel! c))).mp (one _ _ _ hs) h
    | @record t w c h =>
      exact (structure_use hs noSorts (four (kernel! l) (kernel! t) (kernel! w) (kernel! c))).mp
        (record _ _ _ hs) h
  · intro step
    exact ⟨fun _ σ θ hs => (small_use hs σ false θ).mpr (step (.low false)),
      fun _ σ θ hs => (small_use hs σ true θ).mpr (step (.low true)),
      fun _ σ θ hs => (prop_use hs σ false θ).mpr (fun h => step (.prop false h)),
      fun _ σ θ hs => (prop_use hs σ true θ).mpr (fun h => step (.prop true h)),
      fun _ σ θ hs => (data_use hs σ false θ).mpr (fun h => step (.high false h)),
      fun _ σ θ hs => (data_use hs σ true θ).mpr (fun h => step (.high true h)),
      fun _ σ θ hs => (empty_use hs σ false θ).mpr (step (.void false)),
      fun _ σ θ hs => (empty_use hs σ true θ).mpr (step (.void true)),
      fun _ σ θ hs => (under_use hs σ θ).mpr (fun h => step (.parameter h)),
      fun _ σ θ hs => (eta_use hs σ θ).mpr (step .expand),
      fun _ σ θ hs => (k_use hs σ θ).mpr (fun h => step (.constant h.1 h.2)),
      fun _ σ θ hs => (unit_use hs σ θ).mpr (fun h => step (.structureK h)),
      fun _ σ θ hs => (single_use hs σ θ).mpr (fun h => step (.single h)),
      fun _ σ θ hs => (structure_use hs σ θ).mpr (fun h => step (.record h))⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Γ hs₀ l b e need
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem)) need

omit [DecidableEq V] in
def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "eliminates")

omit [DecidableEq V] in
def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ∀ l b e, q.conclusion = ask l b e → Requires D q.hypotheses l b e

omit [DecidableEq V] in
theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) (by simp) ((intro_iff C).mpr ?_)
  intro Γ hs l b e need
  have facts := need.map (E := D) fun _ p => p.1
  refine ⟨introduces d facts, fun _ _ _ _ same => ?_⟩
  cases same
  exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

theorem recovers_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (l : T B Ω level) (b : T B Ω block) (e : T B Ω elimination) :
    From A ⟨Ω, hs, ask l b e⟩ ↔ Requires (From A) hs l b e := by
  refine ⟨fun h => ?_, introduces (pageOf logicText).derivesBy_closed⟩
  refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts l b e rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

end Elimination
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
