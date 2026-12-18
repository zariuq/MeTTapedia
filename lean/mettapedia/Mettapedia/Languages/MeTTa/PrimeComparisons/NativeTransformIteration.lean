module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.NativeIteration
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverPrograms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ComputationCorrespondence

/-!
# Executing an open iteration on the common native rules

Translate whole computation schedules, not just convertibility.
Apply an iterator to a free step and seed before reading its normal
spine as a residual program for any pointed machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.NativeTransformIteration

open _root_.CategoryTheory
open Mettapedia.TypeTheory.Calculi
open ParameterizedPiSigmaId CumulativePiSigmaId SingleBaseSTLC
open Presentation IntrinsicSTT TowerDTT Normalization ProofByReflection
open Mettapedia.Languages.MeTTa.PrimeCandidates
open SharedJudgmentFragment DeclarationBased NativeSimpleFragment
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.TypingStates
open Correspondence NativeLambdaConservativity
open Mettapedia.Computability.FiniteIteration (Probe)

universe u

variable {Γ : List Ty} {A : Ty}

theorem forwards : Forwards Tower.rules common.rules (@Lambda) := by
  intro n x y pure move
  have act := (step_iff HOLNativeRelatorCompatibility.opacity pure).mpr move
  exact ⟨act,step_closed HOLNativeRelatorCompatibility.opacity pure act⟩

theorem backwards : Forwards common.rules Tower.rules (@Lambda) := by
  intro n x y pure move
  exact ⟨(step_iff HOLNativeRelatorCompatibility.opacity pure).mp move,
    step_closed HOLNativeRelatorCompatibility.opacity pure move⟩

abbrev State := LState common.rules Bool
abbrev system := machine common.rules Bool

def start (p : Term Γ A) : State :=
  TransformJudgments.start (ctx Γ) (eraseTerm p)

theorem aligned (p : Term Γ A) : Aligned (@Lambda) (ObserverPrograms.initial p) (start p) := by
  refine Aligned.states (eraseContext Γ) (eraseContext Γ)
    (ObserverPrograms.frame Γ).formed (ctx Γ).formed {false} (fun _ => eraseTerm p)
    [] [] ⟨ObserverPrograms.frame Γ,𝟙 _,?_⟩ ⟨ctx Γ,𝟙 _,?_⟩ (fun _ _ => pure_image p)
    <;> intro _ h <;> cases h

def Shows (s : State) (p : Term Γ A) :=
  s.present.Nonempty ∧ ∀ i ∈ s.present, HEq (s.label i) (eraseTerm p)

theorem shown {s : State} {t : ObserverPrograms.State} {p : Term Γ A}
    (h : Aligned (@Lambda) s t) (ht : ObserverPrograms.Carries p t) :
    Shows s p := by
  constructor
  · rw [h.present]
    cases ht
    exact Finset.singleton_nonempty _
  intro i hi
  exact (h.labels i).trans (ht.read (h.present ▸ hi))

theorem terminates (p : Term Γ A) : Acc Next (start p) :=
  (aligned p).symm.terminates backwards (ObserverPrograms.carries_initial p).terminates

theorem completes (p : Term Γ A) : ∃ r : system.Run (start p), Done r.last := by
  obtain ⟨r,h,_⟩ := (ObserverPrograms.carries_initial p).completes
  obtain ⟨v,_,pair⟩ := (aligned p).run forwards r
  exact ⟨v,pair.symm.done backwards h⟩

theorem final {p : Term Γ A} (r : system.Run (start p)) (done : Done r.last) :
    Shows r.last (normalize p).normalForm := by
  obtain ⟨w,_,pair⟩ := (aligned p).symm.run backwards r
  exact shown pair ((ObserverPrograms.carries_initial p).final w (pair.symm.done forwards done))

theorem preserves {s : State} (r : system.Run s) (h : Typed s.frame s.present s.label) :
    Typed r.last.frame r.last.present r.last.label := by
  induction r with
  | nil => exact h
  | cons f ok _ ih =>
    exact ih (compute_preserves_of
      (fun a step => OpaqueRelatorExtension.step_preserves HOLNativeRelatorCompatibility.opacity a step)
      f ok h)

/-- Every residual still has a term at the original simple type,
the same quotient reading, and the same independent material value. -/
theorem prefix_result {p : Term Γ A} (r : system.Run (start p)) :
    Typed r.last.frame r.last.present r.last.label ∧
    ∃ q : Term Γ A, Shows r.last q ∧
      reading p = reading q ∧
      ∀ (D : ZFSet.{u+1}) (ρ : MaterialIteration.Assignment D Γ),
        MaterialIteration.emit D p ρ = MaterialIteration.emit D q ρ := by
  constructor
  · apply preserves r
    intro i _
    exact ⟨⟨⟨eraseTypeAt _ A,_,.sort (levelOf A),FormationEmbedding.type_formed heads A _⟩,
      ⟨eraseTerm p,FormationEmbedding.typed heads p⟩⟩,rfl⟩
  obtain ⟨w,_,pair⟩ := (aligned p).symm.run backwards r
  obtain ⟨q,h,same⟩ := (ObserverPrograms.carries_initial p).invariant w |>.2
  exact ⟨q,shown pair h,(reading_iff ..).mpr same,
    fun D => material_sound D ((classes_iff ..).mpr same)⟩

open IterationNormalForms (Endo)

abbrev Inputs := [Ty.atom,Endo]

def openInputs : Renaming [] Inputs := fun {_} i => nomatch i

def applied (p : Iteration.Program) : Term Inputs .atom :=
  .app (.app (p.rename openInputs) (.var (.succ .zero))) (.var .zero)

def measure : Environment ℕ Inputs :=
  .extend (A := .atom) (0 : ℕ) (.extend (A := Endo) Nat.succ (emptyEnvironment ℕ))

theorem measure_applied (p : Iteration.Program) :
    (applied p).denote measure = (Iteration.length p : ℕ) := by
  have empty : renamingEnvironment openInputs measure =
      emptyEnvironment ℕ := Environment.ext (fun _ i => nomatch i)
  simp only [applied,Term.denote, Term.denote_rename,empty]
  rfl

theorem measure_spine (n : ℕ) :
    (iterateApplication (Γ := []) n).denote measure = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.succ ((iterateApplication (Γ := []) n).denote measure) = _
    rw [ih]

theorem applied_normal (p : Iteration.Program) :
    (normalize (applied p)).normalForm = iterateApplication (Iteration.length p) := by
  obtain ⟨n,h⟩ := IterationNormalForms.at_base (ConversionDecision.normalize_normal (applied p))
  have read := (normalize_convert (applied p)).denote measure
  rw [h,measure_applied,measure_spine] at read
  rw [h,read]

/-- Run a resident spine against a free transition and seed.
Reject syntax outside this interface. -/
def execute {X : Type*} (step : X → X) (x : X) {n : ℕ} : Tower.Tm n → Option X
  | .var i => if i.val = 0 then some x else none
  | .app (.var i) t => if i.val = 1 then (execute step x t).map step else none
  | _ => none

theorem execute_spine {X : Type*} (f : X → X) (x : X) (n : ℕ) :
    execute f x (eraseTerm (iterateApplication (Γ := []) n)) = some (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (execute f x (eraseTerm (iterateApplication (Γ := []) n))).map f = _
    rw [ih,Function.iterate_succ_apply']
    rfl

def Reads {X : Type*} (p : Iteration.Program) (f : X → X) (x y : X) :=
  ∃ r : system.Run (start (applied p)), Done r.last ∧
    ∃ i ∈ r.last.present, execute f x (r.last.label i) = some y

theorem frame_unchanged {s : State} (r : system.Run s) :
    r.last.frame = s.frame := by
  induction r with
  | nil => rfl
  | cons _ _ _ ih => exact ih

theorem operational {X : Type*} (p : Iteration.Program) (f : X → X) (x : X)
    (r : system.Run (start (applied p))) (done : Done r.last) {i : Bool} (live : i ∈ r.last.present) :
    execute f x (r.last.label i) = some (f^[Iteration.length p] x) := by
  have seen := (final r done).2 i live
  rw [applied_normal] at seen
  have transport {n m : ℕ} (a : Tower.Tm n) (b : Tower.Tm m)
      (size : n = m) (same : HEq a b) : execute f x a = execute f x b := by
    subst m
    rw [eq_of_heq same]
  have arity : r.last.frame.arity = Inputs.length := congrArg (·.arity) (frame_unchanged r)
  exact (transport _ _ arity seen).trans (execute_spine f x _)

theorem reads_iff {X : Type*} (p : Iteration.Program) (f : X → X) (x y : X) :
    Reads p f x y ↔ f^[Iteration.length p] x = y := by
  constructor
  · rintro ⟨r,done,i,live,eq⟩
    exact Option.some.inj ((operational p f x r done live).symm.trans eq)
  · rintro rfl
    obtain ⟨r,done⟩ := completes (applied p)
    obtain ⟨i,live⟩ := (final r done).1
    exact ⟨r,done,i,live,operational p f x r done live⟩

open Mettapedia.Logic.HOL.Embedding.ZFSetDependentProducts (Elements)
open MaterialIteration (Maps ends act)

def Implements (p : Iteration.Program) (graphs : MaterialIteration.Family.{u}) :=
  ∀ (D : ZFSet.{u+1}) (f : Maps D D) (x y : Elements D),
    Reads p (act f) x y ↔ act (act (A := ends D) (B := ends D) (graphs D) f) x = y

theorem implements_iff (p : Iteration.Program) (g : MaterialIteration.Family.{u}) :
    Implements p g ↔ NativeIteration.material (reading p) = g := by
  rw [NativeIteration.material_program]
  constructor
  · intro test
    funext D
    apply MaterialIteration.act_injective (A := ends D) (B := ends D)
    funext f
    apply MaterialIteration.act_injective (A := D) (B := D)
    funext x
    exact ((test D f x _).mp ((reads_iff ..).mpr
      (congrFun (MaterialIteration.act_program D p f) x).symm)).symm
  · rintro rfl D f x y
    rw [reads_iff]
    exact (congrArg (fun z => z = y)
      (congrFun (MaterialIteration.act_program D p f) x).symm).to_iff

theorem realized_iff (g : MaterialIteration.Family.{u}) :
    (∃ p, Implements p g) ↔ MaterialIteration.Transportable g := by
  rw [← NativeIteration.image]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨reading p,(implements_iff ..).mp h⟩
  · rintro ⟨a,h⟩
    obtain ⟨p,rfl⟩ := onto a
    exact ⟨p,(implements_iff ..).mpr h⟩

def FiniteAgreement (d : ℕ) (p q : Iteration.Program) :=
  ∀ t : Probe, Mettapedia.Computability.FiniteIteration.size t ≤ d →
    ∀ x, Reads p t.tick t.start x ↔ Reads q t.tick t.start x

theorem contextual_iff (d : ℕ) (p q : Iteration.Program) :
    FiniteAgreement d p q ↔ NativeIteration.Contextual.{u} d (reading p) (reading q) := by
  rw [NativeIteration.contextual_iff, NativeIteration.amount_program,NativeIteration.amount_program]
  constructor
  · intro h t le
    exact ((reads_iff ..).mp ((h t le _).mp ((reads_iff ..).mpr rfl))).symm
  · intro h t le x
    rw [reads_iff,reads_iff]
    exact (congrArg (fun z => z = x) (h t le)).to_iff

theorem operational_zero {X : Type*} (f : X → X) (x : X) :
    Reads (ProofByReflection.numeral 0) f x x := by
  rw [reads_iff,Iteration.length_numeral]
  rfl

theorem operational_four : Reads twoPlusTwo Nat.succ 0 4 ∧ ¬ Reads twoPlusTwo Nat.succ 0 3 := by
  have n : Iteration.length twoPlusTwo = 4 :=
    (IterationNormalForms.beta_length two_plus_two).trans (Iteration.length_numeral 4)
  rw [reads_iff,reads_iff,n]
  decide

theorem not_a_probe (p : Iteration.Program) :
    execute Nat.succ 0 (eraseTerm (applied p)) = none := rfl

end Mettapedia.Languages.MeTTa.PrimeComparisons.NativeTransformIteration
