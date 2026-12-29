module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSteps
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Which constructor argument a projection returns

Reading the authored clauses fixes the orientation of the application spine. The same field selection licenses congruence and computation.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace FieldArguments

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Introductions (Predicate)
open UnseenValues (head convert convertAt)
open Articles (name)
open ProjectionInputs (structureAt projectAt project record selectionAt selection)
open AppliedFamily (field)
open InductiveAdmission (firstAt)
open CopiedConstructors (nextAt)
open AppliedFamily (appAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def lengthAt (τ : Parameter [] → Ty H V) (b e : T B Ω expr) (n : T B Ω pos) : J B Ω :=
  ⟨⟨.inl (judgment% "length"),τ⟩,.cons b (.cons e (.cons n .nil))⟩

def argumentAt (τ : Parameter [] → Ty H V) (b e : T B Ω expr) (n : T B Ω pos) (a : T B Ω expr) :
    J B Ω :=
  ⟨⟨.inl (judgment% "argument"),τ⟩,.cons b (.cons e (.cons n (.cons a .nil)))⟩

def lengths : List Nat := evaluated% (["LengthNone","LengthNext"].map names.idxOf)
def arguments : List Nat := evaluated% (["ArgumentLast","ArgumentBefore"].map names.idxOf)
def steps : List Nat := evaluated% (["FieldOf","FieldComputation"].map names.idxOf)

def lengthNone : ProjectionInputs.Rule lengths :=
  let E := scope (names := [])
    [("b",expr)]
  let b : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([],
    lengthAt noSorts b b (firstAt noSorts))

def lengthNext : ProjectionInputs.Rule lengths :=
  let E := scope (names := [])
    [("b",expr),("e",expr),("a",expr),("n",pos)]
  let b : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (lengthAt noSorts b e n)],
    lengthAt noSorts b (appAt noSorts e a) (nextAt noSorts n))

def lastOne : ProjectionInputs.Rule arguments :=
  let E := scope (names := [])
    [("b",expr),("e",expr),("n",pos),("a",expr)]
  let b : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 4))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (lengthAt noSorts b e n)],
    argumentAt noSorts b (appAt noSorts e a) n a)

def priorOne : ProjectionInputs.Rule arguments :=
  let E := scope (names := [])
    [("b",expr),("e",expr),("d",expr),("n",pos),("a",expr)]
  let b : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let d : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 5))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (argumentAt noSorts b e n a)],
    argumentAt noSorts b (appAt noSorts e d) n a)

def fieldOf : ProjectionInputs.Rule steps :=
  let E := scope (names := [])
    [("e",expr),("f",expr),("S",expr),("c",name),("k",pos),("n",pos),("b",expr),("A",expr)]
  let e : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 8))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 8))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 8))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (3 : Fin 8))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 8))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (5 : Fin 8))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 8))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (convertAt noSorts e f S),
    premise [] (selectionAt noSorts S c k e n b A)],
    convertAt noSorts (projectAt noSorts c k n e) (projectAt noSorts c k n f) A)

def fieldResult : ProjectionInputs.Rule steps :=
  let E := scope (names := [])
    [("e",expr),("S",expr),("c",name),("k",pos),("n",pos),("b",expr),("a",expr),("A",expr)]
  let e : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 8))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 8))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (2 : Fin 8))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 8))) .nil
  let n : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 8))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 8))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 8))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (convertAt noSorts e e S),
    premise [] (selectionAt noSorts S c k e n b A),
    premise [] (argumentAt noSorts b e n a)],
    convertAt noSorts (projectAt noSorts c k n e) a A)

theorem read_length :
    readings (withRules logicText (part logicText.rules lengths)) = .ok [lengthNone,lengthNext] := by
  kernel_reflexivity

theorem read_argument :
    readings (withRules logicText (part logicText.rules arguments)) = .ok [lastOne,priorOne] := by
  kernel_reflexivity

theorem read_steps :
    readings (withRules logicText (part logicText.rules steps)) = .ok [fieldOf,fieldResult] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem lengthNone_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given lengthNone σ B Ω) :
    let b : T B Ω expr := kernel! θ (0 : Fin 1)
    Goes C D hs lengthNone σ θ ↔
      (D ⟨Ω,hs,lengthAt noSorts b b (firstAt noSorts)⟩) := by
  intro b
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := lengthAt (image σ) (written b) (written b) (firstAt (image σ)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem lengthNext_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given lengthNext σ B Ω) :
    let b : T B Ω expr := kernel! θ (0 : Fin 4)
    let e : T B Ω expr := kernel! θ (1 : Fin 4)
    let a : T B Ω expr := kernel! θ (2 : Fin 4)
    let n : T B Ω pos := kernel! θ (3 : Fin 4)
    Goes C D hs lengthNext σ θ ↔
      (D ⟨Ω,hs,lengthAt noSorts b e n⟩ →
       D ⟨Ω,hs,lengthAt noSorts b (appAt noSorts e a) (nextAt noSorts n)⟩) := by
  intro b e a n
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,lengthAt (image σ) (written b) (written e) (written n)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := lengthAt (image σ) (written b) (appAt (image σ) (written e) (written a)) (nextAt (image σ) (written n)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem lastOne_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given lastOne σ B Ω) :
    let b : T B Ω expr := kernel! θ (0 : Fin 4)
    let e : T B Ω expr := kernel! θ (1 : Fin 4)
    let n : T B Ω pos := kernel! θ (2 : Fin 4)
    let a : T B Ω expr := kernel! θ (3 : Fin 4)
    Goes C D hs lastOne σ θ ↔
      (D ⟨Ω,hs,lengthAt noSorts b e n⟩ →
       D ⟨Ω,hs,argumentAt noSorts b (appAt noSorts e a) n a⟩) := by
  intro b e n a
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,lengthAt (image σ) (written b) (written e) (written n)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := argumentAt (image σ) (written b) (appAt (image σ) (written e) (written a)) (written n) (written a))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem priorOne_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given priorOne σ B Ω) :
    let b : T B Ω expr := kernel! θ (0 : Fin 5)
    let e : T B Ω expr := kernel! θ (1 : Fin 5)
    let d : T B Ω expr := kernel! θ (2 : Fin 5)
    let n : T B Ω pos := kernel! θ (3 : Fin 5)
    let a : T B Ω expr := kernel! θ (4 : Fin 5)
    Goes C D hs priorOne σ θ ↔
      (D ⟨Ω,hs,argumentAt noSorts b e n a⟩ →
       D ⟨Ω,hs,argumentAt noSorts b (appAt noSorts e d) n a⟩) := by
  intro b e d n a
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,argumentAt (image σ) (written b) (written e) (written n) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := argumentAt (image σ) (written b) (appAt (image σ) (written e) (written d)) (written n) (written a))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem fieldOf_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given fieldOf σ B Ω) :
    let e : T B Ω expr := kernel! θ (0 : Fin 8)
    let f : T B Ω expr := kernel! θ (1 : Fin 8)
    let S : T B Ω expr := kernel! θ (2 : Fin 8)
    let c : T B Ω name := kernel! θ (3 : Fin 8)
    let k : T B Ω pos := kernel! θ (4 : Fin 8)
    let n : T B Ω pos := kernel! θ (5 : Fin 8)
    let b : T B Ω expr := kernel! θ (6 : Fin 8)
    let A : T B Ω expr := kernel! θ (7 : Fin 8)
    Goes C D hs fieldOf σ θ ↔
      (D ⟨Ω,hs,convertAt noSorts e f S⟩ ∧
       D ⟨Ω,hs,selectionAt noSorts S c k e n b A⟩ →
       D ⟨Ω,hs,convertAt noSorts (projectAt noSorts c k n e) (projectAt noSorts c k n f) A⟩) := by
  intro e f S c k n b A
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written e) (written f) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,selectionAt (image σ) (written S) (written c) (written k) (written e) (written n) (written b) (written A)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := convertAt (image σ) (projectAt (image σ) (written c) (written k) (written n) (written e)) (projectAt (image σ) (written c) (written k) (written n) (written f)) (written A))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem fieldResult_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given fieldResult σ B Ω) :
    let e : T B Ω expr := kernel! θ (0 : Fin 8)
    let S : T B Ω expr := kernel! θ (1 : Fin 8)
    let c : T B Ω name := kernel! θ (2 : Fin 8)
    let k : T B Ω pos := kernel! θ (3 : Fin 8)
    let n : T B Ω pos := kernel! θ (4 : Fin 8)
    let b : T B Ω expr := kernel! θ (5 : Fin 8)
    let a : T B Ω expr := kernel! θ (6 : Fin 8)
    let A : T B Ω expr := kernel! θ (7 : Fin 8)
    Goes C D hs fieldResult σ θ ↔
      (D ⟨Ω,hs,convertAt noSorts e e S⟩ ∧
       D ⟨Ω,hs,selectionAt noSorts S c k e n b A⟩ ∧
       D ⟨Ω,hs,argumentAt noSorts b e n a⟩ →
       D ⟨Ω,hs,convertAt noSorts (projectAt noSorts c k n e) a A⟩) := by
  intro e S c k n b a A
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written e) (written e) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,selectionAt (image σ) (written S) (written c) (written k) (written e) (written n) (written b) (written A)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,argumentAt (image σ) (written b) (written e) (written n) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := convertAt (image σ) (projectAt (image σ) (written c) (written k) (written n) (written e)) (written a) (written A))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

inductive Sized (D : Predicate B) : Predicate B
  | start {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (b : T B Ω expr) :
      Sized D ⟨Ω,hs,lengthAt noSorts b b first⟩
  | next {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (b e a : T B Ω expr) (n : T B Ω pos) :
      D ⟨Ω,hs,lengthAt noSorts b e n⟩ →
      Sized D ⟨Ω,hs,lengthAt noSorts b (appAt noSorts e a) (following n)⟩

inductive Picks (D : Predicate B) : Predicate B
  | last {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (b e : T B Ω expr) (n : T B Ω pos) (a : T B Ω expr) :
      D ⟨Ω,hs,lengthAt noSorts b e n⟩ →
      Picks D ⟨Ω,hs,argumentAt noSorts b (appAt noSorts e a) n a⟩
  | before {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (b e d : T B Ω expr) (n : T B Ω pos) (a : T B Ω expr) :
      D ⟨Ω,hs,argumentAt noSorts b e n a⟩ →
      Picks D ⟨Ω,hs,argumentAt noSorts b (appAt noSorts e d) n a⟩

theorem lengths_exact : Introductions.ReadingOf (B := B) (judgment% "length") lengths Sized where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ s
    cases s with
    | start => exact .start _
    | next _ _ _ _ step => exact .next _ _ _ _ (lift _ step)
  exactRead := by
    intro I D
    rw [Introductions.selected read_length (by kernel_reflexivity) I D]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨h0,h1⟩ _ step
      cases step with
      | @start Ω hs b => exact (lengthNone_use hs noSorts (one (kernel! b))).mp (h0 _ _ _ hs)
      | @next Ω hs b e a n p =>
        exact (lengthNext_use hs noSorts (four (kernel! b) (kernel! e) (kernel! a) (kernel! n))).mp
          (h1 _ _ _ hs) p
    · intro use
      exact ⟨fun _ σ θ hs => (lengthNone_use hs σ θ).mpr (use (.start _)),
        fun _ σ θ hs => (lengthNext_use hs σ θ).mpr (fun p => use (.next _ _ _ _ p))⟩

theorem picks_exact : Introductions.ReadingOf (B := B) (judgment% "argument") arguments Picks where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ s
    cases s with
    | last _ _ _ _ step => exact .last _ _ _ _ (lift _ step)
    | before _ _ _ _ _ step => exact .before _ _ _ _ _ (lift _ step)
  exactRead := by
    intro I D
    rw [Introductions.selected read_argument (by kernel_reflexivity) I D]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨h0,h1⟩ _ step
      cases step with
      | @last Ω hs b e n a p =>
        exact (lastOne_use hs noSorts (four (kernel! b) (kernel! e) (kernel! n) (kernel! a))).mp
          (h0 _ _ _ hs) p
      | @before Ω hs b e d n a p =>
        exact (priorOne_use hs noSorts
          (Fin.cons (kernel! b) (four (kernel! e) (kernel! d) (kernel! n) (kernel! a)))).mp
          (h1 _ _ _ hs) p
    · intro use
      exact ⟨fun _ σ θ hs => (lastOne_use hs σ θ).mpr (fun p => use (.last _ _ _ _ p)),
        fun _ σ θ hs => (priorOne_use hs σ θ).mpr (fun p => use (.before _ _ _ _ _ p))⟩

variable {L : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {e f b S A a : T B Ω expr} {c : T B Ω name} {k n : T B Ω pos}

theorem congruence (same : From L ⟨Ω,hs,convert e f S⟩)
    (fieldAt : From L ⟨Ω,hs,selection S c k e n b A⟩) :
    From L ⟨Ω,hs,convert (project c k n e) (project c k n f) A⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From L) read_steps (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I fieldOf List.mem_cons_self
  exact (fieldOf_use hs noSorts
    (Fin.cons (kernel! e) (Fin.cons (kernel! f)
          (Fin.cons (kernel! S) (Fin.cons (kernel! c)
            (four (kernel! k) (kernel! n) (kernel! b) (kernel! A))))))).mp
    (hold _ _ _ hs) ⟨same,fieldAt⟩

theorem compute (typed : From L ⟨Ω,hs,convert e e S⟩)
    (fieldAt : From L ⟨Ω,hs,selection S c k e n b A⟩)
    (value : From L ⟨Ω,hs,argumentAt noSorts b e n a⟩) :
    From L ⟨Ω,hs,convert (project c k n e) a A⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From L) read_steps (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I fieldResult (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (fieldResult_use hs noSorts
    (Fin.cons (kernel! e) (Fin.cons (kernel! S)
          (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (four (kernel! n) (kernel! b) (kernel! a) (kernel! A))))))).mp
    (hold _ _ _ hs) ⟨typed,fieldAt,value⟩

end

end FieldArguments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
