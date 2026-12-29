module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSpine
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSpelling
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EliminationReadings
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Rebuilding a structure from its projections

Each field application specializes the remaining constructor type at
that projection. The end rule compares the specialized result with
the type of the original receiver. Eta requires the separate permission
of that structure.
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
open Articles (Terms Judged J image name)
open UnseenValues (expr convert convertAt)
open FieldIndices (Scope)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From)
open Introductions (Predicate)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ContainerInstance (substitute)
open AppliedFamily (field appAt)
open ProjectionInputs (structureAt projectAt project record)
open Elimination (expandAt)

namespace RecordRebuild

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def rebuiltAt (τ : Parameter [] → Ty H V)
    (S : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr)
    (i : T B Ω pos) (C b f : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "rebuilt"),τ⟩,.cons S (.cons c (.cons k (.cons e
    (.cons i (.cons C (.cons b (.cons f .nil)))))))⟩

abbrev rebuilt (S : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr)
    (i : T B Ω pos) (C b f : T B Ω expr) := rebuiltAt noSorts S c k e i C b f

def sites : List Nat := evaluated% (["RebuiltField","RebuiltEnd"].map names.idxOf)
def etaSite : List Nat := evaluated% [names.idxOf "Extensionality"]

def nextField : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("S",expr),("c",name),("k",pos),("e",expr),("i",pos),("A",expr),
    ("C",.arrow expr expr),("b",expr),("f",expr)]
    [("C",1),("C",1),("S",0),("c",0),("k",0),("e",0),("i",0),("A",0),("C",0),("b",0),("f",0)]
  let S : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 9))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (1 : Fin 9))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 9))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 9))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 9))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 9))) .nil
  let C {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (6 : Fin 9))) (.cons x .nil)
  let b : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 9))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 9))) .nil
  .mk [] E ([premise [] (rebuilt S c k e (following i) (C (project c k i e))
    (appAt noSorts b (project c k i e)) f)],rebuilt S c k e i (field a (C (.var .zero))) b f)

def last : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("S",expr),("c",name),("k",pos),("e",expr),("i",pos),("b",expr)]
  let S : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (1 : Fin 6))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 6))) .nil
  let e : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (4 : Fin 6))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([],rebuilt S c k e i S b b)

def extensionality : ProjectionInputs.Rule etaSite :=
  let E := scope (names := []) [("e",expr),("S",expr),("c",name),("k",pos),("b",expr),("C",expr),("f",expr)]
  let e : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 7))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let c : T (unknowns E) [] name := .op (.inr (.mk (2 : Fin 7))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 7))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let C : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (convert e e S),premise [] (record S c k (expandAt noSorts) b C),
    premise [] (rebuilt S c k e first C b f)],convert f e S)

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [nextField,last] :=
  by kernel_reflexivity

theorem read_eta : readings (withRules logicText (part logicText.rules etaSite)) = .ok [extensionality] :=
  by kernel_reflexivity

variable [DecidableEq V] {I : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem nextField_use (θ : Given nextField σ B Ω) :
    let S : T B Ω expr := kernel! θ (0 : Fin 9)
    let c : T B Ω name := kernel! θ (1 : Fin 9)
    let k : T B Ω pos := kernel! θ (2 : Fin 9)
    let e : T B Ω expr := kernel! θ (3 : Fin 9)
    let i : T B Ω pos := kernel! θ (4 : Fin 9)
    let A : T B Ω expr := kernel! θ (5 : Fin 9)
    let C : T B (expr::Ω) expr := kernel! θ (6 : Fin 9)
    let b : T B Ω expr := kernel! θ (7 : Fin 9)
    let f : T B Ω expr := kernel! θ (8 : Fin 9)
    Goes I D hs nextField σ θ ↔
      (D ⟨Ω,hs,rebuilt S c k e (following i) (substitute C (project c k i e))
          (appAt noSorts b (project c k i e)) f⟩ →
       D ⟨Ω,hs,rebuilt S c k e i (field A C) b f⟩) := by
  intro S c k e i A C b f
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · let arg := projectAt (image σ) (written c) (written k) (written i) (written e)
    exact .trans (b := ⟨Ω,writtenHyps hs,rebuiltAt (image σ) (written S) (written c)
      (written k) (written e) (CopiedConstructors.nextAt (image σ) (written i))
      (writtenAt arg C) (appAt (image σ) (written b) arg) (written f)⟩)
      (by kernel_rfl) (by simp only [arg,sorts_none (image σ),writtenHyps_eq,written_eq,writtenAt_eq]; rfl)
  · exact .trans (b := rebuiltAt (image σ) (written S) (written c) (written k) (written e)
      (written i) (Returned.fieldAt (image σ) (written A) (writtenAtVar C)) (written b) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem last_use (θ : Given last σ B Ω) :
    let S : T B Ω expr := kernel! θ (0 : Fin 6)
    let c : T B Ω name := kernel! θ (1 : Fin 6)
    let k : T B Ω pos := kernel! θ (2 : Fin 6)
    let e : T B Ω expr := kernel! θ (3 : Fin 6)
    let i : T B Ω pos := kernel! θ (4 : Fin 6)
    let b : T B Ω expr := kernel! θ (5 : Fin 6)
    Goes I D hs last σ θ ↔ D ⟨Ω,hs,rebuilt S c k e i S b b⟩ := by
  intro S c k e i b
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := rebuiltAt (image σ) (written S) (written c) (written k) (written e)
    (written i) (written S) (written b) (written b))
    (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem extensionality_use (θ : Given extensionality σ B Ω) :
    let e : T B Ω expr := kernel! θ (0 : Fin 7)
    let S : T B Ω expr := kernel! θ (1 : Fin 7)
    let c : T B Ω name := kernel! θ (2 : Fin 7)
    let k : T B Ω pos := kernel! θ (3 : Fin 7)
    let b : T B Ω expr := kernel! θ (4 : Fin 7)
    let C : T B Ω expr := kernel! θ (5 : Fin 7)
    let f : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes I D hs extensionality σ θ ↔
      (D ⟨Ω,hs,convert e e S⟩ ∧ D ⟨Ω,hs,record S c k (expandAt noSorts) b C⟩ ∧
       D ⟨Ω,hs,rebuilt S c k e first C b f⟩ → D ⟨Ω,hs,convert f e S⟩) := by
  intro e S c k b C f
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written e) (written e) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,structureAt (image σ) (written S) (written c)
      (written k) (expandAt (image σ)) (written b) (written C)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,rebuiltAt (image σ) (written S) (written c) (written k)
      (written e) (InductiveAdmission.firstAt (image σ)) (written C) (written b) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := convertAt (image σ) (written f) (written e) (written S))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

end

inductive Step (D : Predicate B) : Predicate B where
  | fieldAt {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (S : T B Ω expr) (c : T B Ω name)
      (k : T B Ω pos) (e : T B Ω expr) (i : T B Ω pos) (A : T B Ω expr)
      (C : T B (expr::Ω) expr) (b f : T B Ω expr) :
      D ⟨Ω,hs,rebuilt S c k e (following i) (substitute C (project c k i e))
        (appAt noSorts b (project c k i e)) f⟩ →
      Step D ⟨Ω,hs,rebuilt S c k e i (field A C) b f⟩
  | done {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (S : T B Ω expr) (c : T B Ω name)
      (k : T B Ω pos) (e : T B Ω expr) (i : T B Ω pos) (b : T B Ω expr) :
      Step D ⟨Ω,hs,rebuilt S c k e i S b b⟩

theorem steps : Introductions.ReadingOf (B := B) (judgment% "rebuilt") sites Step where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ s
    cases s with
    | fieldAt _ _ _ _ _ _ _ _ _ p => exact .fieldAt _ _ _ _ _ _ _ _ _ (lift _ p)
    | done => exact .done _ _ _ _ _ _
  exactRead := by
    intro I D
    rw [Introductions.selected read (by kernel_reflexivity) I D]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨more,stop⟩ _ step
      cases step with
      | @fieldAt Ω hs S c k e i A C b f p =>
        let θ : Given nextField noSorts B Ω := fun (n : Fin 9) => match n with
          | 0 => kernel! S
          | 1 => kernel! c
          | 2 => kernel! k
          | 3 => kernel! e
          | 4 => kernel! i
          | 5 => kernel! A
          | 6 => kernel! C
          | 7 => kernel! b
          | 8 => kernel! f
        exact (nextField_use hs noSorts θ).mp (more _ _ _ hs) p
      | @done Ω hs S c k e i b =>
        exact (last_use hs noSorts (Fin.cons (kernel! S) (Fin.cons (kernel! c)
          (four (kernel! k) (kernel! e) (kernel! i) (kernel! b))))).mp (stop _ _ _ hs)
    · intro use
      exact ⟨fun _ σ θ hs => (nextField_use hs σ θ).mpr (fun p => use (.fieldAt _ _ _ _ _ _ _ _ _ p)),
        fun _ σ θ hs => (last_use hs σ θ).mpr (use (.done _ _ _ _ _ _))⟩

variable {L : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {S e b C f : T B Ω expr} {c : T B Ω name} {k i : T B Ω pos}

/-- The direction in the logic runs from the expanded form to the
receiver. The reference rule uses the symmetric comparison. -/
theorem expand (typed : From L ⟨Ω,hs,convert e e S⟩)
    (allowed : From L ⟨Ω,hs,record S c k (expandAt noSorts) b C⟩)
    (result : From L ⟨Ω,hs,rebuilt S c k e first C b f⟩) :
    From L ⟨Ω,hs,convert f e S⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From L) read_eta (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I extensionality List.mem_cons_self
  exact (extensionality_use hs noSorts (Fin.cons (kernel! e) (Fin.cons (kernel! S) (Fin.cons
    (kernel! c) (four (kernel! k) (kernel! b) (kernel! C) (kernel! f)))))).mp
    (hold _ _ _ hs) ⟨typed,allowed,result⟩

/-- All projections share the receiver, even after the first projection
has changed the type of the remaining telescope. -/
inductive Telescope (S : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr) :
    T B Ω pos → T B Ω expr → List (T B Ω expr) → Prop where
  | last (i : T B Ω pos) : Telescope S c k e i S []
  | fieldAt {i : T B Ω pos} {A : T B Ω expr} {C : T B (expr::Ω) expr} {xs : List (T B Ω expr)} :
      Telescope S c k e (following i) (substitute C (project c k i e)) xs →
      Telescope S c k e i (field A C) (project c k i e :: xs)

open FieldSpine (spine)
open Introductions (Clear)
variable {xs : List (T B Ω expr)}

theorem produce (telescope : Telescope S c k e i C xs) (b : T B Ω expr) :
    From L ⟨Ω,hs,rebuilt S c k e i C b (spine b xs)⟩ := by
  induction telescope generalizing b with
  | last => exact steps.generate (pageOf logicText).derivesBy_closed (.done _ _ _ _ _ _)
  | fieldAt _ ih =>
    exact steps.generate (pageOf logicText).derivesBy_closed (.fieldAt _ _ _ _ _ _ _ _ _ (ih _))

/-- If the receiver type is a family application the end rule can
never compete with the field rule. -/
theorem unique (clean : ∀ j, L j → Clear (judgment% "rebuilt") j)
    (quiet : ∀ j ∈ hs, Clear (judgment% "rebuilt") j)
    (plain : ∀ a u, S ≠ field a u)
    (telescope : Telescope S c k e i C xs) (b f : T B Ω expr) :
    From L ⟨Ω,hs,rebuilt S c k e i C b f⟩ ↔ f = spine b xs := by
  refine ⟨?_,fun same => same.symm ▸ produce telescope b⟩
  intro proof
  induction telescope generalizing b with
  | last =>
    have step := (steps.recover clean quiet rfl).mp proof
    cases step with
    | fieldAt => exact (plain _ _ rfl).elim
    | done => rfl
  | fieldAt _ ih =>
    have step := (steps.recover clean quiet rfl).mp proof
    cases step with
    | fieldAt _ _ _ _ _ _ _ _ _ p => exact ih _ p
    | done => exact (plain _ _ rfl).elim

end
end RecordRebuild
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
