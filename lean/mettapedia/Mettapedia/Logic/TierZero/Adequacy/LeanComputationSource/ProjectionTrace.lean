module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Field selection is a finite walk

The walk records the actual substitutions of projections and the
permissions on fields it uses. Induction on the source derivation
excludes a circular justification or an answer supplied as a local
assumption.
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

namespace ProjectionTrace

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open ProjectionInputs
open AppliedFamily (field)
open ContainerInstance (substitute)
open ConstructorLookup (eta)
open Articles (name)
open Introductions (Predicate)
open ProjectionSteps
open Ordinary (From)
open FieldIndices.Scope (position)
open scoped UnseenValues

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

/-- In a declared structure the permission belongs to the whole
structure. A conditional permission carries a level witness for
each domain inspected. -/
inductive Permits (D : Predicate B) (hs : Facts Judged B Γ) :
    Option (T B Γ level) → T B Γ expr → Prop
  | absolute {a} : Permits D hs none a
  | checked {a l} (m : T B Γ level) :
    D ⟨Γ, hs, domain a m⟩ → D ⟨Γ, hs, ProjectionInputs.guard m l⟩ → Permits D hs (some l) a

inductive Walk (D : Predicate B) (hs : Facts Judged B Γ) (condition : Option (T B Γ level))
    (c : T B Γ name) (k : T B Γ pos) (e : T B Γ expr) (n : T B Γ pos) :
    T B Γ pos → T B Γ expr → T B Γ expr → Prop
  | here {a t} : Permits D hs condition a → Walk D hs condition c k e n n (field a t) a
  | later {i a t u} :
    ((¬ ∃ y, under y = t) → Permits D hs condition a) →
    Walk D hs condition c k e n (following i) (substitute t (project c k i e)) u →
    Walk D hs condition c k e n i (field a t) u

inductive Answer (D : Predicate B) : Bool → Predicate B
  | plain {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {c k e n i t a} :
    Walk D hs none c k e n i t a → Answer D false ⟨Ω, hs, ordinary c k e n i t a⟩
  | conditional {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {c k e n i t l a} :
    Walk D hs (some l) c k e n i t a → Answer D true ⟨Ω, hs, guarded c k e n i t l a⟩

variable {D : Predicate B} {hs : Facts Judged B Γ} {c : T B Γ name} {k n i : T B Γ pos}
    {e a t b s : T B Γ expr} {l : T B Γ level} {condition : Option (T B Γ level)}

theorem dropped (x y : T B Γ expr) : substitute (under y) x = y :=
  inst_weaken (S := ParametricSource.ParameterTerms Terms B) y x

abbrev Clear (j : J B Γ) := Introductions.Clear (judgment% "part") j ∧
  Introductions.Clear (judgment% "proofPart") j ∧ Introductions.Clear (judgment% "selectField") j

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop}

theorem plain_of_walk (p : Walk (From A) hs none c k e n i t a) :
    From A ⟨Γ, hs, ordinary c k e n i t a⟩ := by
  induction p with
  | here _ =>
    exact ordinary_steps.generate (D := From A) (pageOf logicText).derivesBy_closed (.here _ _ _ _ _ _)
  | later _ _ ih =>
    exact ordinary_steps.generate (D := From A) (pageOf logicText).derivesBy_closed (.later _ _ _ _ _ _ _ _ ih)

theorem conditional_of_walk (p : Walk (From A) hs (some l) c k e n i t a) :
    From A ⟨Γ, hs, guarded c k e n i t l a⟩ := by
  induction p with
  | here ok =>
    cases ok with
    | checked m sorted within =>
      exact guarded_steps.generate (D := From A) (pageOf logicText).derivesBy_closed
        (.proofHere _ _ _ _ _ _ _ m sorted within)
  | @later i a t u needs _ ih =>
    apply guarded_steps.generate (D := From A) (pageOf logicText).derivesBy_closed
    by_cases independent : ∃ y, under y = t
    · obtain ⟨y, rfl⟩ := independent
      rw [dropped] at ih
      exact .skip _ _ _ _ _ _ _ _ _ ih
    · cases needs independent with
      | checked m sorted within => exact .through _ _ _ _ _ _ _ _ _ m sorted within ih

variable (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem plain_iff :
    From A ⟨Γ, hs, ordinary c k e n i t a⟩ ↔ Walk (From A) hs none c k e n i t a := by
  refine ⟨fun h => ?_, plain_of_walk⟩
  have result := ordinary_steps.induct (fun j u => (clean j u).1)
    (Answer (From A) false) (by
      intro q step facts _
      cases step with
      | here => exact .plain (.here .absolute)
      | later _ _ _ _ _ _ _ _ more =>
        cases more.2 facts rfl with
        | plain next => exact .plain (.later (fun _ => .absolute) next)) h
    (fun j u => (quiet j u).1) rfl
  cases result with
  | plain next => exact next

theorem conditional_iff :
    From A ⟨Γ, hs, guarded c k e n i t l a⟩ ↔ Walk (From A) hs (some l) c k e n i t a := by
  refine ⟨fun h => ?_, conditional_of_walk⟩
  have result := guarded_steps.induct (fun j u => (clean j u).2.1)
    (Answer (From A) true) (by
      intro q step facts _
      cases step with
      | proofHere _ _ _ _ _ _ _ m sorted within => exact .conditional (.here (.checked m sorted.1 within.1))
      | skip _ _ _ _ _ _ y _ _ more =>
        cases more.2 facts rfl with
        | conditional next =>
          refine .conditional (.later (fun miss => (miss ⟨y,rfl⟩).elim) ?_)
          rw [dropped]
          exact next
      | through _ _ _ _ _ _ _ _ _ m sorted within more =>
        cases more.2 facts rfl with
        | conditional next => exact .conditional (.later (fun _ => .checked m sorted.1 within.1) next)) h
    (fun j u => (quiet j u).2.1) rfl
  cases result with
  | conditional next => exact next

theorem selection_iff :
    From A ⟨Γ, hs, selection s c k e n b a⟩ ↔
      (∃ w t, From A ⟨Γ, hs, record s c k w b t⟩ ∧ Walk (From A) hs none c k e n first t a) ∨
      (∃ t l, From A ⟨Γ, hs, earlier s c k b t l⟩ ∧ Walk (From A) hs (some l) c k e n first t a) := by
  rw [selection_steps.recover (fun j u => (clean j u).2.2) (fun j u => (quiet j u).2.2) rfl]
  constructor
  · intro step
    cases step with
    | recordField _ _ _ _ _ w _ t _ source p => exact .inl ⟨w, t, source, (plain_iff clean quiet).mp p⟩
    | earlierField _ _ _ _ _ _ t l _ source p =>
      exact .inr ⟨t, l, source, (conditional_iff clean quiet).mp p⟩
  · rintro (⟨w, t, source, p⟩ | ⟨t, l, source, p⟩)
    · exact .recordField _ _ _ _ _ w _ t _ source (plain_of_walk p)
    · exact .earlierField _ _ _ _ _ _ t l _ source (conditional_of_walk p)


omit clean quiet [DecidableEq V] in
theorem positions {j m : Nat}
    (eq : position (B := B) (Ω := Γ) j = position m) : j = m := by
  induction j generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => cases eq
  | succ j ih =>
    cases m with
    | zero => cases eq
    | succ m =>
      have inj (x y : T B Γ pos) (same : following x = following y) : x = y := by
        cases same
        rfl
      exact congrArg Nat.succ (ih (inj _ _ eq))

omit clean quiet [DecidableEq V] in
theorem Walk.bound {j m : Nat}
    (p : Walk D hs condition c k e (position m) i t a) (start : i = position j) : j ≤ m := by
  induction p generalizing j with
  | here => exact Nat.le_of_eq (positions start.symm)
  | later _ _ ih => exact Nat.le_of_succ_le (ih (j := j+1) (congrArg following start))

omit clean quiet [DecidableEq V] in
theorem Walk.unique {other : Option (T B Γ level)} {j m : Nat}
    (p : Walk D hs condition c k e (position m) i t a)
    (q : Walk D hs other c k e (position m) i t b) (start : i = position j) : a = b := by
  induction p generalizing b j with
  | here =>
    cases q with
    | here => rfl
    | later _ rest => exact absurd (rest.bound (j := m+1) rfl) (Nat.not_succ_le_self _)
  | later _ more ih =>
    cases q with
    | here => exact absurd (more.bound (j := m+1) rfl) (Nat.not_succ_le_self _)
    | later _ rest => exact ih rest (j := j+1) (congrArg following start)

theorem no_backtrack {m : Nat} :
    ¬ From A ⟨Γ, hs, guarded c k e (position m) (position (m+1)) t l a⟩ :=
  fun p => Nat.not_succ_le_self m (((conditional_iff clean quiet).mp p).bound rfl)

/-- Where both answers are available, adding the proof condition
can never change the selected type. -/
theorem agrees {m j : Nat}
    (h : From A ⟨Γ, hs, ordinary c k e (position m) (position j) t a⟩)
    (p : From A ⟨Γ, hs, guarded c k e (position m) (position j) t l b⟩) : a = b :=
  ((plain_iff clean quiet).mp h).unique ((conditional_iff clean quiet).mp p) rfl

end ProjectionTrace
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
