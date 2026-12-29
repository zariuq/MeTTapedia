module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelBoundary
public import Mettapedia.Languages.Lean.Spec.ProjectionBeta
import all Init.Data.Repr
import all Lean.Level

/-!
# Exact domain obligations for a field query

A complete walk through a constructor has an answer precisely when
its reference selection has one. The conditional case needs one
source typing premise with a scoped universe witness per used field.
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

namespace ProjectionAgreement

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open CodedDerivations
open ProjectionInputs
open LevelBoundary (origin)
open LevelAgreement (context hypotheses)
open Ordinary (From)
open FieldIndices.Scope (position)
open Lean4Lean (VLevel)
open Spec.ProjectionWalk (Select Parameters Reads)
open Spec.Expr (forallTel)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop}
    {owner : Lean.Name} {x s a b : Spec.Expr} {params ds : List Spec.Expr}
    {n : Nat}

theorem on_body {test : Spec.Expr → Prop} (args : Parameters s params b) :
    Reads test owner x params n s a ↔ Select test owner x 0 n b a := by
  constructor
  · rintro ⟨c, args', choice⟩
    rwa [args.unique args']
  · exact fun choice => ⟨_, args, choice⟩

theorem map {test other : Spec.Expr → Prop}
    (read : Reads test owner x params n s a) (change : ∀ t, test t → other t) :
    Reads other owner x params n s a := by
  obtain ⟨c, args, selection⟩ := read
  refine ⟨c, args, ?_⟩
  generalize eq : 0 = i at selection ⊢
  clear eq args
  induction selection with
  | here claim => exact .here (change _ claim)
  | later before _ more => exact .later (fun h => change _ (before h)) more

/-- Neither a library entry nor an ordinary local declaration may
answer the selection itself or equate two universe expressions. -/
def Separate (j : J B Γ) := ProjectionTrace.Clear j ∧ LevelAgreement.separate j

variable [DecidableEq V] (X : Places V) (M : Places B.Names)
    (clean : ∀ j, A j → Separate j)
    (Δ : List (Ty H V)) {U : Nat}
    {locals : Facts LogicRange.Judged B (context Δ U)}
    (quiet : ∀ j ∈ locals, Separate j)
    {src : Scope B (context Δ U)}
    {w z u : T B (context Δ U) expr} {l : VLevel}

noncomputable abbrev ambient (U : Nat) (locals : Facts LogicRange.Judged B (context Δ U)) :=
  hypotheses X M Δ U ++ locals

omit [DecidableEq V] in
include quiet in
theorem clear_context : ∀ j ∈ ambient X M Δ U locals, ProjectionTrace.Clear j := by
  intro j hit
  rcases List.mem_append.mp hit with declared | other
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp declared
    exact ⟨by nofun, by nofun, by nofun⟩
  · exact (quiet _ other).1

/-- This predicate exposes the remaining source typing obligation
after interpreting the guard. The field type itself must be read in
the ambient binding context. -/
def SortsAt (A : ClosedJudgment Judged B → Prop) (src : Scope B (context Δ U))
    (locals : Facts LogicRange.Judged B (context Δ U)) (a : Spec.Expr) (m : VLevel) : Prop :=
  ∃ q, src.write a = some q ∧
    From A ⟨context Δ U, ambient X M Δ U locals, domain q (origin X M Δ U m)⟩

def Admissible (A : ClosedJudgment Judged B → Prop) (src : Scope B (context Δ U))
    (locals : Facts LogicRange.Judged B (context Δ U)) (l : VLevel) (a : Spec.Expr) : Prop :=
  ∃ m : VLevel, m.WF U ∧ Spec.ProjectionSupport.allowed l m = true ∧
    SortsAt X M Δ A src locals a m

include clean quiet

theorem allowed_iff (receiver : l.WF U) :
    ProjectionSpelling.Allowed (From A) (ambient X M Δ U locals)
      (some (origin X M Δ U l)) src a ↔ Admissible X M Δ A src locals l a := by
  have guard := fun q => LevelBoundary.conditional_iff X M (fun j h => (clean j h).2)
    Δ (fun j h => (quiet j h).2) receiver (a := q)
  constructor
  · rintro ⟨q, read, proof⟩
    obtain ⟨f, wf, ok, sorted⟩ := (guard q).mp proof
    exact ⟨f, wf, ok, q, read, sorted⟩
  · rintro ⟨f, wf, ok, q, read, sorted⟩
    exact ⟨q, read, (guard q).mpr ⟨f, wf, ok, sorted⟩⟩

/-- The guarded source query is equivalent to selection after the
actual parameters. The result is the image of the unique selected type.
Indices of the family play no role in the parameter prefix. -/
theorem conditional (receiver : l.WF U) (obj : src.write x = some w)
    (args : Parameters (forallTel ds b) params s) (scope : src.write s = some z)
    (inside : params.length + n < ds.length) :
    From A ⟨context Δ U, ambient X M Δ U locals,
      guarded (src.recordAt owner).1 (src.recordAt owner).2 w (position n) first z
        (origin X M Δ U l) u⟩ ↔
      ∃ a, src.write a = some u ∧ Reads (Admissible X M Δ A src locals l) owner x params n
        (forallTel ds b) a := by
  rw [ProjectionTrace.conditional_iff (fun j h => (clean j h).1) (clear_context X M Δ quiet)]
  refine (ProjectionSpelling.opened_iff (owner := owner) obj args scope inside).trans ?_
  have eq : ProjectionSpelling.Allowed (From A) (ambient X M Δ U locals)
      (some (origin X M Δ U l)) src = Admissible X M Δ A src locals l :=
    funext fun a => propext (allowed_iff X M clean Δ quiet (src := src) (a := a) receiver)
  rw [eq]
  exact exists_congr fun _ => and_congr_right fun _ => (on_body args).symm

/-- The unconditional walk requires only representability of the
domains. The declaration that grants that permission is separate. -/
theorem absolute (obj : src.write x = some w)
    (args : Parameters (forallTel ds b) params s) (scope : src.write s = some z)
    (inside : params.length + n < ds.length) :
    From A ⟨context Δ U, ambient X M Δ U locals,
      ordinary (src.recordAt owner).1 (src.recordAt owner).2 w (position n) first z u⟩ ↔
      ∃ a, src.write a = some u ∧ Reads (fun a => (src.write a).isSome = true) owner x params n
        (forallTel ds b) a := by
  rw [ProjectionTrace.plain_iff (fun j h => (clean j h).1) (clear_context X M Δ quiet)]
  refine (ProjectionSpelling.opened_iff (owner := owner) obj args scope inside).trans ?_
  have eq : ProjectionSpelling.Allowed (From A) (ambient X M Δ U locals) none src =
      (fun a => (src.write a).isSome = true) := by
    funext a
    apply propext
    rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨q, h, _⟩ => ⟨q, h⟩, fun ⟨q, h⟩ => ⟨q, h, .absolute⟩⟩
  rw [eq]
  exact exists_congr fun _ => and_congr_right fun _ => (on_body args).symm

end ProjectionAgreement
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
