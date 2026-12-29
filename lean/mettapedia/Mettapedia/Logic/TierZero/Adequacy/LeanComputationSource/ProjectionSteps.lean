module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionInstances
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inversion of dependent field selection

No additional source inference can introduce an answer for any of
these three questions. The resulting inversion principle needs only
that neither the context nor the library already supplies an answer.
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

namespace ProjectionSteps

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts unit empty)
open ProjectionInputs
open AppliedFamily (field)
open ContainerInstance (substitute)
open ConstructorLookup (eta)
open Articles (name)
open Introductions (Predicate ReadingOf)
open ProjectionInstances
open Ordinary (From)
open scoped UnseenValues

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

inductive Part (D : Predicate B) : Predicate B
  | here {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr) (n : T B Ω pos)
      (a : T B Ω expr) (t : T B (expr :: Ω) expr) :
      Part D ⟨Ω, hs, ordinary c k e n n (field a t) a⟩
  | later {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr) (n i : T B Ω pos)
      (a : T B Ω expr) (t : T B (expr :: Ω) expr) (u : T B Ω expr) :
      D ⟨Ω, hs, ordinary c k e n (following i) (substitute t (project c k i e)) u⟩ →
      Part D ⟨Ω, hs, ordinary c k e n i (field a t) u⟩

variable [DecidableEq V] in
theorem ordinary_steps : ReadingOf (B := B) (judgment% "part") ordinarySites Part where
  cover := ⟨by kernel_reflexivity, by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | here c k e n a t =>
      exact .here c k e n a t
    | later c k e n i a t u h0 =>
      exact .later c k e n i a t u (lift _ h0)
  exactRead := by
    intro C D
    rw [Introductions.selected ordinary_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨case0, case1⟩ q step
      cases step with
      | @here Ω hs c k e n a t =>
        exact (here_use hs noSorts
          (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (four (kernel! e) (kernel! n) (kernel! a) (kernel! t))))).mp
          (case0 _ _ _ hs)
      | @later Ω hs c k e n i a t u h0 =>
        exact (later_use hs noSorts
          (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (Fin.cons (kernel! e) (Fin.cons (kernel! n)
            (four (kernel! i) (kernel! a) (kernel! t) (kernel! u))))))).mp
          (case1 _ _ _ hs) h0
    · intro use
      exact ⟨fun _ σ θ hs => (here_use hs σ θ).mpr
          (use (.here _ _ _ _ _ _)),
        fun _ σ θ hs => (later_use hs σ θ).mpr
          (fun h => use (.later _ _ _ _ _ _ _ _ h))⟩

inductive Conditional (D : Predicate B) : Predicate B
  | proofHere {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr) (n : T B Ω pos)
      (a : T B Ω expr) (t : T B (expr :: Ω) expr) (l m : T B Ω level) :
      D ⟨Ω, hs, domain a m⟩ →
      D ⟨Ω, hs, guard m l⟩ →
      Conditional D ⟨Ω, hs, guarded c k e n n (field a t) l a⟩
  | skip {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr) (n i : T B Ω pos)
      (a t u : T B Ω expr) (l : T B Ω level) :
      D ⟨Ω, hs, guarded c k e n (following i) t l u⟩ →
      Conditional D ⟨Ω, hs, guarded c k e n i (field a (under t)) l u⟩
  | through {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr) (n i : T B Ω pos)
      (a : T B Ω expr) (t : T B (expr :: Ω) expr) (u : T B Ω expr) (l m : T B Ω level) :
      D ⟨Ω, hs, domain a m⟩ →
      D ⟨Ω, hs, guard m l⟩ →
      D ⟨Ω, hs, guarded c k e n (following i) (substitute t (project c k i e)) l u⟩ →
      Conditional D ⟨Ω, hs, guarded c k e n i (field a t) l u⟩

variable [DecidableEq V] in
theorem guarded_steps : ReadingOf (B := B) (judgment% "proofPart") guardedSites Conditional where
  cover := ⟨by kernel_reflexivity, by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | proofHere c k e n a t l m h0 h1 =>
      exact .proofHere c k e n a t l m (lift _ h0) (lift _ h1)
    | skip c k e n i a t u l h0 =>
      exact .skip c k e n i a t u l (lift _ h0)
    | through c k e n i a t u l m h0 h1 h2 =>
      exact .through c k e n i a t u l m (lift _ h0) (lift _ h1) (lift _ h2)
  exactRead := by
    intro C D
    rw [Introductions.selected guarded_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨case0, case1, case2⟩ q step
      cases step with
      | @proofHere Ω hs c k e n a t l m h0 h1 =>
        exact (proofHere_use hs noSorts
          (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (Fin.cons (kernel! e) (Fin.cons (kernel! n)
            (four (kernel! a) (kernel! t) (kernel! l) (kernel! m))))))).mp
          (case0 _ _ _ hs) ⟨h0, h1⟩
      | @skip Ω hs c k e n i a t u l h0 =>
        exact (skip_use hs noSorts
          (Fin.cons (kernel! c)
            (Fin.cons (kernel! k) (Fin.cons (kernel! e)
            (Fin.cons (kernel! n) (Fin.cons (kernel! i)
            (four (kernel! a) (kernel! t) (kernel! u) (kernel! l)))))))).mp
          (case1 _ _ _ hs) h0
      | @through Ω hs c k e n i a t u l m h0 h1 h2 =>
        exact (through_use hs noSorts
          (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (Fin.cons (kernel! e) (Fin.cons (kernel! n)
            (Fin.cons (kernel! i) (Fin.cons (kernel! a)
            (four (kernel! t) (kernel! u) (kernel! l) (kernel! m))))))))).mp
          (case2 _ _ _ hs) ⟨h0, h1, h2⟩
    · intro use
      exact ⟨fun _ σ θ hs => (proofHere_use hs σ θ).mpr
          (fun h => use (.proofHere _ _ _ _ _ _ _ _ h.1 h.2)),
        fun _ σ θ hs => (skip_use hs σ θ).mpr
          (fun h => use (.skip _ _ _ _ _ _ _ _ _ h)),
        fun _ σ θ hs => (through_use hs σ θ).mpr
          (fun h => use (.through _ _ _ _ _ _ _ _ _ _ h.1 h.2.1 h.2.2))⟩

inductive Choose (D : Predicate B) : Predicate B
  | recordField {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (s : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr)
      (n : T B Ω pos) (w : T B Ω eta) (b t a : T B Ω expr) :
      D ⟨Ω, hs, record s c k w b t⟩ →
      D ⟨Ω, hs, ordinary c k e n first t a⟩ →
      Choose D ⟨Ω, hs, selection s c k e n b a⟩
  | earlierField {Ω : List (Ty H V)} {hs : Facts Judged B Ω}
      (s : T B Ω expr) (c : T B Ω name) (k : T B Ω pos) (e : T B Ω expr)
      (n : T B Ω pos) (b t : T B Ω expr) (l : T B Ω level) (a : T B Ω expr) :
      D ⟨Ω, hs, earlier s c k b t l⟩ →
      D ⟨Ω, hs, guarded c k e n first t l a⟩ →
      Choose D ⟨Ω, hs, selection s c k e n b a⟩

variable [DecidableEq V] in
theorem selection_steps : ReadingOf (B := B) (judgment% "selectField") selectionSites Choose where
  cover := ⟨by kernel_reflexivity, by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | recordField s c k e n w b t a h0 h1 =>
      exact .recordField s c k e n w b t a (lift _ h0) (lift _ h1)
    | earlierField s c k e n b t l a h0 h1 =>
      exact .earlierField s c k e n b t l a (lift _ h0) (lift _ h1)
  exactRead := by
    intro C D
    rw [Introductions.selected selection_read (by kernel_reflexivity) C D]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨case0, case1⟩ q step
      cases step with
      | @recordField Ω hs s c k e n w b t a h0 h1 =>
        exact (recordField_use hs noSorts
          (Fin.cons (kernel! s)
            (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (Fin.cons (kernel! e) (Fin.cons (kernel! n)
            (four (kernel! w) (kernel! b) (kernel! t) (kernel! a)))))))).mp
          (case0 _ _ _ hs) ⟨h0, h1⟩
      | @earlierField Ω hs s c k e n b t l a h0 h1 =>
        exact (earlierField_use hs noSorts
          (Fin.cons (kernel! s)
            (Fin.cons (kernel! c) (Fin.cons (kernel! k)
            (Fin.cons (kernel! e) (Fin.cons (kernel! n)
            (four (kernel! b) (kernel! t) (kernel! l) (kernel! a)))))))).mp
          (case1 _ _ _ hs) ⟨h0, h1⟩
    · intro use
      exact ⟨fun _ σ θ hs => (recordField_use hs σ θ).mpr
          (fun h => use (.recordField _ _ _ _ _ _ _ _ _ h.1 h.2)),
        fun _ σ θ hs => (earlierField_use hs σ θ).mpr
          (fun h => use (.earlierField _ _ _ _ _ _ _ _ _ h.1 h.2))⟩

end ProjectionSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
