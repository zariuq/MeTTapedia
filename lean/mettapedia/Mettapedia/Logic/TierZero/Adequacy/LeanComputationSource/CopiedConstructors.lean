module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NamedContainer
public import Mettapedia.GSLT.Compilation.Correctness.FamilyApplication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Which constructors a container contributes

The selection walks the original public rows. Their two positions
supply the name of each constructor. A structure marker imposes a
bound but disappears from the copy. A previous repeated suffix
contributes no further constructors.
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

namespace CopiedConstructors
open ConstructorLookup (pos first following ctor done stop marker flag Row emitRow)
open ConstructorFormation (repeatAt entryAt closeAt endAt boundAt repeats)
open FieldFormation (five)
open Elimination (markedAt)
open UnseenValues (head)
open InductiveAdmission (abstractHead firstAt memberAt)
open ContainerInstance (beneath substitute shift)
open RepeatedRows (Item group row rowAt)
open NestedExpansion (tailFunction prepend raised)
open Introductions (Predicate ReadingOf)

def sites : List Nat := evaluated%
  (["CopiedConstructor","CopiedComplete","CopiedStructure","CopiedDone","CopiedRepeats"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V)
    (e : T B Γ elimination) (g : T B Γ head) (k i : T B Γ pos)
    (q : T B (head :: Γ) expr) (s : T B Γ seqTy) (y : T B (seqTy :: Γ) seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "copied"),τ⟩,.cons e (.cons g (.cons k (.cons i
    (.cons (abstractHead q) (.cons s (.cons (tailFunction y) .nil))))))⟩

def nameAt (τ : Parameter [] → Ty H V) (g : T B Γ head) (k i : T B Γ pos) : T B Γ head :=
  .op (.inl ⟨.declared ⟨.inl (operation% "ConstructorOf"),τ⟩,rfl⟩) (.cons (memberAt τ g k) (.cons i .nil))

abbrev ask (e : T B Γ elimination) (g : T B Γ head) (k i : T B Γ pos)
    (q : T B (head :: Γ) expr) (s : T B Γ seqTy) (y : T B (seqTy :: Γ) seqTy) :=
  askAt noSorts e g k i q s y

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def entry : Rule :=
  let E := beneath (selection := sourceRules) [("Y",[seqTy])] <|
    scope (names := []) [("E",elimination),("g",head),("k",pos),("i",pos),
      ("q",.arrow head expr),("C",expr),("G",seqTy),("Y",.arrow seqTy seqTy)]
    [("q",1),("Y",1),("q",1),("q",1),("Y",1),("E",0),("g",0),
      ("k",0),("i",0),("q",0),("C",0),("G",0),("Y",0)]
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (0 : Fin 8))) .nil
  let g {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (1 : Fin 8))) .nil
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (2 : Fin 8))) .nil
  let i {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (3 : Fin 8))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 8))) (.cons x .nil)
  let c {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (5 : Fin 8))) .nil
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (6 : Fin 8))) .nil
  let y {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (7 : Fin 8))) (.cons x .nil)
  .mk [] E ([premise [] (ask e g k (following i) (q (.var .zero)) s (y (.var .zero)))],
    ask e g k i (q (.var .zero)) (ctor c s)
      (row (q (nameAt noSorts g k i)) c (y (.var .zero))))

def boundary : Rule :=
  let E := beneath (selection := sourceRules) [("q",[head]),("Y",[seqTy])] <|
    scope (names := []) [("E",elimination),("g",head),("k",pos),("i",pos),
      ("q",.arrow head expr),("G",seqTy),("Y",.arrow seqTy seqTy)]
    [("q",1),("Y",1),("q",1),("Y",1),("E",0),("g",0),("k",0),
      ("i",0),("q",0),("G",0),("Y",0)]
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (0 : Fin 7))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 7))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 7))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 7))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 7))) (.cons x .nil)
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (5 : Fin 7))) .nil
  let y {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (6 : Fin 7))) (.cons x .nil)
  .mk [] E ([premise [] (ask e g (following k) first (q (.var .zero)) s (y (.var .zero)))],
    ask e g k i (q (.var .zero)) (stop s) (stop (y (.var .zero))))

def record : Rule :=
  let E := beneath (selection := sourceRules) [("q",[head]),("Y",[seqTy])] <|
    scope (names := []) [("E",elimination),("g",head),("k",pos),("i",pos),
      ("q",.arrow head expr),("w",eta),("G",seqTy),("Y",.arrow seqTy seqTy)]
    [("q",1),("Y",1),("q",1),("Y",1),("E",0),("g",0),("k",0),
      ("i",0),("q",0),("w",0),("G",0),("Y",0)]
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (0 : Fin 8))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 8))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 8))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 8))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 8))) (.cons x .nil)
  let w : T (unknowns E) [] eta := .op (.inr (.mk (5 : Fin 8))) .nil
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (6 : Fin 8))) .nil
  let y {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (7 : Fin 8))) (.cons x .nil)
  .mk [] E ([premise [] (EliminationTags.ask .bounded e),
    premise [] (ask e g k i (q (.var .zero)) s (y (.var .zero)))],
    ask e g k i (q (.var .zero)) (marker w s) (y (.var .zero)))

def finish : Rule :=
  let E := beneath (selection := sourceRules) [("q",[head])] <|
    scope (names := []) [("E",elimination),("g",head),("k",pos),("i",pos),
      ("q",.arrow head expr)]
    [("q",1),("E",0),("g",0),("k",0),("i",0),("q",0)]
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (0 : Fin 5))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 5))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 5))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 5))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 5))) (.cons x .nil)
  .mk [] E ([],ask e g k i (q (.var .zero)) done (.var .zero))

def pending : Rule :=
  let E := beneath (selection := sourceRules) [("q",[head])] <|
    scope (names := []) [("E",elimination),("g",head),("k",pos),("i",pos),
      ("q",.arrow head expr),("G",seqTy)]
    [("q",1),("E",0),("g",0),("k",0),("i",0),("q",0),("G",0)]
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (0 : Fin 6))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 6))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 6))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 6))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 6))) (.cons x .nil)
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([],ask e g k i (q (.var .zero)) (repeats s) (.var .zero))

abbrev allSites := [entry,boundary,record,finish,pending]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

noncomputable def add (g : T B Γ head) (k i : T B Γ pos) (q : T B (head :: Γ) expr)
    (c : T B Γ expr) (y : T B (seqTy :: Γ) seqTy) : T B (seqTy :: Γ) seqTy :=
  row (shift seqTy (substitute q (nameAt noSorts g k i))) (shift seqTy c) y

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem entry_use (θ : Given entry σ B Γ) :
    let e : T B Γ elimination := kernel! θ (0 : Fin 8)
    let g : T B Γ head := kernel! θ (1 : Fin 8)
    let k : T B Γ pos := kernel! θ (2 : Fin 8)
    let i : T B Γ pos := kernel! θ (3 : Fin 8)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 8)
    let c : T B Γ expr := kernel! θ (5 : Fin 8)
    let s : T B Γ seqTy := kernel! θ (6 : Fin 8)
    let y : T B (seqTy :: Γ) seqTy := kernel! θ (7 : Fin 8)
    Goes C D hs entry σ θ ↔
      (D ⟨Γ,hs,ask e g k (following i) q s y⟩ →
       D ⟨Γ,hs,ask e g k i q (ctor c s) (add g k i q c y)⟩) := by
  intro e g k i q c s y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written e) (written g)
      (written k) (nextAt (image σ) (written i)) (writtenAtVar q) (written s) (writtenAtVar y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · refine .trans (b := askAt (image σ) (written e) (written g) (written k) (written i)
      (writtenAtVar q) (entryAt (image σ) (written c) (written s))
      (rowAt (image σ) (writtenUnderAt (k := seqTy)
        (nameAt (image σ) (writtenBelow seqTy g) (writtenBelow seqTy k) (writtenBelow seqTy i)) q)
        (writtenBelow seqTy c) (writtenAtVar y))) (by kernel_rfl) ?_
    have name : nameAt noSorts (shift seqTy g) (shift seqTy k) (shift seqTy i) =
        shift seqTy (nameAt noSorts g k i) := rfl
    simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenBelow_eq]
    rw [name,writtenUnderAt_weaken]
    rfl

theorem boundary_use (θ : Given boundary σ B Γ) :
    let e : T B Γ elimination := kernel! θ (0 : Fin 7)
    let g : T B Γ head := kernel! θ (1 : Fin 7)
    let k : T B Γ pos := kernel! θ (2 : Fin 7)
    let i : T B Γ pos := kernel! θ (3 : Fin 7)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 7)
    let s : T B Γ seqTy := kernel! θ (5 : Fin 7)
    let y : T B (seqTy :: Γ) seqTy := kernel! θ (6 : Fin 7)
    Goes C D hs boundary σ θ ↔
      (D ⟨Γ,hs,ask e g (following k) first q s y⟩ →
       D ⟨Γ,hs,ask e g k i q (stop s) (stop y)⟩) := by
  intro e g k i q s y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written e) (written g)
      (nextAt (image σ) (written k)) (firstAt (image σ)) (writtenAtVar q) (written s) (writtenAtVar y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written e) (written g) (written k) (written i)
      (writtenAtVar q) (closeAt (image σ) (written s)) (closeAt (image σ) (writtenAtVar y)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem record_use (θ : Given record σ B Γ) :
    let e : T B Γ elimination := kernel! θ (0 : Fin 8)
    let g : T B Γ head := kernel! θ (1 : Fin 8)
    let k : T B Γ pos := kernel! θ (2 : Fin 8)
    let i : T B Γ pos := kernel! θ (3 : Fin 8)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 8)
    let w : T B Γ eta := kernel! θ (5 : Fin 8)
    let s : T B Γ seqTy := kernel! θ (6 : Fin 8)
    let y : T B (seqTy :: Γ) seqTy := kernel! θ (7 : Fin 8)
    Goes C D hs record σ θ ↔
      (D ⟨Γ,hs,EliminationTags.ask .bounded e⟩ ∧ D ⟨Γ,hs,ask e g k i q s y⟩ →
       D ⟨Γ,hs,ask e g k i q (marker w s) y⟩) := by
  intro e g k i q w s y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,boundAt (image σ) (written e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written e) (written g)
      (written k) (written i) (writtenAtVar q) (written s) (writtenAtVar y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (written e) (written g) (written k) (written i)
      (writtenAtVar q) (markedAt (image σ) (written w) (written s)) (writtenAtVar y))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem finish_use (θ : Given finish σ B Γ) :
    let e : T B Γ elimination := kernel! θ (0 : Fin 5)
    let g : T B Γ head := kernel! θ (1 : Fin 5)
    let k : T B Γ pos := kernel! θ (2 : Fin 5)
    let i : T B Γ pos := kernel! θ (3 : Fin 5)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 5)
    Goes C D hs finish σ θ ↔ D ⟨Γ,hs,ask e g k i q done (.var .zero)⟩ := by
  intro e g k i q
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (written e) (written g) (written k) (written i)
      (writtenAtVar q) (endAt (image σ)) (.var .zero))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem pending_use (θ : Given pending σ B Γ) :
    let e : T B Γ elimination := kernel! θ (0 : Fin 6)
    let g : T B Γ head := kernel! θ (1 : Fin 6)
    let k : T B Γ pos := kernel! θ (2 : Fin 6)
    let i : T B Γ pos := kernel! θ (3 : Fin 6)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 6)
    let s : T B Γ seqTy := kernel! θ (5 : Fin 6)
    Goes C D hs pending σ θ ↔ D ⟨Γ,hs,ask e g k i q (repeats s) (.var .zero)⟩ := by
  intro e g k i q s
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (written e) (written g) (written k) (written i)
      (writtenAtVar q) (repeatAt (image σ) (written s)) (.var .zero))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

end


inductive Needed (D : Predicate B) : Predicate B
  | entry {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {e g k i q s y} (c : T B Ω expr) :
      D ⟨Ω,hs,ask e g k (following i) q s y⟩ → Needed D ⟨Ω,hs,ask e g k i q (ctor c s) (add g k i q c y)⟩
  | boundary {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {e g k q s y} (i : T B Ω pos) :
      D ⟨Ω,hs,ask e g (following k) first q s y⟩ → Needed D ⟨Ω,hs,ask e g k i q (stop s) (stop y)⟩
  | record {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {e g k i q s y} (w : T B Ω eta) :
      D ⟨Ω,hs,EliminationTags.ask .bounded e⟩ → D ⟨Ω,hs,ask e g k i q s y⟩ →
      Needed D ⟨Ω,hs,ask e g k i q (marker w s) y⟩
  | finish {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {e g k i q} :
      Needed D ⟨Ω,hs,ask e g k i q done (.var .zero)⟩
  | pending {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {e g k i q s} :
      Needed D ⟨Ω,hs,ask e g k i q (repeats s) (.var .zero)⟩

private def six {P : Fin 6 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5

private def seven {P : Fin 7 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5)
    (a6 : P 6) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6

private def eight {P : Fin 8 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5)
    (a6 : P 6) (a7 : P 7) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7

theorem introductions : ReadingOf (B := B) (judgment% "copied") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | entry c h => exact .entry c (lift _ h)
    | boundary i h => exact .boundary i (lift _ h)
    | record w h more => exact .record w (lift _ h) (lift _ more)
    | finish => exact .finish
    | pending => exact .pending
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨newEntry,endRow,mark,full,tail⟩ query step
      cases step with
      | @entry Ω hs e g k i q s y c rest =>
        exact (entry_use hs noSorts (eight (kernel! e) (kernel! g) (kernel! k) (kernel! i)
          (kernel! q) (kernel! c) (kernel! s) (kernel! y))).mp (newEntry _ _ _ hs) rest
      | @boundary Ω hs e g k q s y i rest =>
        exact (boundary_use hs noSorts (seven (kernel! e) (kernel! g) (kernel! k) (kernel! i)
          (kernel! q) (kernel! s) (kernel! y))).mp (endRow _ _ _ hs) rest
      | @record Ω hs e g k i q s y w bound rest =>
        exact (record_use hs noSorts (eight (kernel! e) (kernel! g) (kernel! k) (kernel! i)
          (kernel! q) (kernel! w) (kernel! s) (kernel! y))).mp (mark _ _ _ hs) ⟨bound,rest⟩
      | @finish Ω hs e g k i q =>
        exact (finish_use hs noSorts (five (kernel! e) (kernel! g) (kernel! k) (kernel! i)
          (kernel! q))).mp (full _ _ _ hs)
      | @pending Ω hs e g k i q s =>
        exact (pending_use hs noSorts (six (kernel! e) (kernel! g) (kernel! k) (kernel! i)
          (kernel! q) (kernel! s))).mp (tail _ _ _ hs)
    · intro step
      exact ⟨fun _ σ θ hs => (entry_use hs σ θ).mpr (fun h => step (.entry _ h)),
        fun _ σ θ hs => (boundary_use hs σ θ).mpr (fun h => step (.boundary _ h)),
        fun _ σ θ hs => (record_use hs σ θ).mpr (fun h => step (.record _ h.1 h.2)),
        fun _ σ θ hs => (finish_use hs σ θ).mpr (step .finish),
        fun _ σ θ hs => (pending_use hs σ θ).mpr (step .pending)⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "copied") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
    (e : T B Γ elimination) (g : T B Γ head) (q : T B (head :: Γ) expr)

include clean quiet

theorem recovers_iff (k i : T B Γ pos) (s : T B Γ seqTy) (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k i q s y⟩ ↔ Needed (From A) ⟨Γ,hs,ask e g k i q s y⟩ :=
  introductions.recover clean quiet rfl

theorem entry_iff (k i : T B Γ pos) (c : T B Γ expr) (s : T B Γ seqTy)
    (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k i q (ctor c s) y⟩ ↔
      ∃ rest, From A ⟨Γ,hs,ask e g k (following i) q s rest⟩ ∧ y = add g k i q c rest := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | entry _ h => exact ⟨_,h,rfl⟩
  · rintro ⟨_,step,rfl⟩
    exact .entry _ step

theorem boundary_iff (k i : T B Γ pos) (s : T B Γ seqTy) (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k i q (stop s) y⟩ ↔
      ∃ rest, From A ⟨Γ,hs,ask e g (following k) first q s rest⟩ ∧ y = stop rest := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | boundary _ h => exact ⟨_,h,rfl⟩
  · rintro ⟨_,step,rfl⟩
    exact .boundary _ step

theorem record_iff (k i : T B Γ pos) (w : T B Γ eta) (s : T B Γ seqTy)
    (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k i q (marker w s) y⟩ ↔
      From A ⟨Γ,hs,EliminationTags.ask .bounded e⟩ ∧ From A ⟨Γ,hs,ask e g k i q s y⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | record _ h a => exact ⟨h,a⟩
  · exact fun h => .record _ h.1 h.2

theorem finish_iff (k i : T B Γ pos) (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k i q done y⟩ ↔ y = .var .zero := by
  rw [recovers_iff clean quiet]
  exact ⟨fun h => by cases h; rfl,fun h => by subst y; exact .finish⟩

theorem repeats_iff (k i : T B Γ pos) (s : T B Γ seqTy) (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k i q (repeats s) y⟩ ↔ y = .var .zero := by
  rw [recovers_iff clean quiet]
  exact ⟨fun h => by cases h; rfl,fun h => by subst y; exact .pending⟩

section Rows
omit clean quiet

noncomputable section

def fieldsAt (g : T B Γ head) (q : T B (head :: Γ) expr)
    (k : T B Γ pos) : T B Γ pos → List (T B Γ expr) → List (Item B Γ)
  | _, [] => []
  | i, c :: cs => (substitute q (nameAt noSorts g k i),c) :: fieldsAt g q k (following i) cs

def copied (g : T B Γ head) (q : T B (head :: Γ) expr) :
    T B Γ pos → List (Row B Γ) → List (List (Item B Γ))
  | _, [] => []
  | k, r :: rs => fieldsAt g q k first r.fields :: copied g q (following k) rs

def advance : T B Γ pos → Nat → T B Γ pos
  | k, 0 => k
  | k, n+1 => advance (following k) n

end

omit [DecidableEq V] in
theorem field_position (k i : T B Γ pos) (xs : List (T B Γ expr)) (j : Nat) :
    (fieldsAt g q k i xs)[j]? =
      xs[j]?.map (fun c => (substitute q (nameAt noSorts g k (advance i j)),c)) := by
  induction xs generalizing i j with
  | nil => simp [fieldsAt]
  | cons c cs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ j

omit [DecidableEq V] in
theorem position (k : T B Γ pos) (rs : List (Row B Γ)) (j : Nat) :
    (copied g q k rs)[j]? = rs[j]?.map (fun r => fieldsAt g q (advance k j) first r.fields) := by
  induction rs generalizing k j with
  | nil => simp [copied]
  | cons a rs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ j

omit [DecidableEq V] in
/-- Two indices recover both the instantiated constructor and its
type. At the end of one row the index within the row starts over. -/
theorem original (args : List (T B Γ expr)) (rs : List (Row B Γ)) (i j : Nat) :
    ((copied g (ContainerInstance.underHead args) first rs)[i]?.bind fun xs => xs[j]?) =
      ((rs[i]?.bind fun r => r.fields[j]?).map fun c =>
        (ContainerInstance.applyArgs (UnseenValues.const
          (nameAt noSorts g (advance first i) (advance first j))) args,c)) := by
  rw [position]
  cases rs[i]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some,Option.bind_some,field_position,ContainerInstance.specializes]

end Rows

theorem fields_iff (k i : T B Γ pos) (ts : List (T B Γ expr)) (s : T B Γ seqTy)
    (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k i q (emitRow ts s) y⟩ ↔
      ∃ rest, From A ⟨Γ,hs,ask e g (following k) first q s rest⟩ ∧
        y = group ((fieldsAt g q k i ts).map raised) rest := by
  induction ts generalizing i y with
  | nil => exact boundary_iff clean quiet _ _ _ _ _ _ _
  | cons c ts ih =>
    change From A ⟨Γ,hs,ask e g k i q (ctor c (emitRow ts s)) y⟩ ↔ _
    rw [entry_iff clean quiet]
    constructor
    · rintro ⟨tail,step,rfl⟩
      obtain ⟨z,more,rfl⟩ := (ih _ _).mp step
      exact ⟨z,more,rfl⟩
    · rintro ⟨z,more,rfl⟩
      exact ⟨_,(ih _ _).mpr ⟨z,more,rfl⟩,rfl⟩

theorem row_iff (k : T B Γ pos) (r : Row B Γ) (s : T B Γ seqTy)
    (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k first q (r.write s) y⟩ ↔
      (r.permission.isSome → From A ⟨Γ,hs,EliminationTags.ask .bounded e⟩) ∧
        ∃ rest, From A ⟨Γ,hs,ask e g (following k) first q s rest⟩ ∧
          y = group ((fieldsAt g q k first r.fields).map raised) rest := by
  unfold Row.write
  cases r.permission with
  | none => simpa only [Option.isSome_none,Bool.false_eq_true,false_implies,true_and] using
      fields_iff clean quiet e g q k first r.fields s y
  | some b =>
    rw [record_iff clean quiet,fields_iff clean quiet]
    simp

/-- A container contributes only its original groups. The continuation
is determined even in the presence of empty rows and inherited markers. -/
theorem table_iff (k : T B Γ pos) (rs : List (Row B Γ)) (s : T B Γ seqTy)
    (ends : s = done ∨ ∃ h, s = repeats h) (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g k first q (rs.foldr Row.write s) y⟩ ↔
      (∀ a ∈ rs, a.permission.isSome → From A ⟨Γ,hs,EliminationTags.ask .bounded e⟩) ∧
      y = prepend (copied g q k rs) := by
  induction rs generalizing k y with
  | nil =>
    simp only [List.foldr_nil,List.not_mem_nil,false_implies,implies_true,true_and]
    rcases ends with rfl | ⟨h,rfl⟩
    · exact finish_iff clean quiet _ _ _ _ _ _
    · exact repeats_iff clean quiet _ _ _ _ _ _ _
  | cons a rs ih =>
    rw [List.foldr_cons,row_iff clean quiet,List.forall_mem_cons]
    constructor
    · rintro ⟨permission,rest,step,rfl⟩
      obtain ⟨later,rfl⟩ := (ih _ _).mp step
      exact ⟨⟨permission,later⟩,rfl⟩
    · rintro ⟨⟨permission,later⟩,rfl⟩
      exact ⟨permission,_,(ih _ _).mpr ⟨later,rfl⟩,rfl⟩


theorem deterministic (k : T B Γ pos) (rs : List (Row B Γ)) (s : T B Γ seqTy)
    (ends : s = done ∨ ∃ h, s = repeats h)
    {x y : T B (seqTy :: Γ) seqTy}
    (one : From A ⟨Γ,hs,ask e g k first q (rs.foldr Row.write s) x⟩)
    (two : From A ⟨Γ,hs,ask e g k first q (rs.foldr Row.write s) y⟩) : x = y :=
  ((table_iff clean quiet e g q k rs s ends _).mp one).2.trans
    ((table_iff clean quiet e g q k rs s ends _).mp two).2.symm

theorem requires_bound (k : T B Γ pos) (rs : List (Row B Γ)) (s : T B Γ seqTy)
    (ends : s = done ∨ ∃ h, s = repeats h)
    (mark : ∃ a ∈ rs, a.permission.isSome)
    (no : ¬ From A ⟨Γ,hs,EliminationTags.ask .bounded e⟩)
    (y : T B (seqTy :: Γ) seqTy) :
    ¬ From A ⟨Γ,hs,ask e g k first q (rs.foldr Row.write s) y⟩ := by
  intro step
  obtain ⟨a,m,explicit⟩ := mark
  exact no (((table_iff clean quiet e g q k rs s ends _).mp step).1 a m explicit)

/-- A declaration nested in its container carries its own repeated
suffix. Repeating the container does not copy that suffix again. -/
theorem prior_suffix (rs : List (Row B Γ)) (s : T B Γ seqTy) (y : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,ask e g first first q (rs.foldr Row.write (repeats s)) y⟩ ↔
      From A ⟨Γ,hs,ask e g first first q (rs.foldr Row.write done) y⟩ := by
  rw [table_iff clean quiet e g q _ _ _ (.inr ⟨s,rfl⟩),
    table_iff clean quiet e g q _ _ _ (.inl rfl)]

end CopiedConstructors
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
