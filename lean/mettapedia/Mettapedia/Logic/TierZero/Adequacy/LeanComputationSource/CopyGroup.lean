module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CopiedConstructors
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Copying a nested group

A public type former consumes one new local family. An auxiliary
member of the old declaration consumes no new family. Its own
container is substituted before the walk continues. At the end,
composition inserts the original constructors into the pending table.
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

namespace CopyGroup
open ConstructorLookup (pos first following Row)
open Elimination (block whereAt formerAt under bindsAt)
open FieldFormation (among amongAt arity arityAt)
open UnseenValues (head convertAt convert)
open InductiveAdmission (firstAt memberAt)
open ContainerInstance (beneath substitute shift)
open BlockFormation (withFormer nestedAt)
open MutualFeatures (nested)
open NestedExpansion (askAt ask copyAt copy prepend)
open CopiedConstructors (nextAt copied)
open Introductions (Predicate ReadingOf)

def sites : List Nat := evaluated%
  (["CopyType","CopyNested","CopyWhere"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def former : Rule :=
  let E := beneath (selection := sourceRules) [("X",[seqTy])] <|
    scope (names := []) [("l",level),("E",elimination),("g",head),("k",pos),
      ("q",.arrow head expr),("U",expr),("I",.arrow expr block),("F",expr),
      ("T",expr),("B",.arrow expr block),("V",.arrow expr block),("X",.arrow seqTy seqTy)]
    [("q",1),("I",1),("q",1),("B",1),("V",1),("q",1),("X",1),
      ("q",1),("I",1),("B",1),("q",1),("V",1),("X",1),("l",0),
      ("E",0),("g",0),("k",0),("q",0),("U",0),("I",0),("F",0),
      ("T",0),("B",0),("V",0),("X",0)]
  let l {Ω} : T (unknowns E) Ω level := .op (.inr (.mk (0 : Fin 12))) .nil
  let e {Ω} : T (unknowns E) Ω elimination := .op (.inr (.mk (1 : Fin 12))) .nil
  let g {Ω} : T (unknowns E) Ω head := .op (.inr (.mk (2 : Fin 12))) .nil
  let k {Ω} : T (unknowns E) Ω pos := .op (.inr (.mk (3 : Fin 12))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 12))) (.cons x .nil)
  let u : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 12))) .nil
  let i {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (6 : Fin 12))) (.cons x .nil)
  let f : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 12))) .nil
  let t {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (8 : Fin 12))) .nil
  let b {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (9 : Fin 12))) (.cons x .nil)
  let v {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (10 : Fin 12))) (.cons x .nil)
  let x {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (11 : Fin 12))) (.cons x .nil)
  .mk [] E ([premise [] (convert f f t),premise [] (arity t l),
    .claim ⟨[expr],[among (.var .zero),bindsAt noSorts (.var .zero) t],
      copy l e g (following k) (q (.var .zero))
        (i (q (memberAt noSorts g k))) (b (.var .zero)) (v (q (memberAt noSorts g k))) (x (.var .zero))⟩],
    copy l e g k (q (.var .zero)) (formerAt noSorts u (i (.var .zero)))
      (nested f t (b (.var .zero))) (nested (q (memberAt noSorts g k)) t (v (.var .zero))) (x (.var .zero)))

def auxiliary : Rule :=
  let E := beneath (selection := sourceRules) [("q",[head]),("X",[seqTy])] <|
    scope (names := []) [("l",level),("E",elimination),("g",head),("k",pos),
      ("q",.arrow head expr),("F",expr),("U",expr),("I",.arrow expr block),
      ("B",block),("V",block),("X",.arrow seqTy seqTy)]
    [("q",1),("I",1),("X",1),("q",1),("I",1),("X",1),("l",0),
      ("E",0),("g",0),("k",0),("q",0),("F",0),("U",0),("I",0),
      ("B",0),("V",0),("X",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 11))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 11))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (2 : Fin 11))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 11))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 11))) (.cons x .nil)
  let f : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 11))) .nil
  let u : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 11))) .nil
  let i {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω block :=
    .op (.inr (.mk (7 : Fin 11))) (.cons x .nil)
  let b : T (unknowns E) [] block := .op (.inr (.mk (8 : Fin 11))) .nil
  let v : T (unknowns E) [] block := .op (.inr (.mk (9 : Fin 11))) .nil
  let x {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (10 : Fin 11))) (.cons x .nil)
  .mk [] E ([premise [] (copy l e g (following k) (q (.var .zero)) (i f) b v (x (.var .zero)))],
    copy l e g k (q (.var .zero)) (nested f u (i (.var .zero))) b v (x (.var .zero)))

def boundary : Rule :=
  let E := beneath (selection := sourceRules) [("q",[head]),("X",[seqTy]),("Y",[seqTy])] <|
    scope (names := []) [("l",level),("E",elimination),("g",head),("k",pos),
      ("q",.arrow head expr),("G",seqTy),("B",block),("V",block),
      ("X",.arrow seqTy seqTy),("Y",.arrow seqTy seqTy)]
    [("q",1),("Y",1),("X",1),("Y",1),("q",1),("X",1),("l",0),
      ("E",0),("g",0),("k",0),("q",0),("G",0),("B",0),("V",0),
      ("X",0),("Y",0)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 10))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 10))) .nil
  let g : T (unknowns E) [] head := .op (.inr (.mk (2 : Fin 10))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (3 : Fin 10))) .nil
  let q {Ω} (x : T (unknowns E) Ω head) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 10))) (.cons x .nil)
  let s : T (unknowns E) [] seqTy := .op (.inr (.mk (5 : Fin 10))) .nil
  let b : T (unknowns E) [] block := .op (.inr (.mk (6 : Fin 10))) .nil
  let v : T (unknowns E) [] block := .op (.inr (.mk (7 : Fin 10))) .nil
  let x {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (8 : Fin 10))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω seqTy) : T (unknowns E) Ω seqTy :=
    .op (.inr (.mk (9 : Fin 10))) (.cons x .nil)
  .mk [] E ([premise [] (CopiedConstructors.ask e g first first (q (.var .zero)) s (y (.var .zero))),
    premise [] (ask l e b v (x (y (.var .zero))))],
    copy l e g k (q (.var .zero)) (whereAt noSorts s) b v (x (.var .zero)))

abbrev allSites := [former,auxiliary,boundary]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

/-- At the next type, the caller's new variable is local to the fresh
view. All other references pass that binder unchanged. -/
noncomputable def afterFormer (l : T B Γ level) (e : T B Γ elimination) (g : T B Γ head)
    (k : T B Γ pos) (q : T B (head :: Γ) expr)
    (i b v : T B (expr :: Γ) block) (x : T B (seqTy :: Γ) seqTy) : J B (expr :: Γ) :=
  let actual := substitute q (memberAt noSorts g k)
  copy (under l) (under e) (under g) (following (under k)) (reopenUnder expr q)
    (under (substitute i actual)) b (under (substitute v actual)) (reopenUnder expr x)

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem former_use (θ : Given former σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 12)
    let e : T B Γ elimination := kernel! θ (1 : Fin 12)
    let g : T B Γ head := kernel! θ (2 : Fin 12)
    let k : T B Γ pos := kernel! θ (3 : Fin 12)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 12)
    let u : T B Γ expr := kernel! θ (5 : Fin 12)
    let i : T B (expr :: Γ) block := kernel! θ (6 : Fin 12)
    let f : T B Γ expr := kernel! θ (7 : Fin 12)
    let t : T B Γ expr := kernel! θ (8 : Fin 12)
    let b : T B (expr :: Γ) block := kernel! θ (9 : Fin 12)
    let v : T B (expr :: Γ) block := kernel! θ (10 : Fin 12)
    let x : T B (seqTy :: Γ) seqTy := kernel! θ (11 : Fin 12)
    Goes C D hs former σ θ ↔
      (D ⟨Γ,hs,convert f f t⟩ ∧ D ⟨Γ,hs,arity t l⟩ ∧
        D ⟨expr :: Γ,withFormer hs t,afterFormer l e g k q i b v x⟩ →
       D ⟨Γ,hs,copy l e g k q (formerAt noSorts u i) (nested f t b)
         (nested (substitute q (memberAt noSorts g k)) t v) x⟩) := by
  intro l e g k q u i f t b v x
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written f) (written f) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,arityAt (image σ) (written t) (written l)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · let arg := writtenUnderAt (k := expr)
      (memberAt (image σ) (writtenBelow expr g) (writtenBelow expr k)) q
    refine .trans (b := ⟨expr :: Γ,amongAt (image σ) (.var .zero) ::
      bindsAt (image σ) (.var .zero) (writtenBelow expr t) :: FamilyFormation.below expr hs,
      copyAt (image σ) (writtenBelow expr l) (writtenBelow expr e) (writtenBelow expr g)
        (nextAt (image σ) (writtenBelow expr k)) (writtenUnderVar expr q)
        (writtenUnderAt arg i) (writtenAtVar b) (writtenUnderAt arg v) (writtenUnderVar expr x)⟩)
      (by kernel_rfl) ?_
    have name : memberAt noSorts (shift expr g) (shift expr k) = shift expr (memberAt noSorts g k) := rfl
    simp only [arg,sorts_none (image σ),writtenBelow_eq,writtenUnderVar_eq,writtenAtVar_eq]
    rw [name,writtenUnderAt_weaken,writtenUnderAt_weaken,writtenUnderAt_weaken]
    rfl
  · exact .trans (b := copyAt (image σ) (written l) (written e) (written g) (written k)
      (writtenAtVar q) (formerAt (image σ) (written u) (writtenAtVar i))
      (nestedAt (image σ) (written f) (written t) (writtenAtVar b))
      (nestedAt (image σ) (writtenAt (memberAt (image σ) (written g) (written k)) q)
        (written t) (writtenAtVar v)) (writtenAtVar x))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenAt_eq]; rfl)


theorem auxiliary_use (θ : Given auxiliary σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 11)
    let e : T B Γ elimination := kernel! θ (1 : Fin 11)
    let g : T B Γ head := kernel! θ (2 : Fin 11)
    let k : T B Γ pos := kernel! θ (3 : Fin 11)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 11)
    let f : T B Γ expr := kernel! θ (5 : Fin 11)
    let u : T B Γ expr := kernel! θ (6 : Fin 11)
    let i : T B (expr :: Γ) block := kernel! θ (7 : Fin 11)
    let b : T B Γ block := kernel! θ (8 : Fin 11)
    let v : T B Γ block := kernel! θ (9 : Fin 11)
    let x : T B (seqTy :: Γ) seqTy := kernel! θ (10 : Fin 11)
    Goes C D hs auxiliary σ θ ↔
      (D ⟨Γ,hs,copy l e g (following k) q (substitute i f) b v x⟩ →
       D ⟨Γ,hs,copy l e g k q (nested f u i) b v x⟩) := by
  intro l e g k q f u i b v x
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,copyAt (image σ) (written l) (written e) (written g)
      (nextAt (image σ) (written k)) (writtenAtVar q) (writtenAt (written f) i) (written b)
      (written v) (writtenAtVar x)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq,writtenAt_eq]; rfl)
  · exact .trans (b := copyAt (image σ) (written l) (written e) (written g) (written k)
      (writtenAtVar q) (nestedAt (image σ) (written f) (written u) (writtenAtVar i))
      (written b) (written v) (writtenAtVar x))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem boundary_use (θ : Given boundary σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 10)
    let e : T B Γ elimination := kernel! θ (1 : Fin 10)
    let g : T B Γ head := kernel! θ (2 : Fin 10)
    let k : T B Γ pos := kernel! θ (3 : Fin 10)
    let q : T B (head :: Γ) expr := kernel! θ (4 : Fin 10)
    let s : T B Γ seqTy := kernel! θ (5 : Fin 10)
    let b : T B Γ block := kernel! θ (6 : Fin 10)
    let v : T B Γ block := kernel! θ (7 : Fin 10)
    let x : T B (seqTy :: Γ) seqTy := kernel! θ (8 : Fin 10)
    let y : T B (seqTy :: Γ) seqTy := kernel! θ (9 : Fin 10)
    Goes C D hs boundary σ θ ↔
      (D ⟨Γ,hs,CopiedConstructors.ask e g first first q s y⟩ ∧
        D ⟨Γ,hs,ask l e b v (writtenUnderAt y x)⟩ →
       D ⟨Γ,hs,copy l e g k q (whereAt noSorts s) b v x⟩) := by
  intro l e g k q s b v x y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,CopiedConstructors.askAt (image σ) (written e) (written g)
      (firstAt (image σ)) (firstAt (image σ)) (writtenAtVar q) (written s) (writtenAtVar y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written l) (written e) (written b) (written v)
      (writtenUnderAt (writtenAtVar y) x)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq])
  · exact .trans (b := copyAt (image σ) (written l) (written e) (written g) (written k)
      (writtenAtVar q) (whereAt (image σ) (written s)) (written b) (written v) (writtenAtVar x))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

end

inductive Needed (D : Predicate B) : Predicate B
  | former {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e g k q} (u : T B Ω expr)
      {i f t b v x} :
      D ⟨Ω,hs,convert f f t⟩ → D ⟨Ω,hs,arity t l⟩ →
      D ⟨expr :: Ω,withFormer hs t,afterFormer l e g k q i b v x⟩ →
      Needed D ⟨Ω,hs,copy l e g k q (formerAt noSorts u i) (nested f t b)
        (nested (substitute q (memberAt noSorts g k)) t v) x⟩
  | auxiliary {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e g k q}
      (f u : T B Ω expr) (i : T B (expr :: Ω) block) {b v x} :
      D ⟨Ω,hs,copy l e g (following k) q (substitute i f) b v x⟩ →
      Needed D ⟨Ω,hs,copy l e g k q (nested f u i) b v x⟩
  | boundary {Ω : List (Ty H V)} {hs : Facts Judged B Ω} {l e g}
      (k : T B Ω pos) {q s b v} (x : T B (seqTy :: Ω) seqTy) {y} :
      D ⟨Ω,hs,CopiedConstructors.ask e g first first q s y⟩ →
      D ⟨Ω,hs,ask l e b v (writtenUnderAt y x)⟩ →
      Needed D ⟨Ω,hs,copy l e g k q (whereAt noSorts s) b v x⟩

private def ten {P : Fin 10 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5)
    (a6 : P 6) (a7 : P 7) (a8 : P 8) (a9 : P 9) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9

private def eleven {P : Fin 11 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5)
    (a6 : P 6) (a7 : P 7) (a8 : P 8) (a9 : P 9) (a10 : P 10) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10

private def twelve {P : Fin 12 → Type}
    (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) (a4 : P 4) (a5 : P 5)
    (a6 : P 6) (a7 : P 7) (a8 : P 8) (a9 : P 9) (a10 : P 10) (a11 : P 11) :
    ∀ x, P x := fun
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11

theorem introductions : ReadingOf (B := B) (judgment% "copy") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | former u f a h => exact .former u (lift _ f) (lift _ a) (lift _ h)
    | auxiliary f u i h => exact .auxiliary f u i (lift _ h)
    | boundary k x h later => exact .boundary k x (lift _ h) (lift _ later)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨member,skip,finish⟩ query step
      cases step with
      | @former Ω hs l e g k q u i f t b v x first arities rest =>
        exact (former_use hs noSorts (twelve (kernel! l) (kernel! e) (kernel! g) (kernel! k)
          (kernel! q) (kernel! u) (kernel! i) (kernel! f) (kernel! t) (kernel! b)
          (kernel! v) (kernel! x))).mp (member _ _ _ hs) ⟨first,arities,rest⟩
      | @auxiliary Ω hs l e g k q f u i b v x rest =>
        exact (auxiliary_use hs noSorts (eleven (kernel! l) (kernel! e) (kernel! g) (kernel! k)
          (kernel! q) (kernel! f) (kernel! u) (kernel! i) (kernel! b) (kernel! v) (kernel! x))).mp
            (skip _ _ _ hs) rest
      | @boundary Ω hs l e g k q s b v x y first rest =>
        exact (boundary_use hs noSorts (ten (kernel! l) (kernel! e) (kernel! g) (kernel! k)
          (kernel! q) (kernel! s) (kernel! b) (kernel! v) (kernel! x) (kernel! y))).mp
            (finish _ _ _ hs) ⟨first,rest⟩
    · intro step
      exact ⟨fun _ σ θ hs => (former_use hs σ θ).mpr (fun h => step (.former _ h.1 h.2.1 h.2.2)),
        fun _ σ θ hs => (auxiliary_use hs σ θ).mpr (fun h => step (.auxiliary _ _ _ h)),
        fun _ σ θ hs => (boundary_use hs σ θ).mpr (fun h => step (.boundary _ _ h.1 h.2))⟩


abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "copy") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
    (l : T B Γ level) (e : T B Γ elimination) (g : T B Γ head) (k : T B Γ pos)
    (q : T B (head :: Γ) expr)

include clean quiet

theorem recovers_iff (i b v : T B Γ block) (x : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,copy l e g k q i b v x⟩ ↔ Needed (From A) ⟨Γ,hs,copy l e g k q i b v x⟩ :=
  introductions.recover clean quiet rfl

theorem former_iff (u : T B Γ expr) (i : T B (expr :: Γ) block) (b v : T B Γ block)
    (x : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,copy l e g k q (formerAt noSorts u i) b v x⟩ ↔
      ∃ f t fresh actual,
        b = nested f t fresh ∧ v = nested (substitute q (memberAt noSorts g k)) t actual ∧
        From A ⟨Γ,hs,convert f f t⟩ ∧ From A ⟨Γ,hs,arity t l⟩ ∧
        From A ⟨expr :: Γ,withFormer hs t,afterFormer l e g k q i fresh actual x⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | former _ typed shape rest => exact ⟨_,_,_,_,rfl,rfl,typed,shape,rest⟩
  · rintro ⟨_,_,_,_,rfl,rfl,typed,shape,rest⟩
    exact .former u typed shape rest

theorem auxiliary_iff (f u : T B Γ expr) (i : T B (expr :: Γ) block) (b v : T B Γ block)
    (x : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,copy l e g k q (nested f u i) b v x⟩ ↔
      From A ⟨Γ,hs,copy l e g (following k) q (substitute i f) b v x⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | auxiliary _ _ _ rest => exact rest
  · exact fun rest => .auxiliary f u i rest

theorem boundary_iff (s : T B Γ seqTy) (b v : T B Γ block) (x : T B (seqTy :: Γ) seqTy) :
    From A ⟨Γ,hs,copy l e g k q (whereAt noSorts s) b v x⟩ ↔
      ∃ y, From A ⟨Γ,hs,CopiedConstructors.ask e g first first q s y⟩ ∧
        From A ⟨Γ,hs,ask l e b v (writtenUnderAt y x)⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | boundary _ _ step rest => exact ⟨_,step,rest⟩
  · rintro ⟨_,step,rest⟩
    exact .boundary _ _ step rest

theorem missing_family (u : T B Γ expr) (i : T B (expr :: Γ) block) (s : T B Γ seqTy)
    (v : T B Γ block) (x : T B (seqTy :: Γ) seqTy) :
    ¬ From A ⟨Γ,hs,copy l e g k q (formerAt noSorts u i) (whereAt noSorts s) v x⟩ := by
  rw [former_iff clean quiet]
  rintro ⟨_,_,_,_,eq,_⟩
  cases eq

open RepeatedRows (Item group)
open NestedExpansion (raised)

section Tables

omit clean quiet

omit [DecidableEq V] in
theorem compose_group (items : List (Item B Γ)) (tail y : T B (seqTy :: Γ) seqTy) :
    writtenUnderAt y (group (items.map raised) tail) =
      group (items.map raised) (writtenUnderAt y tail) := by
  induction items with
  | nil => rfl
  | cons p xs ih =>
    change RepeatedRows.row (writtenUnderAt y (shift seqTy p.1))
      (writtenUnderAt y (shift seqTy p.2)) (writtenUnderAt y (group (xs.map raised) tail)) =
      RepeatedRows.row (shift seqTy p.1) (shift seqTy p.2)
        (group (xs.map raised) (writtenUnderAt y tail))
    rw [writtenUnderAt_outer,writtenUnderAt_outer,ih]

omit [DecidableEq V] in
/-- Composing open constructor sequences preserves the order of whole
groups. The tail variable need not be the only variable of the body. -/
theorem compose (left right : List (List (Item B Γ))) :
    writtenUnderAt (prepend right) (prepend left) = prepend (left ++ right) := by
  induction left with
  | nil => rfl
  | cons a xs ih =>
    change writtenUnderAt _ (group (a.map raised) (prepend xs)) =
      group (a.map raised) (prepend (xs ++ right))
    rw [compose_group,ih]

end Tables

theorem at_table (visible : ∀ a, A a → CopiedConstructors.Clear a)
    (locals : ∀ a ∈ hs, CopiedConstructors.Clear a)
    (rows : List (Row B Γ)) (s : T B Γ seqTy)
    (ends : s = ConstructorLookup.done ∨ ∃ h, s = ConstructorFormation.repeats h)
    (b v : T B Γ block) (prior : List (List (Item B Γ))) :
    From A ⟨Γ,hs,copy l e g k q (whereAt noSorts (rows.foldr Row.write s)) b v (prepend prior)⟩ ↔
      (∀ a ∈ rows, a.permission.isSome → From A ⟨Γ,hs,EliminationTags.ask .bounded e⟩) ∧
        From A ⟨Γ,hs,ask l e b v (prepend (prior ++ copied g q first rows))⟩ := by
  rw [boundary_iff clean quiet,← compose]
  constructor
  · rintro ⟨y,step,more⟩
    obtain ⟨bounds,rfl⟩ := (CopiedConstructors.table_iff visible locals _ _ _ _ rows s ends y).mp step
    exact ⟨bounds,more⟩
  · rintro ⟨bounds,more⟩
    exact ⟨_,(CopiedConstructors.table_iff visible locals _ _ _ _ rows s ends _).mpr ⟨bounds,rfl⟩,more⟩

end CopyGroup
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
