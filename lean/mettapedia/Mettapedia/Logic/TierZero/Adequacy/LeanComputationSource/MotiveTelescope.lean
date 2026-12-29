module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderFacts
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Products over the indices of an inductive family

The same construction builds a motive type or the last part of the
recursor type. The variable bound by the return family stays distinct
from every fresh index.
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

namespace MotiveTelescope

open Elimination (under family)
open AppliedFamily (appAt field)
open Returned (fieldAt)
open UnseenValues (sortAt)
open ContainerInstance (beneath)
open Introductions (Predicate ReadingOf)

def sites : List Nat := evaluated% (["EverySort","EveryOver"].map names.idxOf)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V)
    (t s q : T B Γ expr) (k : T B (expr :: Γ) expr) (y : T B Γ expr) : J B Γ :=
  ⟨⟨.inl (judgment% "every"),τ⟩,
    .cons t (.cons s (.cons q (.cons (family k) (.cons y .nil))))⟩

abbrev ask (t s q : T B Γ expr) (k : T B (expr :: Γ) expr) (y : T B Γ expr) :=
  askAt noSorts t s q k y

/-- Apply the current term to a fresh index in the extended context. -/
abbrev applied (q : T B Γ expr) := appAt noSorts (under q) (.var .zero)

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def finish : Rule :=
  let E := beneath (selection := sourceRules) [("K",[expr])] <|
    scope (names := []) [("m",level),("S",expr),("q",expr),("K",.arrow expr expr)]
    [("K",1),("K",1),("m",0),("S",0),("q",0),("K",0)]
  let m : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 4))) .nil
  let s : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let q {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let k {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (3 : Fin 4))) (.cons x .nil)
  .mk [] E ([],ask (sortAt noSorts m) s q (k (.var .zero))
    (field s (k (appAt noSorts q (.var .zero)))))

def step : Rule :=
  let E := beneath (selection := sourceRules) [("K",[expr])] <|
    scope (names := []) [("A",expr),("T",.arrow expr expr),("S",expr),("q",expr),
      ("K",.arrow expr expr),("Y",.arrow expr expr)]
    [("T",1),("K",1),("Y",1),("T",1),("K",1),("Y",1),("A",0),
      ("T",0),("S",0),("q",0),("K",0),("Y",0)]
  let a : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let t {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (1 : Fin 6))) (.cons x .nil)
  let s {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (2 : Fin 6))) .nil
  let q {Ω} : T (unknowns E) Ω expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let k {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (4 : Fin 6))) (.cons x .nil)
  let y {Ω} (x : T (unknowns E) Ω expr) : T (unknowns E) Ω expr :=
    .op (.inr (.mk (5 : Fin 6))) (.cons x .nil)
  .mk [] E ([.claim ⟨[expr],[],ask (t (.var .zero)) (appAt noSorts s (.var .zero))
      (appAt noSorts q (.var .zero)) (k (.var .zero)) (y (.var .zero))⟩],
    ask (field a (t (.var .zero))) s q (k (.var .zero)) (field a (y (.var .zero))))

abbrev allSites := [finish,step]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem finish_use (θ : Given finish σ B Γ) :
    let m : T B Γ level := kernel! θ (0 : Fin 4)
    let s : T B Γ expr := kernel! θ (1 : Fin 4)
    let q : T B Γ expr := kernel! θ (2 : Fin 4)
    let k : T B (expr :: Γ) expr := kernel! θ (3 : Fin 4)
    Goes C D hs finish σ θ ↔
      D ⟨Γ,hs,ask (sortAt noSorts m) s q k (field s (writtenUnderAt (applied q) k))⟩ := by
  intro m s q k
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (sortAt (image σ) (written m)) (written s) (written q)
    (writtenAtVar k) (fieldAt (image σ) (written s)
      (writtenUnderAt (appAt (image σ) (writtenBelow expr q) (.var .zero)) k)))
    (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenBelow_eq,writtenAtVar_eq]; rfl)

theorem step_use (θ : Given step σ B Γ) :
    let a : T B Γ expr := kernel! θ (0 : Fin 6)
    let t : T B (expr :: Γ) expr := kernel! θ (1 : Fin 6)
    let s : T B Γ expr := kernel! θ (2 : Fin 6)
    let q : T B Γ expr := kernel! θ (3 : Fin 6)
    let k : T B (expr :: Γ) expr := kernel! θ (4 : Fin 6)
    let y : T B (expr :: Γ) expr := kernel! θ (5 : Fin 6)
    Goes C D hs step σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask t (applied s) (applied q) (reopenUnder expr k) y⟩ →
       D ⟨Γ,hs,ask (field a t) s q k (field a y)⟩) := by
  intro a t s q k y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,askAt (image σ)
        (writtenAtVar t) (appAt (image σ) (writtenBelow expr s) (.var .zero))
        (appAt (image σ) (writtenBelow expr q) (.var .zero)) (writtenUnderVar expr k) (writtenAtVar y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,writtenBelow_eq,writtenUnderVar_eq])
  · exact .trans (b := askAt (image σ) (fieldAt (image σ) (written a) (writtenAtVar t))
        (written s) (written q) (writtenAtVar k) (fieldAt (image σ) (written a) (writtenAtVar y)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq]; rfl)
end


inductive Needed (D : Predicate B) : Predicate B
  | finish {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (m : T B Ω level)
      (s q : T B Ω expr) (k : T B (expr :: Ω) expr) :
      Needed D ⟨Ω,hs,ask (sortAt noSorts m) s q k (field s (writtenUnderAt (applied q) k))⟩
  | step {Ω : List (Ty H V)} {hs : Facts Judged B Ω} (a : T B Ω expr)
      {t : T B (expr :: Ω) expr} (s q : T B Ω expr) (k : T B (expr :: Ω) expr) {y} :
      D ⟨expr :: Ω,FamilyFormation.below expr hs,ask t (applied s) (applied q) (reopenUnder expr k) y⟩ →
      Needed D ⟨Ω,hs,ask (field a t) s q k (field a y)⟩

theorem introductions : ReadingOf (B := B) (judgment% "every") sites Needed where
  cover := ⟨by kernel_reflexivity,by simp⟩
  weaken := by
    intro _ _ lift _ step
    cases step with
    | finish _ _ _ _ => exact .finish _ _ _ _
    | step a s q k h => exact .step a s q k (lift _ h)
  exactRead := by
    intro C D
    rw [Introductions.selected read (by kernel_reflexivity) C D]
    simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · rintro ⟨endRule,nextRule⟩ u step
      cases step with
      | @finish Ω hs m s q k =>
        exact (finish_use hs noSorts (four (kernel! m) (kernel! s) (kernel! q) (kernel! k))).mp
          (endRule _ _ _ hs)
      | @step Ω hs a t s q k y h =>
        exact (step_use hs noSorts (Fin.cons (kernel! a) (Fin.cons (kernel! t)
          (four (kernel! s) (kernel! q) (kernel! k) (kernel! y))))).mp (nextRule _ _ _ hs) h
    · intro use
      exact ⟨fun _ σ θ hs => (finish_use hs σ θ).mpr (use (.finish _ _ _ _)),
        fun _ σ θ hs => (step_use hs σ θ).mpr (fun h => use (.step _ _ _ _ h))⟩

abbrev Clear (a : J B Γ) := Introductions.Clear (judgment% "every") a

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)

include clean quiet

theorem recovers_iff (t s q : T B Γ expr) (k : T B (expr :: Γ) expr) (y : T B Γ expr) :
    From A ⟨Γ,hs,ask t s q k y⟩ ↔ Needed (From A) ⟨Γ,hs,ask t s q k y⟩ :=
  introductions.recover clean quiet rfl

theorem terminal_iff (m : T B Γ level) (s q : T B Γ expr) (k : T B (expr :: Γ) expr) (y : T B Γ expr) :
    From A ⟨Γ,hs,ask (sortAt noSorts m) s q k y⟩ ↔
      y = field s (writtenUnderAt (applied q) k) := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | finish _ _ _ _ => rfl
  · rintro rfl
    exact .finish _ _ _ _

theorem index_iff (a : T B Γ expr) (t : T B (expr :: Γ) expr)
    (s q : T B Γ expr) (k : T B (expr :: Γ) expr) (y : T B Γ expr) :
    From A ⟨Γ,hs,ask (field a t) s q k y⟩ ↔
      ∃ z, y = field a z ∧ From A ⟨expr :: Γ,FamilyFormation.below expr hs,
          ask t (applied s) (applied q) (reopenUnder expr k) z⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro proof
    cases proof with
    | step _ _ _ _ h => exact ⟨_,rfl,h⟩
  · rintro ⟨_,rfl,h⟩
    exact .step _ _ _ _ h


omit clean quiet [DecidableEq V] in
theorem below_clear (live : ∀ a ∈ hs, Clear a) :
    ∀ a ∈ FamilyFormation.below expr hs, Clear a := by
  intro _ mem
  obtain ⟨prior,here,rfl⟩ := List.mem_map.mp mem
  exact live prior here

omit clean quiet [DecidableEq V] in
theorem returns_value (q : T B Γ expr) :
    writtenUnderAt (applied q) (.var .zero) = applied q := rfl

end MotiveTelescope
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
