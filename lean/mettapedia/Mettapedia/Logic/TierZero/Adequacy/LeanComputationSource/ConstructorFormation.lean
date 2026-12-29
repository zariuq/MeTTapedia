module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorFields
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Whole rows of constructors

The residual is part of the judgment. A repeated tail has to be processed
by the nested declaration. It cannot terminate an ordinary table.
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

namespace ConstructorFormation
open ConstructorLookup (ctor done stop marker flag Row emitRow tableOfRows)
open FieldFormation (five fields fieldsAt)
open Elimination (markedAt)
open EliminationTags (ask)

def sites : List Nat := evaluated%
  (["FormedDone","FormedRepeats","FormedComplete","FormedConstructor","FormedStructure"].map names.idxOf)

theorem covers : Focus.Covers (judgment% "constructors") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)
def formsAt (l : T B Γ level) (e : T B Γ elimination) (g r : T B Γ seqTy) : J B Γ :=
  ⟨⟨.inl (judgment% "constructors"),τ⟩, .cons l (.cons e (.cons g (.cons r .nil)))⟩

def boundAt (e : T B Γ elimination) : J B Γ :=
  ⟨⟨.inl (judgment% "bounded"),τ⟩,.cons e .nil⟩

def endAt : T B Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Done"),τ⟩, rfl⟩) .nil

def repeatAt (g : T B Γ seqTy) : T B Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Repeats"),τ⟩, rfl⟩) (.cons g .nil)

def closeAt (g : T B Γ seqTy) : T B Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Complete"),τ⟩, rfl⟩) (.cons g .nil)

def entryAt (c : T B Γ expr) (g : T B Γ seqTy) : T B Γ seqTy :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Constructor"),τ⟩, rfl⟩) (.cons c (.cons g .nil))
end

abbrev forms (l : T B Γ level) (e : T B Γ elimination) (g r : T B Γ seqTy) :=
  formsAt noSorts l e g r

abbrev repeats (g : T B Γ seqTy) := repeatAt noSorts g
abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def finish : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (sameLevel l l)], forms l e done done)

def pending : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("G",seqTy)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 3))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 3))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([],forms l e (repeats g) (repeats g))

def boundary : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("G",seqTy),("R",seqTy)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 4))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 4))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (2 : Fin 4))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (forms l e g r)],forms l e (stop g) r)

def entry : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("C",expr),("G",seqTy),("R",seqTy)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 5))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (3 : Fin 5))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (fields c l e),premise [] (forms l e g r)],forms l e (ctor c g) r)

def record : Rule :=
  let E := scope (names := []) [("l",level),("E",elimination),("w",eta),("G",seqTy),("R",seqTy)]
  let l : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (1 : Fin 5))) .nil
  let w : T (unknowns E) [] eta := .op (.inr (.mk (2 : Fin 5))) .nil
  let g : T (unknowns E) [] seqTy := .op (.inr (.mk (3 : Fin 5))) .nil
  let r : T (unknowns E) [] seqTy := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (ask .bounded e),premise [] (forms l e g r)],forms l e (marker w g) r)

abbrev allSites := [finish,pending,boundary,entry,record]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

theorem present : allSites = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

end


variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem finish_use (θ : Given finish σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 2)
    let e : T B Γ elimination := kernel! θ (1 : Fin 2)
    Goes C D hs finish σ θ ↔ (D ⟨Γ,hs,sameLevel l l⟩ → D ⟨Γ,hs,forms l e done done⟩) := by
  intro l e
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,sameLevelAt (image σ) (written l) (written l)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := formsAt (image σ) (written l) (written e) (endAt (image σ)) (endAt (image σ)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq]; rfl)

theorem pending_use (θ : Given pending σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 3)
    let e : T B Γ elimination := kernel! θ (1 : Fin 3)
    let g : T B Γ seqTy := kernel! θ (2 : Fin 3)
    Goes C D hs pending σ θ ↔ D ⟨Γ,hs,forms l e (repeats g) (repeats g)⟩ := by
  intro l e g
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := formsAt (image σ) (written l) (written e)
    (repeatAt (image σ) (written g)) (repeatAt (image σ) (written g)))
    (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq])

theorem boundary_use (θ : Given boundary σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 4)
    let e : T B Γ elimination := kernel! θ (1 : Fin 4)
    let g : T B Γ seqTy := kernel! θ (2 : Fin 4)
    let r : T B Γ seqTy := kernel! θ (3 : Fin 4)
    Goes C D hs boundary σ θ ↔ (D ⟨Γ,hs,forms l e g r⟩ → D ⟨Γ,hs,forms l e (stop g) r⟩) := by
  intro l e g r
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,formsAt (image σ) (written l) (written e) (written g) (written r)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := formsAt (image σ) (written l) (written e) (closeAt (image σ) (written g)) (written r))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq,written_eq]; rfl)

theorem entry_use (θ : Given entry σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 5)
    let e : T B Γ elimination := kernel! θ (1 : Fin 5)
    let c : T B Γ expr := kernel! θ (2 : Fin 5)
    let g : T B Γ seqTy := kernel! θ (3 : Fin 5)
    let r : T B Γ seqTy := kernel! θ (4 : Fin 5)
    Goes C D hs entry σ θ ↔
      (D ⟨Γ,hs,fields c l e⟩ ∧ D ⟨Γ,hs,forms l e g r⟩ → D ⟨Γ,hs,forms l e (ctor c g) r⟩) := by
  intro l e c g r
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,fieldsAt (image σ) (written c) (written l) (written e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,formsAt (image σ) (written l) (written e) (written g) (written r)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := formsAt (image σ) (written l) (written e)
      (entryAt (image σ) (written c) (written g)) (written r))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq,written_eq,written_eq]; rfl)

theorem record_use (θ : Given record σ B Γ) :
    let l : T B Γ level := kernel! θ (0 : Fin 5)
    let e : T B Γ elimination := kernel! θ (1 : Fin 5)
    let w : T B Γ eta := kernel! θ (2 : Fin 5)
    let g : T B Γ seqTy := kernel! θ (3 : Fin 5)
    let r : T B Γ seqTy := kernel! θ (4 : Fin 5)
    Goes C D hs record σ θ ↔
      (D ⟨Γ,hs,ask .bounded e⟩ ∧ D ⟨Γ,hs,forms l e g r⟩ → D ⟨Γ,hs,forms l e (marker w g) r⟩) := by
  intro l e w g r
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,boundAt (image σ) (written e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,formsAt (image σ) (written l) (written e) (written g) (written r)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := formsAt (image σ) (written l) (written e)
      (markedAt (image σ) (written w) (written g)) (written r))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq,written_eq,written_eq]; rfl)

end

inductive Requires (D : Query Judged B → Prop) (hs : Facts Judged B Γ) (l : T B Γ level)
    (e : T B Γ elimination) : T B Γ seqTy → T B Γ seqTy → Prop
  | endHere : D ⟨Γ,hs,sameLevel l l⟩ → Requires D hs l e done done
  | later (g) : Requires D hs l e (repeats g) (repeats g)
  | boundary {g r} : D ⟨Γ,hs,forms l e g r⟩ → Requires D hs l e (stop g) r
  | entry {c g r} : D ⟨Γ,hs,fields c l e⟩ → D ⟨Γ,hs,forms l e g r⟩ → Requires D hs l e (ctor c g) r
  | record (w) {g r} : D ⟨Γ,hs,ask .bounded e⟩ → D ⟨Γ,hs,forms l e g r⟩ → Requires D hs l e (marker w g) r

def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Ω} {hs : Facts Judged B Ω} {l e g r}, Requires D hs l e g r → D ⟨Ω,hs,forms l e g r⟩

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ allSites, r.Holds B C D) := by
    rw [present,List.forall_mem_map]
    rfl
  rw [within]
  simp only [allSites,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨f,p,b,c,w⟩ Ω hs l e g r h
    cases h with
    | endHere eq => exact (finish_use hs noSorts (two (kernel! l) (kernel! e))).mp (f _ _ _ hs) eq
    | later z => exact (pending_use hs noSorts (three (kernel! l) (kernel! e) (kernel! z))).mp (p _ _ _ hs)
    | @boundary z rest ready =>
      exact (boundary_use hs noSorts (four (kernel! l) (kernel! e) (kernel! z) (kernel! r))).mp
        (b _ _ _ hs) ready
    | @entry x z rest typed ready =>
      exact (entry_use hs noSorts (five (kernel! l) (kernel! e) (kernel! x) (kernel! z) (kernel! r))).mp
        (c _ _ _ hs) ⟨typed,ready⟩
    | @record x z rest bound ready =>
      exact (record_use hs noSorts (five (kernel! l) (kernel! e) (kernel! x) (kernel! z) (kernel! r))).mp
        (w _ _ _ hs) ⟨bound,ready⟩
  · intro step
    exact ⟨fun _ σ θ hs => (finish_use hs σ θ).mpr (fun h => step (.endHere h)),
      fun _ σ θ hs => (pending_use hs σ θ).mpr (step (.later _)),
      fun _ σ θ hs => (boundary_use hs σ θ).mpr (fun h => step (.boundary h)),
      fun _ σ θ hs => (entry_use hs σ θ).mpr (fun h => step (.entry h.1 h.2)),
      fun _ σ θ hs => (record_use hs σ θ).mpr (fun h => step (.record _ h.1 h.2))⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Ω hs l e g r step
  exact (intro_iff C).mp (fun u mem => known u (mem_of_part mem)) step


omit [DecidableEq V] in
theorem Requires.map {hs : Facts Judged B Γ} {l e g r}
    {E : Query Judged B → Prop} (weaken : ∀ q, D q → E q)
    (h : Requires D hs l e g r) : Requires E hs l e g r := by
  cases h with
  | endHere refl => exact .endHere (weaken _ refl)
  | later tail => exact .later tail
  | boundary step => exact .boundary (weaken _ step)
  | entry typed step => exact .entry (weaken _ typed) (weaken _ step)
  | record w bound step => exact .record w (weaken _ bound) (weaken _ step)

def Clear (j : J B Γ) : Prop := j.head.index ≠ .inl (judgment% "constructors")

def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ∀ l e g r, q.conclusion = forms l e g r → Requires D q.hypotheses l e g r

omit [DecidableEq V] in
theorem other {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => other (hs _ mem) hs)
    (fun q apart => other apart) (by simp) ((intro_iff C).mpr ?_)
  intro Ω hs l e g r need
  have facts := need.map (E := D) fun _ p => p.1
  refine ⟨introduces d facts, fun _ _ _ _ _ same => ?_⟩
  cases same
  exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

theorem recovers_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (l : T B Γ level) (e : T B Γ elimination) (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e g r⟩ ↔ Requires (From A) hs l e g r := by
  refine ⟨fun h => ?_, introduces (pageOf logicText).derivesBy_closed⟩
  refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts l e g r rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), other ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit


section
variable (clean : ∀ a, A a → Clear a) (quiet : ∀ a ∈ hs, Clear a)
  (l : T B Γ level) (e : T B Γ elimination)
include clean quiet

theorem done_iff (r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e done r⟩ ↔ r = done ∧ From A ⟨Γ,hs,sameLevel l l⟩ := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step with
    | endHere ok => exact ⟨rfl,ok⟩
  · rintro ⟨rfl,ok⟩
    exact .endHere ok

theorem pending_iff (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e (repeats g) r⟩ ↔ r = repeats g := by
  rw [recovers_iff clean quiet]
  constructor
  · intro step
    cases step
    rfl
  · rintro rfl
    exact .later g

theorem prefix_iff (ts : List (T B Γ expr)) (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e (emitRow ts g) r⟩ ↔
      (∀ c ∈ ts, From A ⟨Γ,hs,fields c l e⟩) ∧ From A ⟨Γ,hs,forms l e g r⟩ := by
  induction ts with
  | nil =>
    change From A ⟨Γ,hs,forms l e (stop g) r⟩ ↔ _
    rw [recovers_iff clean quiet]
    constructor
    · intro step
      cases step with
      | boundary rest => exact ⟨by simp,rest⟩
    · exact fun h => .boundary h.2
  | cons c cs ih =>
    change From A ⟨Γ,hs,forms l e (ctor c (emitRow cs g)) r⟩ ↔ _
    rw [recovers_iff clean quiet]
    constructor
    · intro step
      cases step with
      | entry typed rest =>
        have tail := ih.mp rest
        exact ⟨by simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨typed,tail.1⟩,tail.2⟩
    · rintro ⟨typed,rest⟩
      exact .entry (typed _ (by simp)) (ih.mpr ⟨fun _ h => typed _ (List.mem_cons_of_mem _ h),rest⟩)

def RowReady (D : Query Judged B → Prop) (hs : Facts Judged B Γ)
    (l : T B Γ level) (e : T B Γ elimination) (row : Row B Γ) : Prop :=
  (row.permission.isSome → D ⟨Γ,hs,ask .bounded e⟩) ∧
  ∀ c ∈ row.fields, D ⟨Γ,hs,fields c l e⟩

theorem row_iff (row : Row B Γ) (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e (row.write g) r⟩ ↔
      RowReady (From A) hs l e row ∧ From A ⟨Γ,hs,forms l e g r⟩ := by
  rcases row with ⟨_ | mark,ts⟩
  · simpa [RowReady,Row.write] using prefix_iff clean quiet l e ts g r
  · change From A ⟨Γ,hs,forms l e (marker (flag mark) (emitRow ts g)) r⟩ ↔ _
    rw [recovers_iff clean quiet]
    constructor
    · intro step
      cases step with
      | record _ bound rest =>
        have tail := (prefix_iff clean quiet l e ts g r).mp rest
        exact ⟨⟨fun _ => bound,tail.1⟩,tail.2⟩
    · rintro ⟨⟨bound,typed⟩,rest⟩
      exact .record _ (bound rfl) ((prefix_iff clean quiet l e ts g r).mpr ⟨typed,rest⟩)

/-- An arbitrary suffix need not be empty. It is checked against the
same result as the whole table, even after empty rows and markers. -/
theorem append_iff (rows : List (Row B Γ)) (tail r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e (rows.foldr Row.write tail) r⟩ ↔
      (∀ row ∈ rows, RowReady (From A) hs l e row) ∧ From A ⟨Γ,hs,forms l e tail r⟩ := by
  induction rows with
  | nil => simp
  | cons row more ih =>
    rw [List.foldr_cons,row_iff clean quiet,ih]
    simp only [List.mem_cons,forall_eq_or_imp,and_assoc]

theorem table_iff (rows : List (Row B Γ)) (r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e (tableOfRows rows) r⟩ ↔
      (∀ row ∈ rows, RowReady (From A) hs l e row) ∧ r = done ∧ From A ⟨Γ,hs,sameLevel l l⟩ := by
  rw [tableOfRows,append_iff clean quiet,done_iff clean quiet]

theorem deferred_iff (rows : List (Row B Γ)) (g r : T B Γ seqTy) :
    From A ⟨Γ,hs,forms l e (rows.foldr Row.write (repeats g)) r⟩ ↔
      (∀ row ∈ rows, RowReady (From A) hs l e row) ∧ r = repeats g := by
  rw [append_iff clean quiet,pending_iff clean quiet]

theorem cannot_hide (rows : List (Row B Γ)) (g : T B Γ seqTy) :
    ¬ From A ⟨Γ,hs,forms l e (rows.foldr Row.write (repeats g)) done⟩ := by
  intro h
  have wrong := ((deferred_iff clean quiet l e rows g done).mp h).2
  cases wrong

end

end ConstructorFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
