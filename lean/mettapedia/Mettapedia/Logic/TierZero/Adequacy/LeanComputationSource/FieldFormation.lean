module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierFeatures
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructor fields in the typed presentation

A field telescope has a type at each step. Its result has to be in
one of the families in the local context and have the agreed sort.
The arity test opens indices without introducing typing assumptions.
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

namespace FieldFormation
open Elimination (under inside bindsAt)
open AppliedFamily (appAt field)
open UnseenValues (convert convertAt sortAt)

def sites : List Nat := evaluated%
  (["ArityOver","AritySort","AmongIndex","FieldsEnd","FieldsOver"].map names.idxOf)

theorem aritySites : Focus.Covers (judgment% "arity") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

theorem familySites : Focus.Covers (judgment% "among") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

theorem fieldSites : Focus.Covers (judgment% "fields") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def arityAt (τ : Parameter [] → Ty H V) (t : T B Ω expr) (l : T B Ω level) : J B Ω :=
  ⟨⟨.inl (judgment% "arity"), τ⟩, .cons t (.cons l .nil)⟩

def amongAt (τ : Parameter [] → Ty H V) (t : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "among"), τ⟩, .cons t .nil⟩

def fieldsAt (τ : Parameter [] → Ty H V) (t : T B Ω expr) (l : T B Ω level)
    (e : T B Ω elimination) : J B Ω :=
  ⟨⟨.inl (judgment% "fields"), τ⟩, .cons t (.cons l (.cons e .nil))⟩

abbrev arity (t : T B Ω expr) (l : T B Ω level) := arityAt noSorts t l
abbrev among (t : T B Ω expr) := amongAt noSorts t
abbrev fields (t : T B Ω expr) (l : T B Ω level) (e : T B Ω elimination) :=
  fieldsAt noSorts t l e

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def argumentType : Rule :=
  let E := scope (names := []) [("A",expr), ("T",.arrow expr expr), ("l",level)]
    [("T",1),("T",1),("A",0),("T",0),("l",0)]
  let a : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let t : T (unknowns E) [expr] expr := .op (.inr (.mk (1 : Fin 3))) (.cons (.var .zero) .nil)
  let l {Γ} : T (unknowns E) Γ level := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([.claim ⟨[expr],[],arity t l⟩], arity (field a t) l)

def terminal : Rule :=
  let E := scope (names := []) [("m",level),("l",level)]
  let m : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (sameLevel m l)], arity (sortAt noSorts m) l)

def argument : Rule :=
  let E := scope (names := []) [("F",expr),("i",expr)]
  let f : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let i : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (among f)], among (appAt noSorts f i))

def result : Rule :=
  let E := scope (names := []) [("C",expr),("l",level),("E",elimination)]
  let c : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 3))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (among c),premise [] (convert c c (sortAt noSorts l))],fields c l e)

def more : Rule :=
  let E := scope (names := []) [("A",expr),("C",.arrow expr expr),("u",level),("l",level),("E",elimination)]
    [("C",1),("C",1),("A",0),("C",0),("u",0),("l",0),("E",0)]
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 5))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (1 : Fin 5))) (.cons (.var .zero) .nil)
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 5))) .nil
  let l {Γ} : T (unknowns E) Γ level := .op (.inr (.mk (3 : Fin 5))) .nil
  let e {Γ} : T (unknowns E) Γ elimination := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (convert a a (sortAt noSorts u)),premise [] (FieldLevels.ask u l e),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) a],fields c l e⟩],fields (field a c) l e)

abbrev allSites := [argumentType,terminal,argument,result,more]

theorem read : readings (withRules logicText sourceRules) = .ok allSites := by kernel_reflexivity

theorem present : allSites = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem arity_use (θ : Given argumentType σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 3)
    let t : T B (expr :: Ω) expr := kernel! θ (1 : Fin 3)
    let l : T B Ω level := kernel! θ (2 : Fin 3)
    Goes C D hs argumentType σ θ ↔
      (D ⟨expr :: Ω, FamilyFormation.below expr hs,arity t (under l)⟩ →
       D ⟨Ω,hs,arity (field a t) l⟩) := by
  intro a t l
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Ω,FamilyFormation.below expr hs,
      arityAt (image σ) (writtenAtVar t) (writtenBelow expr l)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenAtVar_eq,writtenBelow_eq])
  · exact .trans (b := arityAt (image σ) (Returned.fieldAt (image σ)
      (written a) (writtenAtVar t)) (written l))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,writtenAtVar_eq,written_eq]; rfl)

theorem sort_use (θ : Given terminal σ B Ω) :
    let m : T B Ω level := kernel! θ (0 : Fin 2)
    let l : T B Ω level := kernel! θ (1 : Fin 2)
    Goes C D hs terminal σ θ ↔
      (D ⟨Ω,hs,sameLevel m l⟩ → D ⟨Ω,hs,arity (sortAt noSorts m) l⟩) := by
  intro m l
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,sameLevelAt (image σ) (written m) (written l)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := arityAt (image σ) (sortAt (image σ) (written m)) (written l))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq])

theorem argument_use (θ : Given argument σ B Ω) :
    let f : T B Ω expr := kernel! θ (0 : Fin 2)
    let i : T B Ω expr := kernel! θ (1 : Fin 2)
    Goes C D hs argument σ θ ↔
      (D ⟨Ω,hs,among f⟩ → D ⟨Ω,hs,among (appAt noSorts f i)⟩) := by
  intro f i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,amongAt (image σ) (written f)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := amongAt (image σ) (appAt (image σ) (written f) (written i)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq])

theorem result_use (θ : Given result σ B Ω) :
    let c : T B Ω expr := kernel! θ (0 : Fin 3)
    let l : T B Ω level := kernel! θ (1 : Fin 3)
    let e : T B Ω elimination := kernel! θ (2 : Fin 3)
    Goes C D hs result σ θ ↔
      (D ⟨Ω,hs,among c⟩ ∧ D ⟨Ω,hs,convert c c (sortAt noSorts l)⟩ → D ⟨Ω,hs,fields c l e⟩) := by
  intro c l e
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,amongAt (image σ) (written c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written c) (written c)
      (sortAt (image σ) (written l))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := fieldsAt (image σ) (written c) (written l) (written e))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq])

theorem more_use (θ : Given more σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 5)
    let c : T B (expr :: Ω) expr := kernel! θ (1 : Fin 5)
    let u : T B Ω level := kernel! θ (2 : Fin 5)
    let l : T B Ω level := kernel! θ (3 : Fin 5)
    let e : T B Ω elimination := kernel! θ (4 : Fin 5)
    Goes C D hs more σ θ ↔
      (D ⟨Ω,hs,convert a a (sortAt noSorts u)⟩ ∧ D ⟨Ω,hs,FieldLevels.ask u l e⟩ ∧
       D ⟨expr :: Ω,inside hs a,fields c (under l) (under e)⟩ → D ⟨Ω,hs,fields (field a c) l e⟩) := by
  intro a c u l e
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written a) (written a)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,FieldLevels.askAt (image σ) (written u)
      (written l) (written e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨expr :: Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      fieldsAt (image σ) (writtenAtVar c) (writtenBelow expr l) (writtenBelow expr e)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenBelow_eq,writtenBelow_eq,
        writtenAtVar_eq]; rfl)
  · exact .trans (b := fieldsAt (image σ) (Returned.fieldAt (image σ)
      (written a) (writtenAtVar c)) (written l) (written e))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,writtenAtVar_eq,written_eq,written_eq]; rfl)

end

def five {P : Fin 5 → Type} (x : P 0) (y : P 1) (z : P 2) (u : P 3) (v : P 4) :
    ∀ i, P i := fun | 0 => x | 1 => y | 2 => z | 3 => u | 4 => v

/-- All indices are checked against the former whose arity has
already been established. The arity test alone does not provide
typing evidence for a domain. -/
structure Introduces (D : Query Judged B → Prop) : Prop where
  bindIndex : ∀ {Γ} {hs : Facts Judged B Γ} (a : T B Γ expr) {t l},
    D ⟨expr :: Γ,FamilyFormation.below expr hs,arity t (under l)⟩ →
    D ⟨Γ,hs,arity (field a t) l⟩
  sort : ∀ {Γ} {hs : Facts Judged B Γ} {m l},
    D ⟨Γ,hs,sameLevel m l⟩ → D ⟨Γ,hs,arity (sortAt noSorts m) l⟩
  index : ∀ {Γ} {hs : Facts Judged B Γ} {f} (i : T B Γ expr),
    D ⟨Γ,hs,among f⟩ → D ⟨Γ,hs,among (appAt noSorts f i)⟩
  done : ∀ {Γ} {hs : Facts Judged B Γ} {c l} (e : T B Γ elimination),
    D ⟨Γ,hs,among c⟩ → D ⟨Γ,hs,convert c c (sortAt noSorts l)⟩ → D ⟨Γ,hs,fields c l e⟩
  bindField : ∀ {Γ} {hs : Facts Judged B Γ} {a c u l e},
    D ⟨Γ,hs,convert a a (sortAt noSorts u)⟩ → D ⟨Γ,hs,FieldLevels.ask u l e⟩ →
    D ⟨expr :: Γ,inside hs a,fields c (under l) (under e)⟩ → D ⟨Γ,hs,fields (field a c) l e⟩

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
  · rintro ⟨p,t,h,s,g⟩
    constructor
    · intro Γ hs a b l hb
      exact (arity_use hs noSorts (three (kernel! a) (kernel! b) (kernel! l))).mp (p _ _ _ hs) hb
    · intro Γ hs m l same
      exact (sort_use hs noSorts (two (kernel! m) (kernel! l))).mp (t _ _ _ hs) same
    · intro Γ hs f i prev
      exact (argument_use hs noSorts (two (kernel! f) (kernel! i))).mp (h _ _ _ hs) prev
    · intro Γ hs c l e member typed
      exact (result_use hs noSorts (three (kernel! c) (kernel! l) (kernel! e))).mp
        (s _ _ _ hs) ⟨member,typed⟩
    · intro Γ hs a c u l e typed bound rest
      exact (more_use hs noSorts (five (kernel! a) (kernel! c) (kernel! u) (kernel! l) (kernel! e))).mp
        (g _ _ _ hs) ⟨typed,bound,rest⟩
  · intro step
    exact ⟨fun _ σ θ hs => (arity_use hs σ θ).mpr (step.bindIndex _),
      fun _ σ θ hs => (sort_use hs σ θ).mpr step.sort,
      fun _ σ θ hs => (argument_use hs σ θ).mpr (step.index _),
      fun _ σ θ hs => (result_use hs σ θ).mpr (fun h => step.done _ h.1 h.2),
      fun _ σ θ hs => (more_use hs σ θ).mpr (fun h => step.bindField h.1 h.2.1 h.2.2)⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem))

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

/-- An induction principle focused on one of the three judgments.
The other language clauses cannot introduce that judgment. -/
theorem focus {head : Fin LogicRange.judgmentCount}
    (covered : Focus.Covers head sites [] (fun _ => false)) {P : Query Judged B → Prop}
    (assume : ∀ {Γ} {facts : Facts Judged B Γ} {j}, j ∈ facts → P ⟨Γ,facts,j⟩)
    (apart : ∀ q : Query Judged B, q.conclusion.head.index ≠ .inl head → P q)
    (steps : Introduces (fun q => From A q ∧ P q))
    (extra : ∀ a, A a → a.head.index ≠ .inl head)
    {q : Query Judged B} (seen : From A q) : P q := by
  obtain ⟨I⟩ := exists_interpretation B
  have closed := covered.closed I (D := From A) (pageOf logicText).derivesBy_closed
    assume apart (by simp) ((intro_iff I).mpr steps)
  refine (seen _ closed ?_).2
  intro ps goal e all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ e (fun p mem => (all p mem).1), apart goal ?_⟩
  rcases e with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact extra _ hit

/-- Starting at a currently available type former, add zero or more
arguments. Membership alone does not establish their types. -/
inductive Head (hs : Facts Judged B Ω) : T B Ω expr → Prop
  | start {t} : among t ∈ hs → Head hs t
  | index {f} (x : T B Ω expr) : Head hs f → Head hs (appAt noSorts f x)

def familyFree (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "among")

def memberOnly (q : Query Judged B) : Prop :=
  ∀ c, q.conclusion = among c → Head q.hypotheses c

theorem member_iff (clean : ∀ a, A a → familyFree a) (c : T B Ω expr) :
    From A ⟨Ω,hs,among c⟩ ↔ Head hs c := by
  have available := introduces (D := From A) (pageOf logicText).derivesBy_closed
  constructor
  · intro h
    suffices memberOnly ⟨Ω,hs,among c⟩ from this c rfl
    refine focus familySites (P := memberOnly) ?_ ?_ ?_ clean h
    · intro Γ facts j mem _ eq
      exact .start (eq ▸ mem)
    · intro q away _ eq
      exact False.elim (away (congrArg (fun u => u.head.index) eq))
    · constructor
      · intro Γ facts a t l step
        exact ⟨available.bindIndex a step.1,fun _ => by nofun⟩
      · intro Γ facts m l step
        exact ⟨available.sort step.1,fun _ => by nofun⟩
      · intro Γ facts f x step
        refine ⟨available.index x step.1,fun _ eq => ?_⟩
        cases eq
        exact .index x (step.2 _ rfl)
      · intro Γ facts t l e family typed
        exact ⟨available.done e family.1 typed.1,fun _ => by nofun⟩
      · intro Γ facts a b u l e domain bound more
        exact ⟨available.bindField domain.1 bound.1 more.1,fun _ => by nofun⟩
  · intro h
    induction h with
    | start mem => exact (pageOf logicText).derivesBy_closed.hypothesis mem
    | index x _ ih => exact available.index x ih

theorem indices {f : T B Ω expr} (known : among f ∈ hs) (is : List (T B Ω expr)) :
    From A ⟨Ω,hs,among (Returned.indices f is)⟩ := by
  have available := introduces (D := From A) (pageOf logicText).derivesBy_closed
  have initial : From A ⟨Ω,hs,among f⟩ := (pageOf logicText).derivesBy_closed.hypothesis known
  clear known
  induction is generalizing f with
  | nil => exact initial
  | cons i is ih => exact ih (available.index i initial)

inductive ArityStep (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (l : T B Ω level) :
    T B Ω expr → Prop
  | sort {m} : D ⟨Ω,hs,sameLevel m l⟩ → ArityStep D hs l (sortAt noSorts m)
  | index (a) {t} : D ⟨expr :: Ω, FamilyFormation.below expr hs,arity t (under l)⟩ →
      ArityStep D hs l (field a t)

def arityFree (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "arity")

def arityOnly (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, arityFree a) →
    ∀ t l, q.conclusion = arity t l → ArityStep D q.hypotheses l t

theorem arity_iff (clean : ∀ a, A a → arityFree a) (quiet : ∀ a ∈ hs, arityFree a)
    (t : T B Ω expr) (l : T B Ω level) :
    From A ⟨Ω,hs,arity t l⟩ ↔ ArityStep (From A) hs l t := by
  have available := introduces (D := From A) (pageOf logicText).derivesBy_closed
  constructor
  · intro h
    suffices arityOnly (From A) ⟨Ω,hs,arity t l⟩ from this quiet _ _ rfl
    refine focus aritySites (P := arityOnly (From A)) ?_ ?_ ?_ clean h
    · intro Γ facts j mem valid _ _ eq
      exact False.elim (valid j mem (congrArg (fun u => u.head.index) eq))
    · intro q away _ _ _ eq
      exact False.elim (away (congrArg (fun u => u.head.index) eq))
    · constructor
      · intro Γ facts a z m step
        refine ⟨available.bindIndex a step.1,fun _ _ _ eq => ?_⟩
        cases eq
        exact .index a step.1
      · intro Γ facts m n step
        refine ⟨available.sort step.1,fun _ _ _ eq => ?_⟩
        cases eq
        exact .sort step.1
      · intro Γ facts f x step
        exact ⟨available.index x step.1,fun _ _ _ => by nofun⟩
      · intro Γ facts z m e family typed
        exact ⟨available.done e family.1 typed.1,fun _ _ _ => by nofun⟩
      · intro Γ facts a b u m e domain bound more
        exact ⟨available.bindField domain.1 bound.1 more.1,fun _ _ _ => by nofun⟩
  · intro h
    cases h with
    | sort same => exact available.sort same
    | index a step => exact available.bindIndex a step

inductive FieldStep (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (l : T B Ω level)
    (e : T B Ω elimination) : T B Ω expr → Prop
  | done {c} : D ⟨Ω,hs,among c⟩ → D ⟨Ω,hs,convert c c (sortAt noSorts l)⟩ →
      FieldStep D hs l e c
  | add {a c u} : D ⟨Ω,hs,convert a a (sortAt noSorts u)⟩ → D ⟨Ω,hs,FieldLevels.ask u l e⟩ →
      D ⟨expr :: Ω,inside hs a,fields c (under l) (under e)⟩ → FieldStep D hs l e (field a c)

def fieldFree (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "fields")

def fieldsOnly (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, fieldFree a) →
    ∀ c l e, q.conclusion = fields c l e → FieldStep D q.hypotheses l e c

theorem fields_iff (clean : ∀ a, A a → fieldFree a) (quiet : ∀ a ∈ hs, fieldFree a)
    (c : T B Ω expr) (l : T B Ω level) (e : T B Ω elimination) :
    From A ⟨Ω,hs,fields c l e⟩ ↔ FieldStep (From A) hs l e c := by
  have available := introduces (D := From A) (pageOf logicText).derivesBy_closed
  constructor
  · intro h
    suffices fieldsOnly (From A) ⟨Ω,hs,fields c l e⟩ from this quiet _ _ _ rfl
    refine focus fieldSites (P := fieldsOnly (From A)) ?_ ?_ ?_ clean h
    · intro Γ facts j mem valid _ _ _ eq
      exact False.elim (valid j mem (congrArg (fun u => u.head.index) eq))
    · intro q away _ _ _ _ eq
      exact False.elim (away (congrArg (fun u => u.head.index) eq))
    · constructor
      · intro Γ facts a z m step
        exact ⟨available.bindIndex a step.1,fun _ _ _ _ => by nofun⟩
      · intro Γ facts m n step
        exact ⟨available.sort step.1,fun _ _ _ _ => by nofun⟩
      · intro Γ facts f x step
        exact ⟨available.index x step.1,fun _ _ _ _ => by nofun⟩
      · intro Γ facts z m tag family typed
        refine ⟨available.done tag family.1 typed.1,fun _ _ _ _ eq => ?_⟩
        cases eq
        exact .done family.1 typed.1
      · intro Γ facts a b u m tag domain bound more
        refine ⟨available.bindField domain.1 bound.1 more.1,fun _ _ _ _ eq => ?_⟩
        cases eq
        exact .add domain.1 bound.1 more.1
  · intro h
    cases h with
    | done family typed => exact available.done _ family typed
    | add domain bound more => exact available.bindField domain bound more

end FieldFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
