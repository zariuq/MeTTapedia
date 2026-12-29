module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Returned
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# When the fields of a constructor are determined

Every field must be a proof or a returned index. Both alternatives
continue under the very same binder and its typing assumption.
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

namespace Determined

open Elimination (under inside bindsAt fixesAt)
open AppliedFamily (appAt field)
open UnseenValues (convert convertAt prop sortAt)

def sites : List Nat := evaluated%
  (["DeterminedProof","DeterminedIndex","DeterminedHead","DeterminedApplication"].map names.idxOf)
theorem covers : Focus.Covers (judgment% "determined") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

abbrev ask (j c : T B Ω expr) := fixesAt noSorts j c

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def proofRule : Rule :=
  let E := scope (names := []) [("J",expr),("A",expr),("C",.arrow expr expr)]
    [("C",1),("C",1),("J",0),("A",0),("C",0)]
  let j {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (2 : Fin 3))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (convert a a prop),.claim ⟨[expr],[bindsAt noSorts (.var .zero) a],ask j c⟩],
    ask j (field a c))

def indexRule : Rule :=
  let E := scope (names := []) [("J",expr),("A",expr),("C",.arrow expr expr)]
    [("C",1),("C",1),("C",1),("J",0),("A",0),("C",0)]
  let j {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (2 : Fin 3))) (.cons (.var .zero) .nil)
  .mk [] E ([.claim ⟨[expr],[bindsAt noSorts (.var .zero) a],Returned.ask (.var .zero) c⟩,
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) a],ask j c⟩], ask j (field a c))

def headRule : Rule :=
  let E := scope (names := []) [("J",expr)]
  let j : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 1))) .nil
  .mk [] E ([],ask j j)

def appRule : Rule :=
  let E := scope (names := []) [("J",expr),("F",expr),("i",expr)]
  let j : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let i : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (ask j f)],ask j (appAt noSorts f i))

abbrev allRules := [proofRule,indexRule,headRule,appRule]
theorem read : readings (withRules logicText sourceRules) = .ok allRules := by kernel_reflexivity

theorem present : allRules = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))
end

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

section
variable (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)

theorem proof_use (θ : Given proofRule σ B Ω) :
    let j : T B Ω expr := kernel! θ (0 : Fin 3)
    let a : T B Ω expr := kernel! θ (1 : Fin 3)
    let c : T B (expr :: Ω) expr := kernel! θ (2 : Fin 3)
    Goes C D hs proofRule σ θ ↔
      (D ⟨Ω,hs,convert a a prop⟩ ∧
       D ⟨expr :: Ω,inside hs a, ask (under j) c⟩ → D ⟨Ω,hs,ask j (field a c)⟩) := by
  intro j a c
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written a) (written a)
      (sortAt (image σ) (zeroAt (image σ)))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr :: Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      fixesAt (image σ) (writtenBelow expr j) (writtenAtVar c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := fixesAt (image σ) (written j)
      (Returned.fieldAt (image σ) (written a) (writtenAtVar c)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,writtenAtVar_eq]; rfl)

theorem index_use (θ : Given indexRule σ B Ω) :
    let j : T B Ω expr := kernel! θ (0 : Fin 3)
    let a : T B Ω expr := kernel! θ (1 : Fin 3)
    let c : T B (expr :: Ω) expr := kernel! θ (2 : Fin 3)
    Goes C D hs indexRule σ θ ↔
      (D ⟨expr :: Ω,inside hs a, Returned.ask (.var .zero) c⟩ ∧
       D ⟨expr :: Ω,inside hs a, ask (under j) c⟩ → D ⟨Ω,hs,ask j (field a c)⟩) := by
  intro j a c
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      Returned.askAt (image σ) (.var .zero) (writtenAtVar c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := ⟨expr :: Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      fixesAt (image σ) (writtenBelow expr j) (writtenAtVar c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := fixesAt (image σ) (written j)
      (Returned.fieldAt (image σ) (written a) (writtenAtVar c)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,writtenAtVar_eq]; rfl)

theorem head_use (θ : Given headRule σ B Ω) :
    let j : T B Ω expr := kernel! θ (0 : Fin 1)
    Goes C D hs headRule σ θ ↔ D ⟨Ω,hs,ask j j⟩ := by
  intro j
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := fixesAt (image σ) (written j) (written j))
    (by kernel_rfl) (by rw [sorts_none (image σ),written_eq])

theorem app_use (θ : Given appRule σ B Ω) :
    let x : T B Ω expr := kernel! θ (0 : Fin 3)
    let f : T B Ω expr := kernel! θ (1 : Fin 3)
    let i : T B Ω expr := kernel! θ (2 : Fin 3)
    Goes C D hs appRule σ θ ↔
      (D ⟨Ω,hs,ask x f⟩ → D ⟨Ω,hs,ask x (appAt noSorts f i)⟩) := by
  intro x f i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,fixesAt (image σ) (written x) (written f)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := fixesAt (image σ) (written x) (appAt (image σ) (written f) (written i)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq])
end

omit [DecidableEq V] in
inductive Requires (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (j : T B Ω expr) :
    T B Ω expr → Prop
  | head : Requires D hs j j
  | app {f i} : D ⟨Ω,hs,ask j f⟩ → Requires D hs j (appAt noSorts f i)
  | proof {a c} : D ⟨Ω,hs,convert a a prop⟩ →
      D ⟨expr :: Ω,inside hs a,ask (under j) c⟩ → Requires D hs j (field a c)
  | index {a c} : D ⟨expr :: Ω,inside hs a,Returned.ask (.var .zero) c⟩ →
      D ⟨expr :: Ω,inside hs a,ask (under j) c⟩ → Requires D hs j (field a c)

omit [DecidableEq V] in
def Introduces (D : Query Judged B → Prop) :=
  ∀ {Γ} {hs : Facts Judged B Γ} {j c}, Requires D hs j c → D ⟨Γ,hs,ask j c⟩

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ allRules, r.Holds B C D) := by
    rw [present,List.forall_mem_map]
    rfl
  rw [within]
  simp only [allRules,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨p,t,h,s⟩ Γ hs j c step
    cases step with
    | head => exact (head_use hs noSorts (one (kernel! j))).mp (h _ _ _ hs)
    | @app f i prev =>
      exact (app_use hs noSorts (three (kernel! j) (kernel! f) (kernel! i))).mp (s _ _ _ hs) prev
    | @proof a c arg prev =>
      exact (proof_use hs noSorts (three (kernel! j) (kernel! a) (kernel! c))).mp (p _ _ _ hs) ⟨arg,prev⟩
    | @index a c arg prev =>
      exact (index_use hs noSorts (three (kernel! j) (kernel! a) (kernel! c))).mp (t _ _ _ hs) ⟨arg,prev⟩
  · intro step
    exact ⟨fun _ σ θ hs => (proof_use hs σ θ).mpr (fun h => step (.proof h.1 h.2)),
      fun _ σ θ hs => (index_use hs σ θ).mpr (fun h => step (.index h.1 h.2)),
      fun _ σ θ hs => (head_use hs σ θ).mpr (step .head),
      fun _ σ θ hs => (app_use hs σ θ).mpr (fun h => step (.app h))⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Γ facts j c step
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem)) step

omit [DecidableEq V] in
def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "determined")

omit [DecidableEq V] in
def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ∀ j c, q.conclusion = ask j c → Requires D q.hypotheses j c

omit [DecidableEq V] in
theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) (by simp) ((intro_iff C).mpr ?_)
  intro Γ hs j c step
  have fact : Requires D hs j c := by
    cases step with
    | head => exact .head
    | app h => exact .app h.1
    | proof p h => exact .proof p.1 h.1
    | index p h => exact .index p.1 h.1
  refine ⟨introduces d fact, fun _ _ _ same => ?_⟩
  cases same
  exact fact

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

theorem recovers_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (j c : T B Ω expr) : From A ⟨Ω, hs, ask j c⟩ ↔ Requires (From A) hs j c := by
  refine ⟨fun h => ?_, introduces (pageOf logicText).derivesBy_closed⟩
  refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts _ _ rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

omit [DecidableEq V] in
def Separate (j : J B Ω) : Prop := Clear j ∧ Returned.Clear j

omit [DecidableEq V] in
theorem inside_clean (quiet : ∀ a ∈ hs, Separate a) (a : T B Ω expr) :
    ∀ v ∈ inside hs a, Separate v := by
  intro v mem
  rcases List.mem_cons.mp mem with rfl | other
  · exact ⟨by nofun,by nofun⟩
  · obtain ⟨j,h,rfl⟩ := List.mem_map.mp other
    exact quiet j h

theorem field_iff (clean : ∀ a, A a → Separate a) (localFacts : ∀ a ∈ hs, Separate a)
    (j : Var Ω expr) (a : T B Ω expr) (c : T B (expr :: Ω) expr) :
    From A ⟨Ω, hs, ask (.var j) (field a c)⟩ ↔
      (From A ⟨Ω,hs,convert a a prop⟩ ∨ Returned.Argument (.var .zero) c) ∧
        From A ⟨expr :: Ω,inside hs a,ask (under (.var j)) c⟩ := by
  have observed := Returned.argument_iff (fun a h => (clean a h).2)
    (fun v mem => (inside_clean localFacts a v mem).2) (.var .zero) c
  rw [recovers_iff (fun a h => (clean a h).1) (fun v mem => (localFacts v mem).1)]
  constructor
  · intro step
    generalize eq : field a c = y at step
    cases step with
    | head | app => cases eq
    | proof p rest => cases eq; exact ⟨.inl p,rest⟩
    | index p rest => cases eq; exact ⟨.inr (observed.mp p),rest⟩
  · rintro ⟨proof | index,rest⟩
    · exact .proof proof rest
    · exact .index (observed.mpr index) rest

theorem indices (f : T B Ω expr) (is : List (T B Ω expr)) :
    From A ⟨Ω,hs,ask f (Returned.indices f is)⟩ := by
  have step : Introduces (From A) := introduces (pageOf logicText).derivesBy_closed
  suffices ∀ g, From A ⟨Ω,hs,ask f g⟩ → From A ⟨Ω,hs,ask f (Returned.indices g is)⟩ from
    this f (step .head)
  induction is with
  | nil => exact fun _ h => h
  | cons i is ih => exact fun g h => ih (appAt noSorts g i) (step (.app h))

/-- Constructor fields and the entire list of result indices, with
each domain in the context established by the previous fields. -/
inductive Telescope (B : Frame (Constructor.signature Terms V)) : List (Ty H V) → Type
  | result {Γ} : List (T B Γ expr) → Telescope B Γ
  | add {Γ} : T B Γ expr → Telescope B (expr :: Γ) → Telescope B Γ

namespace Telescope

section
omit [DecidableEq V]

noncomputable def expression : {Γ : List (Ty H V)} → Telescope B Γ → Var Γ expr → T B Γ expr
  | _,.result is,j => Returned.indices (.var j) is
  | _,.add a ts,j => field a (expression ts (.succ j))

def returns : {Γ : List (Ty H V)} → Telescope B Γ → Var Γ expr → Prop
  | _,.result is,x => (.var x : T B _ expr) ∈ is
  | _,.add _ ts,x => returns ts (.succ x)

theorem returned (ts : Telescope B Ω) (j x : Var Ω expr) :
    Returned.Argument (.var x) (ts.expression j) ↔ ts.returns x := by
  induction ts with
  | result is => exact Returned.variable_iff _ _ _
  | add a rest ih =>
    rw [expression,returns,Returned.through_iff]
    exact ih _ _

def Eligible (A : ClosedJudgment Judged B → Prop) :
    {Γ : List (Ty H V)} → Facts Judged B Γ → Telescope B Γ → Prop
  | _,_,.result _ => True
  | Γ,localFacts,.add a rest =>
    (From A ⟨Γ,localFacts,convert a a prop⟩ ∨ rest.returns .zero) ∧
      Eligible A (inside localFacts a) rest

end

theorem eligible_iff (clean : ∀ a, A a → Separate a) (localFacts : ∀ a ∈ hs, Separate a)
    (ts : Telescope B Ω) (j : Var Ω expr) :
    From A ⟨Ω,hs,ask (.var j) (ts.expression j)⟩ ↔ ts.Eligible A hs := by
  induction ts with
  | result is => exact iff_of_true (indices _ _) trivial
  | add a rest ih =>
    rw [expression,Eligible,field_iff clean localFacts,returned]
    exact and_congr_right fun _ => ih (inside_clean localFacts a) (.succ j)

end Telescope

end Determined
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
