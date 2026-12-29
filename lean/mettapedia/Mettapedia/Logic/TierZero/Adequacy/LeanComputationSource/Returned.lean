module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MutualFeatures
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# An index that is returned verbatim

In the older elimination test an index must be the field variable
itself. An occurrence under a function is insufficient. Opening
later fields shifts the variable but introduces no typing premise.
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

namespace Returned

open Elimination (under)
open AppliedFamily (appAt field)

def sites : List Nat := evaluated% (["ReturnedUnder","ReturnedHere","ReturnedBefore"].map names.idxOf)
theorem covers : Focus.Covers (judgment% "returned") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def askAt (τ : Parameter [] → Ty H V) (x c : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "returned"), τ⟩, .cons x (.cons c .nil)⟩

abbrev ask (x c : T B Ω expr) := askAt noSorts x c

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

def through : Rule :=
  let E := scope (names := []) [("x",expr),("A",expr),("C",.arrow expr expr)]
    [("C",1),("C",1),("x",0),("A",0),("C",0)]
  let x {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let c : T (unknowns E) [expr] expr := .op (.inr (.mk (2 : Fin 3))) (.cons (.var .zero) .nil)
  .mk [] E ([.claim ⟨[expr], [], ask x c⟩], ask x (field a c))

def here : Rule :=
  let E := scope (names := []) [("x",expr),("F",expr)]
  let x : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([],ask x (appAt noSorts f x))

def earlier : Rule :=
  let E := scope (names := []) [("x",expr),("F",expr),("i",expr)]
  let x : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let i : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (ask x f)],ask x (appAt noSorts f i))

abbrev allRules := [through,here,earlier]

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

theorem through_use (θ : Given through σ B Ω) :
    let x : T B Ω expr := kernel! θ (0 : Fin 3)
    let a : T B Ω expr := kernel! θ (1 : Fin 3)
    let c : T B (expr :: Ω) expr := kernel! θ (2 : Fin 3)
    Goes C D hs through σ θ ↔
      (D ⟨expr :: Ω, FamilyFormation.below expr hs, ask (under x) c⟩ →
       D ⟨Ω,hs,ask x (field a c)⟩) := by
  intro x a c
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Ω,FamilyFormation.below expr hs,
      askAt (image σ) (writtenBelow expr x) (writtenAtVar c)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq])
  · exact .trans (b := askAt (image σ) (written x) (fieldAt (image σ) (written a) (writtenAtVar c)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,writtenAtVar_eq]; rfl)

theorem here_use (θ : Given here σ B Ω) :
    let x : T B Ω expr := kernel! θ (0 : Fin 2)
    let f : T B Ω expr := kernel! θ (1 : Fin 2)
    Goes C D hs here σ θ ↔ D ⟨Ω,hs,ask x (appAt noSorts f x)⟩ := by
  intro x f
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (written x) (appAt (image σ) (written f) (written x)))
    (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq])

theorem earlier_use (θ : Given earlier σ B Ω) :
    let x : T B Ω expr := kernel! θ (0 : Fin 3)
    let f : T B Ω expr := kernel! θ (1 : Fin 3)
    let i : T B Ω expr := kernel! θ (2 : Fin 3)
    Goes C D hs earlier σ θ ↔
      (D ⟨Ω,hs,ask x f⟩ → D ⟨Ω,hs,ask x (appAt noSorts f i)⟩) := by
  intro x f i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,askAt (image σ) (written x) (written f)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq])
  · exact .trans (b := askAt (image σ) (written x) (appAt (image σ) (written f) (written i)))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,written_eq,written_eq])
end

omit [DecidableEq V] in
structure Introduces (D : Query Judged B → Prop) : Prop where
  through : ∀ {Γ} {hs : Facts Judged B Γ} {x a b},
    D ⟨expr :: Γ,FamilyFormation.below expr hs,ask (under x) b⟩ → D ⟨Γ,hs,ask x (field a b)⟩
  here : ∀ {Γ} {hs : Facts Judged B Γ} {x f}, D ⟨Γ,hs,ask x (appAt noSorts f x)⟩
  earlier : ∀ {Γ} {hs : Facts Judged B Γ} {x f i}, D ⟨Γ,hs,ask x f⟩ →
    D ⟨Γ,hs,ask x (appAt noSorts f i)⟩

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
  · rintro ⟨a,b,c⟩
    constructor
    · intro Γ hs x y z h
      exact (through_use hs noSorts (three (kernel! x) (kernel! y) (kernel! z))).mp (a _ _ _ hs) h
    · intro Γ hs x f
      exact (here_use hs noSorts (two (kernel! x) (kernel! f))).mp (b _ _ _ hs)
    · intro Γ hs x f i h
      exact (earlier_use hs noSorts (three (kernel! x) (kernel! f) (kernel! i))).mp (c _ _ _ hs) h
  · intro step
    exact ⟨fun _ σ θ hs => (through_use hs σ θ).mpr (fun h => step.through h),
      fun _ σ θ hs => (here_use hs σ θ).mpr step.here,
      fun _ σ θ hs => (earlier_use hs σ θ).mpr (fun h => step.earlier h)⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem))

omit [DecidableEq V] in
inductive Argument : {Γ : List (Ty H V)} → T B Γ expr → T B Γ expr → Prop
  | through {Γ} {x a : T B Γ expr} {b : T B (expr :: Γ) expr} :
      Argument (under x) b → Argument x (field a b)
  | here {Γ} {x f : T B Γ expr} : Argument x (appAt noSorts f x)
  | earlier {Γ} {x f i : T B Γ expr} :
      Argument x f → Argument x (appAt noSorts f i)

omit [DecidableEq V] in
def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "returned")

omit [DecidableEq V] in
def Recovers (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ∀ x c, q.conclusion = ask x c → Argument x c

omit [DecidableEq V] in
theorem below_clear {hs : Facts Judged B Ω} (safe : ∀ a ∈ hs, Clear a) :
    ∀ a ∈ FamilyFormation.below expr hs, Clear a := by
  intro a h
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp h
  exact safe _ mem

omit [DecidableEq V] in
theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers q :=
  fun _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) (by simp) ((intro_iff C).mpr ?_)
  constructor
  · intro Γ hs x a b h
    refine ⟨(introduces d).through h.1, fun clear _ _ eq => ?_⟩
    cases eq
    exact .through (h.2 (below_clear clear) _ _ rfl)
  · intro Γ hs x f
    refine ⟨(introduces d).here, fun _ _ _ eq => ?_⟩
    cases eq
    exact .here
  · intro Γ hs x f i h
    refine ⟨(introduces d).earlier h.1, fun clear _ _ eq => ?_⟩
    cases eq
    exact .earlier (h.2 clear _ _ rfl)

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

theorem argument_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (x c : T B Ω expr) : From A ⟨Ω, hs, ask x c⟩ ↔ Argument x c := by
  constructor
  · intro h
    refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts _ _ rfl
    intro ps q rule all
    refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
    rcases rule with law | line
    · cases law
      nofun
    · cases line with
      | line _ hit => exact clean _ hit
  · intro h
    have intro := introduces (D := From A) (pageOf logicText).derivesBy_closed
    induction h with
    | here => exact intro.here
    | through _ ih => exact intro.through (ih (below_clear localFacts))
    | earlier _ ih => exact intro.earlier (ih localFacts)

section Indices
omit [DecidableEq V]

theorem through_iff (x a : T B Ω expr) (b : T B (expr :: Ω) expr) :
    Argument x (field a b) ↔ Argument (under x) b := by
  refine ⟨?_, Argument.through⟩
  intro h
  generalize eq : field a b = c at h
  cases h <;> cases eq
  assumption

theorem app_iff (x f i : T B Ω expr) :
    Argument x (appAt noSorts f i) ↔ Argument x f ∨ x = i := by
  constructor
  · intro h
    generalize eq : appAt noSorts f i = c at h
    cases h with
    | through => cases eq
    | here => cases eq; exact .inr rfl
    | earlier rest => cases eq; exact .inl rest
  · rintro (h | rfl)
    · exact .earlier h
    · exact .here

noncomputable def indices (f : T B Ω expr) (is : List (T B Ω expr)) :=
  is.foldl (appAt noSorts) f

theorem indices_iff (x f : T B Ω expr) (is : List (T B Ω expr)) :
    Argument x (indices f is) ↔ Argument x f ∨ x ∈ is := by
  induction is generalizing f with
  | nil => simp [indices]
  | cons i is ih =>
    change Argument x (indices (appAt noSorts f i) is) ↔ _
    rw [ih,app_iff,List.mem_cons,or_assoc]

/-- At the head variable there can be no earlier arguments.
A field is returned exactly when it occurs as an entire index. -/
theorem variable_iff (x : T B Ω expr) (head : Var Ω expr) (is : List (T B Ω expr)) :
    Argument x (indices (.var head) is) ↔ x ∈ is := by
  rw [indices_iff]
  exact or_iff_right (by intro h; cases h)

theorem subterm {f : T B (expr :: Ω) expr} :
    ¬ Argument (.var .zero) (appAt noSorts (.var .zero) (appAt noSorts f (.var .zero))) := by
  rw [app_iff]
  rintro (h | eq)
  · cases h
  · cases eq

theorem before_last (f i x : T B Ω expr) :
    Argument x (appAt noSorts (appAt noSorts f x) i) :=
  .earlier .here

end Indices

end Returned
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
