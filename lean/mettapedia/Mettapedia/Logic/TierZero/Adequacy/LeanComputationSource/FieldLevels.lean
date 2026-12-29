module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadLevels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorTarget
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Universe bounds of constructor fields in the written Lean logic

A field can inhabit a sort no higher than its family's sort. There are
two ways to relax this restriction. In the older editions the family
must be propositional. In the edition with explicit features the
declaration must grant impredicativity. A K family has no fields.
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
open UnseenValues (level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination unbounded inferred)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace FieldLevels

def sites : List Nat := evaluated%
  (["BelowLevel", "BelowAny", "EarlierField"].map names.idxOf)

theorem covers : Focus.Covers (judgment% "below") sites [] (fun _ => false) where
  all := by kernel_reflexivity
  other := by simp

noncomputable section Syntax

variable {V : Type} {F : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  (τ : Parameter [] → Ty H V)

def anyAt : T F Γ elimination :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Unbounded"), τ⟩, rfl⟩) .nil

def earlierAt (e : T F Γ elimination) : T F Γ elimination :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Inferred"), τ⟩, rfl⟩) (.cons e .nil)

def askAt (u l : T F Γ level) (e : T F Γ elimination) : J F Γ :=
  ⟨⟨.inl (judgment% "below"), τ⟩, .cons u (.cons l (.cons e .nil))⟩

abbrev ask (u l : T F Γ level) (e : T F Γ elimination) : J F Γ := askAt noSorts u l e

end Syntax

noncomputable section Readings

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites

def lower : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("u", level), ("l", level), ("E", elimination)]
  let u : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 3))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 3))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (sameLevel (sup u l) l)], ask u l e)

def free : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("u", level), ("l", level)]
  let u : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 2))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (sameLevel u u)], ask u l unbounded)

def historical : Reading (withRules logicText sourceRules) :=
  let E := scope (names := []) [("u", level), ("l", level), ("E", elimination)]
  let u : T (unknowns E) [] level := .op (.inr (.mk (0 : Fin 3))) .nil
  let l : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 3))) .nil
  let e : T (unknowns E) [] elimination := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (sameLevel l LevelAgreement.zero), premise [] (sameLevel u u)],
    ask u l (inferred e))

abbrev allThree : List (Reading (withRules logicText sourceRules)) := [lower, free, historical]

theorem read : readings (withRules logicText sourceRules) = .ok allThree := by kernel_reflexivity

theorem present : allThree = (part (found logicText) sites).map (·.within sourceRules) := by
  have inside : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

end Readings

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

theorem lower_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns lower.scope)).arity
      B.arity Ω) :
    let u : T B Ω level := kernel! θ (0 : Fin 3)
    let l : T B Ω level := kernel! θ (1 : Fin 3)
    let e : T B Ω elimination := kernel! θ (2 : Fin 3)
    ((∀ p ∈ lower.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ lower.body.2)⟩) ↔
      (D ⟨Ω, hs, sameLevel (sup u l) l⟩ → D ⟨Ω, hs, ask u l e⟩) := by
  intro u l e
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      sameLevelAt (image σ) (supAt (image σ) (written u) (written l)) (written l)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := askAt (image σ) (written u) (written l) (written e)) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, written_eq])

theorem free_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns free.scope)).arity
      B.arity Ω) :
    let u : T B Ω level := kernel! θ (0 : Fin 2)
    let l : T B Ω level := kernel! θ (1 : Fin 2)
    ((∀ p ∈ free.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ free.body.2)⟩) ↔
      (D ⟨Ω, hs, sameLevel u u⟩ → D ⟨Ω, hs, ask u l unbounded⟩) := by
  intro u l
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameLevelAt (image σ) (written u) (written u)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := askAt (image σ) (written u) (written l) (anyAt (image σ))) (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq]; kernel_rfl)

theorem historical_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : OpenAssignment ((SortInstantiation.change Terms Judged σ).frame (unknowns historical.scope)).arity
      B.arity Ω) :
    let u : T B Ω level := kernel! θ (0 : Fin 3)
    let l : T B Ω level := kernel! θ (1 : Fin 3)
    let e : T B Ω elimination := kernel! θ (2 : Fin 3)
    ((∀ p ∈ historical.body.1, GuardedPremises.Requires C σ θ D p (unit B) (empty B) hs) →
      D ⟨Ω, hs, GuardedPremises.supply θ (unit B) (empty B) (SortInstantiation.atContext σ historical.body.2)⟩) ↔
      (D ⟨Ω, hs, sameLevel l LevelAgreement.zero⟩ ∧ D ⟨Ω, hs, sameLevel u u⟩ →
        D ⟨Ω, hs, ask u l (inferred e)⟩) := by
  intro u l e
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameLevelAt (image σ) (written l) (zeroAt (image σ))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq]; kernel_rfl)
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameLevelAt (image σ) (written u) (written u)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := askAt (image σ) (written u) (written l) (earlierAt (image σ) (written e)))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq, written_eq, written_eq]; kernel_rfl)

omit [DecidableEq V] in
inductive Requires (D : Query Judged B → Prop) (hs : Facts Judged B Ω)
    (u l : T B Ω level) : T B Ω elimination → Prop
  | lower {e} : D ⟨Ω, hs, sameLevel (sup u l) l⟩ → Requires D hs u l e
  | free : D ⟨Ω, hs, sameLevel u u⟩ → Requires D hs u l unbounded
  | historical {e} : D ⟨Ω, hs, sameLevel l LevelAgreement.zero⟩ →
      D ⟨Ω, hs, sameLevel u u⟩ → Requires D hs u l (inferred e)

omit [DecidableEq V] in
def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {u l e}, Requires D hs u l e → D ⟨Γ, hs, ask u l e⟩

variable (C) in
theorem intro_iff :
    (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) sites, r.Holds B C D) ↔
      (∀ r ∈ allThree, r.Holds B C D) := by
    rw [present, List.forall_mem_map]
    rfl
  rw [within]
  simp only [allThree, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨a, b, c⟩ Γ hs u l e req
    cases req with
    | lower h => exact (lower_use hs noSorts (three (kernel! u) (kernel! l) (kernel! e))).mp (a _ _ _ hs) h
    | free h => exact (free_use hs noSorts (two (kernel! u) (kernel! l))).mp (b _ _ _ hs) h
    | @historical e h k =>
      exact (historical_use hs noSorts (three (kernel! u) (kernel! l) (kernel! e))).mp (c _ _ _ hs) ⟨h, k⟩
  · intro step
    exact ⟨fun _ σ θ hs => (lower_use hs σ θ).mpr (fun h => step (.lower h)),
      fun _ σ θ hs => (free_use hs σ θ).mpr (fun h => step (.free h)),
      fun _ σ θ hs => (historical_use hs σ θ).mpr (fun h => step (.historical h.1 h.2))⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Γ hs₀ u l e need
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem)) need

omit [DecidableEq V] in
def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "below")

omit [DecidableEq V] in
def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ∀ u l e, q.conclusion = ask u l e → Requires D q.hypotheses u l e

omit [DecidableEq V] in
theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) (by simp) ((intro_iff C).mpr ?_)
  intro Γ hs u l e need
  have facts : Requires D hs u l e := by
    cases need with
    | lower a => exact .lower a.1
    | free a => exact .free a.1
    | historical a b => exact .historical a.1 b.1
  refine ⟨introduces d facts, fun _ _ _ _ same => ?_⟩
  cases same
  exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω} {u l : T B Ω level}

theorem recovers_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (e : T B Ω elimination) :
    From A ⟨Ω, hs, ask u l e⟩ ↔ Requires (From A) hs u l e := by
  refine ⟨fun h => ?_, introduces (pageOf logicText).derivesBy_closed⟩
  refine (h _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2 localFacts u l e rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

/-- This disjunction describes the actual outer tag, before specializing
to a release. In particular there is no unrestricted K wrapper rule. -/
theorem syntax_iff (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (e : T B Ω elimination) :
    From A ⟨Ω, hs, ask u l e⟩ ↔
      From A ⟨Ω, hs, sameLevel (sup u l) l⟩ ∨
      From A ⟨Ω, hs, sameLevel u u⟩ ∧
        (e = unbounded ∨ (∃ f, e = inferred f) ∧ From A ⟨Ω, hs, sameLevel l LevelAgreement.zero⟩) := by
  rw [recovers_iff clean localFacts]
  constructor
  · intro h
    cases h with
    | lower h => exact .inl h
    | free h => exact .inr ⟨h, .inl rfl⟩
    | @historical e h k => exact .inr ⟨k, .inr ⟨⟨e, rfl⟩, h⟩⟩
  · rintro (h | ⟨h,rfl | ⟨⟨f,rfl⟩,k⟩⟩)
    · exact .lower h
    · exact .free h
    · exact .historical k h

section Specification

variable (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
  (Δ : List (Ty H V)) {U : Nat}
  {locals : Facts LogicRange.Judged B (LevelAgreement.context Δ U)}
  {a b : VLevel}

noncomputable abbrev origin (U : Nat) (l : VLevel) :
    T B (LevelAgreement.context Δ U) level :=
  LevelAgreement.encode (LevelAgreement.parameters (B := B) X M Δ U) l

noncomputable abbrev ambient (hs : Facts LogicRange.Judged B (LevelAgreement.context Δ U)) :
    Facts LogicRange.Judged B (LevelAgreement.context Δ U) :=
  LevelAgreement.hypotheses (B := B) X M Δ U ++ hs

omit [DecidableEq V] in
theorem max_iff : VLevel.max a b ≈ b ↔ a ≤ b := by
  refine ⟨fun h ρ => ?_, VLevel.LE.max_eq_right⟩
  have eq : max (a.eval ρ) (b.eval ρ) = b.eval ρ := VLevel.equiv_def.mp h ρ
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_eq eq)

variable (lines : ∀ j, A j → Clear j ∧ LevelAgreement.separate j)
  (safe : ∀ j ∈ locals, Clear j ∧ LevelAgreement.separate j)

include I lines safe in
theorem derives_iff (wa : a.WF U) (wb : b.WF U)
    (e : T B (LevelAgreement.context Δ U) elimination) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, ambient X M Δ locals,
        ask (origin X M Δ U a) (origin X M Δ U b) e⟩ ↔
      a ≤ b ∨ e = unbounded ∨ (∃ f, e = inferred f) ∧ b ≈ .zero := by
  have quiet : ∀ j ∈ ambient X M Δ locals, Clear j := by
    intro j h
    rcases List.mem_append.mp h with param | other
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp param
      nofun
    · exact (safe j other).1
  have eq (l m : VLevel) (wl : l.WF U) (wm : m.WF U) :
      From A ⟨LevelAgreement.context Δ U, ambient X M Δ locals,
        sameLevel (origin X M Δ U l) (origin X M Δ U m)⟩ ↔ l ≈ m := by
    refine (from_iff I _).trans ?_
    exact LevelAgreement.derives_iff X M I (fun j h => (lines j h).2)
      Δ (hs := locals) (fun j h => (safe j h).2) wl wm
  rw [← from_iff I, syntax_iff (fun j h => (lines j h).1) quiet]
  change (From A ⟨_, _, sameLevel (origin X M Δ U (.max a b)) (origin X M Δ U b)⟩ ∨
    From A ⟨_, _, sameLevel (origin X M Δ U a) (origin X M Δ U a)⟩ ∧
      (e = unbounded ∨ (∃ f, e = inferred f) ∧
        From A ⟨_, _, sameLevel (origin X M Δ U b) (origin X M Δ U .zero)⟩)) ↔ _
  rw [eq (.max a b) b ⟨wa,wb⟩ wb, max_iff, eq a a wa wa, and_iff_right (show a ≈ a from rfl), eq b .zero wb trivial]

omit [DecidableEq V] in
theorem declared_tag (a : Features) :
    (EquationPermission.policy (B := B) (Γ := Ω) .v438 a = unbounded ↔
      a.k = false ∧ a.impredicative = true) ∧
    ¬ ∃ e, EquationPermission.policy (B := B) (Γ := Ω) .v438 a = inferred e := by
  unfold EquationPermission.policy EquationPermission.annotate EquationPermission.kind
  constructor
  · cases a.k <;> cases a.impredicative <;> cases a.large <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, and_false, true_and,
        iff_false] <;> nofun
  · rintro ⟨e,h⟩
    cases hk : a.k <;> cases hi : a.impredicative <;> cases hl : a.large <;>
      rw [hk,hi,hl] at h <;> cases h

omit [DecidableEq V] in
theorem earlier_tag (imp : Bool) (q : Recursors.Policy) :
    RecursorTarget.describe (B := B) (Γ := Ω) .v436 imp q ≠ unbounded ∧
    ((∃ e, RecursorTarget.describe (B := B) (Γ := Ω) .v436 imp q = inferred e) ↔ q.k = false) := by
  unfold RecursorTarget.describe EquationPermission.annotate
  cases q.k
  · exact ⟨by nofun, ⟨fun _ => rfl, fun _ => ⟨_,rfl⟩⟩⟩
  · refine ⟨by nofun, ⟨?_, by nofun⟩⟩
    rintro ⟨e,h⟩
    cases h

omit [DecidableEq V] in
theorem field_excludes_k {d : InductDecl} {t : InductiveType}
    {c : Mettapedia.Languages.Lean.Spec.Constructor} {f : Mettapedia.Languages.Lean.Spec.Field}
    (typ : t ∈ d.types) (ctor : c ∈ t.ctors) (field : f ∈ c.fields) :
    Block.kTarget d = false := by
  apply Bool.eq_false_iff.mpr
  intro k
  unfold Block.kTarget at k
  have shape := (Bool.and_eq_true _ _).mp k |>.2
  split at shape
  · next t' types =>
      have same : t = t' := by simpa [types] using typ
      subst t'
      split at shape
      · next c' ctors =>
          have same : c = c' := by simpa [ctors] using ctor
          subst c'
          have none : c.fields = [] := List.isEmpty_iff.mp shape
          simp [none] at field
      · contradiction
  · contradiction

/-- All the size questions for the actual fields of a member. Indices
and parameters are handled separately by the block formation judgment. -/
noncomputable def Tests (A : ClosedJudgment Judged B → Prop) (U : Nat)
    (locals : Facts LogicRange.Judged B (LevelAgreement.context Δ U))
    (d : InductDecl) (t : InductiveType) (e : T B (LevelAgreement.context Δ U) elimination) : Prop :=
  ∀ c ∈ t.ctors, ∀ f ∈ c.fields, DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
    ⟨LevelAgreement.context Δ U, ambient X M Δ locals,
      ask (origin X M Δ U f.level) (origin X M Δ U d.resultLevel) e⟩

variable {d : InductDecl} {t : InductiveType}
  (member : t ∈ d.types) (wb : d.resultLevel.WF U)
  (wa : ∀ c ∈ t.ctors, ∀ f ∈ c.fields, f.level.WF U)

include lines safe member wb wa in
theorem declared_iff {flags : Features} (single : flags.k = true → Block.kTarget d = true) :
    Tests X M I Δ A U locals d t (EquationPermission.policy .v438 flags) ↔
      Features.Fields d t flags := by
  unfold Tests Features.Fields
  refine forall_congr' fun c => forall_congr' fun ctor => forall_congr' fun f => forall_congr' fun fld => ?_
  have nonK := field_excludes_k member ctor fld
  have tag : flags.k = false := Bool.eq_false_iff.mpr fun k => Bool.false_ne_true (nonK.symm.trans (single k))
  obtain ⟨freeField,now⟩ := declared_tag (B := B) (Ω := LevelAgreement.context Δ U) flags
  rw [derives_iff X M I Δ lines safe (wa c ctor f fld) wb, freeField,
    iff_false_intro now, false_and, or_false, and_iff_right tag, or_comm]

include lines safe member wb wa in
theorem earlier_iff :
    Tests X M I Δ A U locals d t (RecursorTarget.describe .v436
      (Features.inferred d t).impredicative (Recursors.inferred d)) ↔
      Features.Fields d t (Features.inferred d t) := by
  unfold Tests Features.Fields
  refine forall_congr' fun c => forall_congr' fun ctor => forall_congr' fun f => forall_congr' fun fld => ?_
  have nonK : (Recursors.inferred d).k = false := field_excludes_k member ctor fld
  obtain ⟨old,tag⟩ := earlier_tag (B := B) (Ω := LevelAgreement.context Δ U)
    (Features.inferred d t).impredicative (Recursors.inferred d)
  rw [derives_iff X M I Δ lines safe (wa c ctor f fld) wb, iff_false_intro old, false_or,
    tag, and_iff_right nonK, or_comm]
  simp only [Features.inferred, decide_eq_true_eq]

include lines safe member wb wa in
/-- A caller of the revision checker can test the actual authored
questions using only the ordinary field criterion. -/
theorem declared_check {flags : Features} (valid : Features.check d t flags = true) :
    Tests X M I Δ A U locals d t (EquationPermission.policy .v438 flags) := by
  have checked := Features.check_iff.mp valid
  exact (declared_iff X M I Δ lines safe member wb wa checked.singleton).mpr checked.fields

include lines safe in
theorem controls :
    let high := origin X M Δ U (.succ .zero)
    let low := origin X M Δ U .zero
    let succeeds := fun u l e => DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨LevelAgreement.context Δ U, ambient X M Δ locals, ask u l e⟩
    succeeds low high EquationPermission.small ∧
    succeeds high low (inferred EquationPermission.large) ∧
    succeeds high low unbounded ∧
    ¬ succeeds high low EquationPermission.large ∧
    ¬ succeeds high low (EquationPermission.withK unbounded) := by
  have upper := derives_iff X M I Δ lines safe (a := .succ .zero) (b := .zero) trivial trivial
  have lowerBound := derives_iff X M I Δ lines safe (a := .zero) (b := .succ .zero) trivial trivial
  intro high low succeeds
  refine ⟨(lowerBound _).mpr (.inl (fun _ => Nat.zero_le _)),
    (upper _).mpr (.inr (.inr ⟨⟨_,rfl⟩, rfl⟩)),
    (upper _).mpr (.inr (.inl rfl)), ?_, ?_⟩
  all_goals
    intro h
    rcases (upper _).mp h with small | same | ⟨⟨_,same⟩,_⟩
    · exact Nat.not_succ_le_zero _ (small [])
    · cases same
    · cases same

end Specification

end FieldLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
