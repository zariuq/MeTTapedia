module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryReadings

/-!
# Admission of ordinary declarations in both directions

The policy and scheme on a question are fixed. Inversion is admissible
when neither a hypothesis nor a supplied line can already assert
admission. In particular a library of issued declarations is sufficient.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open SuppliedJudgments (moved answer)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level value assumed defined proved hidden saying forLevels convert sameLevel
  sayingAt assumedAt definedAt provedAt hiddenAt forLevelsAt convertAt sameLevelAt sortAt zeroAt prop
  operationOf firstOf secondOf saysOperation levelsOperation)
open scoped UnseenValues

namespace Ordinary

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {D : Query Judged B → Prop}

def withLevel (hs : Facts Judged B Γ) : Facts Judged B (level :: Γ) :=
  sameLevel (.var .zero) (.var .zero) :: FamilyFormation.below level hs

abbrev lower (p : T B Γ policy) : T B (level :: Γ) policy :=
  weaken (S := ParametricSource.ParameterTerms Terms B) p

/-- The immediate obligations, as term judgments in the original context. -/
inductive Needs (D : Query Judged B → Prop) (hs : Facts Judged B Γ) :
    T B Γ policy → T B Γ scheme → Prop
  | assume {A l} : D ⟨Γ, hs, convert A A (sort l)⟩ → Needs D hs Policy.open.term (saying A assumed)
  | define {p A v l} : D ⟨Γ, hs, convert A A (sort l)⟩ → D ⟨Γ, hs, convert v v A⟩ →
      Needs D hs p (saying A (defined v))
  | prove {p A v} : D ⟨Γ, hs, convert A A prop⟩ → D ⟨Γ, hs, convert v v A⟩ →
      Needs D hs p (saying A (proved v))
  | opaqueBody {p A v l} : D ⟨Γ, hs, convert A A (sort l)⟩ → D ⟨Γ, hs, convert v v A⟩ →
      Needs D hs p (saying A (hidden v))
  | poly {p S} : D ⟨level :: Γ, withLevel hs, admitted (lower p) S⟩ → Needs D hs p (forLevels S)

theorem Needs.map {E : Query Judged B → Prop} (weaken : ∀ q, D q → E q)
    {hs : Facts Judged B Γ} {p S} (h : Needs D hs p S) : Needs E hs p S := by
  cases h with
  | assume a => exact .assume (weaken _ a)
  | define a b => exact .define (weaken _ a) (weaken _ b)
  | prove a b => exact .prove (weaken _ a) (weaken _ b)
  | opaqueBody a b => exact .opaqueBody (weaken _ a) (weaken _ b)
  | poly s => exact .poly (weaken _ s)

def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {p S}, Needs D hs p S → D ⟨Γ, hs, admitted p S⟩

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

theorem intro_iff :
    (∀ r ∈ part (found logicText) positions, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) positions, r.Holds B C D) ↔
      (∀ r ∈ fiveReadings, r.Holds B C D) := by
    rw [present, List.forall_mem_map]
    rfl
  rw [within]
  simp only [fiveReadings, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨a, d, t, o, l⟩ Γ hs p S need
    cases need with
    | @assume A u h =>
      exact (axiom_use hs noSorts (two (kernel! A) (kernel! u))).mp (a _ _ _ hs) h
    | @define p A v u h w =>
      exact (body_use hs noSorts false (four (kernel! p) (kernel! A) (kernel! v) (kernel! u))).mp
        (d _ _ _ hs) ⟨h, w⟩
    | @prove p A v h w =>
      exact (theorem_use hs noSorts (three (kernel! p) (kernel! A) (kernel! v))).mp (t _ _ _ hs) ⟨h, w⟩
    | @opaqueBody p A v u h w =>
      exact (body_use hs noSorts true (four (kernel! p) (kernel! A) (kernel! v) (kernel! u))).mp
        (o _ _ _ hs) ⟨h, w⟩
    | @poly p S need =>
      exact (poly_use hs noSorts (two (kernel! p) (kernel! S))).mp (l _ _ _ hs) need
  · intro step
    exact ⟨fun _ σ θ hs => (axiom_use hs σ θ).mpr (fun h => step (.assume h)),
      fun _ σ θ hs => (body_use hs σ false θ).mpr (fun h => step (.define h.1 h.2)),
      fun _ σ θ hs => (theorem_use hs σ θ).mpr (fun h => step (.prove h.1 h.2)),
      fun _ σ θ hs => (body_use hs σ true θ).mpr (fun h => step (.opaqueBody h.1 h.2)),
      fun _ σ θ hs => (poly_use hs σ θ).mpr (fun h => step (.poly h))⟩

theorem introduces (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Γ hs₀ p S need
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem)) need

omit [DecidableEq V] in
def Clear (j : J B Γ) : Prop := j.head.index ≠ .inl (4 : Fin LogicRange.judgmentCount)

/-- A possible use of one of the five clauses must expose its premises. -/
def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    focused (shape LogicRange.numbers (plain q.conclusion)) = true →
    ∀ p S, q.conclusion = admitted p S → Needs D q.hypotheses p S

omit [DecidableEq V] in
theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) ?_ ((intro_iff C).mpr ?_)
  · intro t h ss vs q shap _ yes
    rw [shap, misses t h ss vs] at yes
    contradiction
  · intro Γ hs p S h
    have facts := h.map (fun _ q => q.1)
    refine ⟨introduces d facts, fun _ _ p' S' same => ?_⟩
    cases same
    exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
  {p : T B Γ policy} {S : T B Γ scheme}

theorem recovers (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (form : focused (shape LogicRange.numbers (plain (admitted (F := B) p S))) = true)
    (derived : From A ⟨Γ, hs, admitted p S⟩) : Needs (From A) hs p S := by
  refine (derived _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2
    localFacts form p S rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

theorem from_needs (need : Needs (From A) hs p S) : From A ⟨Γ, hs, admitted p S⟩ :=
  introduces (pageOf logicText).derivesBy_closed need

omit [DecidableEq V] in
theorem level_clear (clear : ∀ a ∈ hs, Clear a) : ∀ a ∈ withLevel hs, Clear a := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl | old
  · nofun
  · obtain ⟨b, fact, rfl⟩ := List.mem_map.mp old
    exact clear _ fact

theorem issued_clear {N : Type} {old : List (N × Files.Says N)} :
    ∀ a, Files.Issued old a → Clear a := by
  rintro _ ⟨_, _, rfl⟩
  nofun

omit [DecidableEq V] in
theorem focused_body {Q : J B Γ}
    (root : ((secondOf (shape LogicRange.numbers (plain Q))).bind operationOf).any
      (fun i => i == saysOperation || i == levelsOperation) = true)
    (value : (((secondOf (shape LogicRange.numbers (plain Q))).bind secondOf).bind operationOf).any
      (· == assumedTag) = false) : focused (shape LogicRange.numbers (plain Q)) = true := by
  rw [focused, special, root, value, Bool.and_false]
  rfl

variable (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
include clean localFacts

theorem definition_iff {a v : T B Γ expr} :
    From A ⟨Γ, hs, admitted p (saying a (defined v))⟩ ↔
      (∃ l, From A ⟨Γ, hs, convert a a (sort l)⟩) ∧ From A ⟨Γ, hs, convert v v a⟩ := by
  constructor
  · intro h
    cases recovers clean localFacts (focused_body (by kernel_rfl) (by kernel_rfl)) h with
    | define a b => exact ⟨⟨_, a⟩, b⟩
  · rintro ⟨⟨_, a⟩, b⟩
    exact from_needs (.define a b)

theorem opaque_iff {a v : T B Γ expr} :
    From A ⟨Γ, hs, admitted p (saying a (hidden v))⟩ ↔
      (∃ l, From A ⟨Γ, hs, convert a a (sort l)⟩) ∧ From A ⟨Γ, hs, convert v v a⟩ := by
  constructor
  · intro h
    cases recovers clean localFacts (focused_body (by kernel_rfl) (by kernel_rfl)) h with
    | opaqueBody a b => exact ⟨⟨_, a⟩, b⟩
  · rintro ⟨⟨_, a⟩, b⟩
    exact from_needs (.opaqueBody a b)

theorem proof_iff {a v : T B Γ expr} :
    From A ⟨Γ, hs, admitted p (saying a (proved v))⟩ ↔
      From A ⟨Γ, hs, convert a a prop⟩ ∧ From A ⟨Γ, hs, convert v v a⟩ := by
  constructor
  · intro h
    cases recovers clean localFacts (focused_body (by kernel_rfl) (by kernel_rfl)) h with
    | prove a b => exact ⟨a, b⟩
  · exact fun ⟨a, b⟩ => from_needs (.prove a b)

theorem open_iff {a : T B Γ expr} :
    From A ⟨Γ, hs, admitted Policy.open.term (saying a assumed)⟩ ↔
      ∃ l, From A ⟨Γ, hs, convert a a (sort l)⟩ := by
  constructor
  · intro h
    cases recovers clean localFacts (by kernel_rfl) h with
    | assume a => exact ⟨_, a⟩
  · exact fun ⟨_, a⟩ => from_needs (.assume a)

theorem sealed_forbids (a : T B Γ expr) :
    ¬ From A ⟨Γ, hs, admitted Policy.sealed.term (saying a assumed)⟩ := by
  intro h
  cases recovers clean localFacts (by kernel_rfl) h

theorem poly_iff {s : T B (level :: Γ) scheme} :
    From A ⟨Γ, hs, admitted p (forLevels s)⟩ ↔
      From A ⟨level :: Γ, withLevel hs, admitted (lower p) s⟩ := by
  constructor
  · intro h
    cases recovers clean localFacts (focused_body (by kernel_rfl) (by kernel_rfl)) h with
    | poly s => exact s
  · exact fun h => from_needs (.poly h)

set_option smartUnfolding true in
def withLevels : (n : Nat) → Facts Judged B (List.replicate n level ++ Γ)
  | 0 => hs
  | Nat.succ n => withLevel (withLevels n)

theorem all_iff (r : Policy) (n : Nat) (s : T B (List.replicate n level ++ Γ) scheme) :
    From A ⟨Γ, hs, admitted r.term (UnseenValues.forAll n s)⟩ ↔
      From A ⟨_, withLevels (hs := hs) n, admitted r.term s⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (ih (forLevels s)).trans ?_
    have free : ∀ a ∈ withLevels (hs := hs) n, Clear a := by
      clear ih s
      induction n with
      | zero => exact localFacts
      | succ _ h => exact level_clear h
    refine (poly_iff clean free).trans ?_
    rw [lower, Articles.policy_weaken]
    rfl

end Ordinary
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
