module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadLevels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SeenDefinitions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening a published scheme at its universe arguments

The declarations of an ordinary constant can be read one argument at
a time. Each step opens one native binder and requires the actual level
to be well formed. Neither a member of an inductive block nor an
operation on quotients can provide a missing ordinary declaration.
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


open UnseenValues (head declared atLevel sameHead declaredAt atLevelAt sameHeadAt sameStartReading sameStart_use)
open Ordinary (From from_iff)
open Lean4Lean (VLevel)


open UnseenValues (headSays startReading levelReading start_use level_use handledRules)
open HeadLevels (outside ordinary misses Unissued issued_from)
open Files (Names Issued)

namespace HeadInstantiation

def positions : List Nat := evaluated% (["Start", "Level"].map names.idxOf)
def others : List Nat := evaluated%
  (["TypeMember", "ConstructorMember", "RecursorMember", "QuotientMember",
    "ClassMember", "LiftMember", "InductionMember"].map names.idxOf)

def other (n : Nat) := Focus.testAt outside others n
kernel_checks different : other below 7

theorem covers : Focus.Covers (judgment% "says") positions others outside where
  all := by kernel_reflexivity
  other := different

abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules positions

theorem present :
    [startReading.within sourceRules, levelReading.within sourceRules] =
      (part (found logicText) positions).map (·.within sourceRules) := by
  have inside : ∀ i ∈ positions, i < logicText.rules.length := by
    have result : positions.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  have read : readings (withRules logicText sourceRules) =
      .ok [startReading.within sourceRules, levelReading.within sourceRules] := by kernel_reflexivity
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {D : Query Judged B → Prop}

abbrev openAt (body : T B (level :: Ω) scheme) (u : T B Ω level) : T B Ω scheme :=
  inst (S := ParametricSource.ParameterTerms Terms B) body u

inductive Requires (D : Query Judged B → Prop) (hs : Facts Judged B Ω) :
    T B Ω head → T B Ω scheme → Prop
  | start {c S} : D ⟨Ω, hs, issued c S⟩ → Requires D hs (declared c) S
  | step {h S l} : D ⟨Ω, hs, headSays h (forLevels S)⟩ → D ⟨Ω, hs, sameLevel l l⟩ →
      Requires D hs (atLevel h l) (openAt S l)

def Introduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {h S}, Requires D hs h S → D ⟨Γ, hs, headSays h S⟩

def Clear (j : J B Ω) : Prop := j.head.index ≠ .inl (judgment% "says")

def Recovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear a) →
    ordinary (shape LogicRange.numbers (plain q.conclusion)) = true →
    ∀ h S, q.conclusion = headSays h S → Requires D q.hypotheses h S

theorem clear_recovers {q : Query Judged B} (h : Clear q.conclusion) : Recovers D q :=
  fun _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

variable [DecidableEq V]

theorem intro_iff (C : GuardedPremises.Interpretation B) :
    (∀ r ∈ part (found logicText) positions, r.Holds B C D) ↔ Introduces D := by
  have within : (∀ r ∈ part (found logicText) positions, r.Holds B C D) ↔
      (startReading.Holds B C D ∧ levelReading.Holds B C D) := by
    have e : (∀ r ∈ part (found logicText) positions, r.Holds B C D) ↔
        (∀ r ∈ [startReading.within sourceRules, levelReading.within sourceRules], r.Holds B C D) := by
      rw [present, List.forall_mem_map]
      rfl
    rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rfl
  rw [within]
  constructor
  · rintro ⟨s, l⟩ Γ hs h S need
    cases need with
    | @start c S fact => exact (start_use hs noSorts (two (kernel! c) (kernel! S))).mp (s _ _ _ hs) fact
    | @step h S u stmt valid =>
      exact (level_use hs noSorts (three (kernel! h) (kernel! S) (kernel! u))).mp
        (l _ _ _ hs) ⟨stmt, valid⟩
  · intro step
    exact ⟨fun _ σ θ hs => (start_use hs σ θ).mpr (fun h => step (.start h)),
      fun _ σ θ hs => (level_use hs σ θ).mpr (fun h => step (.step h.1 h.2))⟩

theorem intro_logic (d : (pageOf logicText).Closed B D) : Introduces D := by
  obtain ⟨C⟩ := exists_interpretation B
  have hs := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B C D).mpr d))).2
  intro Γ hs₀ h S need
  exact (intro_iff C).mp (fun r mem => hs r (mem_of_part mem)) need

theorem closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Recovers D q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine covers.closed C d (fun mem hs => clear_recovers (hs _ mem) hs)
    (fun q apart => clear_recovers apart) ?_ ((intro_iff C).mpr ?_)
  · intro t h ss vs q shap _ yes
    rw [shap, misses t h ss vs] at yes
    contradiction
  · intro Γ hs h S need
    have facts : Requires D hs h S := by
      cases need with
      | start a => exact .start a.1
      | step a b => exact .step a.1 b.1
    refine ⟨intro_logic d facts, fun _ _ h' S' same => ?_⟩
    cases same
    exact facts

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω} {h : T B Ω head} {S : T B Ω scheme}

theorem recovers (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
    (form : ordinary (shape LogicRange.numbers (plain (headSays h S))) = true)
    (derived : From A ⟨Ω, hs, headSays h S⟩) : Requires (From A) hs h S := by
  refine (derived _ (closed (D := From A) (pageOf logicText).derivesBy_closed) ?_).2
    localFacts form h S rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), clear_recovers ?_⟩
  rcases rule with law | line
  · cases law
    nofun
  · cases line with
    | line _ hit => exact clean _ hit

theorem sufficient (need : Requires (From A) hs h S) : From A ⟨Ω, hs, headSays h S⟩ :=
  intro_logic (pageOf logicText).derivesBy_closed need

variable (clean : ∀ a, A a → Clear a) (localFacts : ∀ a ∈ hs, Clear a)
include clean localFacts

theorem start_iff {c : T B Ω name} :
    From A ⟨Ω, hs, headSays (declared c) S⟩ ↔ From A ⟨Ω, hs, issued c S⟩ := by
  refine ⟨fun d => ?_, fun h => sufficient (.start h)⟩
  cases recovers clean localFacts (by kernel_rfl) d with
  | start fact => exact fact

theorem at_iff {l : T B Ω level} :
    From A ⟨Ω, hs, headSays (atLevel h l) S⟩ ↔
    (∃ body, From A ⟨Ω, hs, headSays h (forLevels body)⟩ ∧ S = openAt body l) ∧
      From A ⟨Ω, hs, sameLevel l l⟩ := by
  constructor
  · intro d
    cases recovers clean localFacts (by kernel_rfl) d with
    | @step _ body _ said eq => exact ⟨⟨body, said, rfl⟩, eq⟩
  · rintro ⟨⟨body, said, rfl⟩, eq⟩
    exact sufficient (.step said eq)

omit clean localFacts

section Lookup

variable {N : Type} {Γ : List (Ty H Empty)} {facts : Facts Judged (Names N) Γ}
  {lib : List (N × Files.Says N)} {a : N} {value : T (Names N) Γ scheme}

/-- Move a declaration into the ambient context. As a declaration it
cannot already have a free level or term variable. -/
def inContext (Γ : List (Ty H Empty)) (s : Files.Says N) : T (Names N) Γ scheme :=
  rename (S := ParametricSource.ParameterTerms Terms (Names N)) (fun _ (v : Var [] _) => nomatch v) s

theorem clean_lib : ∀ j, Issued lib j → Clear j := by
  rintro _ ⟨_, _, rfl⟩
  nofun

theorem lookup (away : ∀ j ∈ facts, Clear j) (quiet : ∀ j ∈ facts, Unissued j) :
    From (Issued lib) ⟨Γ, facts, headSays (declared (constant a)) value⟩ ↔
      ∃ s, (a, s) ∈ lib ∧ value = inContext Γ s := by
  rw [start_iff clean_lib away]
  constructor
  · intro hit
    obtain ⟨_, ⟨⟨c, s⟩, mem, rfl⟩, eq⟩ := issued_from quiet (fun no => no rfl) hit
    change issued (constant c) (inContext Γ s) = issued (constant a) value at eq
    cases eq
    exact ⟨s, mem, rfl⟩
  · rintro ⟨s, mem, rfl⟩
    have given : Issued lib (issued (constant a) s) := ⟨(a, s), mem, rfl⟩
    exact HeadLevels.line (hs := facts) given

/-- Apply the innermost supplied argument first. Each step removes
exactly one level binder, by capture-avoiding substitution. -/
def Opens (f : VLevel → T (Names N) Γ level) (s : T (Names N) Γ scheme) :
    List VLevel → T (Names N) Γ scheme → Prop
  | [], S => S = s
  | l :: ls, S => ∃ body, Opens f s ls (forLevels body) ∧ S = openAt body (f l)

variable {f : VLevel → T (Names N) Γ level} {s : T (Names N) Γ scheme} {us : List VLevel}

theorem Opens.functional {u v : T (Names N) Γ scheme} (first : Opens f s us u)
    (second : Opens f s us v) : u = v := by
  induction us generalizing u v with
  | nil => exact Eq.trans first (Eq.symm second)
  | cons l ls ih =>
    obtain ⟨b, prefix₁, rfl⟩ := first
    obtain ⟨d, prefix₂, rfl⟩ := second
    obtain rfl := UnseenValues.forLevels_injective (ih prefix₁ prefix₂)
    rfl

theorem Opens.append (ls ms : List VLevel) (out : T (Names N) Γ scheme) :
    Opens f s (ls ++ ms) out ↔ ∃ mid, Opens f s ms mid ∧ Opens f mid ls out := by
  induction ls generalizing out with
  | nil =>
    constructor
    · exact fun got => ⟨_, got, rfl⟩
    · rintro ⟨mid, ok, eq⟩
      change out = mid at eq
      exact eq.symm ▸ ok
  | cons l ls ih =>
    constructor
    · rintro ⟨body, prefix₁, rfl⟩
      obtain ⟨mid, first, next⟩ := (ih _).mp prefix₁
      exact ⟨mid, first, body, next, rfl⟩
    · rintro ⟨mid, first, body, next, rfl⟩
      exact ⟨body, (ih _).mpr ⟨mid, first, next⟩, rfl⟩

theorem fromOutside_iff (away : ∀ j ∈ facts, Clear j) (quiet : ∀ j ∈ facts, Unissued j)
    (valid : ∀ l ∈ us, From (Issued lib) ⟨Γ, facts, sameLevel (f l) (f l)⟩) :
    From (Issued lib) ⟨Γ, facts, headSays (HeadLevels.fromOutside f a us) value⟩ ↔
      ∃ S, (a, S) ∈ lib ∧ Opens f (inContext Γ S) us value := by
  induction us generalizing value with
  | nil => exact lookup away quiet
  | cons l ls ih =>
    change From _ ⟨Γ, facts, headSays (atLevel (HeadLevels.fromOutside f a ls) (f l)) value⟩ ↔ _
    rw [at_iff clean_lib away, and_iff_left (valid _ (List.mem_cons_self ..))]
    have tail := fun u (m : u ∈ ls) => valid u (List.mem_cons_of_mem _ m)
    constructor
    · rintro ⟨body, found, rfl⟩
      obtain ⟨S, given, pre⟩ := (ih tail).mp found
      exact ⟨S, given, body, pre, rfl⟩
    · rintro ⟨S, given, body, pre, rfl⟩
      exact ⟨body, (ih tail).mpr ⟨S, given, pre⟩, rfl⟩

end Lookup

section Specification

open Mettapedia.Languages.Lean.Spec
open HeadLevels (instanceAt localContext origin)
open UnseenValues (const constant_use constantReading handled_holds)

variable {N : Type} (M : Places N) (I : GuardedPremises.Interpretation (Names N))
  (Δ : List (Ty H Empty)) {U : Nat}
  {lib : List (N × Files.Says N)} {a b : N} {ls ms : List VLevel}
  {hs : Facts LogicRange.Judged (Names N) (LevelAgreement.context Δ U)}
  {result : T (Names N) (LevelAgreement.context Δ U) scheme}

theorem obtains_iff
    (ambient : ∀ j ∈ hs, Clear j ∧ Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ u ∈ ls, u.WF U) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs, headSays (instanceAt M Δ U a ls) result⟩ ↔
      ∃ s, (a, s) ∈ lib ∧ Opens (origin M Δ U) (inContext (LevelAgreement.context Δ U) s) ls.reverse result := by
  have simple : ∀ j ∈ localContext M Δ hs, Clear j ∧ Unissued j := by
    intro j h
    rcases List.mem_append.mp h with param | other
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp param
      exact ⟨by nofun, by nofun⟩
    · exact ⟨(ambient _ other).1, (ambient _ other).2.1⟩
  refine (from_iff I (A := Issued lib) _).symm.trans ?_
  refine fromOutside_iff (facts := localContext M Δ hs) (f := origin M Δ U) (a := a)
    (fun _ m => (simple _ m).1) (fun _ m => (simple _ m).2) ?_
  intro l m
  have hl := wf l (List.mem_reverse.mp m)
  refine (from_iff I _).mpr ?_
  exact LevelAgreement.derives_of_equal (B := Names N) noParameters M I Δ hs
    (LevelInferences.equal_iff.mpr ⟨hl, hl, VLevel.equiv_def.mpr (fun _ => rfl)⟩)

/-- Use the constant introduction of the authored logic. Both
premises are judgments, so each may have a separate proof. -/
theorem constant_step {hs₀ : Facts Judged B Ω} {A : ClosedJudgment Judged B → Prop}
    {h k : T B Ω head} {t : T B Ω expr} {v : T B Ω UnseenValues.value}
    (said : From A ⟨Ω, hs₀, headSays h (saying t v)⟩)
    (eq : From A ⟨Ω, hs₀, sameHead h k⟩) :
    From A ⟨Ω, hs₀, convert (const h) (const k) t⟩ := by
  obtain ⟨C⟩ := exists_interpretation B
  have d : (pageOf logicText).Closed B (From A) := (pageOf logicText).derivesBy_closed
  have holds := ((closed_iff_readings (readings_found logic_coded.1) B C (From A)).mp ((closedOf_split _ C
    (ofClaims_of_fits fits_logic) (From A)).mp (((pageOf logicText).closed_logic B C (From A)).mpr d))).2
  have yes : constantReading.Holds B C (From A) := handled_holds holds _ (by simp)
  exact (constant_use hs₀ noSorts (four (kernel! h) (kernel! k) (kernel! t) (kernel! v))).mp
    (yes _ _ _ hs₀) ⟨said, eq⟩

/-- The two premises of constant congruence, with no supplied
typing or equality assertions about either occurrence. -/
theorem congruence
    (ambient : ∀ j ∈ hs, Clear j ∧ HeadLevels.Clear j ∧ Unissued j ∧ LevelAgreement.separate j)
    (left : ∀ u ∈ ls, u.WF U) (right : ∀ u ∈ ms, u.WF U)
    (eq : List.Forall₂ (· ≈ ·) ls ms)
    {t : T (Names N) (LevelAgreement.context Δ U) expr}
    {v : T (Names N) (LevelAgreement.context Δ U) UnseenValues.value}
    {s : Files.Says N} (issued : (a, s) ∈ lib)
    (applied : Opens (origin M Δ U) (inContext (LevelAgreement.context Δ U) s) ls.reverse (saying t v)) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs,
        convert (const (instanceAt M Δ U a ls)) (const (instanceAt M Δ U a ms)) t⟩ := by
  have statement := (obtains_iff M I Δ (lib := lib) (a := a) (result := saying t v) (hs := hs)
    (fun _ mem => ⟨(ambient _ mem).1, (ambient _ mem).2.2⟩) left).mpr ⟨s, issued, applied⟩
  have same := (HeadLevels.compares_iff M I Δ (lib := lib) (a := a) (b := a) (hs := hs)
    (fun _ mem => (ambient _ mem).2) left right).mpr ⟨rfl, List.mem_map_of_mem issued, eq⟩
  exact (from_iff I _).mp (constant_step ((from_iff I _).mpr statement) ((from_iff I _).mpr same))

/-- No additional argument can be applied once the body has been
reached, even if it is definitionally equal to an earlier level. -/
theorem Opens.no_more {N : Type} {Γ : List (Ty H Empty)} {f : VLevel → T (Names N) Γ level}
    {t : T (Names N) Γ expr} {v : T (Names N) Γ UnseenValues.value}
    {s : T (Names N) Γ scheme} {l : VLevel} {us : List VLevel} :
    ¬ Opens f (saying t v) (l :: us) s := by
  induction us generalizing l s with
  | nil =>
    rintro ⟨body, earlier, _⟩
    change forLevels body = saying t v at earlier
    cases earlier
  | cons m ms ih =>
    rintro ⟨body, earlier, _⟩
    exact ih earlier

private theorem single {N : Type} {lib : List (N × Files.Says N)} {a : N} {s t : Files.Says N}
    (ordered : (lib.map (·.1)).Nodup) (hs : (a, s) ∈ lib) (ht : (a, t) ∈ lib) : s = t := by
  induction lib with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons e more ih =>
    obtain ⟨newName, unique⟩ := List.nodup_cons.mp ordered
    rcases List.mem_cons.mp hs with eq | first
    · subst e
      rcases List.mem_cons.mp ht with eq | second
      · exact (congrArg Prod.snd eq).symm
      · exact False.elim (newName (List.mem_map.mpr ⟨_, second, rfl⟩))
    · rcases List.mem_cons.mp ht with eq | second
      · subst e
        exact False.elim (newName (List.mem_map.mpr ⟨_, first, rfl⟩))
      · exact ih unique first second

/-- Two uses of the same name at the same arguments retrieve one
scheme, even under further hypotheses about terms. -/
theorem unique (ordered : (lib.map (·.1)).Nodup)
    (ambient : ∀ j ∈ hs, Clear j ∧ Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ u ∈ ls, u.WF U) {r : T (Names N) (LevelAgreement.context Δ U) scheme}
    (left : DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs, headSays (instanceAt M Δ U a ls) result⟩)
    (right : DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs, headSays (instanceAt M Δ U a ls) r⟩) :
    result = r := by
  obtain ⟨s, first, applied⟩ := (obtains_iff M I Δ ambient wf).mp left
  obtain ⟨t, second, also⟩ := (obtains_iff M I Δ ambient wf).mp right
  obtain rfl := single ordered first second
  exact applied.functional also

/-- Unfolding uses the selected definition after all its level
substitutions. A type alone, a theorem or an opaque value is insufficient. -/
theorem delta
    (ambient : ∀ j ∈ hs, Clear j ∧ Unissued j ∧ LevelAgreement.separate j)
    (wf : ∀ u ∈ ls, u.WF U)
    {t v : T (Names N) (LevelAgreement.context Δ U) expr}
    {s : Files.Says N} (issued : (a, s) ∈ lib)
    (applied : Opens (origin M Δ U) (inContext (LevelAgreement.context Δ U) s) ls.reverse
      (saying t (defined v))) :
    DerivesWith (reconstructed logicText) (Names N) I (EqualityLaw ⊔ Lines (Issued lib))
      ⟨LevelAgreement.context Δ U, localContext M Δ hs, convert (const (instanceAt M Δ U a ls)) v t⟩ := by
  have authorization := (obtains_iff M I Δ (lib := lib) (a := a) (result := saying t (defined v))
    ambient wf).mpr ⟨s, issued, applied⟩
  intro D closed further
  have holds := ((closed_iff_readings (readings_found logic_coded.1) (Names N) I D).mp closed).2
  exact (UnseenValues.unfold_use (localContext M Δ hs) noSorts
    (three (kernel! (instanceAt M Δ U a ls)) (kernel! t) (kernel! v))).mp
      (UnseenValues.unfold_holds holds _ _ _ (localContext M Δ hs)) (authorization D closed further)

include I in
/-- Recover the specific published declaration and its sequence of
substitutions from any successful selection in the generated program. -/
theorem returned
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    {known : Files.Closed (Names N) → Prop} {places : List Nat}
    (ordered : (lib.map (·.1)).Nodup) (subset : ∀ j, known j → Issued lib j)
    (inside : ∀ i ∈ places, i < firstFact) (wf : ∀ u ∈ ls, u.WF 0) {out : Files.Says N}
    (ran : Execution.Returns F places known (headSays (instanceAt M [] 0 a ls) out)) :
    ∃ s, (a, s) ∈ lib ∧ Opens (origin M [] 0) (inContext [] s) ls.reverse out := by
  have d := Execution.derives F M I (Files.declaresOnce M ordered) subset inside
    (j := headSays (instanceAt M [] 0 a ls) out)
    (show aboutArticles saysNumber = false by decide +kernel)
    (show aboutClaims saysNumber = false by decide +kernel) ran
  exact (obtains_iff M I [] (hs := []) (fun _ no => nomatch no) wf).mp d

end Specification

end HeadInstantiation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
