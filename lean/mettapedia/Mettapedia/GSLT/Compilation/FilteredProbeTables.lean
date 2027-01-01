module

public import Mettapedia.GSLT.Compilation.RootRewritesOnTheStep
public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization
public import Mettapedia.GSLT.Core.ComputabilityExamples
public import Mettapedia.Computability.CodedRelations
public import Mettapedia.Computability.ComputableLists

/-!
# Exact effective boundary for a family of filtered transition tables

Each probe has two constants and a possible move from the first to the second.
A stage declares an initial segment of the constants and all its enabled moves.
Later stages retain the earlier table and add disjoint probes. Every finite
stage compiles to Transform. In the actual operational colimit, reaching a
probe's answer from its question is equivalent to membership in the predicate
used to select the moves.

An increasing computable sequence of finite positive observations covers these
colimit queries exactly when the predicate is recursively enumerable. Taking
nonhalting gives a filtered system of individually compilable stages whose
colimit queries have no such sequence. The obstruction already occurs with
typed ground terms, no equations, and at most one successor per state.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.FilteredProbeTables

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.GSLT (GSLT)
open Mettapedia.GSLT.IndexedOperational
open OperationalColimits (inject multiStep_from_stage_iff inject_eq_iff_eventually_equal)
open Mettapedia.Languages.TransitionSystem (Table state)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines (RootStep)
open RootRewritesOnTheStep (encode)
open Nat.Partrec (Code)

def label (probe : ℕ × Bool) : String :=
  String.ofList ((if probe.2 then 'b' else 'a') :: List.replicate probe.1 'x')

theorem label_injective : Function.Injective label := by
  intro ⟨index, tag⟩ ⟨other, otherTag⟩ same
  have chars := congrArg String.toList same
  have numbers := congrArg List.length chars
  simp [label] at numbers
  subst other
  cases tag <;> cases otherTag <;> simp_all [label]

def probe (index : ℕ) (answered : Bool) : Pattern := state (label (index, answered))

def move (index : ℕ) : String × String × String :=
  (label (index, false), label (index, false), label (index, true))

def table (width : ℕ) (enabled : ℕ → Bool) : Table where
  states := (List.range width).map (fun n => label (n, false)) ++
    (List.range width).map (fun n => label (n, true))
  moves := ((List.range width).filter enabled).map move

private theorem label_at_injective (tag : Bool) : Function.Injective (fun n => label (n, tag)) :=
  fun _ _ same => congrArg Prod.fst (label_injective same)

theorem table_wellFormed (width : ℕ) (enabled : ℕ → Bool) : (table width enabled).WellFormed := by
  constructor
  · refine List.nodup_append.mpr ⟨List.Nodup.map (label_at_injective false) List.nodup_range,
      List.Nodup.map (label_at_injective true) List.nodup_range, ?_⟩
    intro a onLeft b onRight same
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp onLeft
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp onRight
    cases congrArg Prod.snd (label_injective same)
  · constructor
    · change ((((List.range width).filter enabled).map move).map Prod.fst).Nodup
      rw [List.map_map]
      exact List.Nodup.map (label_at_injective false) (List.Nodup.filter _ List.nodup_range)
    · intro row member
      obtain ⟨index, active, rfl⟩ := List.mem_map.mp member
      have indexIn := (List.mem_filter.mp active).1
      exact ⟨List.mem_append_left _ (List.mem_map_of_mem indexIn),
        List.mem_append_right _ (List.mem_map_of_mem indexIn)⟩

theorem table_step_iff {width : ℕ} {enabled : ℕ → Bool} {index : ℕ} {tag : Bool}
    {target : Pattern} :
    Step (engineBasePremises RelationEnv.empty) (table width enabled).language (probe index tag) target ↔
      index < width ∧ enabled index = true ∧ tag = false ∧ target = probe index true := by
  rw [Table.step_iff]
  constructor
  · rintro ⟨row, member, start, finish⟩
    obtain ⟨j, enabledHere, rfl⟩ := List.mem_map.mp member
    have same := label_injective (Mettapedia.Languages.TransitionSystem.state_injective start)
    have sameIndex : index = j := congrArg Prod.fst same
    have tagIsFalse : tag = false := congrArg Prod.snd same
    subst j
    exact ⟨List.mem_range.mp (List.mem_filter.mp enabledHere).1,
      (List.mem_filter.mp enabledHere).2, tagIsFalse, finish⟩
  · rintro ⟨less, on, rfl, rfl⟩
    exact ⟨move index, List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr less, on⟩), rfl, rfl⟩

noncomputable def stage (enabled : ℕ → Prop) (width : ℕ) : LanguageDef.Source :=
  letI := Classical.propDecidable
  (table width (fun n => decide (enabled n))).language

theorem stage_valid (enabled : ℕ → Prop) (width : ℕ) : (stage enabled width).validate = [] :=
  Table.validate_eq_nil (table_wellFormed _ _)

theorem stage_compiles (enabled : ℕ → Prop) (width : ℕ) :
    ∃ schemas, RootRewritesOnTheStep.compile (stage enabled width) = .ok schemas :=
  RootRewritesOnTheStep.Controls.table_compiles _

/-- Growing the table does not create moves from any already declared
constant. This holds even if some new probes are enabled. -/
theorem old_probe_steps_iff (enabled : ℕ → Prop) {earlier later index : ℕ}
    (grown : earlier ≤ later) (declared : index < earlier) (tag : Bool) (target : Pattern) :
    Step (engineBasePremises RelationEnv.empty) (stage enabled earlier) (probe index tag) target ↔
      Step (engineBasePremises RelationEnv.empty) (stage enabled later) (probe index tag) target := by
  have new : index < later := declared.trans_le grown
  unfold stage
  simp only [table_step_iff, declared, new, true_and]

/-- The finite carrier consists exactly of the positions of the constants
declared at this width and their tags. -/
def stageSystem (enabled : ℕ → Prop) (width : ℕ) : GSLT :=
  equalityGSLT (Fin width × Bool) fun s t =>
    s.1 = t.1 ∧ s.2 = false ∧ t.2 = true ∧ enabled s.1.val

theorem stage_matches_table (enabled : ℕ → Prop) (width : ℕ) (s t : Fin width × Bool) :
    (stageSystem enabled width).Step s t ↔
      Step (engineBasePremises RelationEnv.empty) (stage enabled width) (probe s.1 s.2) (probe t.1 t.2) := by
  have compare : probe t.1 t.2 = probe s.1 true ↔ s.1 = t.1 ∧ t.2 = true := by
    constructor
    · intro same
      have tags := label_injective (Mettapedia.Languages.TransitionSystem.state_injective same)
      exact ⟨Fin.ext (congrArg Prod.fst tags).symm, congrArg Prod.snd tags⟩
    · rintro ⟨index, tag⟩
      simp [index, tag]
  classical
  refine Iff.trans ?_ table_step_iff.symm
  change (s.1 = t.1 ∧ s.2 = false ∧ t.2 = true ∧ enabled s.1.val) ↔ _
  simp only [s.1.isLt, true_and, decide_eq_true_eq, compare]
  tauto

/-- The finite Transform rules preserve and reflect the steps of the
finite carrier on the encoded constants. -/
theorem stage_exact (enabled : ℕ → Prop) (width : ℕ) :
    ∃ schemas, RootRewritesOnTheStep.compile (stage enabled width) = .ok schemas ∧
      ∀ s t : Fin width × Bool, (stageSystem enabled width).Step s t ↔
        RootStep schemas (encode (probe s.1 s.2)) (encode (probe t.1 t.2)) := by
  obtain ⟨schemas, compiled⟩ := stage_compiles enabled width
  exact ⟨schemas, compiled, fun s t => (stage_matches_table enabled width s t).trans
    (RootRewritesOnTheStep.rootStep_encode_iff (relEnv := RelationEnv.empty) compiled _ _).symm⟩

/-- Inclusions retain every existing probe and adjoin new disjoint ones. -/
def diagram (enabled : ℕ → Prop) : ℕ ⥤ OperationalTheory.{0} where
  obj width := ⟨stageSystem enabled width⟩
  map route :=
    { mapTerm := fun v => (Fin.castLE (leOfHom route) v.1, v.2)
      mapEquiv := by
        intro left right equality
        change left = right at equality
        cases equality
        rfl
      mapStep := fun ⟨index, start, finish, allows⟩ =>
        ⟨congrArg (Fin.castLE (leOfHom route)) index, start, finish, allows⟩ }
  map_id _ := OperationalTranslation.ext rfl
  map_comp _ _ := OperationalTranslation.ext rfl

theorem map_step_iff (enabled : ℕ → Prop) {earlier later : ℕ} (route : earlier ⟶ later)
    (s t : Fin earlier × Bool) :
    (stageSystem enabled later).Step ((diagram enabled).map route |>.mapTerm s)
      ((diagram enabled).map route |>.mapTerm t) ↔ (stageSystem enabled earlier).Step s t := by
  change (Fin.castLE (leOfHom route) s.1 = Fin.castLE (leOfHom route) t.1 ∧
    s.2 = false ∧ t.2 = true ∧ enabled s.1.val) ↔
    (s.1 = t.1 ∧ s.2 = false ∧ t.2 = true ∧ enabled s.1.val)
  simp only [Fin.ext_iff, Fin.val_castLE]

private theorem first_move_or_eq {S : GSLT} {s t : S.Term} (path : S.MultiStep s t) :
    s = t ∨ ∃ u, S.Step s u := by
  cases path with
  | refl => exact .inl rfl
  | step step _ => exact .inr ⟨_, step⟩

def namedProbe (index : ℕ) (tag : Bool) : Fin (index + 1) × Bool :=
  (⟨index, Nat.lt_succ_self _⟩, tag)

/-- Every ambient probe query is already a query between declared constants
of stage `index + 1`. Its answer in the colimit is the selected predicate. -/
theorem colimit_path_iff (enabled : ℕ → Prop) (index : ℕ) :
    (OperationalColimits.theory (diagram enabled)).MultiStep
      (inject (diagram enabled) (index + 1) (namedProbe index false))
      (inject (diagram enabled) (index + 1) (namedProbe index true)) ↔ enabled index := by
  refine (multiStep_from_stage_iff (diagram enabled) (site := index + 1)
    (namedProbe index false) (inject (diagram enabled) (index + 1) (namedProbe index true))).trans ?_
  constructor
  · rintro ⟨later, route, result, path, equal⟩
    obtain ⟨_, _, _, same⟩ :=
      (inject_eq_iff_eventually_equal (diagram enabled) result (namedProbe index true)).mp equal
    have tag : result.2 = true := congrArg Prod.snd same
    rcases first_move_or_eq path with still | ⟨_, moved⟩
    · have impossible : false = true := (congrArg Prod.snd still).trans tag
      cases impossible
    · exact moved.2.2.2
  · intro on
    let system := stageSystem enabled (index + 1)
    have moved : system.Step (namedProbe index false) (namedProbe index true) := ⟨rfl, rfl, rfl, on⟩
    have path : system.MultiStep (namedProbe index false) (namedProbe index true) :=
      .step moved (.refl _)
    exact ⟨index + 1, 𝟙 _, namedProbe index true, path, rfl⟩

/-! ## Effective observation of the colimit -/

/-- A clocked list of the probes a code has accepted by the given stage. -/
def positives (code : Code) (clock : ℕ) : List ℕ :=
  (List.range clock).filter (fun n => (code.evaln clock n).isSome)

theorem positives_computable (code : Code) : Computable (positives code) :=
  Computable.list_filter' Primrec.list_range.to_comp
    (Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const code)).pair Primrec.snd))).to_comp.to₂

theorem mem_positives_iff (code : Code) (clock n : ℕ) :
    n ∈ positives code clock ↔ (code.evaln clock n).isSome = true := by
  rw [positives, List.mem_filter, List.mem_range]
  refine ⟨And.right, fun seen => ⟨?_, seen⟩⟩
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp seen
  exact Code.evaln_bound found

/-- Every clock can run the exact finite program it has seen so far. The
converted rows have a root step exactly for an accepted probe. -/
theorem compiled_prefix_step (code : Code) (clock index : ℕ) :
    ∃ schemas, RootRewritesOnTheStep.compile
      (table clock (fun n => (code.evaln clock n).isSome)).language = .ok schemas ∧
      (RootStep schemas (encode (probe index false)) (encode (probe index true)) ↔
        index ∈ positives code clock) := by
  obtain ⟨schemas, compiled⟩ := RootRewritesOnTheStep.Controls.table_compiles
    (table clock (fun n => (code.evaln clock n).isSome))
  refine ⟨schemas, compiled, (RootRewritesOnTheStep.rootStep_encode_iff
    (relEnv := RelationEnv.empty) compiled _ _).trans (table_step_iff.trans ?_)⟩
  simp [positives]

/-- The literal prefix contains every true answer below its width. -/
noncomputable def completePrefix (enabled : ℕ → Prop) (width : ℕ) : List ℕ :=
  letI := Classical.propDecidable
  (List.range width).filter (fun n => decide (enabled n))

theorem mem_completePrefix_iff (enabled : ℕ → Prop) (width n : ℕ) :
    n ∈ completePrefix enabled width ↔ n < width ∧ enabled n := by
  classical
  simp [completePrefix]

/-- Reading a literal finite prefix on demand requires deciding the
predicate. Positive enumeration can defer an answer to a later stage. -/
theorem complete_prefix_computable_iff (enabled : ℕ → Prop) :
    Computable (completePrefix enabled) ↔ ComputablePred enabled := by
  constructor
  · intro computed
    have member : Computable fun n : ℕ => decide (n ∈ completePrefix enabled (n + 1)) :=
      Mettapedia.Computability.member_computable (computed.comp Primrec.succ.to_comp) Computable.id
    exact member.computablePred.of_eq fun n =>
      (mem_completePrefix_iff enabled (n + 1) n).trans (and_iff_right (Nat.lt_succ_self _))
  · intro decided
    obtain ⟨test, computable, agrees⟩ := ComputablePred.computable_iff.mp decided
    refine (Computable.list_filter' Primrec.list_range.to_comp
      (computable.comp Computable.snd).to₂).of_eq fun clock => ?_
    apply List.filter_congr
    intro n _
    have here := congrFun agrees n
    classical
    exact Bool.eq_iff_iff.mpr ((Iff.of_eq here).symm.trans decide_eq_true_iff.symm)

/-- Exact positive observations of this colimit can be enumerated in
computable increasing finite batches precisely for enumerable predicates. -/
theorem effective_observations_iff (enabled : ℕ → Prop) :
    REPred enabled ↔ ∃ report : ℕ → List ℕ, Computable report ∧
      (∀ {early late}, early ≤ late → ∀ n ∈ report early, n ∈ report late) ∧
      (∀ n, enabled n ↔ ∃ clock, n ∈ report clock) := by
  constructor
  · intro enumerable
    have counted : Partrec fun n => (Part.assert (enabled n) fun _ => Part.some ()).map (fun _ => (0 : ℕ)) :=
      Partrec.map enumerable (Computable.const 0).to₂
    obtain ⟨code, agreed⟩ := Code.exists_code.mp (Partrec.nat_iff.mp counted)
    have codeDom : ∀ n, (code.eval n).Dom ↔ enabled n := by
      intro n
      rw [agreed]
      by_cases on : enabled n <;> simp [on, Part.assert_pos, Part.assert_neg]
    refine ⟨positives code, positives_computable code, ?_, fun n => ?_⟩
    · intro early late later n member
      obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp ((mem_positives_iff code early n).mp member)
      exact (mem_positives_iff code late n).mpr (Option.isSome_iff_exists.mpr ⟨value, Code.evaln_mono later found⟩)
    · rw [← codeDom]
      constructor
      · intro existsValue
        obtain ⟨value, found⟩ := Part.dom_iff_mem.mp existsValue
        obtain ⟨clock, seen⟩ := Code.evaln_complete.mp found
        exact ⟨clock, (mem_positives_iff _ _ _).mpr (Option.isSome_iff_exists.mpr ⟨value, seen⟩)⟩
      · rintro ⟨clock, member⟩
        obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp ((mem_positives_iff code clock n).mp member)
        exact Part.dom_iff_mem.mpr ⟨value, Code.evaln_sound found⟩
  · rintro ⟨report, computes, _, exactReport⟩
    have test : Computable₂ fun n clock => decide (n ∈ report clock) :=
      (Mettapedia.Computability.member_computable (computes.comp Computable.snd) Computable.fst).to₂
    have search : Partrec fun n => Nat.rfind fun clock => Part.some (decide (n ∈ report clock)) :=
      Partrec.rfind test.partrec₂
    refine (Partrec.dom_re search).of_eq fun n => Nat.rfind_dom.trans ?_
    simpa using (exactReport n).symm

def nonhalting (n : ℕ) : Prop := ¬ ((Denumerable.ofNat Code n).eval 0).Dom

theorem nonhalting_not_enumerable : ¬ REPred nonhalting := by
  intro enumerable
  have coded : REPred fun code : Code => nonhalting (Encodable.encode code) :=
    Partrec.comp enumerable Computable.encode
  exact ComputablePred.halting_problem_not_re 0
    (coded.of_eq fun code => by rw [nonhalting, Denumerable.ofNat_encode])

/-- Waiting for evidence strictly extends what can be executed. Halting
has effective positive observations, though its literal prefixes cannot
be computed. -/
theorem halting_enumerable_without_complete_prefix :
    REPred (fun n : ℕ => ((Denumerable.ofNat Code n).eval 0).Dom) ∧
      ¬ Computable (completePrefix (fun n => ((Denumerable.ofNat Code n).eval 0).Dom)) := by
  refine ⟨Partrec.comp (ComputablePred.halting_problem_re 0) (Primrec.ofNat Code).to_comp, ?_⟩
  intro computed
  exact nonhalting_not_enumerable (((complete_prefix_computable_iff _).mp computed).not.to_re)

/-- Every stage is finitely compiled, but the colimit has no complete
computable enumeration of its positive probe answers. -/
theorem colimit_without_computable_observations :
    (∀ width, ∃ schemas, RootRewritesOnTheStep.compile (stage nonhalting width) = .ok schemas) ∧
    ¬ REPred (fun n => (OperationalColimits.theory (diagram nonhalting)).MultiStep
      (inject (diagram nonhalting) (n + 1) (namedProbe n false))
      (inject (diagram nonhalting) (n + 1) (namedProbe n true))) :=
  ⟨stage_compiles nonhalting, fun listed => nonhalting_not_enumerable
    (listed.of_eq (colimit_path_iff nonhalting))⟩

/-- No computable bounded query procedure can report exactly the positive
answers of every probe in the nonhalting colimit, even with unlimited retry
budgets. This quantifies over procedures, independently of their compiler. -/
theorem no_exact_positive_runner (accepts : ℕ → ℕ → Bool) (computes : Computable₂ accepts) :
    ¬ ∀ n, (∃ budget, accepts n budget = true) ↔
      (OperationalColimits.theory (diagram nonhalting)).MultiStep
        (inject (diagram nonhalting) (n + 1) (namedProbe n false))
        (inject (diagram nonhalting) (n + 1) (namedProbe n true)) := by
  intro agrees
  have search : Partrec fun n => Nat.rfind fun budget => Part.some (accepts n budget) :=
    Partrec.rfind computes.partrec₂
  apply colimit_without_computable_observations.2
  refine (Partrec.dom_re search).of_eq fun n => Nat.rfind_dom.trans ?_
  simpa using agrees n

end Mettapedia.GSLT.Compilation.FilteredProbeTables
