module

public import Mettapedia.Languages.MeTTa.HE.RawMatchingFinite
public import Mettapedia.Languages.MeTTa.HE.CheckedCastBatch
public import Mettapedia.Languages.MeTTa.HE.CheckedEquationDecision
public import Mettapedia.Algorithms.CoveredProduct

/-! An HE type comparison can have several exact source records. First
consult the raw relation; its finite-model guard is a separate question.
The guard can reject every alternative without enumerating their records
in the finite profile. It cannot certify a raw mismatch. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type (TypeMatchRel)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Eval.Completed (Policy Frame TypeMatchingPolicy TypeCheckRel)
open Spec.Bindings.ScopeObservation.ModelTransport (specTypeBindingSatisfied_iff_heBindingSatisfied_translated
  encodeModelAtom_applyTypeValuation)
open Spec.Match.SolutionTheory (encodeModelAtom encodeModelAtom_injective matchRel_solution_iff mergeRel_solution_iff)
open Spec.Match.Merge (MatchRel MergeRel equalityGroundedSemantic)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open CheckedTypeComparison (Wild policy_match)

abbrev Model (record : Bindings) : Prop := ∃ valuation : String → Atom, TypeBindingSatisfied valuation record

theorem wildcard {expected actual : Atom} (isWild : Wild expected actual) (b : Bindings) :
    TypeMatchRel expected actual b b := by
  rcases isWild with rfl | rfl | rfl | rfl
  · exact .undefinedLeft _ _
  · exact .atomLeft _ _
  · exact .undefinedRight _ _
  · exact .atomRight _ _

theorem raw_iff {before after : Bindings} {expected actual : Atom} (ordinary : ¬ Wild expected actual) :
    TypeMatchRel expected actual before after ↔
      ∃ matched, MatchRel equalityGroundedSemantic expected actual matched ∧ MergeRel equalityGroundedSemantic before matched after := by
  have ⟨a,b,c,d⟩ : expected ≠ Atom.undefinedType ∧ expected ≠ Atom.atomType ∧
      actual ≠ Atom.undefinedType ∧ actual ≠ Atom.atomType := by
    simpa only [Wild, not_or] using ordinary
  exact ⟨TypeMatchRel.structural_of_nonWildcard a b c d,
    fun ⟨_, matching, merged⟩ => .structural a b c d matching merged⟩

def search (before : Bindings) (expected actual : Atom) (depth : Nat) : List Bindings :=
  if Wild expected actual then [before]
  else (RawMatchingSearch.search depth (.atoms expected actual)).flatMap fun matchRecord =>
    RawMatchingSearch.search depth (.merge before matchRecord)

theorem search_sound {before after : Bindings} {expected actual : Atom} {depth : Nat}
    (seen : after ∈ search before expected actual depth) : TypeMatchRel expected actual before after := by
  unfold search at seen
  split at seen
  · have same := List.mem_singleton.mp seen
    subst after
    exact wildcard ‹_› before
  · obtain ⟨matched, found, merged⟩ := List.mem_flatMap.mp seen
    exact (raw_iff ‹_›).mpr ⟨matched, RawMatchingSearch.search_sound found, RawMatchingSearch.search_sound merged⟩

theorem search_eventually {before after : Bindings} {expected actual : Atom}
    (source : TypeMatchRel expected actual before after) :
    ∃ lower, ∀ depth, lower ≤ depth → after ∈ search before expected actual depth := by
  by_cases wild : Wild expected actual
  · exact ⟨0, fun depth _ => by simp [search, wild, source.wildcard_output wild]⟩
  · obtain ⟨matched, checked, merged⟩ := (raw_iff wild).mp source
    obtain ⟨m, ready⟩ := RawMatchingSearch.search_eventually (request := .atoms expected actual) checked
    obtain ⟨n, finished⟩ := RawMatchingSearch.search_eventually (request := .merge before matched) merged
    refine ⟨max m n, fun depth enough => ?_⟩
    simp only [search, ite_eq_right wild, List.mem_flatMap]
    exact ⟨matched, ready depth (Nat.le_trans (Nat.le_max_left ..) enough),
      finished depth (Nat.le_trans (Nat.le_max_right ..) enough)⟩

def exactRawCheck (before : Bindings) (expected actual : Atom) (depth : Nat) :
    Option (Cover (TypeMatchRel expected actual before)) :=
  if wild : Wild expected actual then
    some (Cover.singleton before (wildcard wild before) (fun _ source => source.wildcard_output wild))
  else do
    let matched ← RawMatchingSearch.complete depth (.atoms expected actual)
    let merged ← matched.bindChecked (fun record => RawMatchingSearch.complete depth (.merge before record))
    return merged.transport (fun _ => (raw_iff wild).symm)

/-- Read the projected raw type results. Any member has a source preimage;
the key itself need not be a permitted binding record. -/
def projectedRawCheck (before : Bindings) (expected actual : Atom) (depth : Nat) :
    Option (Cover (fun answer => ∃ raw, TypeMatchRel expected actual before raw ∧ RawBindingKey.key raw = answer)) :=
  if wild : Wild expected actual then
    some ((Cover.singleton before (wildcard wild before) (fun _ source => source.wildcard_output wild)).map RawBindingKey.key)
  else do
    let matched ← RawMatchingKeySearch.check depth (.atoms expected actual)
    let covered ← matched.bindChecked (fun record => RawMatchingKeySearch.check depth (.merge before record))
    return covered.transport fun answer => by
      constructor
      · rintro ⟨canonical, ⟨matched, licensed, exactKey⟩, merged⟩
        have same : RawMatchingKeySearch.address (.merge before canonical) = RawMatchingKeySearch.address (.merge before matched) := by
          simp only [RawMatchingKeySearch.address, ← exactKey, RawBindingKey.key_key]
        obtain ⟨out, legal, keyEq⟩ := (RawMatchingKeySearch.projected_congr same answer).mp merged
        exact ⟨out, (raw_iff wild).mpr ⟨matched, licensed, legal⟩, keyEq⟩
      · rintro ⟨out, permitted, keyEq⟩
        obtain ⟨matched, licensed, merged⟩ := (raw_iff wild).mp permitted
        have same : RawMatchingKeySearch.address (.merge before matched) =
            RawMatchingKeySearch.address (.merge before (RawBindingKey.key matched)) := by
          simp only [RawMatchingKeySearch.address, RawBindingKey.key_key]
        exact ⟨RawBindingKey.key matched, ⟨matched, licensed, rfl⟩,
          (RawMatchingKeySearch.projected_congr same answer).mp ⟨out, merged, keyEq⟩⟩

/-- A closed projected table may certify a missing match. It cannot
provide an exact positive presentation to the ordinary comparison. -/
def rawCheck (before : Bindings) (expected actual : Atom) (depth : Nat) :
    Option (Cover (TypeMatchRel expected actual before)) :=
  (exactRawCheck before expected actual depth).orElse (fun _ => do
    let table ← projectedRawCheck before expected actual depth
    if empty : table.values = [] then
      some ⟨[], fun out => by
        constructor
        · intro impossible; cases impossible
        · intro legal
          have recorded := (table.exact (RawBindingKey.key out)).mpr ⟨out, legal, rfl⟩
          rw [empty] at recorded
          cases recorded⟩
    else none)

theorem projectedRawCheck_eventually (before : Bindings) (expected actual : Atom) :
    ∃ bound, ∀ depth, bound ≤ depth → ∃ cover,
      projectedRawCheck before expected actual depth = some cover := by
  by_cases wild : Wild expected actual
  · refine ⟨0, fun _ _ => ?_⟩
    simp only [projectedRawCheck, dite_eq_left wild]
    exact ⟨_, rfl⟩
  obtain ⟨first, reaches⟩ := RawMatchingKeySearch.check_eventually (.atoms expected actual)
  obtain ⟨initial, _⟩ := reaches first le_rfl
  let Ready (record : Bindings) (threshold : Nat) : Prop :=
    ∀ depth, threshold ≤ depth → ∃ cover, RawMatchingKeySearch.check depth (.merge before record) = some cover
  have keeps (record : Bindings) {n m : Nat} (more : n ≤ m) (ready : Ready record n) : Ready record m :=
    fun depth enough => ready depth (Nat.le_trans more enough)
  obtain ⟨last, finishes⟩ := Mettapedia.Machines.ReadOnlyAlternatives.list_threshold initial.values Ready keeps
  refine ⟨max first last, fun depth enough => ?_⟩
  obtain ⟨matched, arrives⟩ := reaches depth (Nat.le_trans (Nat.le_max_left ..) enough)
  have mergedReady : (matched.bindChecked (fun b => RawMatchingKeySearch.check depth (.merge before b))).isSome = true := by
    apply (matched.bindChecked_ready _).mpr
    intro record licensed
    have bound : ∃ needed, Ready record needed := RawMatchingKeySearch.check_eventually (.merge before record)
    obtain ⟨cover, ready⟩ := finishes record ((initial.exact record).mpr licensed) bound depth
      (Nat.le_trans (Nat.le_max_right ..) enough)
    exact Option.isSome_iff_exists.mpr ⟨cover, ready⟩
  obtain ⟨_, merged⟩ := Option.isSome_iff_exists.mp mergedReady
  simp only [projectedRawCheck, dite_eq_right wild, arrives, bind, Option.bind_some, merged]
  exact ⟨_, rfl⟩

/-- A proved raw mismatch always gets an executable negative certificate.
Nonempty projected covers are never substituted for exact source records. -/
theorem rawCheck_eventually_empty (before : Bindings) (expected actual : Atom)
    (unmatched : ∀ out, ¬TypeMatchRel expected actual before out) :
    ∃ bound, ∀ depth, bound ≤ depth → ∃ cover,
      rawCheck before expected actual depth = some cover ∧ cover.values = [] := by
  obtain ⟨bound, ready⟩ := projectedRawCheck_eventually before expected actual
  refine ⟨bound, fun depth enough => ?_⟩
  cases exactRead : exactRawCheck before expected actual depth with
  | some raw =>
    have empty : raw.values = [] := by
      by_contra hasValue
      obtain ⟨value, seen⟩ := List.exists_mem_of_ne_nil _ hasValue
      exact unmatched value ((raw.exact value).mp seen)
    exact ⟨raw, by simp only [rawCheck, exactRead, Option.orElse], empty⟩
  | none =>
    obtain ⟨projected, checked⟩ := ready depth enough
    have empty : projected.values = [] := by
      by_contra hasValue
      obtain ⟨value, seen⟩ := List.exists_mem_of_ne_nil _ hasValue
      obtain ⟨raw, licensed, _⟩ := (projected.exact value).mp seen
      exact unmatched raw licensed
    simp only [rawCheck, exactRead, Option.orElse, checked, bind, Option.bind_some, dite_eq_left empty]
    exact ⟨_, rfl, rfl⟩

theorem raw_theory {before after : Bindings} {expected actual : Atom} (ordinary : ¬ Wild expected actual)
    (source : TypeMatchRel expected actual before after) (valuation : String → Atom) :
    TypeBindingSatisfied valuation after ↔
      TypeBindingSatisfied valuation before ∧ applyTypeValuation valuation expected = applyTypeValuation valuation actual := by
  obtain ⟨matched, equation, merged⟩ := (raw_iff ordinary).mp source
  rw [specTypeBindingSatisfied_iff_heBindingSatisfied_translated valuation after,
    mergeRel_solution_iff merged, ← specTypeBindingSatisfied_iff_heBindingSatisfied_translated valuation before,
    matchRel_solution_iff equation, ← encodeModelAtom_applyTypeValuation, ← encodeModelAtom_applyTypeValuation]
  exact and_congr_right (fun _ => encodeModelAtom_injective.eq_iff)

structure Comparison (p : TypeMatchingPolicy) (before : Bindings) (expected actual : Atom) where
  permitted : Cover (p.Rel expected actual before)
  modeled : Cover (fun out => p.Rel expected actual before out ∧ Model out)

def absent {A : Type*} {P : A → Prop} (none : ∀ a, ¬ P a) : Cover P :=
  ⟨[], fun a => by simp [none a]⟩

def withModel (p : TypeMatchingPolicy) {before : Bindings} {expected actual : Atom}
    (raw : Cover (TypeMatchRel expected actual before))
    (every : ∀ out, TypeMatchRel expected actual before out → Model out) : Comparison p before expected actual :=
  ⟨raw.transport (fun out => ⟨fun h => policy_match h (every out h) p, TypeMatchingPolicy.Rel.source⟩),
    raw.transport (fun out => ⟨fun h => ⟨policy_match h (every out h) p, every out h⟩, fun h => h.1.source⟩)⟩

theorem no_model {before : Bindings} {expected actual : Atom} (ordinary : ¬ Wild expected actual)
    (refuted : ¬∃ out, Spec.Eval.Steps.UnifyCandidateRel expected actual before out)
    (out : Bindings) (raw : TypeMatchRel expected actual before out) : ¬Model out := by
  obtain ⟨matchRecord, equation, merged⟩ := (raw_iff ordinary).mp raw
  intro model
  obtain ⟨heOut, heMerge⟩ := (Spec.Eval.Steps.HEMergeRel.exists_iff_logical matchRecord before).mpr
    ⟨out, (merged.logicalMerge model).comm⟩
  exact refuted ⟨heOut, matchRecord, equation, heMerge⟩

theorem common_model {before witness : Bindings} {expected actual : Atom} (ordinary : ¬ Wild expected actual)
    (solved : Spec.Eval.Steps.UnifyCandidateRel expected actual before witness)
    (out : Bindings) (raw : TypeMatchRel expected actual before out) : Model out := by
  obtain ⟨valuation, model⟩ := (show Model witness from (Exists.choose_spec solved).2.model)
  have conjunction := (solved.solutions valuation).mp model
  exact ⟨valuation, (raw_theory ordinary raw valuation).mpr ⟨conjunction.2, conjunction.1⟩⟩

def withoutModel {before : Bindings} {expected actual : Atom}
    (no : ∀ out, TypeMatchRel expected actual before out → ¬Model out)
    (receive : Unit → Option (Cover (TypeMatchRel expected actual before))) :
    (p : TypeMatchingPolicy) → Option (Comparison p before expected actual)
  | .raw => (receive ()).map fun raw => ⟨raw, absent fun out legal => no out legal.1 legal.2⟩
  | .finite =>
    let fails : ∀ out, ¬(TypeMatchingPolicy.finite.Rel expected actual before out) := fun out legal => no out legal.1 legal.2
    some ⟨absent fails, absent fun out legal => fails out legal.1⟩

def compare (p : TypeMatchingPolicy) (before : Frame) (expected actual : Atom) (depth allowance : Nat) :
    Option (Comparison p before.bindings expected actual) :=
  if wild : Wild expected actual then
    some (withModel p (Cover.singleton before.bindings (wildcard wild _) (fun _ source => source.wildcard_output wild))
      (fun _ raw => (raw.wildcard_output wild).symm ▸ before.certified.satisfiable))
  else do
    let decided ← CheckedEquationDecision.check expected actual before.bindings allowance
    match decided with
    | .hit _ solved =>
      (rawCheck before.bindings expected actual depth).map (fun raw => withModel p raw (common_model wild solved))
    | .miss refuted =>
      withoutModel (no_model wild refuted) (fun _ => rawCheck before.bindings expected actual depth) p

/-- Absence under either source matching policy eventually becomes a
checked empty comparison. For the raw policy the absence concerns
records, not just finite solutions. -/
theorem compare_eventually_empty (p : TypeMatchingPolicy) (before : Frame) (expected actual : Atom)
    (denied : ∀ out, ¬p.Rel expected actual before.bindings out) :
    ∃ readDepth budget, ∀ depth allowance, readDepth ≤ depth → budget ≤ allowance →
      ∃ compared, compare p before expected actual depth allowance = some compared ∧ compared.permitted.values = [] := by
  classical
  have ordinary : ¬ Wild expected actual := by
    intro wild
    exact denied _ (policy_match (wildcard wild before.bindings) before.certified.satisfiable p)
  obtain ⟨budget, decides⟩ := CheckedEquationDecision.check_eventually expected actual before.bindings
  by_cases noRaw : ∀ out, ¬TypeMatchRel expected actual before.bindings out
  · obtain ⟨lower, ready⟩ := rawCheck_eventually_empty before.bindings expected actual noRaw
    refine ⟨lower, budget, fun depth allowance reads work => ?_⟩
    obtain ⟨raw, checked, empty⟩ := ready depth reads
    obtain ⟨decision, verdict⟩ := decides allowance work
    cases decision with
    | hit _ solved =>
      refine ⟨withModel p raw (common_model ordinary solved), ?_, empty⟩
      simp only [compare, dite_eq_right ordinary, verdict, bind, Option.bind_some, checked, Option.map_some]
    | miss no =>
      cases p with
      | raw =>
        simp only [compare, dite_eq_right ordinary, verdict, bind, Option.bind_some, withoutModel, checked, Option.map_some]
        exact ⟨_, rfl, empty⟩
      | finite =>
        simp only [compare, dite_eq_right ordinary, verdict, bind, Option.bind_some, withoutModel]
        exact ⟨_, rfl, rfl⟩
  · push Not at noRaw
    obtain ⟨out, raw⟩ := noRaw
    cases p with
    | raw => exact (denied out raw).elim
    | finite =>
      refine ⟨0, budget, fun depth allowance _ work => ?_⟩
      obtain ⟨decision, verdict⟩ := decides allowance work
      cases decision with
      | hit _ solved => exact (denied out ⟨raw, common_model ordinary solved out raw⟩).elim
      | miss no =>
        simp only [compare, dite_eq_right ordinary, verdict, bind, Option.bind_some, withoutModel]
        exact ⟨_, rfl, rfl⟩

private abbrev eraseTable (frame : Frame) := Spec.Eval.Entry.Value.eraseEnvironment frame.environment

/-- With an ordinary contradictory comparison, the finite policy reaches
an exact negative result without needing a closed raw search. -/
theorem finite_eventually_empty (before : Frame) (expected actual : Atom) (ordinary : ¬ Wild expected actual)
    (impossible : ¬∃ valuation : String → Atom, TypeBindingSatisfied valuation before.bindings ∧
      applyTypeValuation valuation expected = applyTypeValuation valuation actual) :
    ∃ lower, ∀ depth allowance, lower ≤ allowance → ∃ decided,
      compare .finite before expected actual depth allowance = some decided ∧ decided.permitted.values = [] := by
  obtain ⟨lower, solves⟩ := CheckedEquationDecision.check_eventually expected actual before.bindings
  refine ⟨lower, fun depth allowance enough => ?_⟩
  obtain ⟨reply, verdict⟩ := solves allowance enough
  cases reply with
  | miss _ =>
    simp only [compare, dite_eq_right ordinary, verdict, bind, Option.bind_some, withoutModel]
    exact ⟨_, rfl, rfl⟩
  | hit _ candidate =>
    obtain ⟨valuation, model⟩ := (Exists.choose_spec candidate).2.model
    have entails := (candidate.solutions valuation).mp model
    exact (impossible ⟨valuation, entails.2, entails.1⟩).elim

/-- The requested record is an exact source record from the comparison.
The reached annotated environment is computed, never taken from it. -/
def renew (p : Policy) (before : Frame) (expected actual : Atom) (allowance : Nat) (out : Bindings)
    (accepted : p.matching.Rel expected actual before.bindings out) (model : Model out) :
    Option { after : Frame // after.bindings = out ∧ Frame.TypeRenewRel p expected actual before after } :=
  if same : out = before.bindings then some ⟨before, same.symm, .unchanged (same ▸ accepted)⟩
  else
    match found : CheckedAnnotatedUnification.solve p.rebuilding allowance before.environment
        (Spec.Eval.Entry.Value.ofAtom expected) (Spec.Eval.Entry.Value.ofAtom actual) with
    | none => none
    | some table =>
      let got := CheckedAnnotatedUnification.solve_sound p.rebuilding allowance found
      let reached : Frame := ⟨out, table, got.certifies_constraint before.certified (CheckedCastBatch.modelled_candidate accepted.source same model)⟩
      some ⟨reached, rfl, .unified accepted got⟩

theorem renew_eventually (p : Policy) (before : Frame) (expected actual : Atom) (out : Bindings)
    (accepted : p.matching.Rel expected actual before.bindings out) (model : Model out) :
    ∃ lower, ∀ allowance, lower ≤ allowance → ∃ after, renew p before expected actual allowance out accepted model = some after := by
  by_cases same : out = before.bindings
  · refine ⟨0, fun _ _ => ?_⟩
    simp only [renew, dite_eq_left same]
    exact ⟨_, rfl⟩
  · obtain ⟨_, done, _⟩ := Spec.Eval.Entry.Value.UnifyRel.of_source_constraint (policy := p.rebuilding)
      before.certified (CheckedCastBatch.modelled_candidate accepted.source same model)
    obtain ⟨lower, ready⟩ := CheckedAnnotatedUnification.solve_eventually p.rebuilding done
    refine ⟨lower, fun allowance enough => ?_⟩
    simp only [renew, dite_eq_right same]
    split
    · rename_i exhausted
      cases exhausted.symm.trans (ready allowance enough)
    · exact ⟨_, rfl⟩

theorem renew_unique {p : Policy} {before first second : Frame} {expected actual : Atom}
    (earlier : Frame.TypeRenewRel p expected actual before first) (later : Frame.TypeRenewRel p expected actual before second)
    (same : first.bindings = second.bindings) : first = second := by
  cases earlier with
  | unchanged _ =>
    cases later with
    | unchanged _ => rfl
    | unified _ read =>
      have cert : Spec.Type.Presentation.BindingTheory.ReadoutCertificate before.bindings (eraseTable second) :=
        same.symm ▸ second.certified
      exact CheckedCastBatch.frame_ext same
        (CheckedAnnotatedUnification.unchanged_of_same_theory read before.certified cert).symm
  | unified _ firstRead =>
    cases later with
    | unchanged _ =>
      have cert : Spec.Type.Presentation.BindingTheory.ReadoutCertificate before.bindings (eraseTable first) :=
        same ▸ first.certified
      exact CheckedCastBatch.frame_ext same
        (CheckedAnnotatedUnification.unchanged_of_same_theory firstRead before.certified cert)
    | unified _ other =>
      exact CheckedCastBatch.frame_ext same (CheckedAnnotatedUnification.environment_unique firstRead other)

theorem renewal_allowed {p : Policy} {before after : Frame} {expected actual : Atom}
    (renewed : Frame.TypeRenewRel p expected actual before after) : p.matching.Rel expected actual before.bindings after.bindings :=
  policy_match renewed.source after.certified.satisfiable p.matching

def renewedChoices (p : Policy) (before : Frame) (expected actual : Atom) (allowance : Nat)
    (available : Comparison p.matching before.bindings expected actual) :
    Option (Cover (Frame.TypeRenewRel p expected actual before)) := do
  let complete ← available.modeled.bindKnown (Q := fun record (frame : Frame) =>
    frame.bindings = record ∧ Frame.TypeRenewRel p expected actual before frame) fun record legal => do
    let frame ← renew p before expected actual allowance record legal.1 legal.2
    return Cover.singleton frame.val frame.property (fun _ confirmed =>
      renew_unique confirmed.2 frame.property.2 (confirmed.1.trans frame.property.1.symm))
  return complete.transport fun after => ⟨fun ⟨_, _, _, hit⟩ => hit,
    fun hit => ⟨after.bindings, ⟨renewal_allowed hit, after.certified.satisfiable⟩, rfl, hit⟩⟩

/-- A certified empty comparison rejects the type. A raw match without a
finite frame is not a mismatch, even when it yields no accepted frame. -/
def check (p : Policy) (before : Frame) (expected actual : Atom) (depth allowance : Nat) :
    Option (Cover (TypeCheckRel p expected before actual)) := do
  let compared ← compare p.matching before expected actual depth allowance
  if empty : compared.permitted.values = [] then
    let no : ∀ out, ¬p.matching.Rel expected actual before.bindings out := fun out source => by
      have found := (compared.permitted.exact out).mpr source
      rw [empty] at found
      cases found
    return Cover.singleton (.inl actual) (.rejected no) (fun _ checked => by
      cases checked with
      | rejected _ => rfl
      | accepted legal => exact (no _ (renewal_allowed legal)).elim)
  else
    let frames ← renewedChoices p before expected actual allowance compared
    return (frames.map (Sum.inr (α := Atom))).transport (fun _ => by
      constructor
      · rintro ⟨_, legal, rfl⟩
        exact .accepted legal
      · intro checked
        cases checked with
        | accepted legal => exact ⟨_, legal, rfl⟩
        | rejected blocked =>
          obtain ⟨raw, present⟩ := List.exists_mem_of_ne_nil _ empty
          exact (blocked raw ((compared.permitted.exact _).mp present)).elim)

def inferred (p : Policy) (before : Frame) (expected : Atom) (actuals : List Atom) (depth allowance : Nat) :
    Option (Cover (List.Forall₂ (TypeCheckRel p expected before) actuals)) :=
  Cover.pairChoices (fun actual => check p before expected actual depth allowance) actuals

def returned (p : Policy) (expected actual : Atom) (frames : List Frame) (depth allowance : Nat) :
    Option (Cover (List.Forall₂ (fun before => TypeCheckRel p expected before actual) frames)) :=
  Cover.pairChoices (fun before => check p before expected actual depth allowance) frames

/-- Validate a requested raw outcome without exhausting the other outcomes.
Zero depth cannot justify a structural record, and a model alone is not a
raw match. This check produces a positive frame, never a rejection. -/
def select (p : Policy) (before : Frame) (expected actual : Atom) (depth allowance : Nat) (record : Bindings) :
    Option { after : Frame // after.bindings = record ∧ Frame.TypeRenewRel p expected actual before after } :=
  if found : record ∈ search before.bindings expected actual depth then
    let matched := search_sound found
    if wild : Wild expected actual then
      let model : Model record := (matched.wildcard_output wild).symm ▸ before.certified.satisfiable
      renew p before expected actual allowance record (policy_match matched model p.matching) model
    else do
      let decision ← CheckedEquationDecision.check expected actual before.bindings allowance
      match decision with
      | .miss _ => none
      | .hit _ solved =>
        let model := common_model wild solved record matched
        renew p before expected actual allowance record (policy_match matched model p.matching) model
  else none

theorem select_eventually (p : Policy) (before after : Frame) (expected actual : Atom)
    (source : Frame.TypeRenewRel p expected actual before after) :
    ∃ readDepth budget, ∀ depth allowance, readDepth ≤ depth → budget ≤ allowance →
      ∃ chosen, select p before expected actual depth allowance after.bindings = some chosen ∧ chosen.val = after := by
  obtain ⟨d, found⟩ := search_eventually source.source
  have model := after.certified.satisfiable
  obtain ⟨work, finishes⟩ := renew_eventually p before expected actual after.bindings (renewal_allowed source) model
  obtain ⟨analysisBudget, decides⟩ := CheckedEquationDecision.check_eventually expected actual before.bindings
  refine ⟨d, max analysisBudget work, fun depth allowance depthOK budgetOK => ?_⟩
  have ready := found depth depthOK
  obtain ⟨chosen, done⟩ := finishes allowance (Nat.le_trans (Nat.le_max_right ..) budgetOK)
  have exactFrame := renew_unique chosen.property.2 source chosen.property.1
  refine ⟨chosen, ?_, exactFrame⟩
  by_cases wild : Wild expected actual
  · simpa only [select, dite_eq_left ready, dite_eq_left wild] using done
  · obtain ⟨decision, decided⟩ := decides allowance (Nat.le_trans (Nat.le_max_left ..) budgetOK)
    cases decision with
    | miss impossible => exact (no_model wild impossible _ source.source model).elim
    | hit _ _ => simpa only [select, dite_eq_left ready, dite_eq_right wild, decided, bind, Option.bind_some] using done

end Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices
