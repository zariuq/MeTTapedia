module

public import Mettapedia.Languages.MeTTa.HE.CheckedInvocationSelection
public import Mettapedia.Languages.MeTTa.HE.ScopedTypeCatalogue
public import Mettapedia.Languages.MeTTa.HE.ArgumentSelectionRenaming

/-!
# A finite name bound for the complete typed invocation

The source chooses a new ordered family at each query. Record the names of
every family in a derivation, including families used by abandoned signatures.
The width of each inferred batch, not just the number of operands, bounds
the number of queries at the next argument.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.ScopedInvocationSupport

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.Presentation.TypeSubst (typeVarsList)
open Spec.Type.Presentation.Exact (ArgumentAlphaVariantsRel)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Type.Presentation.ScopeObservation (typeVarsList_renameTypeVars)
open ScopedTypeCatalogue (Within within_append variants_name_count)
open CheckedInvocationSelection (Profile)
open EquationOrbitRows (spares spares_length spares_nodup_avoids)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes named_in_alphabet privateNames)

def restricted (alphabet : List String) (lookup : TypeLookupRel) : TypeLookupRel :=
  fun bindings subject expected actuals =>
    lookup bindings subject expected actuals ∧ Within alphabet (typeVarsList actuals)

def boundedLookup (alphabet : List String) : CastLookup :=
  fun scope space => restricted alphabet (scopedLookup scope space)

/-- An upper bound on the total variable occurrences in the recorded reads,
and a witness that the very same derivation works with those reads retained. -/
def Support (budget : Nat) (holds : List String → Prop) : Prop :=
  ∃ names : List String, names.length ≤ budget ∧
    ∀ alphabet, Within alphabet names → holds alphabet

namespace Support

theorem pure {budget : Nat} {holds : List String → Prop} (run : ∀ names, holds names) :
    Support budget holds :=
  ⟨[], Nat.zero_le _, fun _ _ => run _⟩

theorem enlarge {cost budget : Nat} {holds : List String → Prop}
    (covered : Support cost holds) (enough : cost ≤ budget) : Support budget holds := by
  obtain ⟨names, bound, recorded⟩ := covered
  exact ⟨names, bound.trans enough, recorded⟩

theorem map {cost : Nat} {first second : List String → Prop} (source : Support cost first)
    (result : ∀ names, first names → second names) : Support cost second := by
  obtain ⟨names, bound, recorded⟩ := source
  exact ⟨names, bound, fun input whole => result input (recorded input whole)⟩

theorem append {m n : Nat} {first second outcome : List String → Prop}
    (head : Support m first) (tail : Support n second)
    (combine : ∀ names, first names → second names → outcome names) : Support (m + n) outcome := by
  obtain ⟨left, enoughLeft, runsLeft⟩ := head
  obtain ⟨right, enoughRight, runsRight⟩ := tail
  refine ⟨left ++ right, by simpa only [List.length_append] using Nat.add_le_add enoughLeft enoughRight, ?_⟩
  intro alphabet present
  obtain ⟨keepsLeft, keepsRight⟩ := within_append.mp present
  exact combine alphabet (runsLeft _ keepsLeft) (runsRight _ keepsRight)

end Support

def width (space : Space) (subject : Atom) : Nat := (getAtomTypes space subject).length
def readNames (space : Space) (subject : Atom) : Nat := (typeVarsList (getAtomTypes space subject)).length

theorem width_positive (space : Space) (subject : Atom) : 0 < width space subject := by
  by_contra! zero
  have empty : getAtomTypes space subject = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
  have present := (CheckedCastBatch.literal_query space subject).occurrences
  rw [empty] at present
  exact present.nonempty rfl

private theorem variants_width {avoid : List String} {raw actuals : List Atom}
    (variants : ArgumentAlphaVariantsRel avoid raw actuals) : actuals.length = raw.length := by
  induction variants with
  | nil => rfl
  | cons _ _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

theorem read_width {scope : List String} {space : Space} {bindings : Bindings}
    {subject expected : Atom} {actuals : List Atom}
    (asked : scopedLookup scope space bindings subject expected actuals) :
    actuals.length = width space subject := by
  obtain ⟨original, stored, variants⟩ := asked
  exact (variants_width variants).trans (congrArg List.length (stored.unique (CheckedCastBatch.literal_query ..)))

theorem read_support {scope : List String} {space : Space} {bindings : Bindings}
    {subject expected : Atom} {actuals : List Atom}
    (asked : scopedLookup scope space bindings subject expected actuals) :
    Support (readNames space subject)
      (fun alphabet => boundedLookup alphabet scope space bindings subject expected actuals) := by
  obtain ⟨original, stored, variants⟩ := asked
  refine ⟨typeVarsList actuals, ?_, fun _ inside => ⟨⟨_, stored, variants⟩, inside⟩⟩
  exact ((variants_name_count variants).trans (congrArg (fun xs => (typeVarsList xs).length)
    (stored.unique (CheckedCastBatch.literal_query ..)))).le

private theorem kept_le (checks : List (Sum Atom Frame)) : (checkedFrames checks).length ≤ checks.length := by
  unfold checkedFrames
  exact List.length_filterMap_le _ _

theorem inferred_support {scope : List String} {space : Space} {p : Policy}
    {expression subject formal : Atom} {position : Nat} {incoming outputs : List Frame} {errors : List Atom}
    (source : ArgumentChecksRel space (scopedLookup scope space) p expression subject formal position
      incoming outputs errors) :
    outputs.length ≤ incoming.length * width space subject ∧
    Support (incoming.length * readNames space subject) (fun alphabet =>
      ArgumentChecksRel space (boundedLookup alphabet scope space) p expression subject formal position
        incoming outputs errors) := by
  induction source with
  | nil => exact ⟨Nat.zero_le _, Support.pure (fun _ => .nil)⟩
  | @cons before rest actuals checks outputs errors read checked _ ih =>
    have exactSize := checked.length_eq
    have kept := kept_le checks
    rw [← exactSize, read_width read] at kept
    constructor
    · simpa only [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add kept ih.1
    · have result := Support.append (read_support read) ih.2 (fun _ first later => ArgumentChecksRel.cons first checked later)
      simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm] using result

theorem operand_support (profile : Profile)
    {scope : List String} {space : Space} {p : Policy} {expression subject formal : Atom}
    {position : Nat} {before : Frame} {outputs : List Frame} {errors : List Atom}
    (source : profile.admission space (scopedLookup scope space) p expression subject formal position
      before outputs errors) :
    outputs.length ≤ width space subject ∧
    Support (readNames space subject) (fun alphabet =>
      profile.admission space (boundedLookup alphabet scope space) p expression subject formal position
        before outputs errors) := by
  cases profile with
  | historical =>
    have checked : ArgumentChecksRel space (scopedLookup scope space) p expression subject formal position
        [before] outputs errors := source
    simpa only [Profile.admission, queriedArgument, List.length_singleton, Nat.one_mul] using inferred_support checked
  | kind =>
    change KindArgumentAdmissionRel space (scopedLookup scope space) p expression subject formal position
      before outputs errors at source
    cases source with
    | kind kind cut =>
      exact ⟨width_positive space subject, Support.pure (fun _ => .kind kind cut)⟩
    | inferred noCut inferred =>
      obtain ⟨bound, all⟩ := inferred_support inferred
      refine ⟨by simpa only [List.length_singleton, Nat.one_mul] using bound, ?_⟩
      have actual := all.map (fun _ check => KindArgumentAdmissionRel.inferred noCut check)
      simpa only [Profile.admission, List.length_singleton, Nat.one_mul] using actual

theorem frames_support (profile : Profile) {scope : List String} {space : Space} {p : Policy}
    {expression subject formal : Atom} {position : Nat} {incoming outputs : List Frame} {errors : List Atom}
    (source : AdmissionFramesRel profile.admission space (scopedLookup scope space) p expression subject formal
      position incoming outputs errors) :
    outputs.length ≤ incoming.length * width space subject ∧
    Support (incoming.length * readNames space subject) (fun alphabet =>
      AdmissionFramesRel profile.admission space (boundedLookup alphabet scope space) p expression subject formal
        position incoming outputs errors) := by
  induction source with
  | nil => exact ⟨Nat.zero_le _, Support.pure (fun _ => .nil)⟩
  | cons first _ ih =>
    obtain ⟨bound, captured⟩ := operand_support profile first
    constructor
    · simpa only [List.length_cons, List.length_append, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add bound ih.1
    · have result := Support.append captured ih.2 (fun _ => AdmissionFramesRel.cons)
      simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm] using result

/-- Count queries through all incoming frame occurrences at each operand.
The bound includes structurally held operands, which may use no read at all. -/
def argumentBudget (space : Space) : List Atom → Nat → Nat
  | [], _ => 0
  | subject :: others, incoming =>
    incoming * readNames space subject + argumentBudget space others (incoming * width space subject)

theorem argumentBudget_mono (space : Space) (operands : List Atom) {first second : Nat}
    (included : first ≤ second) : argumentBudget space operands first ≤ argumentBudget space operands second := by
  induction operands generalizing first second with
  | nil => rfl
  | cons subject rest ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_right _ included)
      (ih (Nat.mul_le_mul_right _ included))

theorem arguments_support (profile : Profile) {scope : List String} {space : Space} {p : Policy}
    {expression : Atom} {position : Nat} {subjects formals : List Atom}
    {incoming outputs : List Frame} {errors : List Atom}
    (source : AdmissionArgumentsRel profile.admission space (scopedLookup scope space) p expression position
      subjects formals incoming outputs errors) :
    Support (argumentBudget space subjects incoming.length) (fun alphabet =>
      AdmissionArgumentsRel profile.admission space (boundedLookup alphabet scope space) p expression position
        subjects formals incoming outputs errors) := by
  induction source with
  | nil => exact Support.pure (fun _ => .nil)
  | cons first _ ih =>
    obtain ⟨bound, captured⟩ := frames_support profile first
    exact Support.append captured (ih.enlarge (argumentBudget_mono _ _ bound)) (fun _ => AdmissionArgumentsRel.cons)

theorem application_support (profile : Profile) {scope : List String} {space : Space} {p : Policy}
    {operator expected : Atom} {operands : List Atom} {signature : SelectedTypePolicy}
    {before : Frame} {outputs : List Frame} {errors : List Atom}
    (source : AdmissionApplicationRel profile.admission space (scopedLookup scope space) p
      (.expression (operator :: operands)) expected signature before outputs errors) :
    Support (argumentBudget space operands 1) (fun alphabet =>
      AdmissionApplicationRel profile.admission space (boundedLookup alphabet scope space) p
        (.expression (operator :: operands)) expected signature before outputs errors) := by
  cases source with
  | wrongArity shaped different => exact Support.pure (fun _ => .wrongArity shaped different)
  | checked shaped checked returned =>
    have same := (List.cons.inj (Atom.expression.inj shaped)).2
    cases same
    exact (arguments_support profile checked).map (fun _ done => .checked shaped done returned)

theorem scan_support (profile : Profile) {scope : List String} {space : Space} {p : Policy}
    {operator expected : Atom} {operands candidates : List Atom} {before : Frame} {result : InvocationSelection}
    (source : AdmissionScanRel profile.admission space (scopedLookup scope space) p
      (.expression (operator :: operands)) expected before candidates result) :
    Support (candidates.length * argumentBudget space operands 1) (fun alphabet =>
      AdmissionScanRel profile.admission space (boundedLookup alphabet scope space) p
        (.expression (operator :: operands)) expected before candidates result) := by
  induction source with
  | nil => exact Support.pure (fun _ => .nil)
  | @nonFunction candidate candidates result absent _ ih =>
    exact (ih.map (fun _ => AdmissionScanRel.nonFunction absent)).enlarge
      (by simp only [List.length_cons, Nat.succ_mul]; exact Nat.le_add_right ..)
  | @selected signature candidates frames errors application nonempty =>
    exact ((application_support profile application).map (fun _ found => AdmissionScanRel.selected found nonempty)).enlarge
      (by simp only [List.length_cons, Nat.succ_mul]; exact Nat.le_add_left ..)
  | rejected application _ ih =>
    have results := Support.append (application_support profile application) ih
      (fun _ => AdmissionScanRel.rejected)
    simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm] using results

def invocationBudget (space : Space) (operator : Atom) (operands : List Atom) : Nat :=
  readNames space operator + width space operator * argumentBudget space operands 1

/-- Every complete source selection has a witness bounded before execution.
This uses the exact number and size of stored type occurrences, not any
restriction on which names an individual read is free to choose. -/
theorem invocation_support (profile : Profile) (space : Space) (p : Policy) (live : List Atom)
    (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom) (before : Frame)
    {result : InvocationSelection}
    (source : profile.service.selection space scopedLookup p live scope
      (.expression (operator :: operands)) operator expected before result) :
    Support (invocationBudget space operator operands) (fun alphabet =>
      profile.service.selection space (boundedLookup alphabet) p live scope
        (.expression (operator :: operands)) operator expected before result) := by
  obtain ⟨types, read, scan⟩ := (profile.selection_iff space scopedLookup p live scope _ operator expected before _).mp source
  have scanned := scan_support profile scan
  rw [read_width read] at scanned
  exact Support.append (read_support read) scanned (fun alphabet operatorRead reached =>
    (profile.selection_iff space (boundedLookup alphabet) p live scope _ operator expected before _).mpr
      ⟨types, operatorRead, reached⟩)

theorem rename_boundedLookup (names : Equiv.Perm String) (alphabet : List String) :
    renameCastLookup names (boundedLookup alphabet) = boundedLookup (alphabet.map names) := by
  funext scope space bindings subject expected actuals
  apply propext
  change (renameCastLookup names scopedLookup scope space bindings subject expected actuals ∧
      Within alphabet (typeVarsList (actuals.map (renameTypeVars names.symm)))) ↔
    (scopedLookup scope space bindings subject expected actuals ∧
      Within (alphabet.map names) (typeVarsList actuals))
  rw [renameCastLookup_scopedLookup, typeVarsList_renameTypeVars]
  apply and_congr_right fun _ => ?_
  constructor
  · intro atSource name member
    have kept := atSource (names.symm name) (List.mem_map_of_mem member)
    exact List.mem_map.mpr ⟨names.symm name, kept, names.apply_symm_apply name⟩
  · intro atTarget name member
    obtain ⟨original, used, rfl⟩ := List.mem_map.mp member
    obtain ⟨source, selected, equals⟩ := List.mem_map.mp (atTarget original used)
    exact (congrArg names.symm equals).symm ▸ (show names.symm (names source) ∈ alphabet by simpa using selected)

def alphabet (fixed : List String) (space : Space) (operator : Atom) (operands : List Atom) : List String :=
  fixed ++ spares fixed (invocationBudget space operator operands)

theorem profile_transport (profile : Profile) (names : Equiv.Perm String) :
    RecursiveMachine.Contextual.SelectionTransport names profile.service profile.service := by
  cases profile with
  | historical => exact RecursiveMachine.Contextual.historical_selection_transport names
  | kind => exact kind_selection_transport names

/-- One permutation moves the actual choices of a complete invocation into
the finite alphabet. The choices are moved together: equal private names
in different queries stay equal. The caller decides which names must be
fixed, independently of any query's local avoidance set. -/
theorem invocation_represents (fixed : List String) (profile : Profile) (space : Space) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom) (before : Frame)
    {result : InvocationSelection}
    (source : profile.service.selection space scopedLookup p live scope
      (.expression (operator :: operands)) operator expected before result) :
    ∃ names : Equiv.Perm String, Fixes fixed names ∧
      profile.service.selection (Renaming.space names space) (boundedLookup (alphabet fixed space operator operands)) p
        (live.map (renameTypeVars names)) (scope.map names) (renameTypeVars names (.expression (operator :: operands)))
        (renameTypeVars names operator) (renameTypeVars names expected) (before.rename names) (result.rename names) := by
  obtain ⟨used, withinBudget, record⟩ :=
    invocation_support profile space p live scope operator operands expected before source
  let reserve := spares fixed (invocationBudget space operator operands)
  have enough : (privateNames fixed used).length ≤ reserve.length := by
    rw [spares_length]
    exact ((List.dedup_sublist _).trans List.filter_sublist).length_le.trans withinBudget
  obtain ⟨names, keeps, covered⟩ := named_in_alphabet fixed reserve used (spares_nodup_avoids ..).1
    (spares_nodup_avoids ..).2 enough
  have original := record ((alphabet fixed space operator operands).map names.symm) (fun name inUse =>
    List.mem_map.mpr ⟨names name, covered _ (List.mem_map_of_mem inUse), names.symm_apply_apply name⟩)
  have collapse : ((alphabet fixed space operator operands).map names.symm).map names =
      alphabet fixed space operator operands := by
    rw [List.map_map, show names ∘ names.symm = id from funext names.apply_symm_apply, List.map_id]
  refine ⟨names, keeps, ?_⟩
  simpa only [rename_boundedLookup, collapse] using
    profile_transport profile names original

section ForgetBound

variable {alphabet scope : List String} {space : Space} {p : Policy}

private theorem forget_checks {expression subject formal : Atom} {position : Nat}
    {before after : List Frame} {errors : List Atom}
    (run : ArgumentChecksRel space (boundedLookup alphabet scope space) p expression subject formal position
      before after errors) :
    ArgumentChecksRel space (scopedLookup scope space) p expression subject formal position before after errors := by
  induction run with
  | nil => exact .nil
  | cons read checked _ ih => exact .cons read.1 checked ih

private theorem forget_operand (profile : Profile) {expression subject formal : Atom} {position : Nat}
    {before : Frame} {frames : List Frame} {errors : List Atom}
    (run : profile.admission space (boundedLookup alphabet scope space) p expression subject formal position before frames errors) :
    profile.admission space (scopedLookup scope space) p expression subject formal position before frames errors := by
  cases profile with
  | historical =>
    exact forget_checks (show ArgumentChecksRel space (boundedLookup alphabet scope space) p expression subject formal
      position [before] frames errors from run)
  | kind =>
    change KindArgumentAdmissionRel space (boundedLookup alphabet scope space) p expression subject formal
      position before frames errors at run
    cases run with
    | kind derived holds => exact .kind derived holds
    | inferred absent checked => exact .inferred absent (forget_checks checked)

private theorem forget_frames (profile : Profile) {expression subject formal : Atom} {position : Nat}
    {before after : List Frame} {errors : List Atom}
    (run : AdmissionFramesRel profile.admission space (boundedLookup alphabet scope space) p expression subject formal
      position before after errors) :
    AdmissionFramesRel profile.admission space (scopedLookup scope space) p expression subject formal
      position before after errors := by
  induction run with
  | nil => exact .nil
  | cons first _ ih => exact .cons (forget_operand profile first) ih

private theorem forget_operands (profile : Profile) {expression : Atom} {position : Nat} {subjects formals : List Atom}
    {before after : List Frame} {errors : List Atom}
    (run : AdmissionArgumentsRel profile.admission space (boundedLookup alphabet scope space) p expression position
      subjects formals before after errors) :
    AdmissionArgumentsRel profile.admission space (scopedLookup scope space) p expression position
      subjects formals before after errors := by
  induction run with
  | nil => exact .nil
  | cons first _ ih => exact .cons (forget_frames profile first) ih

private theorem forget_application (profile : Profile) {expression expected : Atom} {before : Frame}
    {signature : SelectedTypePolicy} {frames : List Frame} {errors : List Atom}
    (run : AdmissionApplicationRel profile.admission space (boundedLookup alphabet scope space) p expression expected
      signature before frames errors) :
    AdmissionApplicationRel profile.admission space (scopedLookup scope space) p expression expected
      signature before frames errors := by
  cases run with
  | wrongArity shape first => exact .wrongArity shape first
  | checked shape passed returns => exact .checked shape (forget_operands profile passed) returns

private theorem forget_scan (profile : Profile) {expression expected : Atom} {before : Frame}
    {types : List Atom} {result : InvocationSelection}
    (run : AdmissionScanRel profile.admission space (boundedLookup alphabet scope space) p expression expected
      before types result) :
    AdmissionScanRel profile.admission space (scopedLookup scope space) p expression expected before types result := by
  induction run with
  | nil => exact .nil
  | nonFunction absent _ ih => exact .nonFunction absent ih
  | selected called nonempty => exact .selected (forget_application profile called) nonempty
  | rejected called _ ih => exact .rejected (forget_application profile called) ih

theorem forget_bound (profile : Profile) {live : List Atom} {expression operator expected : Atom}
    {before : Frame} {result : InvocationSelection}
    (run : profile.service.selection space (boundedLookup alphabet) p live scope
      expression operator expected before result) :
    profile.service.selection space scopedLookup p live scope expression operator expected before result := by
  obtain ⟨types, read, scanned⟩ :=
    (profile.selection_iff space (boundedLookup alphabet) p live scope expression operator expected before result).mp run
  exact (profile.selection_iff space scopedLookup p live scope expression operator expected before result).mpr
    ⟨types, read.1, forget_scan profile scanned⟩

end ForgetBound

end Mettapedia.Languages.MeTTa.HE.ScopedInvocationSupport
