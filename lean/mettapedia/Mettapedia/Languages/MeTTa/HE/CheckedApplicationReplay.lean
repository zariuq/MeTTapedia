module

public import Mettapedia.Languages.MeTTa.HE.CheckedInvocationSelection
public import Mettapedia.Languages.MeTTa.HE.CheckedTypeReplay

/-! A finite application recipe selects all the actual reads and exact
type records of one source application. The surrounding scan need not
compute a complete list of the other applications of the same arrow. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.CheckedApplicationReplay

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type Spec.Eval Spec.Eval.Completed
open CheckedInvocationSelection (Profile Lookup Batch argumentErrors returnErrors read_own_signature nonArrow rejectedArrow)
open FirstSuccessRecursiveStrategy (readPolicy readPolicy_none_iff readPolicy_sound)

inductive OperandChoice where
  | held
  | inferred (family : Nat) (records : List (Option Bindings))

inductive Choice where
  | wrongArity
  | checked (operands : List (List OperandChoice)) (returns : List (Option Bindings))

variable {rel : TypeLookupRel} (reader : Lookup rel) (p : Policy) (depth allowance : Nat)

def inferred (space : Space) (expression subject formal : Atom) (position : Nat)
    (before : Frame) (family : Nat) (records : List (Option Bindings)) :
    Option { batch : Batch // queriedArgument space rel p expression subject formal position before batch.1 batch.2 } := do
  let families := reader.query before.bindings subject formal
  match found : families.values[family]? with
  | none => none
  | some inferred =>
    let checks ← CheckedTypeReplay.inferred p before formal inferred depth allowance records
    let query := (families.exact inferred).mp (List.mem_iff_getElem?.mpr ⟨family, found⟩)
    return ⟨(checkedFrames checks.val, argumentErrors expression formal position checks.val), by
      simpa only [queriedArgument, argumentErrors, List.append_nil] using
        (ArgumentChecksRel.cons (space := space) (expression := expression) (position := position)
          query checks.property ArgumentChecksRel.nil)⟩

private theorem inferred_eventually (space : Space) (expression subject formal : Atom) (position : Nat)
    (before : Frame) {frames : List Frame} {errors : List Atom}
    (source : queriedArgument space rel p expression subject formal position before frames errors) :
    ∃ family records d b, ∀ depth allowance, d ≤ depth → b ≤ allowance →
      ∃ done, inferred reader p depth allowance space expression subject formal position before family records =
        some done ∧ done.val = (frames, errors) := by
  change ArgumentChecksRel space rel p expression subject formal position [before] frames errors at source
  cases source with
  | @cons _ _ actuals checks _ _ queried checked tail =>
    cases tail
    obtain ⟨family, found⟩ := List.mem_iff_getElem?.mp (((reader.query before.bindings subject formal).exact actuals).mpr queried)
    obtain ⟨records, d, b, ready⟩ := CheckedTypeReplay.inferred_eventually checked
    refine ⟨family, records, d, b, fun depth allowance reads work => ?_⟩
    obtain ⟨seen, computed, same⟩ := ready depth allowance reads work
    simp only [inferred]
    split
    · rename_i missing
      rw [found] at missing
      cases missing
    · rename_i picked established
      rw [found] at established
      cases Option.some.inj established
      simp only [computed, bind, Option.bind_some]
      refine ⟨_, rfl, ?_⟩
      simp only [List.append_nil]
      exact congrArg (fun result => (checkedFrames result, argumentErrors expression formal position result)) same

def operand (profile : Profile) (space : Space) (expression subject formal : Atom) (position : Nat)
    (before : Frame) (choice : OperandChoice) :
    Option { batch : Batch // profile.admission space rel p expression subject formal position before batch.1 batch.2 } :=
  match profile, choice with
  | .historical, .held => none
  | .historical, .inferred family records => inferred reader p depth allowance space expression subject formal position before family records
  | .kind, choice =>
    let law := KindArgumentCode.admission_iff space rel p expression subject formal position before
    if held : KindArgumentCode.hold subject formal = true then
      match choice with
      | .held => some ⟨([before], []), (law _ _).mpr (by simp [held])⟩
      | .inferred _ _ => none
    else
      match choice with
      | .held => none
      | .inferred family records =>
        (inferred reader p depth allowance space expression subject formal position before family records).map fun result =>
          ⟨result.val, (law _ _).mpr (by
            simpa only [held, Bool.false_eq_true, if_false, queriedArgument] using result.property)⟩

theorem operand_eventually (profile : Profile) (space : Space) (expression subject formal : Atom) (position : Nat)
    (before : Frame) {frames : List Frame} {errors : List Atom}
    (source : profile.admission space rel p expression subject formal position before frames errors) :
    ∃ choice d b, ∀ depth allowance, d ≤ depth → b ≤ allowance →
      ∃ done, operand reader p depth allowance profile space expression subject formal position before choice =
        some done ∧ done.val = (frames, errors) := by
  cases profile with
  | historical =>
    obtain ⟨family, records, d, b, ready⟩ := inferred_eventually reader p space expression subject formal position before source
    exact ⟨.inferred family records, d, b, ready⟩
  | kind =>
    have permitted := (KindArgumentCode.admission_iff space rel p expression subject formal position before frames errors).mp source
    by_cases holds : KindArgumentCode.hold subject formal = true
    · have same : frames = [before] ∧ errors = [] := by simpa only [holds, if_true] using permitted
      refine ⟨.held, 0, 0, fun _ _ _ _ => ?_⟩
      simp only [operand, dif_pos holds]
      exact ⟨_, rfl, Prod.ext same.1.symm same.2.symm⟩
    · have compared : queriedArgument space rel p expression subject formal position before frames errors := by
        simpa only [holds, Bool.false_eq_true, if_false, queriedArgument] using permitted
      obtain ⟨family, records, d, b, ready⟩ := inferred_eventually reader p space expression subject formal position before compared
      refine ⟨.inferred family records, d, b, fun depth allowance reads work => ?_⟩
      obtain ⟨_, checked, exactBatch⟩ := ready depth allowance reads work
      simp only [operand, dif_neg holds, checked, Option.map_some]
      exact ⟨_, rfl, exactBatch⟩

def frames (profile : Profile) (space : Space) (expression subject formal : Atom) (position : Nat) :
    (incoming : List Frame) → (choices : List OperandChoice) →
    Option { batch : Batch // AdmissionFramesRel profile.admission space rel p expression subject formal position
      incoming batch.1 batch.2 }
  | [], [] => some ⟨([], []), .nil⟩
  | first :: rest, choice :: choices => do
    let chosen ← operand reader p depth allowance profile space expression subject formal position first choice
    let later ← frames profile space expression subject formal position rest choices
    return ⟨(chosen.val.1 ++ later.val.1, chosen.val.2 ++ later.val.2), .cons chosen.property later.property⟩
  | _, _ => none

theorem frames_eventually (profile : Profile) (space : Space) (expression subject formal : Atom) (position : Nat)
    {incoming out : List Frame} {errors : List Atom}
    (source : AdmissionFramesRel profile.admission space rel p expression subject formal position incoming out errors) :
    ∃ choices d b, ∀ depth allowance, d ≤ depth → b ≤ allowance →
      ∃ done, frames reader p depth allowance profile space expression subject formal position incoming choices =
        some done ∧ done.val = (out, errors) := by
  induction source with
  | nil => exact ⟨[], 0, 0, fun _ _ _ _ => ⟨_, rfl, rfl⟩⟩
  | cons first _ ih =>
    obtain ⟨choice, d, b, ready⟩ := operand_eventually reader p profile space expression subject formal position _ first
    obtain ⟨rest, e, c, remaining⟩ := ih
    refine ⟨choice :: rest, max d e, max b c, fun depth allowance reads work => ?_⟩
    obtain ⟨chosen, ran, same⟩ := ready depth allowance (Nat.le_trans (Nat.le_max_left ..) reads)
      (Nat.le_trans (Nat.le_max_left ..) work)
    obtain ⟨tail, next, later⟩ := remaining depth allowance (Nat.le_trans (Nat.le_max_right ..) reads)
      (Nat.le_trans (Nat.le_max_right ..) work)
    simp only [frames, ran, next, bind, Option.bind_some]
    exact ⟨_, rfl, congrArg₂ (fun a b : Batch => (a.1 ++ b.1, a.2 ++ b.2)) same later⟩

def arguments (profile : Profile) (space : Space) (expression : Atom) :
    (actuals formals : List Atom) → (position : Nat) → (incoming : List Frame) →
    (choices : List (List OperandChoice)) →
    Option { batch : Batch // AdmissionArgumentsRel profile.admission space rel p expression position
      actuals formals incoming batch.1 batch.2 }
  | [], [], _, incoming, [] => some ⟨(incoming, []), .nil⟩
  | subject :: rest, formal :: later, position, incoming, choice :: choices => do
    let chosen ← frames reader p depth allowance profile space expression subject formal position incoming choice
    let tail ← arguments profile space expression rest later (position + 1) chosen.val.1 choices
    return ⟨(tail.val.1, chosen.val.2 ++ tail.val.2), .cons chosen.property tail.property⟩
  | _, _, _, _, _ => none

theorem arguments_eventually (profile : Profile) (space : Space) {expression : Atom} {position : Nat}
    {actuals formals : List Atom} {incoming out : List Frame} {errors : List Atom}
    (source : AdmissionArgumentsRel profile.admission space rel p expression position actuals formals incoming out errors) :
    ∃ choices d b, ∀ depth allowance, d ≤ depth → b ≤ allowance →
      ∃ done, arguments reader p depth allowance profile space expression actuals formals position incoming choices =
        some done ∧ done.val = (out, errors) := by
  induction source with
  | nil => exact ⟨[], 0, 0, fun _ _ _ _ => ⟨_, rfl, rfl⟩⟩
  | cons first _ ih =>
    obtain ⟨choice, d, b, ready⟩ := frames_eventually reader p profile space _ _ _ _ first
    obtain ⟨rest, e, c, remaining⟩ := ih
    refine ⟨choice :: rest, max d e, max b c, fun depth allowance reads work => ?_⟩
    obtain ⟨⟨⟨_, _⟩, _⟩, ran, same⟩ := ready depth allowance (Nat.le_trans (Nat.le_max_left ..) reads)
      (Nat.le_trans (Nat.le_max_left ..) work)
    cases same
    obtain ⟨tail, next, later⟩ := remaining depth allowance (Nat.le_trans (Nat.le_max_right ..) reads)
      (Nat.le_trans (Nat.le_max_right ..) work)
    simp only [arguments, ran, next, bind, Option.bind_some]
    exact ⟨_, rfl, congrArg (fun b : Batch => (b.1, _ ++ b.2)) later⟩

def applyChoice (profile : Profile) (space : Space) (operator : Atom) (operands : List Atom)
    (expected : Atom) (before : Frame) (signature : SelectedTypePolicy) (choice : Choice) :
    Option { batch : Batch // AdmissionApplicationRel profile.admission space rel p
      (.expression (operator :: operands)) expected signature before batch.1 batch.2 } :=
  let expression := Atom.expression (operator :: operands)
  match choice with
  | .wrongArity =>
    if wrong : operands.length ≠ signature.argumentTypes.length then
      some ⟨([], [mkError expression .incorrectNumberOfArguments]), .wrongArity rfl wrong⟩
    else none
  | .checked checks returns => do
    let checked ← arguments reader p depth allowance profile space expression operands signature.argumentTypes 1 [before] checks
    let returned ← CheckedTypeReplay.returned p expected signature.returnType checked.val.1 depth allowance returns
    return ⟨(checkedFrames returned.val, checked.val.2 ++ returnErrors expression expected returned.val),
      .checked rfl checked.property returned.property⟩

theorem applyChoice_eventually (profile : Profile) (space : Space) (operator : Atom) (operands : List Atom)
    (expected : Atom) (before : Frame) (signature : SelectedTypePolicy) {frames : List Frame} {errors : List Atom}
    (source : AdmissionApplicationRel profile.admission space rel p (.expression (operator :: operands))
      expected signature before frames errors) :
    ∃ choice d b, ∀ depth allowance, d ≤ depth → b ≤ allowance →
      ∃ seen, applyChoice reader p depth allowance profile space operator operands expected before signature choice =
        some seen ∧ seen.val = (frames, errors) := by
  cases source with
  | wrongArity shape wrong =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj shape)
    refine ⟨.wrongArity, 0, 0, fun _ _ _ _ => ?_⟩
    simp only [applyChoice, dif_pos wrong]
    exact ⟨_, rfl, rfl⟩
  | checked shape checked returned =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj shape)
    obtain ⟨args, d, b, ready⟩ := arguments_eventually reader p profile space checked
    obtain ⟨returns, e, c, returnReady⟩ := CheckedTypeReplay.returned_eventually returned
    refine ⟨.checked args returns, max d e, max b c, fun depth allowance reads work => ?_⟩
    obtain ⟨⟨⟨_, _⟩, _⟩, computed, same⟩ := ready depth allowance (Nat.le_trans (Nat.le_max_left ..) reads)
      (Nat.le_trans (Nat.le_max_left ..) work)
    cases same
    obtain ⟨reply, done, output⟩ := returnReady depth allowance (Nat.le_trans (Nat.le_max_right ..) reads)
      (Nat.le_trans (Nat.le_max_right ..) work)
    simp only [applyChoice, computed, done, bind, Option.bind_some]
    exact ⟨_, rfl, congrArg (fun l => (checkedFrames l, _ ++ returnErrors _ expected l)) output⟩

abbrev Scanned (profile : Profile) (space : Space) (operator : Atom) (operands : List Atom)
    (expected : Atom) (before : Frame) (candidates : List Atom) (out : InvocationSelection) : Prop :=
  AdmissionScanRel profile.admission space rel p (.expression (operator :: operands)) expected before candidates out

/-- Each visited arrow needs a checked application. A nonempty batch
stops the scan; trailing commands cannot conceal a different suffix. -/
def scan (profile : Profile) (space : Space) (operator : Atom) (operands : List Atom)
    (expected : Atom) (before : Frame) :
    (candidates : List Atom) → List (Option Choice) →
    Option { outcome : InvocationSelection // Scanned (rel := rel) p profile space operator operands expected before candidates outcome }
  | [], [] => some ⟨.exhausted [] false, .nil⟩
  | candidate :: rest, choice :: choices =>
    match parsed : readPolicy candidate with
    | none =>
      match choice with
      | some _ => none
      | none => do
        let continued ← scan profile space operator operands expected before rest choices
        return ⟨nonArrow continued.val, .nonFunction ((readPolicy_none_iff _).mp parsed) continued.property⟩
    | some signature =>
      match choice with
      | none => none
      | some test => do
        let applied ← applyChoice reader p depth allowance profile space operator operands expected before signature test
        let arrow := readPolicy_sound parsed
        if empty : applied.val.1 = [] then
          let continued ← scan profile space operator operands expected before rest choices
          return ⟨rejectedArrow applied.val.2 continued.val, arrow ▸ .rejected (empty ▸ applied.property) continued.property⟩
        else if choices.isEmpty then
          some ⟨.selected signature applied.val.1, arrow ▸ .selected applied.property empty⟩
        else none
  | _, _ => none

theorem scan_eventually (profile : Profile) (space : Space) (operator : Atom) (operands : List Atom)
    (expected : Atom) (before : Frame) {candidates : List Atom} {out : InvocationSelection}
    (source : Scanned (rel := rel) p profile space operator operands expected before candidates out) :
    ∃ choices d b, ∀ depth allowance, d ≤ depth → b ≤ allowance →
      ∃ seen, scan reader p depth allowance profile space operator operands expected before candidates choices =
        some seen ∧ seen.val = out := by
  induction source with
  | nil => exact ⟨[], 0, 0, fun _ _ _ _ => ⟨_, rfl, rfl⟩⟩
  | nonFunction absent _ ih =>
    obtain ⟨rest, d, b, ready⟩ := ih
    refine ⟨none :: rest, d, b, fun depth allowance reads work => ?_⟩
    obtain ⟨_, computed, same⟩ := ready depth allowance reads work
    simp only [scan]
    split
    · simp only [computed, bind, Option.bind_some]
      exact ⟨_, rfl, congrArg nonArrow same⟩
    · rename_i _ parsed
      rw [(readPolicy_none_iff _).mpr absent] at parsed
      cases parsed
  | @selected signature _ _ _ applied nonempty =>
    obtain ⟨choice, d, b, ready⟩ := applyChoice_eventually reader p profile space operator operands expected before signature applied
    refine ⟨[some choice], d, b, fun depth allowance reads work => ?_⟩
    obtain ⟨⟨⟨_, _⟩, _⟩, computed, same⟩ := ready depth allowance reads work
    cases same
    simp only [scan]
    split
    · rename_i absent
      rw [read_own_signature] at absent
      cases absent
    · rename_i _ parsed
      rw [read_own_signature] at parsed
      cases Option.some.inj parsed
      simp only [computed, bind, Option.bind_some, dif_neg nonempty, List.isEmpty_nil, if_true]
      exact ⟨_, rfl, rfl⟩
  | @rejected signature _ errors _ applied _ ih =>
    obtain ⟨choice, d, b, ready⟩ := applyChoice_eventually reader p profile space operator operands expected before signature applied
    obtain ⟨rest, e, c, remaining⟩ := ih
    refine ⟨some choice :: rest, max d e, max b c, fun depth allowance reads work => ?_⟩
    obtain ⟨⟨⟨_, _⟩, _⟩, computed, same⟩ := ready depth allowance (Nat.le_trans (Nat.le_max_left ..) reads)
      (Nat.le_trans (Nat.le_max_left ..) work)
    cases same
    obtain ⟨_, next, later⟩ := remaining depth allowance (Nat.le_trans (Nat.le_max_right ..) reads)
      (Nat.le_trans (Nat.le_max_right ..) work)
    simp only [scan]
    split
    · rename_i absent
      rw [read_own_signature] at absent
      cases absent
    · rename_i _ parsed
      rw [read_own_signature] at parsed
      cases Option.some.inj parsed
      simp only [computed, bind, Option.bind_some, next]
      exact ⟨_, rfl, congrArg (rejectedArrow errors) later⟩

structure InvocationChoice where
  family : Nat
  tested : List (Option Choice)

def select (profile : Profile) (space : Space) (view : CastLookup) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom)
    (before : Frame) (depth allowance : Nat)
    (lookup : Lookup (view (invocationTypeScope scope live (.expression (operator :: operands)) expected before.bindings) space))
    (choice : InvocationChoice) :
    Option { outcome : InvocationSelection // profile.service.selection space view p live scope
      (.expression (operator :: operands)) operator expected before outcome } := do
  let types := lookup.query before.bindings operator Atom.undefinedType
  match read : types.values[choice.family]? with
  | none => none
  | some candidates =>
    let result ← scan lookup p depth allowance profile space operator operands expected before candidates choice.tested
    let legal := (types.exact candidates).mp (List.mem_iff_getElem?.mpr ⟨choice.family, read⟩)
    return ⟨result.val, (profile.selection_iff space view p live scope (.expression (operator :: operands))
      operator expected before result.val).mpr ⟨candidates, legal, result.property⟩⟩

theorem select_eventually (profile : Profile) (space : Space) (view : CastLookup) (p : Policy)
    (live : List Atom) (scope : List String) (operator : Atom) (operands : List Atom) (expected : Atom)
    (before : Frame)
    (lookup : Lookup (view (invocationTypeScope scope live (.expression (operator :: operands)) expected before.bindings) space))
    {out : InvocationSelection} (source : profile.service.selection space view p live scope
      (.expression (operator :: operands)) operator expected before out) :
    ∃ choice d b, ∀ depth allowance, d ≤ depth → b ≤ allowance →
      ∃ seen, select profile space view p live scope operator operands expected before depth allowance lookup choice =
        some seen ∧ seen.val = out := by
  obtain ⟨candidates, legal, scanned⟩ :=
    (profile.selection_iff space view p live scope (.expression (operator :: operands)) operator expected before out).mp source
  obtain ⟨family, found⟩ := List.mem_iff_getElem?.mp
    (((lookup.query before.bindings operator Atom.undefinedType).exact candidates).mpr legal)
  obtain ⟨tested, d, b, ready⟩ := scan_eventually lookup p profile space operator operands expected before scanned
  refine ⟨⟨family, tested⟩, d, b, fun depth allowance reads work => ?_⟩
  obtain ⟨_, computed, same⟩ := ready depth allowance reads work
  simp only [select]
  split
  · rename_i missing
    rw [found] at missing
    cases missing
  · rename_i picked established
    rw [found] at established
    cases Option.some.inj established
    simp only [computed, bind, Option.bind_some]
    exact ⟨_, rfl, same⟩

end Mettapedia.Languages.MeTTa.HE.CheckedApplicationReplay
