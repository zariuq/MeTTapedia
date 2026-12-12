module

public import Mettapedia.Machines.ReadOnlyQuery.FirstReads
public import Mettapedia.Languages.Lean.ModuleManifest
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Read certificates for Lean import resolution

The read plan links the checked catalogue against a registry snapshot. It visits
the ordered occurrences up to and including the first unavailable dependency.
An observation can be reused in another snapshot when those reads agree.
-/


@[expose] public section

namespace Mettapedia.Languages.Lean.ModuleManifest

open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.Machines

variable {limits : Limits}

abbrev ImportObservation (limits : Limits) :=
  ReadOnlyQuery.Observation Dependency (Option (RegistryEntry limits))
    (Option (List (Resolved limits)))

/-- Read the commitment on each occurrence, stopping at the first missing one. -/
def importPlan (edges : List Occurrence) :
    ReadOnlyQuery.Program Dependency (Option (RegistryEntry limits))
      (Option (List (Resolved limits))) :=
  match edges with
  | [] => .pure (some [])
  | edge :: tail =>
    .read edge.dependency fun
      | none => .pure none
      | some entry => ReadOnlyQuery.map (Option.map ((edge, entry) :: ·)) (importPlan tail)

def observeImports (snapshot : Snapshot limits) (edges : List Occurrence) :
    ImportObservation limits :=
  ReadOnlyQuery.run (resolve? snapshot) (importPlan edges)

/-- The scan carries the successful prefix in reverse. Each transition issues
one lookup, and a successful scan reverses its prefix once. -/
def scanImports : List Occurrence → List (Resolved limits) →
    ReadOnlyQuery.Program Dependency (Option (RegistryEntry limits))
      (Option (List (Resolved limits)))
  | [], reversed => .pure (some reversed.reverse)
  | edge :: tail, reversed =>
    .read edge.dependency fun
      | none => .pure none
      | some entry => scanImports tail ((edge, entry) :: reversed)

/-- Execute the same import plan with an accumulator for the resolved prefix. -/
def observeImportsLinear (snapshot : Snapshot limits) (edges : List Occurrence) :
    ImportObservation limits :=
  ReadOnlyQuery.run (resolve? snapshot) (scanImports edges [])

private theorem accumulator_matches_reference (snapshot : Snapshot limits) (edges : List Occurrence)
    (reversed : List (Resolved limits)) :
    ReadOnlyQuery.run (resolve? snapshot) (scanImports edges reversed) =
      let old := ReadOnlyQuery.run (resolve? snapshot) (importPlan edges)
      ⟨old.answer.map (reversed.reverse ++ ·), old.reads⟩ := by
  induction edges generalizing reversed with
  | nil => simp [scanImports, importPlan, ReadOnlyQuery.run]
  | cons edge tail ih =>
    cases found : resolve? snapshot edge.dependency with
    | none => simp [scanImports, importPlan, ReadOnlyQuery.run, found]
    | some entry =>
      simp only [scanImports, importPlan, ReadOnlyQuery.run, found, ReadOnlyQuery.run_map]
      rw [ih]
      simp [List.reverse_cons, List.append_assoc, Function.comp_def]

/-- Compilation may use the accumulator scan. The kernel definition remains
the interpretation of the authored plan and retains its reduction equations. -/
@[csimp] theorem observeImports_eq_linear : @observeImports = @observeImportsLinear := by
  funext limits snapshot edges
  simpa [observeImports, observeImportsLinear] using
    (accumulator_matches_reference snapshot edges []).symm

/-- The plan computes the catalogue's original result, including failure. -/
theorem observeImports_answer (snapshot : Snapshot limits) (edges : List Occurrence) :
    (observeImports snapshot edges).answer = resolveOccurrences? snapshot edges := by
  induction edges with
  | nil => rfl
  | cons edge tail ih =>
    cases found : resolve? snapshot edge.dependency with
    | none =>
      simp [observeImports, importPlan, ReadOnlyQuery.run, resolveOccurrences?,
        attach?, List.mapM_cons, found]
    | some entry =>
      simp [observeImports, importPlan, ReadOnlyQuery.run, ReadOnlyQuery.run_map,
        resolveOccurrences?, attach?, List.mapM_cons, found]
      change Option.map ((edge, entry) :: ·) (observeImports snapshot tail).answer =
        (resolveOccurrences? snapshot tail).bind (fun answers => some ((edge, entry) :: answers))
      rw [ih]
      cases resolveOccurrences? snapshot tail <;> rfl

/-- A successful receipt retains one read for every occurrence, even when
two occurrences resolve to the same entry. -/
theorem observeImports_success_reads (snapshot : Snapshot limits)
    {edges : List Occurrence} {answers : List (Resolved limits)}
    (success : resolveOccurrences? snapshot edges = some answers) :
    (observeImports snapshot edges).reads =
      answers.map fun answer => (answer.1.dependency, some answer.2) := by
  have matched := (resolveOccurrences_iff snapshot edges answers).1 success
  clear success
  induction matched with
  | nil => rfl
  | @cons edge answer edges answers head tail ih =>
    obtain ⟨rfl, resolves⟩ := head
    have found := (resolve_eq_some_iff snapshot _ _).2 resolves
    simp only [observeImports, importPlan, ReadOnlyQuery.run, found, ReadOnlyQuery.run_map,
      List.map_cons]
    exact congrArg ((answer.1.dependency, some answer.2) :: ·) ih

/-- An observed receipt is indexed by the exact authored header. The snapshot
witness is a proposition and need not be stored in an executable receipt. -/
def ImportReceipt (limits : Limits) (edges : List Occurrence) :=
  { receipt : ImportObservation limits // ∃ snapshot, receipt = observeImports snapshot edges }

def captureImports (snapshot : Snapshot limits) (edges : List Occurrence) :
    ImportReceipt limits edges :=
  ⟨observeImports snapshot edges, ⟨snapshot, rfl⟩⟩

/-- The outer option describes cache validation. A retained linking failure is
`some none` and includes its negative lookup. -/
def reuseImports? {edges : List Occurrence} (receipt : ImportReceipt limits edges)
    (snapshot : Snapshot limits) : Option (Option (List (Resolved limits))) :=
  if ReadOnlyQuery.checkReads (resolve? snapshot) receipt.val.reads then
    some receipt.val.answer
  else none

instance : Hashable Dependency where
  hash dep := match dep.reference with
    | .registry name => hash (false, name, dep.commitment)
    | .file path => hash (true, path, dep.commitment)

/-- The checks for a captured import receipt, with their validation contract. -/
structure ImportValidationPlan {edges : List Occurrence} (receipt : ImportReceipt limits edges) where
  requirements : ReadOnlyQuery.Reads Dependency (Option (RegistryEntry limits))
  exactAt : ∀ snapshot : Snapshot limits,
    ReadOnlyQuery.checkReads (resolve? snapshot) requirements =
      ReadOnlyQuery.checkReads (resolve? snapshot) receipt.val.reads

/-- Prepare one requirement per dependency, retaining the first observed
value. The original receipt carries all its ordered import occurrences. -/
def prepareImportChecks {edges : List Occurrence} (receipt : ImportReceipt limits edges) :
    ImportValidationPlan receipt := by
  refine ⟨List.FirstByKey.select Prod.fst receipt.val.reads, fun snapshot => ?_⟩
  obtain ⟨prior, captured⟩ := receipt.property
  apply ReadOnlyQuery.checkReads_select_eq (resolve? prior)
  rw [captured]
  exact ReadOnlyQuery.run_agrees _ _

def reusePreparedImports? {edges : List Occurrence} {receipt : ImportReceipt limits edges}
    (plan : ImportValidationPlan receipt) (snapshot : Snapshot limits) :
    Option (Option (List (Resolved limits))) :=
  if ReadOnlyQuery.checkReads (resolve? snapshot) plan.requirements then some receipt.val.answer else none

theorem reusePreparedImports_eq {edges : List Occurrence} {receipt : ImportReceipt limits edges}
    (plan : ImportValidationPlan receipt) (snapshot : Snapshot limits) :
    reusePreparedImports? plan snapshot = reuseImports? receipt snapshot := by
  rw [reusePreparedImports?, plan.exactAt, reuseImports?]

/-- Validation needs each distinct requirement once. The result and the
receipt still retain the original occurrences and their order. -/
theorem checkDistinctImportReads {edges : List Occurrence} (receipt : ImportReceipt limits edges)
    (snapshot : Snapshot limits) :
    ReadOnlyQuery.checkReads (resolve? snapshot) receipt.val.reads.eraseDups =
      ReadOnlyQuery.checkReads (resolve? snapshot) receipt.val.reads := by
  apply Bool.eq_iff_iff.mpr
  simp only [ReadOnlyQuery.checkReads_iff, ReadOnlyQuery.Agrees, List.mem_eraseDups]

/-- Import reuse agrees with the fresh answer and its ordered reads. This
also distinguishes failures at different import occurrences. -/
theorem reuseImports_exact {edges : List Occurrence} (receipt : ImportReceipt limits edges)
    (snapshot : Snapshot limits) {answer : Option (List (Resolved limits))} :
    reuseImports? receipt snapshot = some answer ↔
      observeImports snapshot edges = receipt.val ∧ receipt.val.answer = answer := by
  constructor
  · intro reused
    unfold reuseImports? at reused
    split at reused
    · rename_i valid
      have agrees := (ReadOnlyQuery.checkReads_iff _ _).mp valid
      obtain ⟨prior, captured⟩ := receipt.property
      rw [captured] at agrees reused ⊢
      exact ⟨ReadOnlyQuery.run_eq_of_agrees (resolve? prior) (resolve? snapshot)
        (importPlan edges) agrees, Option.some.inj reused⟩
    · contradiction
  · rintro ⟨observed, rfl⟩
    have agrees : ReadOnlyQuery.Agrees (resolve? snapshot) (observeImports snapshot edges).reads :=
      ReadOnlyQuery.run_agrees (resolve? snapshot) (importPlan edges)
    rw [observed] at agrees
    simp [reuseImports?, (ReadOnlyQuery.checkReads_iff _ _).mpr agrees]

/-- Deduplicating lookup requirements preserves exact observations on reuse. -/
theorem reusePreparedImports_exact {edges : List Occurrence}
    {receipt : ImportReceipt limits edges} (plan : ImportValidationPlan receipt)
    (snapshot : Snapshot limits) {answer : Option (List (Resolved limits))} :
    reusePreparedImports? plan snapshot = some answer ↔
      observeImports snapshot edges = receipt.val ∧ receipt.val.answer = answer := by
  rw [reusePreparedImports_eq, reuseImports_exact]

theorem reuseImports_sound {edges : List Occurrence} (receipt : ImportReceipt limits edges)
    (snapshot : Snapshot limits) {answer : Option (List (Resolved limits))}
    (reused : reuseImports? receipt snapshot = some answer) :
    resolveOccurrences? snapshot edges = answer := by
  obtain ⟨observed, result⟩ := (reuseImports_exact receipt snapshot).mp reused
  rw [← observeImports_answer snapshot edges, observed, result]

/-- For a previously successful link, reuse accepts precisely those snapshots
that would resolve the same ordered entries from scratch. -/
theorem reuseImports_success_iff (prior current : Snapshot limits)
    {edges : List Occurrence} {answers : List (Resolved limits)}
    (success : resolveOccurrences? prior edges = some answers) :
    reuseImports? (captureImports prior edges) current = some (some answers) ↔
      resolveOccurrences? current edges = some answers := by
  refine ⟨reuseImports_sound _ _, fun found => ?_⟩
  have sameReads : (observeImports prior edges).reads = (observeImports current edges).reads :=
    (observeImports_success_reads prior success).trans (observeImports_success_reads current found).symm
  have valid : ReadOnlyQuery.checkReads (resolve? current) (observeImports prior edges).reads = true := by
    rw [sameReads, ReadOnlyQuery.checkReads_iff]
    exact ReadOnlyQuery.run_agrees (resolve? current) (importPlan edges)
  simp [reuseImports?, captureImports, valid, observeImports_answer, success]

section Controls

private def provider (name : String) : RegistryEntry upstreamLimits :=
  ⟨.registry name, List.replicate 32 0, ⟨⟨"Provider", [], [⟨"Witness", .boolean true⟩]⟩, by decide⟩⟩

private def primary := provider "Main"
private def original : Snapshot upstreamLimits := ⟨[primary], by decide⟩
private def unrelated : Snapshot upstreamLimits := ⟨[provider "Extra", primary], by decide⟩
private def missing : Snapshot upstreamLimits := ⟨[], by decide⟩
private def replaced : Snapshot upstreamLimits :=
  ⟨[{primary with commitment := List.replicate 32 1}], by decide⟩
private def use : Occurrence := ⟨⟨primary.reference, primary.commitment⟩, true, false, false⟩
private def metaUse : Occurrence := {use with isMeta := true}

example : reuseImports? (captureImports original [use, metaUse]) unrelated =
    some (some [(use, primary), (metaUse, primary)]) := by decide

example : (observeImports original [use, metaUse]).reads =
    [(use.dependency, some primary), (metaUse.dependency, some primary)] := by decide

example : (observeImports original [use, metaUse]).reads.eraseDups.length = 1 := by decide

example : (observeImports missing [use, metaUse]).reads =
    [(use.dependency, none)] := by decide

example : reuseImports? (captureImports original [use]) missing = none := by decide

example : reuseImports? (captureImports original [use]) replaced = none := by decide

example : reuseImports? (captureImports missing [use]) missing = some none := by decide

example : reuseImports? (captureImports missing [use]) original = none := by decide

private def extra := provider "Extra"
private def useExtra : Occurrence := ⟨⟨extra.reference, extra.commitment⟩, false, false, false⟩
private def suffixOnly : Snapshot upstreamLimits := ⟨[extra], by decide⟩

/-- Installing an unread suffix preserves the failed observation. -/
example : observeImports suffixOnly [use, useExtra] = observeImports missing [use, useExtra] :=
  ((reuseImports_exact (captureImports missing [use, useExtra]) suffixOnly).mp
    (by decide : reuseImports? (captureImports missing [use, useExtra]) suffixOnly = some none)).1

/-- Resolving the first missing edge and failing later gives the same answer
with a different read certificate, so reuse refuses. -/
example : resolveOccurrences? original [use, useExtra] = none ∧
    reuseImports? (captureImports missing [use, useExtra]) original = none := by decide

end Controls

end Mettapedia.Languages.Lean.ModuleManifest
