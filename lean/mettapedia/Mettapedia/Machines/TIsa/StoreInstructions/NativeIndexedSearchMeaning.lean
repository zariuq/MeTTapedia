module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedSearch
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeIndexedPremiseScan

@[expose] public section

/-!
# What a native indexed search enumerates

The reference reads the same snapshot at each premise.
Index order may change the order of leaves, but equal
values retain their occurrence identities. More
importantly, a rigid mismatch may be dropped before
the solver even when a premise depends on unknowns.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan

open Mettapedia.Logic.LP
open Derivation (Role Store)
open Derivation.FirstOrderTerms (Head)
open Derivation.SymbolicIndex (compatible compatible_of_unified)
open FiringPremiseTape (Entry)
open SymbolicExecution (Equations propose)
open NativeRoleGate (Ports WordAt)

variable {σ : LPSignature}

def descend {α : Type*} (premise : Role × Term σ) (entry : Entry σ) (next : Entry σ → List α)
    (candidate : ℕ × Term σ) : List α :=
  (propose premise.1 premise.2 entry candidate).map next |>.getD []

def enumerate (candidates : Term σ → List (ℕ × Term σ)) :
    List (Role × Term σ) → Entry σ → List (Entry σ)
  | [], entry => [entry]
  | premise :: tail, entry => (candidates premise.2).flatMap (descend premise entry (enumerate candidates tail))

private theorem select_history {premise : Role × Term σ} {entry next : Entry σ} {candidate : ℕ × Term σ}
    (found : propose premise.1 premise.2 entry candidate = some next) :
    next.bindings.newer = (premise.2, candidate.2) :: entry.bindings.newer := by
  unfold propose at found
  split at found
  · obtain rfl := (Option.some.inj found).symm
    cases premise.1 <;> rfl
  · contradiction

theorem enumerate_retains_equations (candidates : Term σ → List (ℕ × Term σ)) (premises : List (Role × Term σ))
    {entry finish : Entry σ} (found : finish ∈ enumerate candidates premises entry) :
    entry.bindings.newer ⊆ finish.bindings.newer := by
  induction premises generalizing entry with
  | nil =>
    have same : finish = entry := List.mem_singleton.mp found
    rw [same]
  | cons premise tail ih =>
    obtain ⟨candidate, _, inside⟩ := List.mem_flatMap.mp found
    unfold descend at inside
    cases chosen : propose premise.1 premise.2 entry candidate with
    | none => simp [chosen] at inside
    | some next =>
      have known : finish ∈ enumerate candidates tail next := by
        simpa only [chosen, Option.map_some, Option.getD_some] using inside
      intro equation old
      apply ih known
      rw [select_history chosen]
      exact List.mem_cons_of_mem _ old

variable {slot : Word} {cap postCap dirCap : ℕ}
variable {shared : Shared σ cap postCap dirCap} {size : ℕ} {root : WordAt slot} {uses : Ports slot}

def Plan.premises : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} →
    Plan shared size root uses → List (Role × Term σ)
  | _, _, _, .leaf .. => []
  | _, _, _, .next depth child => (depth.role, depth.pattern) :: child.premises

def Plan.requests : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} →
    Plan shared size root uses → List (ℕ × Term σ)
  | _, _, _, .leaf .. => []
  | _, _, _, .next depth child => (depth.queryKey, depth.pattern) :: child.requests

def Plan.IndexedBy (plan : Plan shared size root uses) (queries : List (Term σ)) : Prop :=
  ∀ request ∈ plan.requests, queries[request.1]? = some request.2

variable {K : Type*} [BEq K] [LawfulBEq K]

def compatibleCandidates (key : Head σ → K) (width : ℕ) (source : Store (Term σ)) (pattern : Term σ) :
    List (ℕ × Term σ) :=
  source.occurrences.filter fun candidate => compatible key width pattern candidate.2

theorem Plan.answers_perm [Hashable K] (key : Head σ → K) (width : ℕ)
    (plan : Plan shared size root uses) {queries : List (Term σ)}
    (built : IndexedPremisePostings.pack key width shared.store queries = some shared.index)
    (requests : plan.IndexedBy queries) (entry : Entry σ) :
    (plan.answers entry).Perm (enumerate (compatibleCandidates key width shared.store) plan.premises entry) := by
  induction plan generalizing entry with
  | leaf => rfl
  | next depth child ih =>
    have indexed : queries[depth.queryKey]? = some depth.pattern := requests _ List.mem_cons_self
    obtain ⟨candidates, selected, ordered⟩ :=
      IndexedPremisePostings.candidates key width shared.codes shared.formed built indexed
    have read := NativeIndexedPremiseScan.decoded_window shared.codes depth.window selected
    have exactCandidates : depth.candidates = candidates := Option.some.inj (depth.decoded.symm.trans read)
    have childRequests : child.IndexedBy queries := fun item member => requests item (List.mem_cons_of_mem _ member)
    change (depth.candidates.flatMap (descend (depth.role, depth.pattern) entry child.answers)).Perm
      ((compatibleCandidates key width shared.store depth.pattern).flatMap
        (descend (depth.role, depth.pattern) entry (enumerate (compatibleCandidates key width shared.store) child.premises)))
    rw [exactCandidates]
    exact ordered.flatMap fun choice _ => by
      cases selected : propose depth.role depth.pattern entry choice with
      | none => simp [descend, selected]
      | some following => simpa [descend, selected] using ih childRequests following

private theorem filtered_flatMap {α β : Type*} (keep : α → Bool) (visit : α → List β) (entries : List α) :
    (entries.filter keep).flatMap visit = entries.flatMap (fun x => if keep x then visit x else []) := by
  induction entries with
  | nil => rfl
  | cons first later ih => cases passed : keep first <;> simp [passed, ih]

/-- No observer returning a solved outcome distinguishes these two
    enumerations. Even an excluded candidate followed by many later
    branches cannot contribute a solved outcome: its equation is
    still present in every one of those branches. -/
theorem solved_filter_exact {A : Type*} (key : Head σ → K) (width : ℕ) (source : Store (Term σ))
    (premises : List (Role × Term σ)) (entry : Entry σ) (fire : Entry σ → Option A)
    (sound : ∀ e outcome, fire e = some outcome → ∃ subst : Subst σ, Unifies subst e.bindings.newer) :
    (enumerate (compatibleCandidates key width source) premises entry).filterMap fire =
      (enumerate (fun _ => source.occurrences) premises entry).filterMap fire := by
  induction premises generalizing entry with
  | nil => rfl
  | cons premise tail ih =>
    simp only [enumerate, List.filterMap_flatMap, compatibleCandidates]
    rw [filtered_flatMap]
    apply List.flatMap_congr
    intro candidate _
    by_cases fits : compatible key width premise.2 candidate.2
    · rw [if_pos fits]
      unfold descend
      cases choose : propose premise.1 premise.2 entry candidate with
      | none => simp
      | some next => exact ih next
    · rw [if_neg fits]
      unfold descend
      cases choose : propose premise.1 premise.2 entry candidate with
      | none => simp
      | some next =>
        simp only [Option.map_some, Option.getD_some]
        symm
        apply List.filterMap_eq_nil_iff.mpr
        intro finish comesFrom
        cases result : fire finish with
        | none => rfl
        | some outcome =>
          obtain ⟨subst, verified⟩ := sound finish outcome result
          have isEquation : (premise.2, candidate.2) ∈ next.bindings.newer := by
            rw [select_history choose]
            exact List.mem_cons_self
          have included := enumerate_retains_equations _ _ comesFrom isEquation
          exact False.elim (fits (compatible_of_unified key width _ _ subst (verified _ included)))

theorem Plan.solved_answers_perm {A : Type*} [Hashable K] (key : Head σ → K) (width : ℕ)
    (plan : Plan shared size root uses) {queries : List (Term σ)}
    (built : IndexedPremisePostings.pack key width shared.store queries = some shared.index)
    (requests : plan.IndexedBy queries) (entry : Entry σ) (fire : Entry σ → Option A)
    (sound : ∀ e outcome, fire e = some outcome → ∃ subst : Subst σ, Unifies subst e.bindings.newer) :
    ((plan.answers entry).filterMap fire).Perm
      ((enumerate (fun _ => shared.store.occurrences) plan.premises entry).filterMap fire) := by
  have preserved := (plan.answers_perm key width built requests entry).filterMap fire
  rw [solved_filter_exact key width shared.store plan.premises entry fire sound] at preserved
  exact preserved

section Native

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open NativeChoiceTrace (Witnesses)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- The pruning argument does not depend on which later observer
    consumes a solved match. It applies as well when a continuation
    rejects some unifiable matches after running guards. -/
theorem fetchedFiltered {A : Type*} [Hashable K]
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start done invalid : ℕ}
    (knowledge : Equations σ) (machine : WordExecution.State)
    (plan : Plan shared size root uses) {link : ℕ → ℕ} (installed : PlacedTo link image invalid plan start done)
    {finishRegs : Finset Register} {finishBytes : Finset ℕ} (finishData : finishRegs ⊆ dataRegisters)
    (space : SpaceWith finishBytes image base plan) (untouched : shared.Apart (plan.writesWith finishBytes))
    (fire : Entry σ → Option A) (observe : A → Native → Prop)
    (sound : ∀ e a, fire e = some a → ∃ subst : Subst σ, Unifies subst e.bindings.newer)
    (ambient : Native → Prop)
    (preserve : ∀ {bef aft : Native}, X86StateFrame.Frame plan.clobbers plan.writes bef aft → ambient bef → ambient aft)
    {arena : PackedEquations.Arena} {tip : Word}
    (complete : Closing other extra vector shared image base link (plan.leafReturn start done) finishRegs finishBytes
      arena tip plan.finalSize plan.lastRoot plan.lastUses (fun entry => (fire entry).toList) observe ambient)
    (headKey : Head σ → K) (width : ℕ) {queries : List (Term σ)}
    (index : IndexedPremisePostings.pack headKey width shared.store queries = some shared.index)
    (requests : plan.IndexedBy queries)
    {entry : Entry σ} {before : Native} (same : arena.size = size)
    (snapshot : shared.Resident before) (localMatch : Local shared root uses arena tip entry before)
    (writer : ambient before) (point : At image before base start) (controls : Controls before) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps trace answers,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame (plan.clobbersWith finishRegs) (plan.writesWith finishBytes) before after ∧
      Witnesses observe before steps trace answers ∧
      answers.Perm ((enumerate (fun _ => shared.store.occurrences) plan.premises entry).filterMap fire) ∧
      ambient after ∧ Nonempty (At image after base done) := by
  obtain ⟨after, steps, trace, ran, frame, seen, ready, endpoint⟩ :=
    fetchedTo other extra vector knowledge machine plan installed finishData space untouched
      (fun e => (fire e).toList) observe ambient preserve complete same (NativeBacktrackArena.Branch.same arena tip)
      snapshot localMatch writer point controls
  have as_filterMap (entries : List (Entry σ)) :
      (entries.flatMap fun e => (fire e).toList) = entries.filterMap fire := by
    induction entries with
    | nil => rfl
    | cons first later ih => cases value : fire first <;> simp [value, ih]
  rw [as_filterMap] at seen
  exact ⟨after, steps, trace, _, ran, frame, seen, plan.solved_answers_perm headKey width index requests entry fire sound, ready, endpoint⟩

end Native

namespace Examples

abbrev signature : LPSignature where
  vars := ℕ
  constants := Bool
  relationSymbols := Empty
  relationArity := nofun
  functionSymbols := Empty
  functionArity := nofun

def atom : Term signature := .const true

theorem siblings_reuse_only_the_unclaimed_occurrence :
    ((enumerate (fun _ => [(7, atom), (9, atom)]) [(.take, atom), (.take, atom)] (SymbolicExecution.initial signature)).map
      fun choice => choice.taken) = [[7, 9], [9, 7]] := by
  decide +kernel

theorem the_same_atom_does_not_supply_two_takes :
    (enumerate (fun _ => [(7, atom)]) [(.take, atom), (.take, atom)] (SymbolicExecution.initial signature)).length = 0 := by
  decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan

end
