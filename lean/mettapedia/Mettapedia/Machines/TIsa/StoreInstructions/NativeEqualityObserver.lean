module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverSelect

@[expose] public section

/-!
# Native equality after resolving the shared equations

An equality test is not a new binding. It reads two resolved
roots and accepts only the certain tag. It does not accept a
merely unifiable pair, and it does not require identical
handles for structurally equal terms.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeEqualityObserver

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open X86PlacedScalar (Code CompareBranch)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeLiveRootEntry (Descriptor Held)
open NativeGuardInstall (guardFrame)
open NativeGuardLoop (CanProbe)
open NativeGuardState (Geometry Stable)
open NativeSolverStep (Writes)
open NativeResolveTest (ReturnPlaced returnCode return_size)
open SolverGuardTrichotomy (Observation specification)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

def trialAt (start : ℕ) : ℕ := start + 38
def solverAt (start : ℕ) : ℕ := trialAt start + 105
def bitAt (start : ℕ) : ℕ := NativeSolverImage.finish (solverAt start) + 59
def yesAt (start : ℕ) : ℕ := bitAt start + 9
def noAt (start : ℕ) : ℕ := yesAt start + 11
def endAt (start : ℕ) : ℕ := noAt start + 11

def emit (right start next exhausted malformed : ℕ) : List ℕ :=
  NativeGuardInstall.emitRoot true right ++ (NativeGuardOperands.patternCode ++
    (NativeGuardTrial.emit ++ (NativeGuardDecision.emit 0 (solverAt start) (bitAt start) exhausted malformed ++
      (NativeDecisions.compareBytes .lessUnsigned 13 0 (bitAt start) (noAt start) ++
        (returnCode 0 1 (yesAt start) next ++ returnCode 0 0 (noAt start) next)))))

private theorem solver_end (start next exhausted malformed : ℕ) :
    start + (NativeGuardDecision.emit 0 start next exhausted malformed).length = NativeSolverImage.finish start + 59 := by
  simp only [NativeGuardDecision.emit, List.length_append, NativeGuardDecision.success_size, return_size,
    ← Nat.add_assoc, NativeSolverImage.emit_size]

theorem emit_end (right start next exhausted malformed : ℕ) :
    start + (emit right start next exhausted malformed).length = endAt start := by
  simp only [emit, List.length_append, ← Nat.add_assoc, NativeGuardInstall.emitRoot_size, NativeGuardTrial.emit_size,
    show NativeGuardOperands.patternCode.length = 7 from rfl, NativeDecisions.compare_size, return_size]
  change (solverAt start + (NativeGuardDecision.emit 0 (solverAt start) (bitAt start) exhausted malformed).length) + 9 + 11 + 11 = _
  rw [solver_end]
  rfl

theorem start_le_end (start : ℕ) : start ≤ endAt start := by
  unfold endAt noAt yesAt bitAt solverAt trialAt NativeSolverImage.finish NativeSolverImage.bindingAt NativeSolverImage.shared
    NativeSolverImage.expandAt
  omega

structure Placed (image : NativeImage.View) (right start next exhausted malformed : ℕ) : Prop where
  extent : endAt start ≤ image.size
  root : NativeGuardInstall.RootPlaced image true start right
  left : Code image (start + 31) NativeGuardOperands.patternCode
  trial : NativeGuardTrial.Placed image (trialAt start)
  classify : NativeGuardDecision.Placed image 0 (solverAt start) (bitAt start) exhausted malformed
  check : CompareBranch image (bitAt start) (noAt start) .lessUnsigned 13 0
  yes : ReturnPlaced image 0 1 (yesAt start) next
  no : ReturnPlaced image 0 0 (noAt start) next

theorem placed_of_emitted (image : NativeImage.View) (right start next exhausted malformed : ℕ)
    (extent : endAt start ≤ image.size) (target : next ≤ image.size) (lack : exhausted ≤ image.size)
    (bad : malformed ≤ image.size) (short : image.size < 2 ^ 31)
    (placed : Code image start (emit right start next exhausted malformed)) :
    Placed image right start next exhausted malformed := by
  obtain ⟨root, rest⟩ := NativeWords.code_append (show Code image start (NativeGuardInstall.emitRoot true right ++ _) from placed)
  rw [NativeGuardInstall.emitRoot_size] at rest
  obtain ⟨left, rest⟩ := NativeWords.code_append rest
  change Code image (trialAt start) _ at rest
  obtain ⟨trial, rest⟩ := NativeWords.code_append rest
  change Code image (solverAt start) _ at rest
  obtain ⟨solve, rest⟩ := NativeWords.code_append rest
  rw [solver_end] at rest
  obtain ⟨check, rest⟩ := NativeWords.code_append rest
  rw [NativeDecisions.compare_size] at rest
  obtain ⟨yes, no⟩ := NativeWords.code_append rest
  rw [return_size] at no
  have ext := extent
  unfold endAt noAt yesAt at ext
  have lower : start + 143 ≤ bitAt start := by
    unfold bitAt solverAt trialAt NativeSolverImage.finish NativeSolverImage.bindingAt NativeSolverImage.shared NativeSolverImage.expandAt
    omega
  exact ⟨extent, NativeGuardInstall.root_placed image true _ _ (by omega) root, left,
    NativeGuardTrial.placed_of_emitted image _ (by unfold trialAt; omega) trial,
    NativeGuardDecision.placed_of_emitted image _ _ _ _ _ (show bitAt start ≤ image.size by omega) (by omega) lack bad short solve,
    NativeDecisions.compare_placed image _ _ _ _ _ (by omega) (by unfold noAt yesAt; omega) short check,
    NativeResolveTest.return_placed image _ _ _ _ (by unfold yesAt; omega) target short yes,
    NativeResolveTest.return_placed image _ _ _ _ extent target short no⟩

noncomputable abbrev handlers := X86IndexedAddress.handlers
abbrev clobbers := NativeGuardLoop.clobbers
theorem clobbers_data : clobbers ⊆ dataRegisters := NativeGuardLoop.clobbers_data

private theorem sure (tag : Observation) : Comparison.evaluate .lessUnsigned 1 (NativeGuardDecision.word tag) = tag.must := by
  cases tag <;> rfl

private theorem fetched_bit (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start next exhausted malformed right : ℕ} {before : Native}
    (code : Placed image right start next exhausted malformed) (point : At image before base (bitAt start)) (tag : Observation)
    (word : lookup before 0 = some (NativeGuardDecision.word tag)) (one : lookup before 13 = some 1) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 4).run before = .ok () after ∧
      X86StateFrame.Frame {.rax, .rflags, .rip} ∅ before after ∧
      lookup after 0 = some (booleanWord tag.must) ∧ Nonempty (At image after base next) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨a, tested, compare, ⟨branch⟩⟩ := X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase other)
    extra vector point .lessUnsigned 13 0 code.check 1 _ one word
  rw [sure] at branch
  have selected : ∃ after, (X86FuelPrefix.fetches 2).run a = .ok () after ∧
      X86StateFrame.Frame (NativeResolveTest.returnClobbers 0) ∅ a after ∧
      lookup after 0 = some (booleanWord tag.must) ∧ Nonempty (At image after base next) := by
    cases yes : tag.must
    · rw [yes] at branch
      exact NativeResolveTest.fetched_return other extra vector branch 0 0 code.no
    · rw [yes] at branch
      exact NativeResolveTest.fetched_return other extra vector branch 0 1 code.yes
  obtain ⟨after, ran, returned, bit, endpoint⟩ := selected
  exact ⟨after, X86FuelPrefix.fetches_then 2 2 before a after tested ran,
    ((X86StateFrame.registerOnly compare).trans returned).mono (by decide) (by simp), bit, endpoint⟩

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable {nc ec mc ac tc rc cap : ℕ} {d : Descriptor}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {words : Array Word} {table : Region cap}
variable {source : PackedTerms.Arena} {needle : Word} {handles : Array Word}
variable {image : NativeImage.View} {base : BitVec 48}

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start next exhausted malformed : ℕ} {before : Native}
    (rhs : Fin words.size) (code : Placed image rhs.val start next exhausted malformed)
    (point : At image before base start) (controls : Controls before)
    (ready : Stable term map (guardFrame d) agenda trail table source needle handles before)
    (held : Held d roots words before)
    (space : Geometry term map (guardFrame d) agenda trail table image base)
    (rootSpace : NativeBindingRootMemory.Geometry roots d term map agenda trail image base)
    (apart : Separated roots (guardFrame d).region) (room : 0 < ac)
    (symbols : UnifierHeaders.Symbols σ) (left right : Term σ)
    (readL : PackedTerms.lookup symbols source needle = some left)
    (readR : PackedTerms.lookup symbols source words[rhs] = some right)
    (plan : CanProbe nc ec mc ac tc source needle words[rhs]) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps work, (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers work before after ∧ Writes term map (guardFrame d).solver agenda trail work ∧
      Stable term map (guardFrame d) agenda trail table source needle handles after ∧ Held d roots words after ∧
      lookup after 0 = some (booleanWord (decide (left = right))) ∧ Nonempty (At image after base next) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨a, read, framed, pointer, rightWord, _, ⟨atLeft⟩⟩ :=
    NativeGuardInstall.fetched_root other extra vector true rhs code.root point controls rfl held ready.scratch.stack
  have readRoom : start + 38 ≤ image.size := (by
    unfold endAt noAt yesAt bitAt solverAt trialAt NativeSolverImage.finish NativeSolverImage.bindingAt NativeSolverImage.shared
      NativeSolverImage.expandAt
    omega : start + 38 ≤ endAt start).trans code.extent
  obtain ⟨b, loaded, loadFrame, word, ⟨atTrial⟩⟩ := (NativeAgendaRead.fieldSource (guardFrame d) 11).fetch
    (handlers other extra) vector NativeGuardOperands.indexWire needle atLeft
    (controls.transport framed NativeGuardInstall.clobbers_data) pointer (ready.directory.pattern.preserved framed (by simp))
    readRoom code.left
  have glued : NativeWords.handlers (handlers other extra) = handlers other extra := rfl
  rw [glued] at loaded
  have throughRead := (framed.trans loadFrame).mono (Finset.Subset.refl _) (show _ ⊆ (∅ : Finset ℕ) by simp)
  have stable := ready.preserved throughRead (by decide) (by decide) (by decide)
  obtain ⟨c, seeded, seedFrame, seedWrites, seed, number, empty, ⟨atSolve⟩⟩ := NativeGuardTrial.fetched
    other extra vector (show At image b base (trialAt start) from atTrial)
    (controls.transport throughRead (by decide)) code.trial space.workspace source stable.scratch
    needle words[rhs] word ((loadFrame.lookup 2 (by decide)).trans rightWord) room
  obtain ⟨fuel, budget, needed, aligns, fits⟩ := plan
  have fitsSeed : NativeSolverResources.planned fuel seed.equations.size seed.bindings.size
        (.working ⟨source, [(needle, words[rhs])], []⟩) = some needed := by rw [number, empty]; exact aligns
  have throughSeed := throughRead.trans seedFrame
  obtain ⟨e, solved, bytes, classified, solveFrame, solveWrites, tag, termReady, one, ⟨atBit⟩⟩ :=
    NativeGuardDecision.fetched other extra vector 0 code.classify (show At image c base (solverAt start) from atSolve)
      (controls.transport throughSeed (by decide)) space.workspace.solver symbols source needle words[rhs] left right seed
      readL readR fuel budget needed fitsSeed fits
  obtain ⟨after, returned, returnFrame, bit, endpoint⟩ := fetched_bit other extra vector code atBit _ tag (one (by decide))
  let work := NativeGuardTrial.bytes (guardFrame d) agenda trail room ∪ bytes
  have all : X86StateFrame.Frame clobbers work before after :=
    ((throughSeed.trans solveFrame).trans returnFrame).mono (by decide)
      (by simp only [work, Finset.empty_union, Finset.union_empty]; exact Finset.Subset.refl _)
  have effects : Writes term map (guardFrame d).solver agenda trail work := .union seedWrites solveWrites
  have retained := NativeObserverSelect.keep_roots rootSpace apart held effects (marks := ∅) (by simp) (by simp)
    (all.mono (Finset.Subset.refl _) (by simp))
  have checkpoint := ready.afterSolver space all effects (termReady.preserved returnFrame) (by decide) (by decide)
    ((returnFrame.lookup 13 (by decide)).trans (one (by decide)))
  have consistent := bit.trans (congrArg (fun ok => some (booleanWord ok)) (SolverGuardTrichotomy.must_exact left right))
  have run := X86FuelPrefix.fetches_then (24 + solved) 4 before e after
    (X86FuelPrefix.fetches_then 24 solved before c e
      (X86FuelPrefix.fetches_then 6 18 before b c
        (X86FuelPrefix.fetches_then 5 1 before a b read loaded) seeded) classified) returned
  exact ⟨after, _, work, run, all, effects, checkpoint, retained, consistent, endpoint⟩

namespace Examples

theorem a_unifiable_pair_is_not_credited_as_equal :
    Comparison.evaluate .lessUnsigned 1 (NativeGuardDecision.word .possible) = false := by decide +kernel

theorem an_already_equal_pair_is_credited :
    Comparison.evaluate .lessUnsigned 1 (NativeGuardDecision.word .assured) = true := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.NativeEqualityObserver

end
