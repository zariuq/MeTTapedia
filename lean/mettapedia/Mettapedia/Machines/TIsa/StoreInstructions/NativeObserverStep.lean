module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverInstruction

@[expose] public section

/-!
# One fetched instruction of the observation tape

Physical witnesses refer to occurrence positions and to
their original IDs. They do not require keeping the output
pointer of the instruction that produced them. All writes are
accounted for in the workspace, the frame, or a selected bank.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverStep

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls CodeApart footprint)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered External)
open NativeObserverSelect (Mode Ready)
open NativeObserverInstruction (Instruction Banks Placed)
open NativeGuardState (Stable counters)
open NativeGuardLoop (CanProbe)
open NativeLiveRootEntry (Held)
open NativeSolverStep (Writes)
open ObserverTape (Claim Observed)
open SolverGuardTrichotomy (specification)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

noncomputable abbrev handlers := X86IndexedAddress.handlers
abbrev clobbers := NativeGuardLoop.clobbers
theorem clobbers_data : clobbers ⊆ dataRegisters := NativeGuardLoop.clobbers_data

variable {b size : ℕ}

def WritesBank (banks : Banks b size) (slot : Option (Fin b)) (bytes : Finset ℕ) : Prop :=
  match slot with
  | none => bytes = ∅
  | some i => Covered (banks i) bytes

def Witness (bank : Region size) (ids : List ℕ) (native : Native) (claim : Claim) : Prop :=
  ∃ bits : List Bool, NativeMarkTable.PrefixReady NativeCollectMemory.mark bank bits.toArray native ∧
    bits.length = ids.length ∧ (OccurrenceMask.identities ids bits).toFinset = claim

theorem Witness.kept {bank : Region size} {ids : List ℕ} {claim : Claim}
    {before after : Native} {regs : Finset Register} {bytes : Finset ℕ}
    (known : Witness bank ids before claim) (framed : X86StateFrame.Frame regs bytes before after)
    (apart : ∀ i : Fin size, Disjoint (NativeCollectMemory.slotBytes bank i) bytes) :
    Witness bank ids after claim := by
  obtain ⟨bits, held, length, selected⟩ := known
  exact ⟨bits, held.kept framed apart, length, selected⟩

def BitAndClaim (banks : Banks b size) (slot : Option (Fin b)) (ids : List ℕ) (native : Native) (observed : Observed) : Prop :=
  lookup native 0 = some (booleanWord observed.isSome) ∧
    ∀ claim, observed = some (some claim) → ∃ i, slot = some i ∧ Witness (banks i) ids native claim

private theorem field (layout : NativeObserverScratch.Layout) (i : Fin 19) :
    Covered layout.region (footprint (layout.cell i).address) := by
  have same : (((layout.region.slice 0 19 (by decide) (by decide) (by decide)).cell i).address) =
      (layout.cell i).address := by rw [Region.slice_address, Nat.zero_add]; rfl
  rw [← same]
  exact Covered.cell layout.region 0 19 (by decide) (by decide) (by decide) i

theorem descriptor (layout : NativeObserverScratch.Layout) (i : Fin 16) : Covered layout.region (NativeGuardInstall.slotBytes layout.guard i) := by
  rw [NativeGuardInstall.slotBytes, layout.guard_slot]
  exact field layout _

theorem selection (layout : NativeObserverScratch.Layout) (mode : Mode) : Covered layout.region (mode.writes layout.guard) := by
  cases mode
  · exact ((descriptor layout 11).union (descriptor layout 12)).union
      ((descriptor layout 8).union ((descriptor layout 9).union (descriptor layout 13)))
  · exact descriptor layout 11

theorem scan_fields (layout : NativeObserverScratch.Layout) : Covered layout.region (counters layout.guard) :=
  (descriptor layout 14).union (descriptor layout 15)

private theorem stacked_union (a b c e f : Finset ℕ) :
    a ∪ (b ∪ ((c ∪ e) ∪ f)) ⊆ (c ∪ ((a ∪ b) ∪ f)) ∪ e := by
  intro byte seen
  simp only [Finset.mem_union] at seen ⊢
  tauto

private theorem move_frame (a b c : Finset ℕ) : a ∪ (b ∪ c) ⊆ (b ∪ (a ∪ c)) ∪ ∅ := by
  intro byte seen
  simp only [Finset.mem_union, Finset.notMem_empty, or_false] at seen ⊢
  tauto

private theorem move_equal (a b : Finset ℕ) : a ∪ b ⊆ (b ∪ a) ∪ ∅ := by
  intro byte member
  rcases Finset.mem_union.mp member with site | later
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ site)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ later)

private theorem select_clobbers : NativeObserverSelect.clobbers ⊆ clobbers := by decide
private theorem output_clobbers : NativeMaskOutput.clobbers ⊆ clobbers := by decide

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

structure Source (σ : LPSignature.{u,u,p,u}) where
  frame : SymbolicExecution.Frame σ
  equations : SymbolicExecution.Equations σ
  answer : Subst σ
  level : ℕ
  destination : SourceSyntax.Reg
  resolved : (frame.levels level).bindings.answer = some answer
  patterns : List (Term σ)

def Source.atoms (src : Source σ) := src.frame.store.occurrences
def Source.ids (src : Source σ) := src.atoms.map Prod.fst
def Source.operands (src : Source σ) := RootedObserverLayout.operands src.patterns src.atoms
def Source.request (src : Source σ) (pattern : Fin src.patterns.length) : NativeObserverBlock.Request σ :=
  ⟨src.frame, src.equations, src.patterns, pattern, src.level, src.destination, src.answer, src.resolved⟩
def Source.report (src : Source σ) (ins : Instruction src.patterns.length b) :=
  ins.op.observe (patterns := src.patterns) src.answer src.atoms

def Source.view (src : Source σ) {words : Array Word} (size : words.size = src.patterns.length + src.atoms.length)
    (p : Fin src.patterns.length) : NativeRootSlices.View words :=
  RootedObserverLayout.view src.patterns src.atoms words size p

def Source.table (src : Source σ) {words : Array Word} {rc : ℕ} (size : words.size = src.patterns.length + src.atoms.length) (roots : Region rc)
    (fit : words.size ≤ rc) : Region src.atoms.length :=
  NativeRootSlices.window roots src.patterns.length src.atoms.length (size ▸ fit)

def Source.handles (src : Source σ) {words : Array Word} (_size : words.size = src.patterns.length + src.atoms.length) : Array Word :=
  words.extract src.patterns.length (src.patterns.length + src.atoms.length)

def Source.tags (src : Source σ) {words : Array Word} (size : words.size = src.patterns.length + src.atoms.length)
    (pattern : Fin src.patterns.length) (i : Fin (src.view size pattern).occurrences.size) :=
  specification (src.answer.applyTerm src.patterns[pattern])
    (NativeGuardRegion.operand src.answer src.atoms (src.view size pattern).size i)

def Source.probes (src : Source σ) {words : Array Word} (size : words.size = src.patterns.length + src.atoms.length)
    (lhs : Fin src.patterns.length) (nc ec mc ac tc : ℕ) (graph : PackedTerms.Arena)
    (i : Fin (src.view size lhs).occurrences.size) :=
  CanProbe nc ec mc ac tc graph (src.view size lhs).needle (src.view size lhs).occurrences[i.val]

def Plan (src : Source σ) {words : Array Word} (size : words.size = src.patterns.length + src.atoms.length) (graph : PackedTerms.Arena)
    (nc ec mc ac tc : ℕ) : Instruction src.patterns.length b → Prop
  | .check lhs query => query.target < 2 ^ 64 → NativeGuardLoop.Plan query (src.tags size lhs)
      (src.probes size lhs nc ec mc ac tc graph) 0 query.target
  | .equal lhs rhs => CanProbe nc ec mc ac tc graph (src.view size lhs).needle (src.view size rhs).needle
  | .collect lhs _ => NativeCollectLoop.Plan (src.tags size lhs) (src.probes size lhs nc ec mc ac tc graph) 0

variable {nc ec mc ac tc rc : ℕ}

structure Geometry (src : Source σ) (words : Array Word) (size : words.size = src.patterns.length + src.atoms.length)
    (term : NativeTermArena.Layout nc ec) (map : Region mc) (layout : NativeObserverScratch.Layout)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc) (roots : Region rc) (fit : words.size ≤ rc)
    (banks : Banks b src.atoms.length) (image : NativeImage.View) (base : BitVec 48) : Prop where
  observe : NativeGuardState.Geometry term map layout.guard agenda trail (src.table size roots fit) image base
  scratch : NativeObserverScratch.Geometry layout term map agenda trail roots (src.table size roots fit)
  rootSpace : NativeBindingRootMemory.Geometry roots layout.rootDescriptor term map agenda trail image base
  apart : Separated roots layout.guard.region
  selectCode : ∀ mode : Mode, CodeApart image base (mode.writes layout.guard)
  outputCode : CodeApart image base (footprint layout.output.address)
  collect : ∀ slot, NativeCollectMemory.Geometry term map layout.guard agenda trail (src.table size roots fit)
    (banks slot) layout.output image base
  bankRoot : ∀ slot, Separated roots (banks slot)
  bankDesc : ∀ slot, Separated layout.rootDescriptor.region (banks slot)

variable {term : NativeTermArena.Layout nc ec} {map : Region mc}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {words : Array Word} {fit : words.size ≤ rc}
variable {layout : NativeObserverScratch.Layout} {graph : PackedTerms.Arena}
variable {image : NativeImage.View} {base : BitVec 48}

private theorem checkOnly (confirmed : Bool) :
    (if confirmed then some (none : Option Claim) else none).isSome = confirmed := by cases confirmed <;> rfl

private theorem checkNoClaim (confirmed : Bool) (claim : Claim) :
    (if confirmed then some (none : Option Claim) else none) ≠ some (some claim) := by
  cases confirmed <;> simp

/-- Execute the instruction selected by the tape and return
its exact branch bit and, for collection, a resident mask.
The scratch plan never supplies or assumes the verdict. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {start next exhausted malformed : ℕ} {before : Native}
    (src : Source σ) (symbols : UnifierHeaders.Symbols σ) (banks : Banks b src.atoms.length)
    (size : words.size = src.patterns.length + src.atoms.length)
    (decoded : PackedRootedMeaning.roots symbols graph words = some (src.operands.map src.answer.applyTerm))
    (mode : Mode) (ins : Instruction src.patterns.length b)
    (code : Placed image banks mode src.patterns.length src.atoms.length start next exhausted malformed ins)
    (point : At image before base start) (controls : Controls before)
    (input : Ready term map layout.rootDescriptor agenda trail roots words fit graph (src.view size ins.op.lhs) before mode)
    (space : Geometry src words size term map layout agenda trail roots fit banks image base)
    (room : 0 < ac) (plan : Plan src size graph nc ec mc ac tc ins) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps work header marks,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers ((work ∪ header) ∪ marks) before after ∧
      Writes term map layout.guard.solver agenda trail work ∧ Covered layout.region header ∧ WritesBank banks ins.bank marks ∧
      Stable term map layout.guard agenda trail (src.table size roots fit) graph (src.view size ins.op.lhs).needle
        (src.handles size) after ∧ Held layout.rootDescriptor roots words after ∧
      BitAndClaim banks ins.bank src.ids after (src.report ins) ∧ Nonempty (At image after base next) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  cases ins with
  | check lhs query =>
    let req := src.request lhs
    obtain ⟨after, steps, work, reported, ran, framed, writes, ready, root, sourceStep, bit, _, endpoint⟩ :=
      NativeObserverBlock.fetched_guard other extra vector req mode query symbols size decoded code point controls input
        space.observe space.rootSpace space.apart (space.selectCode mode) room plan
    let result := SymbolicExecution.guard src.answer src.atoms (query.check src.patterns[lhs])
    have applies := NativeGuardRegion.test_bit src.equations src.frame src.level src.destination query src.patterns[lhs]
      src.answer src.resolved
    have same := Except.ok.inj (sourceStep.symm.trans applies)
    have actual : lookup after 0 = some (booleanWord result) := by
      rw [same] at bit
      simpa [result, req, Source.request, Source.atoms, StoreInstructions.State.write, WordExecution.State.write] using bit
    have observation : BitAndClaim banks none src.ids after (src.report (.check (b := b) lhs query)) := by
      constructor
      · change lookup after 0 = some (booleanWord ((if result then some (none : Option Claim) else none).isSome))
        rw [checkOnly]
        exact actual
      · exact fun claim invalid => (checkNoClaim result claim invalid).elim
    exact ⟨after, steps, work, mode.writes layout.guard ∪ counters layout.guard, ∅, ran,
      framed.mono (Finset.Subset.refl _) (move_frame _ _ _), writes, (selection layout mode).union (scan_fields layout),
      rfl, ready, root, observation, endpoint⟩
  | equal lhs rhs =>
    let x := src.view size lhs
    let y := src.view size rhs
    obtain ⟨a, selected, checked, ready, held, ⟨atBody⟩⟩ :=
      NativeObserverSelect.fetched other extra vector mode layout.rootDescriptor x code.1 point controls graph input
        space.observe space.apart (space.selectCode mode)
    have left := (RootedObserverLayout.normalized symbols graph words src.patterns src.atoms src.answer decoded size lhs).left
    have right := (RootedObserverLayout.normalized symbols graph words src.patterns src.atoms src.answer decoded size rhs).left
    obtain ⟨after, steps, work, ran, framed, writes, ready, root, bit, endpoint⟩ :=
      NativeEqualityObserver.fetched other extra vector y.pattern code.2 atBody
        (controls.transport checked NativeObserverSelect.clobbers_data) ready held space.observe space.rootSpace
        space.apart room symbols _ _ left right plan
    let equal := decide (src.answer.applyTerm src.patterns[lhs] = src.answer.applyTerm src.patterns[rhs])
    have observation : BitAndClaim banks none src.ids after (src.report (.equal (b := b) lhs rhs)) := by
      constructor
      · change lookup after 0 = some (booleanWord ((if equal then some (none : Option Claim) else none).isSome))
        rw [checkOnly]
        exact bit
      · exact fun claim invalid => (checkNoClaim equal claim invalid).elim
    exact ⟨after, mode.cost + steps, work, mode.writes layout.guard, ∅,
      X86FuelPrefix.fetches_then _ _ before a after selected ran,
      (checked.trans framed).mono (Finset.union_subset select_clobbers (Finset.Subset.refl _)) (move_equal _ _),
      writes, selection layout mode, rfl, ready, root, observation, endpoint⟩
  | collect lhs bank =>
    let req := src.request lhs
    let destination := (banks bank).atWord 0
    obtain ⟨a, prepared, pointerFrame, address, ⟨atBlock⟩⟩ := NativeMaskOutput.fetched other extra vector
      layout.output destination code.1 point controls (NativeObserverScratch.Geometry.select_stack input) space.outputCode
    have ready := space.scratch.keep_select input pointerFrame
    obtain ⟨after, steps, work, marks, ran, framed, writes, marked, ready, root, answer, _, endpoint⟩ :=
      NativeObserverBlock.fetched_collect other extra vector req mode symbols size decoded code.2
        (show At image a base (start + 20) from atBlock) (controls.transport pointerFrame NativeMaskOutput.clobbers_data)
        ready (space.collect bank) space.rootSpace space.apart (space.selectCode mode)
        (space.bankRoot bank) (space.bankDesc bank) address (layout.output_select_apart mode) room (Nat.le_refl _) plan
    let result := SymbolicExecution.collect src.answer src.atoms src.patterns[lhs]
    have observation : BitAndClaim banks (some bank) src.ids after (src.report (.collect lhs bank)) := by
      change NativeCollectRegion.Answer _ _ _ _ _ result at answer
      change BitAndClaim banks (some bank) src.ids after (result.map some)
      cases computed : result with
      | none =>
        rw [computed] at answer
        exact ⟨answer, fun _ empty => nomatch empty⟩
      | some visible =>
        rw [computed] at answer
        obtain ⟨bit, bits, kept, width, exact⟩ := answer
        refine ⟨bit, fun claim h => ?_⟩
        have same := Option.some.inj (Option.some.inj h)
        subst claim
        exact ⟨bank, rfl, bits, kept.bits, width, exact⟩
    exact ⟨after, 3 + steps, work, (footprint layout.output.address ∪ mode.writes layout.guard) ∪ counters layout.guard,
      marks, X86FuelPrefix.fetches_then 3 _ before a after prepared ran,
      (pointerFrame.trans framed).mono (Finset.union_subset output_clobbers (Finset.Subset.refl _)) (stacked_union _ _ _ _ _),
      writes, (layout.covered.union (selection layout mode)).union (scan_fields layout), marked, ready, root, observation, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverStep

end
