module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverStep
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverCode

@[expose] public section

/-!
# A fetched run of an ordered observation tape

The first failed observer takes the refusal edge. Successful
collections leave distinct, resident masks whose actual
occurrence identities are recovered in source order. Later
trials cannot alter an earlier claim.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverTape

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls footprint)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered)
open NativeObserverStep (Plan Geometry Witness BitAndClaim clobbers clobbers_data handlers)
open NativeObserverInstruction (Instruction Banks)
open NativeObserverSelect (Ready Mode)
open NativeGuardState (Stable)
open NativeLiveRootEntry (Held)
open NativeSolverStep (Writes)
open ObserverTape (Claim Observed)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {n b oc : ℕ}

def banksUsed (code : List (Instruction n b)) : List (Fin b) := code.filterMap Instruction.bank

theorem allocated_distinct (source : List (ObserverTape.Op n)) (start : ℕ)
    (room : start + NativeObserverInstruction.count source ≤ b) :
    (banksUsed (NativeObserverInstruction.allocate source start room)).Nodup := by
  apply List.Nodup.of_map Fin.val
  rw [banksUsed, NativeObserverInstruction.allocate_banks]
  exact List.nodup_range'

def MaskWrites (banks : Banks b oc) (selected : List (Fin b)) (writes : Finset ℕ) : Prop :=
  ∀ byte ∈ writes, ∃ bank ∈ selected, ∃ cell : Fin oc, byte ∈ NativeCollectMemory.slotBytes (banks bank) cell

theorem MaskWrites.idle (banks : Banks b oc) (possible : List (Fin b)) : MaskWrites banks possible ∅ :=
  fun byte absent => (Finset.notMem_empty byte absent).elim

theorem MaskWrites.step {banks : Banks b oc} {op : Instruction n b} {code : List (Instruction n b)} {writes : Finset ℕ}
    (effect : NativeObserverStep.WritesBank banks op.bank writes) : MaskWrites banks (banksUsed (op :: code)) writes := by
  intro byte touched
  cases slot : op.bank with
  | none =>
    rw [slot] at effect
    have empty : writes = ∅ := effect
    exact (Finset.notMem_empty byte (empty ▸ touched)).elim
  | some bank =>
    rw [slot] at effect
    obtain ⟨i, atWord⟩ := effect byte touched
    exact ⟨bank, by simp [banksUsed, slot], i, atWord⟩

theorem MaskWrites.union {banks : Banks b oc} {op : Instruction n b} {code : List (Instruction n b)}
    {left right : Finset ℕ} (first : MaskWrites banks (banksUsed (op :: code)) left)
    (rest : MaskWrites banks (banksUsed code) right) :
    MaskWrites banks (banksUsed (op :: code)) (left ∪ right) := by
  intro byte member
  rcases Finset.mem_union.mp member with head | tail
  · exact first byte head
  · obtain ⟨bank, used, index, cell⟩ := rest byte tail
    refine ⟨bank, ?_, index, cell⟩
    cases pick : op.bank <;> simp_all [banksUsed]

theorem MaskWrites.absent {banks : Banks b oc} {chosen : List (Fin b)} {bytes : Finset ℕ}
    (writes : MaskWrites banks chosen bytes) {old : Fin b} (unused : old ∉ chosen)
    (separate : ∀ i j : Fin b, i ≠ j → Separated (banks i) (banks j)) (slot : Fin oc) :
    Disjoint (NativeCollectMemory.slotBytes (banks old) slot) bytes := by
  apply Finset.disjoint_left.mpr
  intro byte held touched
  obtain ⟨other, chosen, index, atWord⟩ := writes byte touched
  have different : old ≠ other := fun same => unused (same ▸ chosen)
  exact Finset.disjoint_left.mp (Covered.separate (separate old other different)
    (Covered.word (banks old) slot) (Covered.word (banks other) index)) held atWord

inductive Fitted (enough : Instruction n b → Prop) (reports : Instruction n b → Observed) :
    List (Instruction n b) → Prop
  | empty : Fitted enough reports []
  | cons {first rest} : enough first → ((reports first).isSome = true → Fitted enough reports rest) →
      Fitted enough reports (first :: rest)

theorem Fitted.of_all (enough : Instruction n b → Prop) (reports : Instruction n b → Observed)
    (code : List (Instruction n b)) (fits : ∀ i ∈ code, enough i) : Fitted enough reports code := by
  induction code with
  | nil => exact .empty
  | cons first rest ih =>
    exact .cons (fits first List.mem_cons_self) (fun _ => ih (fun i seen => fits i (List.mem_cons_of_mem _ seen)))

def Claims (banks : Banks b oc) (ids : List ℕ) (state : Native) (used : List (Fin b)) (claims : List Claim) : Prop :=
  List.Forall₂ (fun bank claim => Witness (banks bank) ids state claim) used claims

def Result (banks : Banks b oc) (ids : List ℕ) (used : List (Fin b)) (image : NativeImage.View) (base : BitVec 48)
    (accepted refused : ℕ) (state : Native) : Option (List Claim) → Prop
  | none => lookup state 0 = some 0 ∧ Nonempty (At image state base refused)
  | some claims => lookup state 0 = some 1 ∧ Claims banks ids state used claims ∧ Nonempty (At image state base accepted)

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

private theorem noBank {src : NativeObserverStep.Source σ} {op : Instruction src.patterns.length b}
    (known : src.report op = some none) : op.bank = none := by
  cases op with
  | check | equal => rfl
  | collect lhs bank =>
    let readout := SymbolicExecution.collect src.answer src.atoms src.patterns[lhs]
    change readout.map some = some none at known
    cases chosen : readout <;> rw [chosen] at known <;> cases known

private theorem observe_cons (src : NativeObserverStep.Source σ) (first : Instruction src.patterns.length b)
    (tail : List (Instruction src.patterns.length b)) :
    ObserverTape.observe src.answer src.atoms ((first :: tail).map Instruction.op) =
      (src.report first).bind fun claim => (ObserverTape.observe src.answer src.atoms (tail.map Instruction.op)).map
        (claim.toList ++ ·) := rfl

private theorem source_of_result (src : NativeObserverStep.Source σ) (code : List (Instruction src.patterns.length b)) :
    SymbolicTestCode.apply src.equations src.frame.store (code.map (fun ins => .perform (ins.op.goal (patterns := src.patterns))))
      (src.frame.levels src.level) =
        (ObserverTape.observe src.answer src.atoms (code.map Instruction.op)).map
          (fun seen => {src.frame.levels src.level with seen := (src.frame.levels src.level).seen ++ seen}) := by
  have exact := ObserverTape.observe_exact (patterns := src.patterns) (code.map Instruction.op) src.answer src.equations src.frame.store
    (src.frame.levels src.level) src.resolved
  simpa only [List.map_map, Function.comp_def, NativeObserverStep.Source.atoms] using exact

variable {nc ec mc ac tc rc : ℕ}
variable {term : NativeTermArena.Layout nc ec} {map : Region mc} {layout : NativeObserverScratch.Layout}
variable {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc}
variable {roots : Region rc} {words : Array Word} {fit : words.size ≤ rc} {graph : PackedTerms.Arena}
variable {image : NativeImage.View} {base : BitVec 48}

/- The guard's saved agenda and its non-count header words
survive a whole observation, including an early refusal. -/
structure Persistent (term : NativeTermArena.Layout nc ec) (layout : NativeObserverScratch.Layout)
    (agenda : NativeAgendaRecords.Layout ac) (graph : PackedTerms.Arena) (native : Native) : Prop where
  graphReady : NativeTermArena.Ready term graph native
  pool : X86PlacedMemory.Reads native (agenda.metadata.cell 1).address term.edges.pointer
  limit : X86PlacedMemory.Reads native (agenda.metadata.cell 2).address (BitVec.ofNat 64 ac)
  saved : X86PlacedMemory.Reads native (layout.guard.cell 10).address agenda.words.pointer

theorem Persistent.fromInput {before : Native}
    (input : NativeGuardInstall.Input term map layout.guard agenda trail layout.rootDescriptor roots graph words before) :
    Persistent term layout agenda graph before :=
  ⟨input.graphReady, input.aux.pool, input.aux.agendaLimit, input.savedAgenda⟩

private theorem Persistent.fromStable {before : Native} {n : ℕ} {table : Region n} {needle : Word} {handles : Array Word}
    (stable : Stable term map layout.guard agenda trail table graph needle handles before) :
    Persistent term layout agenda graph before :=
  ⟨stable.scratch.sourceReady, stable.scratch.pool, stable.scratch.agendaLimit, stable.scratch.saved 10 (by decide) (by decide)⟩

theorem Persistent.preserved {before after : Native} {regs : Finset Register}
    (persistent : Persistent term layout agenda graph before)
    (frame : X86StateFrame.Frame regs ∅ before after) : Persistent term layout agenda graph after :=
  ⟨persistent.graphReady.preserved frame, persistent.pool.preserved frame (by simp),
    persistent.limit.preserved frame (by simp), persistent.saved.preserved frame (by simp)⟩

def Entry (src : NativeObserverStep.Source σ) (size : words.size = src.patterns.length + src.atoms.length)
    (term : NativeTermArena.Layout nc ec) (map : Region mc) (layout : NativeObserverScratch.Layout)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc)
    (roots : Region rc) (fit : words.size ≤ rc) (graph : PackedTerms.Arena) (state : Native) :
    List (Instruction src.patterns.length b) → Mode → Prop
  | [], _ => Held layout.rootDescriptor roots words state ∧ lookup state 12 = some 0 ∧ lookup state 13 = some 1 ∧
    Persistent term layout agenda graph state
  | first :: _, mode => Ready term map layout.rootDescriptor agenda trail roots words fit graph (src.view size first.op.lhs) state mode

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem next_entry (src : NativeObserverStep.Source σ) (size : words.size = src.patterns.length + src.atoms.length)
    (code : List (Instruction src.patterns.length b)) {state : Native} {needle : Word}
    (held : Held layout.rootDescriptor roots words state)
    (ready : Stable term map layout.guard agenda trail (src.table size roots fit) graph needle (src.handles size) state) :
    Entry src size term map layout agenda trail roots fit graph state code .reuse := by
  cases code with
  | nil => exact ⟨held, ready.scratch.zero, ready.scratch.one, Persistent.fromStable ready⟩
  | cons first rest => exact .reuse needle held ready

private theorem branch_subset : NativeObserverCode.branchClobbers ⊆ clobbers := by decide
private theorem branch_data : NativeObserverCode.branchClobbers ⊆ dataRegisters := by decide

private theorem join_bytes (a b c d e f : Finset ℕ) :
    ((a ∪ b) ∪ c) ∪ ((d ∪ e) ∪ f) ⊆ ((a ∪ d) ∪ (b ∪ e)) ∪ (c ∪ f) := by
  intro byte touched
  simp only [Finset.mem_union] at touched ⊢
  tauto

omit [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
private theorem keep_claim {src : NativeObserverStep.Source σ} {size : words.size = src.patterns.length + src.atoms.length}
    {banks : Banks b src.atoms.length}
    (space : Geometry src words size term map layout agenda trail roots fit banks image base)
    (bankFrame : ∀ i : Fin b, Separated (banks i) layout.region)
    (apart : ∀ i j : Fin b, i ≠ j → Separated (banks i) (banks j))
    {oldState newState : Native} {regs : Finset Register} {work header marks : Finset ℕ}
    (frame : X86StateFrame.Frame regs ((work ∪ header) ∪ marks) oldState newState)
    (actually : Writes term map layout.guard.solver agenda trail work) (localWrites : Covered layout.region header)
    {used : List (Fin b)} (mask : MaskWrites banks used marks) {i : Fin b} (before : i ∉ used) {claim : Claim}
    (witness : Witness (banks i) src.ids oldState claim) : Witness (banks i) src.ids newState claim := by
  apply witness.kept frame
  intro slot
  exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨
    ((space.collect i).mask_avoids slot).kept actually,
    Covered.separate (bankFrame i) (Covered.word (banks i) slot) localWrites⟩,
    mask.absent before apart slot⟩

/-- A complete fetched run agrees with the source TEST
tape, and all claims are still resident when it succeeds.
Only observations on the admitted prefix need fitting scratch. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {accepted refused exhausted malformed : ℕ}
    (src : NativeObserverStep.Source σ) (symbols : UnifierHeaders.Symbols σ) (banks : Banks b src.atoms.length)
    (size : words.size = src.patterns.length + src.atoms.length)
    (decoded : PackedRootedMeaning.roots symbols graph words = some (src.operands.map src.answer.applyTerm))
    (space : Geometry src words size term map layout agenda trail roots fit banks image base)
    (bankFrame : ∀ i : Fin b, Separated (banks i) layout.region)
    (bankApart : ∀ i j : Fin b, i ≠ j → Separated (banks i) (banks j))
    (room : 0 < ac) (code : List (Instruction src.patterns.length b)) (uniques : (banksUsed code).Nodup)
    (plans : Fitted (Plan src size graph nc ec mc ac tc) src.report code)
    (mode : Mode) (start : ℕ) {before : Native}
    (placed : NativeObserverCode.Placed image banks src.patterns.length src.atoms.length accepted refused exhausted malformed code mode start)
    (point : At image before base start) (controls : Controls before)
    (input : Entry src size term map layout agenda trail roots fit graph before code mode) :
    let outcome := ObserverTape.observe src.answer src.atoms (code.map Instruction.op)
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after steps work header marks,
      (X86FuelPrefix.fetches steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers ((work ∪ header) ∪ marks) before after ∧
      Writes term map layout.guard.solver agenda trail work ∧ Covered layout.region header ∧ MaskWrites banks (banksUsed code) marks ∧
      Held layout.rootDescriptor roots words after ∧ lookup after 12 = some 0 ∧ lookup after 13 = some 1 ∧
      Persistent term layout agenda graph after ∧
      Result banks src.ids (banksUsed code) image base accepted refused after outcome ∧
      SymbolicTestCode.apply src.equations src.frame.store (code.map (fun ins => .perform (ins.op.goal (patterns := src.patterns))))
        (src.frame.levels src.level) = outcome.map
          (fun claims => {src.frame.levels src.level with seen := (src.frame.levels src.level).seen ++ claims}) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  induction code generalizing mode start before with
  | nil =>
    obtain ⟨held, zero, one, persistent⟩ := input
    obtain ⟨after, ran, framed, bit, endpoint⟩ := NativeResolveTest.fetched_return other extra vector point 0 1 placed
    have retained : Held layout.rootDescriptor roots words after :=
      ⟨held.descriptor.kept framed (by simp) (by simp), held.words.preserved framed⟩
    exact ⟨after, 2, ∅, ∅, ∅, ran, framed.mono (by decide) (Finset.empty_subset _), .idle,
      Covered.empty _, MaskWrites.idle _ _, retained, (framed.lookup 12 (by decide)).trans zero,
      (framed.lookup 13 (by decide)).trans one, persistent.preserved framed, ⟨bit, .nil, endpoint⟩, source_of_result src []⟩
  | cons first tail ih =>
    cases plans with
    | cons here more =>
      obtain ⟨body, decision, suffix⟩ := placed
      obtain ⟨a, fetchedSteps, work, header, marks, ran, framed, writes, saved, touched, stable, held, known, ⟨atDecision⟩⟩ :=
        NativeObserverStep.fetched other extra vector src symbols banks size decoded mode first body point controls input space room here
      obtain ⟨middle, branched, fork, bit, route⟩ := NativeObserverCode.fetched_branch other extra vector decision atDecision
        (src.report first).isSome known.1 stable.scratch.zero
      have leading : X86StateFrame.Frame clobbers ((work ∪ header) ∪ marks) before middle :=
        (framed.trans fork).mono (Finset.union_subset (Finset.Subset.refl _) branch_subset) (by rw [Finset.union_empty])
      have spent := X86FuelPrefix.fetches_then fetchedSteps 2 before a middle ran branched
      have stableMid := stable.preserved fork (by decide) (by decide) (by decide)
      have heldMid : Held layout.rootDescriptor roots words middle :=
        ⟨held.descriptor.kept fork (by simp) (by simp), held.words.preserved fork⟩
      cases found : src.report first with
      | none =>
        rw [found] at bit route
        have stops : Result banks src.ids (banksUsed (first :: tail)) image base accepted refused middle
            (ObserverTape.observe src.answer src.atoms ((first :: tail).map Instruction.op)) := by
          rw [observe_cons, found]
          exact ⟨bit, route⟩
        exact ⟨middle, fetchedSteps + 2, work, header, marks, spent, leading, writes, saved,
          MaskWrites.step touched, heldMid, stableMid.scratch.zero, stableMid.scratch.one, Persistent.fromStable stableMid,
          stops, source_of_result src (first :: tail)⟩
      | some claim =>
        have tailUnique : (banksUsed tail).Nodup := by
          cases slot : first.bank <;> simp_all [banksUsed]
        have cert : Fitted (Plan src size graph nc ec mc ac tc) src.report tail := more (by rw [found]; rfl)
        rw [found] at route
        obtain ⟨atTail⟩ := route
        obtain ⟨after, restSteps, nextWork, nextHeaders, nextMarks, remainder, finalFrame, nextWrites, finalHeader, finalMasks,
          root, zero, one, persistent, answer, _⟩ :=
          ih tailUnique cert .reuse (NativeObserverCode.following mode start first) suffix (by exact atTail)
            (controls.transport leading clobbers_data) (next_entry src size tail heldMid stableMid)
        have whole : X86StateFrame.Frame clobbers (((work ∪ nextWork) ∪ (header ∪ nextHeaders)) ∪ (marks ∪ nextMarks)) before after :=
          (leading.trans finalFrame).mono (Finset.union_subset (Finset.Subset.refl _) (Finset.Subset.refl _)) (join_bytes _ _ _ _ _ _)
        have exact : Result banks src.ids (banksUsed (first :: tail)) image base accepted refused after
            (ObserverTape.observe src.answer src.atoms ((first :: tail).map Instruction.op)) := by
          rw [observe_cons, found]
          change Result banks src.ids (banksUsed (first :: tail)) image base accepted refused after
            ((ObserverTape.observe src.answer src.atoms (tail.map Instruction.op)).map (claim.toList ++ ·))
          cases final : ObserverTape.observe src.answer src.atoms (tail.map Instruction.op) with
          | none =>
            rw [final] at answer
            exact answer
          | some claims =>
            rw [final] at answer
            obtain ⟨bit, physical, endpoint⟩ := answer
            refine ⟨bit, ?_, endpoint⟩
            cases claim with
            | none =>
              have absent : first.bank = none := noBank found
              simpa only [banksUsed, List.filterMap_cons, absent, Option.toList_none, List.nil_append] using physical
            | some visible =>
              obtain ⟨bank, owns, selected⟩ := known.2 visible found
              have distinct : (bank :: banksUsed tail).Nodup := by
                simpa only [banksUsed, List.filterMap_cons, owns] using uniques
              have prior := (List.nodup_cons.mp distinct).1
              have all := finalFrame
              have safe := keep_claim space bankFrame bankApart all nextWrites finalHeader finalMasks prior
                (selected.kept fork (by intro _; simp))
              have combined : Claims banks src.ids after (bank :: banksUsed tail) (visible :: claims) :=
                List.Forall₂.cons safe physical
              simpa only [banksUsed, List.filterMap_cons, owns, Option.toList_some, List.singleton_append] using
                combined
        exact ⟨after, fetchedSteps + 2 + restSteps, work ∪ nextWork, header ∪ nextHeaders, marks ∪ nextMarks,
          X86FuelPrefix.fetches_then _ _ before middle after spent remainder, whole, .union writes nextWrites, saved.union finalHeader,
          (MaskWrites.step touched).union finalMasks, root, zero, one, persistent, exact, source_of_result src (first :: tail)⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverTape

end
