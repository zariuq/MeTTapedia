module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeLiteralBlock
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeResolveLeaf

/-!
# Reinitialize a resolver workspace without copying the graph

The same initialized term prefix can be used for every
alternative. A new attempt installs its lengths, empty
binding trail, and original rooted operands. Stale records
outside these lengths are not read or cleared.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeLeafReset

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Reads CodeApart footprint)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativeBindingSelection (Separated)
open NativeBindingRootMemory (Covered External)
open NativeLiveRootEntry (Descriptor)
open NativeLiteralBlock (Block sequence touched cost)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

structure Workspace (nc ec mc ac tc rc : ℕ) where
  term : NativeTermArena.Layout nc ec
  map : Region mc
  desk : Descriptor
  agenda : NativeAgendaRecords.Layout ac
  trail : NativeAgendaRecords.Layout tc
  roots : Region rc
  terms : PackedTerms.Arena
  values : Array Word
  fit : values.size ≤ rc
  agendaSize : ℕ

variable {nc ec mc ac tc rc : ℕ}
local notation "W" => Workspace nc ec mc ac tc rc

def Workspace.tableWords (w : W) : List (Fin 18 × Word) :=
  let v := NativeSubstitutionFrame.values w.term w.map w.terms
  [(0, v 0), (1, v 1), (2, v 2), (3, v 3), (4, v 4), (5, v 5), (6, v 6),
    (7, w.trail.words.pointer), (16, w.roots.atWord 0), (17, BitVec.ofNat 64 w.values.size)]

def Workspace.descriptor (w : W) : Block :=
  ⟨18, w.desk, w.tableWords, by
    change ([0, 1, 2, 3, 4, 5, 6, 7, 16, 17] : List (Fin 18)).Nodup
    decide +kernel⟩

def Workspace.agendaMeta (w : W) : Block :=
  ⟨3, w.agenda.metadata, [(0, BitVec.ofNat 64 w.agendaSize), (1, w.term.edges.pointer), (2, BitVec.ofNat 64 ac)], by
    change ([0, 1, 2] : List (Fin 3)).Nodup
    decide +kernel⟩

def Workspace.trailMeta (w : W) : Block :=
  ⟨3, w.trail.metadata, [(0, 0), (2, BitVec.ofNat 64 tc)], by
    change ([0, 2] : List (Fin 3)).Nodup
    decide +kernel⟩

def Workspace.operand (w : W) (i : Fin w.values.size) : Fin rc × Word :=
  (⟨i.val, i.isLt.trans_le w.fit⟩, w.values[i])

def Workspace.vector (w : W) (short : 8 * rc ≤ 2 ^ 31) : Block :=
  ⟨rc, ⟨w.roots.pointer, w.roots.aligned, w.roots.area, short⟩, (List.finRange w.values.size).map w.operand, by
    rw [List.map_map]
    apply List.Nodup.map
    · intro a b same
      exact Fin.ext (congrArg (fun i : Fin rc => i.val) same)
    · exact List.nodup_finRange _⟩

def Workspace.blocks (w : W) (short : 8 * rc ≤ 2 ^ 31) : List Block :=
  [w.descriptor, w.agendaMeta, w.trailMeta, w.vector short]

def Workspace.emit (w : W) (short : 8 * rc ≤ 2 ^ 31) := sequence (w.blocks short)
def Workspace.bytes (w : W) (short : 8 * rc ≤ 2 ^ 31) := touched (w.blocks short)
def Workspace.steps (w : W) (short : 8 * rc ≤ 2 ^ 31) := cost (w.blocks short)

theorem Workspace.reset_cost (w : W) (short : 8 * rc ≤ 2 ^ 31) :
    w.steps short = 34 + 2 * w.values.size := by
  simp only [Workspace.steps, Workspace.blocks, NativeLiteralBlock.cost, Block.instructions,
    Workspace.descriptor, Workspace.tableWords, Workspace.agendaMeta, Workspace.trailMeta, Workspace.vector,
    List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  omega

def Workspace.Scratch (w : W) (state : Native) : Prop :=
  NativeResolveLeaf.Scratch w.term w.map w.desk w.agenda w.trail w.roots w.terms #[] w.values state

structure Workspace.Input (w : W) (state : Native) : Prop where
  graph : NativeTermArena.Ready w.term w.terms state
  stack : lookup state 4 = some w.desk.solver.substitution.pointer

theorem Workspace.Input.kept {w : W} {before after : Native} {regs : Finset Register} {bytes : Finset ℕ}
    (ready : w.Input before) (frame : X86StateFrame.Frame regs bytes before after) (stack : key (4 : Fin 16) ∉ regs)
    (nodes : ∀ i j, Disjoint (footprint ((w.term.record i).cell j).address) bytes)
    (edges : ∀ i, Disjoint (footprint ((w.term.child i).cell 0).address) bytes) : w.Input after :=
  ⟨ready.graph.kept frame nodes edges, (frame.lookup 4 stack).trans ready.stack⟩

private theorem block_covered (b : Block) {n : ℕ} {region : Region n}
    (known : ∀ i v, (i, v) ∈ b.changes → Covered region (footprint (b.bank.cell i).address)) :
    Covered region b.writes := by
  intro byte hit
  obtain ⟨i, v, found, placed⟩ := NativeLiteralBlock.written_at b.bank hit
  exact known i v found byte placed

theorem Workspace.descriptorCovered (w : W) : Covered w.desk.region w.descriptor.writes :=
  block_covered w.descriptor (fun i _ _ => Covered.field w.desk i)

theorem Workspace.agendaCovered (w : W) : Covered w.agenda.words w.agendaMeta.writes :=
  block_covered w.agendaMeta (fun i _ _ => Covered.metadata w.agenda i)

theorem Workspace.trailCovered (w : W) : Covered w.trail.words w.trailMeta.writes :=
  block_covered w.trailMeta (fun i _ _ => Covered.metadata w.trail i)

theorem Workspace.vectorCovered (w : W) (short : 8 * rc ≤ 2 ^ 31) : Covered w.roots (w.vector short).writes := by
  refine block_covered (w.vector short) (fun i _ _ => ?_)
  have same : ((w.vector short).bank.cell i).address = ((w.roots.wordCell i).cell 0).address := by
    simp only [Region.wordCell, Region.slice_address, Fin.val_zero, Nat.add_zero]
    rfl
  rw [same]
  exact Covered.word w.roots i

variable {w : W} {image : NativeImage.View} {base : BitVec 48}

theorem Workspace.separated (w : W) (short : 8 * rc ≤ 2 ^ 31)
    (space : NativeBindingMemory.Geometry w.term w.map w.desk.solver w.agenda w.trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry w.roots w.desk w.term w.map w.agenda w.trail image base) :
    (w.blocks short).Pairwise (fun a b => Disjoint a.writes b.writes) := by
  simp only [Workspace.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, ?_, ?_, fun _ falsehood => falsehood.elim, .nil⟩
  · intro other h
    rcases h with rfl | rfl | rfl
    · exact Covered.separate rootSpace.descriptor.agenda w.descriptorCovered w.agendaCovered
    · exact Covered.separate rootSpace.descriptor.trail w.descriptorCovered w.trailCovered
    · exact Covered.separate rootSpace.rootFrame.symm w.descriptorCovered (w.vectorCovered short)
  · intro other h
    rcases h with rfl | rfl
    · exact Covered.separate space.trailAgenda.symm w.agendaCovered w.trailCovered
    · exact Covered.separate rootSpace.rootSpace.agenda.symm w.agendaCovered (w.vectorCovered short)
  · rintro _ rfl
    exact Covered.separate rootSpace.rootSpace.trail.symm w.trailCovered (w.vectorCovered short)

theorem Workspace.keeps_graph (w : W) (short : 8 * rc ≤ 2 ^ 31)
    (space : NativeBindingMemory.Geometry w.term w.map w.desk.solver w.agenda w.trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry w.roots w.desk w.term w.map w.agenda w.trail image base) :
    (∀ i j, Disjoint (footprint ((w.term.record i).cell j).address) (w.bytes short)) ∧
    (∀ i, Disjoint (footprint ((w.term.child i).cell 0).address) (w.bytes short)) := by
  refine ⟨fun i j => NativeLiteralBlock.apart_touched ?_, fun i => NativeLiteralBlock.apart_touched ?_⟩
  · intro block h
    simp only [Workspace.blocks, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact Covered.separate rootSpace.descriptor.nodes.symm (Covered.node w.term i j) w.descriptorCovered
    · exact Covered.separate space.substitute.agendaNode.symm (Covered.node w.term i j) w.agendaCovered
    · exact Covered.separate space.trailNode.symm (Covered.node w.term i j) w.trailCovered
    · exact Covered.separate rootSpace.rootSpace.nodes.symm (Covered.node w.term i j) (w.vectorCovered short)
  · intro block h
    simp only [Workspace.blocks, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact Covered.separate rootSpace.descriptor.edges.symm (Covered.edge w.term i) w.descriptorCovered
    · exact Covered.separate space.substitute.agendaEdge.symm (Covered.edge w.term i) w.agendaCovered
    · exact Covered.separate space.trailEdge.symm (Covered.edge w.term i) w.trailCovered
    · exact Covered.separate rootSpace.rootSpace.edges.symm (Covered.edge w.term i) (w.vectorCovered short)

theorem Workspace.keeps_agenda (w : W) (short : 8 * rc ≤ 2 ^ 31) (depth : ℕ)
    (space : NativeBindingMemory.Geometry w.term w.map w.desk.solver w.agenda w.trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry w.roots w.desk w.term w.map w.agenda w.trail image base) :
    NativeAgendaFloor.Keeps w.agenda depth (w.bytes short) := by
  intro i _ col
  apply NativeLiteralBlock.apart_touched
  intro block h
  simp only [Workspace.blocks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Covered.separate rootSpace.descriptor.agenda.symm (Covered.record w.agenda i col) w.descriptorCovered
  · apply NativeLiteralBlock.apart
    intro field value _
    have inside := i.isLt
    exact (w.agenda.words.slices_disjoint 0 3 (3 * (i.val + 1)) 3 (by decide) (by decide)
      (by omega) (by omega) (by decide) (by decide) (by omega) field col).symm
  · exact Covered.separate space.trailAgenda.symm (Covered.record w.agenda i col) w.trailCovered
  · exact Covered.separate rootSpace.rootSpace.agenda.symm (Covered.record w.agenda i col) (w.vectorCovered short)

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (w : W) (short : 8 * rc ≤ 2 ^ 31) {start : ℕ} {before : Native}
    (space : NativeBindingMemory.Geometry w.term w.map w.desk.solver w.agenda w.trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry w.roots w.desk w.term w.map w.agenda w.trail image base)
    (ready : w.Input before) (point : At image before base start) (controls : Controls before)
    (extent : start + (w.emit short).length ≤ image.size) (code : Code image start (w.emit short))
    (safe : CodeApart image base (w.bytes short)) :
    letI : OtherOpcodeHandlers := X86IndexedAddress.handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (w.steps short)).run before = .ok () after ∧
      X86StateFrame.Frame NativeLiteralBlock.clobbers (w.bytes short) before after ∧
      w.Scratch after ∧ Reads after (w.agenda.header.cell 0).address (BitVec.ofNat 64 w.agendaSize) ∧
      Nonempty (At image after base (start + (w.emit short).length)) := by
  obtain ⟨after, ran, framed, stored, endpoint⟩ :=
    NativeLiteralBlock.fetched_sequence other extra vector (w.blocks short) point controls extent code
      (w.separated short space rootSpace) safe
  have table : ∀ (i : Fin 18) v, (i, v) ∈ w.tableWords → Reads after (w.desk.cell i).address v :=
    stored w.descriptor (by simp [Workspace.blocks])
  have agenda : ∀ (i : Fin 3) v, (i, v) ∈ w.agendaMeta.changes → Reads after (w.agenda.metadata.cell i).address v :=
    stored w.agendaMeta (by simp [Workspace.blocks])
  have trail : ∀ (i : Fin 3) v, (i, v) ∈ w.trailMeta.changes → Reads after (w.trail.metadata.cell i).address v :=
    stored w.trailMeta (by simp [Workspace.blocks])
  have roots := stored (w.vector short) (by simp [Workspace.blocks])
  have input := ready.kept framed (by decide) (w.keeps_graph short space rootSpace).1 (w.keeps_graph short space rootSpace).2
  have physicalRoot : NativeSubstLeaf.MapReady w.roots w.values after := by
    refine ⟨w.fit, fun i => ?_⟩
    have found : w.operand i ∈ (w.vector short).changes :=
      List.mem_map_of_mem (List.mem_finRange i)
    have word := roots _ _ found
    change Reads after ((w.vector short).bank.cell (w.operand i).1).address (w.operand i).2 at word
    simp only [Region.wordCell, Region.slice_address, Fin.val_zero, Nat.add_zero]
    exact word
  have metadata : NativeLiveRootEntry.Metadata w.desk w.roots w.values.size after :=
    ⟨table 16 _ (by simp [Workspace.tableWords]),
      table 17 _ (by simp [Workspace.tableWords])⟩
  refine ⟨after, ran, framed, ⟨input.graph, ⟨input.stack, ?_⟩, ?_, ?_, ⟨metadata, physicalRoot⟩⟩,
    agenda 0 _ List.mem_cons_self, endpoint⟩
  · intro field
    rw [w.desk.solver.substitution_cell, w.desk.cell_of_solver]
    fin_cases field <;> exact table _ _ (by simp [Workspace.tableWords])
  · exact ⟨by simp, trail 0 0 List.mem_cons_self, fun i => Fin.elim0 i⟩
  · refine ⟨agenda 1 _ (List.mem_cons_of_mem _ List.mem_cons_self),
      agenda 2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      trail 2 _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    rw [show (w.desk.solver.cell 7).address = (w.desk.cell 7).address from w.desk.cell_of_solver 7]
    exact table 7 _ (by simp [Workspace.tableWords])

end Mettapedia.Machines.TIsa.StoreInstructions.NativeLeafReset
