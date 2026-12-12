module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlaced

/-!
# Immutable snapshot and branch-local data during indexed search

The posting directory and occurrence store are shared.
One level owns its cursor, its use cells, and its live
equation prefix. Deeper levels can reuse the remaining
arena space but cannot overwrite what the parent will
use on return.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan

open Mettapedia.Logic.LP
open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedMemory (CodeApart Reads footprint)
open NativeRoleGate (Ports WordAt)
open PackedEquations (Arena)
open FiringPremiseTape (Entry)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {cap postCap dirCap : ℕ}
variable {shared : Shared σ cap postCap dirCap} {size : ℕ} {root : WordAt slot} {uses : Ports slot}

structure Shared.Resident (shared : Shared σ cap postCap dirCap) (state : Native) : Prop where
  occurrences : shared.placement.Ready state
  directory : NativePostingOpen.Directory shared.directory shared.index state
  postings : NativePostingWindow.Resident shared.postings shared.index state

def Shared.pair (shared : Shared σ cap postCap dirCap) (i : Fin shared.index.directory.size) :
    NativePostingOpen.Pair :=
  NativePostingOpen.pairAt shared.directory i.val (by have := i.isLt; have := shared.dirFits; omega)

structure Shared.Apart (shared : Shared σ cap postCap dirCap) (bytes : Finset ℕ) : Prop where
  occurrences : shared.placement.Apart bytes
  directory : ∀ (i : Fin shared.index.directory.size) (field : Fin 2),
    Disjoint (footprint ((shared.pair i).cell field).address) bytes
  postings : ∀ i : Fin postCap, Disjoint (footprint ((shared.postings.wordCell i).cell 0).address) bytes

theorem Shared.Apart.mono {a b : Finset ℕ} (apart : shared.Apart b) (contained : a ⊆ b) :
    shared.Apart a :=
  ⟨apart.occurrences.mono contained, fun i field => (apart.directory i field).mono_right contained,
    fun i => (apart.postings i).mono_right contained⟩

theorem Shared.Resident.kept {before after : Native} {regs : Finset Register} {bytes : Finset ℕ}
    (resident : shared.Resident before) (frame : X86StateFrame.Frame regs bytes before after)
    (apart : shared.Apart bytes) : shared.Resident after :=
  ⟨resident.occurrences.kept frame apart.occurrences,
    ⟨shared.dirFits, fun i => (resident.directory.offset i).preserved frame (apart.directory i 0),
      fun i => (resident.directory.count i).preserved frame (apart.directory i 1)⟩,
    resident.postings.kept frame apart.postings⟩

structure Local (shared : Shared σ cap postCap dirCap) (root : WordAt slot) (uses : Ports slot)
    (arena : Arena) (parent : Word) (entry : Entry σ) (state : Native) : Prop where
  head : Reads state root.cell.address parent
  uses : uses.Represents state entry
  records : NativeEquationAppend.Represents shared.bank arena state
  binding : PackedEquations.Symbolic.Represents shared.codes arena parent entry.bindings

def Plan.finalSize : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → ℕ
  | _, _, _, .leaf size _ _ => size
  | _, _, _, .next _ child => child.finalSize

def Plan.depth : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → ℕ
  | _, _, _, .leaf .. => 0
  | _, _, _, .next _ child => 1 + child.depth

theorem Plan.final_size (plan : Plan shared size root uses) : plan.finalSize = size + plan.depth := by
  induction plan with
  | leaf => simp [Plan.finalSize, Plan.depth]
  | next _ _ tail => simp only [Plan.finalSize, Plan.depth, tail, Nat.add_assoc]

def Plan.observes (plan : Plan shared size root uses) (source : Arena) (firstTip : Word)
    (entry : Entry σ) (state : Native) : Prop :=
  ∃ arena parent, arena.size = plan.finalSize ∧
    NativeBacktrackArena.Branch source firstTip arena parent ∧
    Local shared plan.lastRoot plan.lastUses arena parent entry state

theorem Plan.observed_tip (plan : Plan shared size root uses) {source : Arena} {firstTip : Word}
    {entry : Entry σ} {state : Native} (same : source.size = size) (nonempty : 0 < plan.depth)
    (observed : plan.observes source firstTip entry state) :
    ∃ arena parent, NativeBacktrackArena.Extends source arena ∧
      parent = BitVec.ofNat 64 arena.size ∧ Local shared plan.lastRoot plan.lastUses arena parent entry state := by
  obtain ⟨arena, parent, final, branch, read⟩ := observed
  rw [plan.final_size] at final
  exact ⟨arena, parent, branch.history, branch.tip_of_growth (by omega), read⟩

def Plan.clobbersWith (finish : Finset Register) :
    {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → Finset Register
  | _, _, _, .leaf .. => {.rip} ∪ finish
  | _, _, _, .next _ child => NativePortEnter.clobbers ∪ NativePortLoop.clobbers (child.clobbersWith finish)

theorem Plan.clobbersWith_data (plan : Plan shared size root uses) {finish : Finset Register}
    (data : finish ⊆ dataRegisters) : plan.clobbersWith finish ⊆ dataRegisters := by
  induction plan with
  | leaf =>
    exact Finset.union_subset (by decide) data
  | next _ _ inner =>
    exact Finset.union_subset NativePortEnter.clobbers_data (NativePortLoop.clobbers_data inner)

abbrev Plan.clobbers (plan : Plan shared size root uses) := plan.clobbersWith ∅
theorem Plan.clobbers_data (plan : Plan shared size root uses) : plan.clobbers ⊆ dataRegisters :=
  plan.clobbersWith_data (Finset.empty_subset _)

inductive SpaceWith (finish : Finset ℕ) (image : NativeImage.View) (base : BitVec 48) :
    {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → Prop
  | leaf {size : ℕ} {root : WordAt slot} {uses : Ports slot} :
      SpaceWith finish image base (Plan.leaf (shared := shared) size root uses)
  | next {size : ℕ} {root : WordAt slot} {uses : Ports slot} {depth : Depth shared size root uses}
      {child : Plan shared (size + 1) depth.target (uses.add depth.mark depth.role)}
      (opening : ∀ (arena : Arena) (same : arena.size = size), NativePortEnter.Apart (depth.port arena same))
      (openCode : CodeApart image base (NativePortEnter.bytes depth.referencePort))
      (trial : ∀ (arena : Arena) (same : arena.size = size) (parent : Word),
        NativePortScope.Geometry (depth.port arena same) parent image base)
      (preserved : ∀ (arena : Arena) (same : arena.size = size),
        NativePortScope.Apart (depth.port arena same) (child.writesWith finish))
      (children : SpaceWith finish image base child) :
      SpaceWith finish image base (Plan.next depth child)

abbrev Space (image : NativeImage.View) (base : BitVec 48) (plan : Plan shared size root uses) :=
  SpaceWith ∅ image base plan

end Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan
