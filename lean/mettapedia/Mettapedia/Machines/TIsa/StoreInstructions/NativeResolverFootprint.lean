module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeLeafReset

/-!
# Static storage bounds for a repeatedly invoked solver

Individual branches can allocate different amounts of
scratch. A single enclosing search can reserve one
region per kind of storage. The agenda part of that
region starts after the leaf's live records, rather
than at the beginning of the equation arena.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeResolverFootprint

open NativeArenaGeometry (Region)
open NativeBindingRootMemory (Covered)
open NativeAgendaFloor (Keeps)
open NativeSolverStep (Writes)
open X86PlacedMemory (footprint)
open NativeSubstitutionMemory (Includes nodeBytes edgeBytes mapBytes)

variable {nc ec mc ac tc rc : ℕ}

def slab {capacity : ℕ} (region : Region capacity) : Finset ℕ :=
  Finset.univ.biUnion fun i : Fin capacity => footprint ((region.wordCell i).cell 0).address

theorem covered_subset {capacity : ℕ} {region : Region capacity} {effects : Finset ℕ} (known : Covered region effects) :
    effects ⊆ slab region := by
  intro byte touched
  obtain ⟨i, here⟩ := known byte touched
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, here⟩

def agendaSuffix (agenda : NativeAgendaRecords.Layout ac) (floor : ℕ) : Finset ℕ :=
  NativeBindingPublish.header agenda ∪
    ((Finset.univ.filter fun i : Fin ac => floor ≤ i.val).biUnion fun i =>
      Finset.univ.biUnion fun col : Fin 3 => footprint ((agenda.record i).cell col).address)

theorem agendaApart (agenda : NativeAgendaRecords.Layout ac) (floor : ℕ) : Keeps agenda floor (agendaSuffix agenda floor) := by
  intro i before col
  refine Finset.disjoint_union_right.mpr ⟨NativeAgendaFloor.header _ _ i before col, ?_⟩
  apply Finset.disjoint_left.mpr
  intro byte owned changed
  obtain ⟨k, late, fields⟩ := Finset.mem_biUnion.mp changed
  obtain ⟨j, _, cell⟩ := Finset.mem_biUnion.mp fields
  have above := (Finset.mem_filter.mp late).2
  exact Finset.disjoint_left.mp (agenda.records_apart i k (before.trans_le above) col j) owned cell

def graph (term : NativeTermArena.Layout nc ec) (map : Region mc) (frame : NativeSubstitutionFrame.Table) : Finset ℕ :=
  (slab term.nodes ∪ slab term.edges) ∪ (slab map ∪ NativeSubstitutionFrame.mutableBytes frame)

theorem graph_subset {term : NativeTermArena.Layout nc ec} {map : Region mc} {frame : NativeSubstitutionFrame.Table}
    {bytes : Finset ℕ} (effect : Includes term map frame bytes) : bytes ⊆ graph term map frame := by
  intro byte touch
  rw [graph, Finset.mem_union, Finset.mem_union, Finset.mem_union]
  rcases effect byte touch with ⟨i, j, wrote⟩ | ⟨i, wrote⟩ | ⟨i, wrote⟩ | wrote
  · exact Or.inl (Or.inl (covered_subset (Covered.node term i j) wrote))
  · exact Or.inl (Or.inr (covered_subset (Covered.edge term i) wrote))
  · exact Or.inr (Or.inl (covered_subset (Covered.word map i) wrote))
  · exact Or.inr (Or.inr wrote)

def solver (term : NativeTermArena.Layout nc ec) (map : Region mc) (d : NativeTrailReserve.Descriptor)
    (agenda : NativeAgendaRecords.Layout ac) (trail : NativeAgendaRecords.Layout tc) (floor : ℕ) : Finset ℕ :=
  graph term map d.substitution ∪ (agendaSuffix agenda floor ∪ slab trail.words)

theorem solver_subset {term : NativeTermArena.Layout nc ec} {map : Region mc} {d : NativeTrailReserve.Descriptor}
    {agenda : NativeAgendaRecords.Layout ac} {trail : NativeAgendaRecords.Layout tc} {floor : ℕ} {bytes : Finset ℕ}
    (effect : Writes term map d agenda trail bytes) (held : Keeps agenda floor bytes) :
    bytes ⊆ solver term map d agenda trail floor := by
  induction effect with
  | idle => exact Finset.empty_subset _
  | graph written => exact (graph_subset written).trans Finset.subset_union_left
  | pending written =>
    intro byte touched
    obtain ⟨i, j, _, _, atCell⟩ := written byte touched
    have acceptable : floor ≤ i.val := by
      by_contra wrong
      exact Finset.disjoint_left.mp (held i (Nat.lt_of_not_ge wrong) j) atCell touched
    have near : byte ∈ agendaSuffix agenda floor := Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, acceptable⟩,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, atCell⟩⟩)
    exact Finset.mem_union_right _ (Finset.mem_union_left _ near)
  | binding written =>
    exact (covered_subset (Covered.agendaWrites written)).trans
      (Finset.subset_union_right.trans Finset.subset_union_right)
  | header => exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)
  | trailHeader =>
    exact (covered_subset (Covered.header trail)).trans
      (Finset.subset_union_right.trans Finset.subset_union_right)
  | headers =>
    exact Finset.union_subset ((covered_subset (Covered.header trail)).trans
      (Finset.subset_union_right.trans Finset.subset_union_right))
      (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right))
  | union _ _ ih₁ ih₂ =>
    exact Finset.union_subset (ih₁ (fun i old j => (held i old j).mono_right Finset.subset_union_left))
      (ih₂ (fun i old j => (held i old j).mono_right Finset.subset_union_right))

def closing (w : NativeLeafReset.Workspace nc ec mc ac tc rc) (short : 8 * rc ≤ 2 ^ 31) : Finset ℕ :=
  w.bytes short ∪ (solver w.term w.map w.desk.solver w.agenda w.trail w.agendaSize ∪ slab w.roots)

theorem closing_keeps {w : NativeLeafReset.Workspace nc ec mc ac tc rc} {short : 8 * rc ≤ 2 ^ 31}
    {image : NativeImage.View} {base : BitVec 48}
    (space : NativeBindingMemory.Geometry w.term w.map w.desk.solver w.agenda w.trail image base)
    (rootSpace : NativeBindingRootMemory.Geometry w.roots w.desk w.term w.map w.agenda w.trail image base) :
    Keeps w.agenda w.agendaSize (closing w short) := by
  refine (w.keeps_agenda short w.agendaSize space rootSpace).union ?_
  -- The coarse graph bound includes only the three term/map banks and two mutable descriptor words.
  have graphApart : Keeps w.agenda w.agendaSize (graph w.term w.map w.desk.solver.substitution) := by
    intro i _ j
    have inAgenda := Covered.record w.agenda i j
    have entire (n : ℕ) (region : Region n) : Covered region (slab region) := by
      intro byte hit
      obtain ⟨field, _, present⟩ := Finset.mem_biUnion.mp hit
      exact ⟨field, present⟩
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Covered.separate space.substitute.agendaNode inAgenda (entire _ _),
        Covered.separate space.substitute.agendaEdge inAgenda (entire _ _)⟩,
      Finset.disjoint_union_right.mpr ⟨Covered.separate space.substitute.agendaMap inAgenda (entire _ _), ?_⟩⟩
    exact NativeAgendaFloor.graph space (Includes.lengths w.term w.map w.desk.solver.substitution) i (by assumption) j
  have entire {n : ℕ} (region : Region n) : Covered region (slab region) := by
    intro byte hit
    obtain ⟨field, _, present⟩ := Finset.mem_biUnion.mp hit
    exact ⟨field, present⟩
  have bindings : Keeps w.agenda w.agendaSize (slab w.trail.words) :=
    fun i _ j => Covered.separate space.trailAgenda.symm (Covered.record w.agenda i j) (entire _)
  have operands : Keeps w.agenda w.agendaSize (slab w.roots) :=
    fun i _ j => Covered.separate rootSpace.rootSpace.agenda.symm (Covered.record w.agenda i j) (entire _)
  exact (graphApart.union ((agendaApart _ _).union bindings)).union operands

end Mettapedia.Machines.TIsa.StoreInstructions.NativeResolverFootprint
