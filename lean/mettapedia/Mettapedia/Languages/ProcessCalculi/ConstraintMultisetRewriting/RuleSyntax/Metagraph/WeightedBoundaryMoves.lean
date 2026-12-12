module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMorphisms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionBoundaryReadback

/-!
# Grades across the outer-space boundary

The outer weights are keyed by live root occurrences, not values or
positions in a materialized bag. The inner weights are keyed by the
member identifiers of the reached collection. Both are changed by
one successfully staged boundary move.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBoundaryMoves

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space Ans)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication RuleDomains.Interchange RuleDomains.ClosedValues
open CollectionRoutes (Selector)
open OuterCollectionMovement CollectionBoundaryReadback WeightedCollectionMoves
open CollectionGradeGeometry (placed_shape)
open CollectionMovement (take_taken)
open CollectionMovement.Addressing (Site)

structure Roots (K O : Type*) [Zero K] (s : Store O) where
  grade : Space K O
  supported : grade.support ⊆ s.live

structure After (K O : Type*) [Zero K] (s : Store O) (p : Pattern) where
  roots : Roots K O s
  collection : GradedAt K p

variable {K : Type*} {O : Type} [DecidableEq O] [Semiring K] {s t : Store O}

noncomputable def debitRoot (g : Roots K O s) (i : O) (live : t.live = s.live.erase i) :
    Roots K O t where
  grade := g.grade.erase i
  supported := by
    intro j keep
    rw [Finsupp.support_erase,Finset.mem_erase] at keep
    rw [live]
    exact Finset.mem_erase.mpr ⟨keep.1,g.supported keep.2⟩

noncomputable def creditRoot (g : Roots K O s) (i : O) (w : K) (live : t.live = insert i s.live) :
    Roots K O t where
  grade := g.grade + Finsupp.single i w
  supported := by
    intro j active
    rw [live]
    rcases Finset.mem_union.mp (Finsupp.support_add active) with old | new_
    · exact Finset.mem_insert_of_mem (g.supported old)
    · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset new_)))

noncomputable def received (outer : O) (port : Address O) {value before : Pattern}
    (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant) (where_ : CollectionMovement.Placement)
    {arrival : Arrival} (selected : receive key carry grant value before where_ = some arrival)
    (coefficient : K) (roots : Roots K O s) (inside : GradedAt K before) {can : Write O → Bool}
    (staged : Batch can s [.erase outer,.put port (wire arrival.destination)] t) :
    After K O t arrival.destination :=
  After.mk (debitRoot roots outer (in_layout staged).2.2.1)
    (give inside (placed_shape ((receive_exact ..).mp selected).2.2.2.2) (coefficient * roots.grade outer))

noncomputable def departed (port : Address O) (outer : O) {before : Pattern}
    (carry : Pattern → Option Pattern) (grant : Grant) (choose : Selector)
    {departure : Departure} (selected : departure ∈ depart carry grant before choose)
    (coefficient : K) (roots : Roots K O s) (inside : GradedAt K before) {can : Write O → Bool}
    (staged : Batch can s [.put port (wire departure.selected.remaining),.insert outer (wire departure.delivered)] t) :
    After K O t departure.selected.remaining :=
  After.mk
    (creditRoot roots outer (coefficient * inside.grade departure.selected.origin) (out_layout staged).2.2.1)
    (spend inside departure.selected (take_taken ((depart_exact ..).mp selected).1))

theorem received_balance (outer : O) (port : Address O) {value before : Pattern}
    (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant) (where_ : CollectionMovement.Placement)
    {arrival : Arrival} (selected : receive key carry grant value before where_ = some arrival)
    (coefficient : K) (roots : Roots K O s) (inside : GradedAt K before) {can : Write O → Bool}
    (staged : Batch can s [.erase outer,.put port (wire arrival.destination)] t) :
    let out := received outer port key carry grant where_ selected coefficient roots inside staged
    mass roots.grade = mass out.roots.grade + roots.grade outer ∧
      mass out.collection.grade = mass inside.grade + coefficient * roots.grade outer :=
  ⟨mass_erase _ _,give_mass inside (placed_shape ((receive_exact ..).mp selected).2.2.2.2) _⟩

theorem departed_balance (port : Address O) (outer : O) {before : Pattern}
    (carry : Pattern → Option Pattern) (grant : Grant) (choose : Selector)
    {departure : Departure} (selected : departure ∈ depart carry grant before choose)
    (coefficient : K) (roots : Roots K O s) (inside : GradedAt K before) {can : Write O → Bool}
    (staged : Batch can s [.put port (wire departure.selected.remaining),.insert outer (wire departure.delivered)] t) :
    let out := departed port outer carry grant choose selected coefficient roots inside staged
    mass inside.grade = mass out.collection.grade + inside.grade departure.selected.origin ∧
      mass out.roots.grade = mass roots.grade + coefficient * inside.grade departure.selected.origin := by
  dsimp only [departed]
  refine ⟨spend_mass _ _ _,?_⟩
  change mass (roots.grade + Finsupp.single outer (coefficient * inside.grade departure.selected.origin)) = _
  rw [mass_add,mass_single]

/-- Publish the checked inward move and its annotations together.
The same batch is the physical evidence in both results. -/
theorem publish_received {m : Policy} (src : O) {value before : Pattern} (dst : Site m s before)
    (read : s.label src = wire value)
    (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant) (where_ : CollectionMovement.Placement)
    {arrival : Arrival} (selected : receive key carry grant value before where_ = some arrival)
    (k : EquationStore Tree) (known : ground.Models (a:=()) (b:=()) () k) (can : Write O → Bool)
    (staged : Batch can s [.erase src,.put dst.address (wire arrival.destination)] t)
    (roots : Roots K O s) (inside : GradedAt K before) :
    let out := received src dst.address key carry grant where_ selected 1 roots inside staged
    Fires (E:=LiteralTakePlan.E) (.parts m (receivingRules key carry grant where_)) ground
      (state () k s) (state () (k++[(wire value,wire value),(wire before,wire before)]) t) can ∧
    mass out.roots.grade + mass out.collection.grade = mass roots.grade + mass inside.grade := by
  intro out
  have layout := in_layout staged
  have apart := Ne.symm (Finset.mem_erase.mp layout.2.1).1
  refine ⟨publish_in src dst layout.1 read apart key carry grant where_ selected k known can staged,?_⟩
  have := received_balance src dst.address key carry grant where_ selected 1 roots inside staged
  obtain ⟨debit,credit⟩ := this
  change mass roots.grade = mass out.roots.grade + roots.grade src at debit
  change mass out.collection.grade = mass inside.grade + 1 * roots.grade src at credit
  rw [debit,credit,one_mul]
  ac_rfl

theorem publish_departed {m : Policy} {before : Pattern} (src : Site m s before) (dst : O)
    (carry : Pattern → Option Pattern) (grant : Grant) (choose : Selector)
    {departure : Departure} (selected : departure ∈ depart carry grant before choose)
    (k : EquationStore Tree) (known : ground.Models (a:=()) (b:=()) () k) (can : Write O → Bool)
    (staged : Batch can s [.put src.address (wire departure.selected.remaining),.insert dst (wire departure.delivered)] t)
    (roots : Roots K O s) (inside : GradedAt K before) :
    let out := departed src.address dst carry grant choose selected 1 roots inside staged
    Fires (E:=LiteralTakePlan.E) (.parts m (departingRules carry grant choose)) ground
      (state () k s) (state () (k++[(wire before,wire before)]) t) can ∧
    mass out.roots.grade + mass out.collection.grade = mass roots.grade + mass inside.grade := by
  intro out
  have fresh := (out_layout staged).2.1
  refine ⟨publish_out src dst fresh carry grant choose selected k known can staged,?_⟩
  obtain ⟨debit,credit⟩ := departed_balance src.address dst carry grant choose selected 1 roots inside staged
  change mass inside.grade = mass out.collection.grade + inside.grade departure.selected.origin at debit
  change mass out.roots.grade = mass roots.grade + 1 * inside.grade departure.selected.origin at credit
  rw [debit,credit,one_mul]
  ac_rfl

variable {L : Type*} [Semiring L]

noncomputable def mapRootGrades (φ : K →+* L) (g : Roots K O s) : Roots L O s :=
  ⟨Ans.mapK φ g.grade,fun _ active => g.supported (Finsupp.support_mapRange active)⟩

/-- Changing the coefficient algebra leaves the selected root, the
reached collection, the write plan and its authority exactly as before. -/
theorem map_received (φ : K →+* L) (outer : O) (port : Address O) {value before : Pattern}
    (key : Pattern) (carry : Pattern → Option Pattern) (grant : Grant) (where_ : CollectionMovement.Placement)
    {arrival : Arrival} (selected : receive key carry grant value before where_ = some arrival)
    (coefficient : K) (roots : Roots K O s) (inside : GradedAt K before) {can : Write O → Bool}
    (staged : Batch can s [.erase outer,.put port (wire arrival.destination)] t) :
    let original := received outer port key carry grant where_ selected coefficient roots inside staged
    let interpreted := received outer port key carry grant where_ selected (φ coefficient)
      (mapRootGrades φ roots) (mapGrade φ inside) staged
    Ans.mapK φ original.roots.grade = interpreted.roots.grade ∧
      Ans.mapK φ original.collection.grade = interpreted.collection.grade := by
  simp only [received,debitRoot,mapRootGrades,map_erase,map_give,Ans.mapK_apply,map_mul,and_self]

theorem map_departed (φ : K →+* L) (port : Address O) (outer : O) {before : Pattern}
    (carry : Pattern → Option Pattern) (grant : Grant) (choose : Selector)
    {departure : Departure} (selected : departure ∈ depart carry grant before choose)
    (coefficient : K) (roots : Roots K O s) (inside : GradedAt K before) {can : Write O → Bool}
    (staged : Batch can s [.put port (wire departure.selected.remaining),.insert outer (wire departure.delivered)] t) :
    let original := departed port outer carry grant choose selected coefficient roots inside staged
    let interpreted := departed port outer carry grant choose selected (φ coefficient)
      (mapRootGrades φ roots) (mapGrade φ inside) staged
    Ans.mapK φ original.roots.grade = interpreted.roots.grade ∧
      Ans.mapK φ original.collection.grade = interpreted.collection.grade := by
  simp only [departed,creditRoot,mapRootGrades,Ans.mapK_add,Ans.mapK_single,
    mapGrade,Ans.mapK_apply,map_mul,map_spend,and_self]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBoundaryMoves
