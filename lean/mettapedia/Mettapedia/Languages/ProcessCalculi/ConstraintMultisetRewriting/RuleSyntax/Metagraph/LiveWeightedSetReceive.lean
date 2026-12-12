module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveWeightedSchedules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionGradeKeys
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBoundaryMoves
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveCollectionBoundaries

/-!
# Weight reads for a set receiving an outer occurrence

An identified arrival reads its source weight and the destination's
canonical member class. This is a fixed-key fast path: set classes are
stable across insertion. The boundary theorem retains the physical
batch, including its authority; the weight query cannot authorize that
batch on its own. Bag slots and sequence gaps have different reindexing
and do not use this construction.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SetReceive

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Publication RulePositions
open CollectionMovement (MemberId)
open OuterCollectionMovement (Arrival Grant receive)
open WeightedCollectionMoves (GradedAt)
open WeightedBoundaryMoves (received)

def classCell (at_ : Address Nat) (value : Pattern) : GradeKey :=
  .member at_ (.memberClass (canon value))

/-- Use a class key already determined by selection. `query`
computes it when the input is still an unnormalized value. -/
def queryAtClass {K : Type} [Semiring K] (src : Nat) (dst : Address Nat)
    (representative : Pattern) (coefficient : K) : Query GradeKey K :=
  let cell := GradeKey.member dst (.memberClass representative)
  .read (.root src) fun incoming =>
    .read cell fun old => .pure (some [(.root src,0),(cell,old + coefficient * incoming)])

def query {K : Type} [Semiring K] (src : Nat) (dst : Address Nat)
    (value : Pattern) (coefficient : K) : Query GradeKey K :=
  queryAtClass src dst (canon value) coefficient

def credited {K : Type} [Semiring K] [DecidableEq K] (g : Space K GradeKey) (src : Nat) (dst : Address Nat)
    (value : Pattern) (coefficient : K) : Space K GradeKey :=
  patch g [(.root src,0),(classCell dst value,g (classCell dst value) + coefficient * g (.root src))]

theorem query_updates {K : Type} [Semiring K] [DecidableEq K] (g : Space K GradeKey) (src : Nat)
    (dst : Address Nat) (value : Pattern) (coefficient : K) :
    ((run g (query src dst value coefficient)).answer.map (patch g)) =
      some (credited g src dst value coefficient) := rfl

theorem untouched {K : Type} [Semiring K] [DecidableEq K] (g : Space K GradeKey) (src : Nat)
    (dst : Address Nat) (value : Pattern) (coefficient : K) (cell : GradeKey)
    (otherRoot : cell ≠ .root src) (otherClass : cell ≠ classCell dst value) :
    credited g src dst value coefficient cell = g cell := by
  apply patch_off
  simp [otherRoot,otherClass]

/-- Every root coefficient and every member coefficient of the selected
set agree with the independently specified checked boundary move. -/
theorem readback {K : Type} [Semiring K] [DecidableEq K] {s t : Store Nat}
    (src : Nat) (dst : Address Nat) {value : Pattern} {xs : List Pattern}
    (key : Pattern) (carry : Pattern → Option Pattern) (allow : Grant) {arr : Arrival}
    (chosen : receive key carry allow value (.collection .hashSet xs none) .member = some arr)
    (coefficient : K) (roots : WeightedBoundaryMoves.Roots K Nat s)
    (inside : GradedAt K (.collection .hashSet xs none))
    {can : Write Nat → Bool} (staged : Batch can s [.erase src,.put dst (wire arr.destination)] t)
    (g : Space K GradeKey) (rootGrades : ∀ i, g (.root i) = roots.grade i)
    (memberGrades : ∀ i, g (.member dst i) = inside.grade i) :
    let out := received src dst key carry allow .member chosen coefficient roots inside staged
    let next := credited g src dst arr.delivered coefficient
    (∀ i, next (.root i) = out.roots.grade i) ∧
      (∀ i, next (.member dst i) = out.collection.grade i) := by
  refine ⟨?_,?_⟩
  · intro i
    change credited g src dst arr.delivered coefficient (.root i) = (roots.grade.erase src) i
    by_cases same : i = src
    · subst i; simp [credited,patch,classCell]
    · simp [credited,patch,classCell,same,rootGrades,Finsupp.erase_ne same]
  · intro i
    change credited g src dst arr.delivered coefficient (.member dst i) =
      (WeightedCollectionMoves.give inside (.class xs arr.delivered) (coefficient * roots.grade src)).grade i
    rw [WeightedCollectionMoves.set_credit]
    by_cases same : i = .memberClass (canon arr.delivered)
    · subst i; simp [credited,patch,classCell,rootGrades,memberGrades]
    · simp [credited,patch,classCell,same,memberGrades,Finsupp.single_eq_of_ne same]

/-- A successful scheduled receive has the same physical batch and the
same annotated root and set coefficients as the boundary specification.
It does not move additional annotations inside the received value. -/
theorem performed_readback {I K : Type} [Semiring K] [DecidableEq K] {ds : RuleDomains.Rules Unit}
    {Profile : I → Type} (choices : (i : I) → Checked.Item ds (Profile i))
    (ask : I → Query GradeKey K) (i : I) (s t : World I GradeKey K)
    (src : Nat) (dst : Address Nat) (apart : src ≠ dst.1) {value : Pattern} {xs : List Pattern}
    (key : Pattern) (carry : Pattern → Option Pattern) (allow : Grant) {arr : Arrival}
    (chosen : receive key carry allow value (.collection .hashSet xs none) .member = some arr)
    (included : (OuterCollectionMovement.receivingRules key carry allow .member).clauses ⊆ ds.clauses)
    (policy : TracedFiringPolicy.Strategy Nat (Profile i))
    (writer : Write Nat → StrategyReads.Q Nat Bool)
    (picked : choices i = LiveCollectionBoundaries.receiveItem src dst apart key carry allow .member
      chosen included policy writer)
    (coefficient : K) (requested : ask i = query src dst arr.delivered coefficient)
    (roots : WeightedBoundaryMoves.Roots K Nat s.data.storage)
    (inside : GradedAt K (.collection .hashSet xs none))
    (rootGrades : ∀ j, s.grades (.root j) = roots.grade j)
    (memberGrades : ∀ j, s.grades (.member dst j) = inside.grade j)
    (success : perform choices ask s i = some t) :
    ∃ staged : Batch (LiveAddressed.grant s.data.storage (choices i)) s.data.storage
        [.erase src,.put dst (wire arr.destination)] t.data.storage,
      let out := received src dst key carry allow .member chosen coefficient roots inside staged
      (∀ j, t.grades (.root j) = out.roots.grade j) ∧
        (∀ j, t.grades (.member dst j) = out.collection.grade j) := by
  obtain ⟨_,answer,base,updated,_⟩ := (perform_exact choices ask).mp success
  have ran := (Checked.fire_exact ..).mp base
  have staged := ran.commit.writes
  have edits : (choices i).plan.edits = [.erase src,.put dst (wire arr.destination)] := by
    rw [picked]
    rfl
  rw [edits] at staged
  have answer' := congrArg (fun o => o.map (patch s.grades)) answer
  rw [requested,query_updates] at answer'
  have match_ := updated.trans (Option.some.inj answer').symm
  refine ⟨staged,?_⟩
  rw [match_]
  exact readback src dst key carry allow chosen coefficient roots inside staged s.grades rootGrades memberGrades

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SetReceive
