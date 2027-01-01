module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedSlotReadback
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedCollectionMovement

/-!
# A scoped, scheduled move publishes both coordinate changes

The typed ports select and authorize the ordinary pair firing.
The slot query receives the resulting geometry, not an independent
match or rule search. Both the exact weight projections and the
typed contexts are read back from a successful checked transition.
Weights of descendants inside a moved value are not addressed here.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType LanguageDef.Source)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Publication RulePositions
open CollectionRoutes (Selector)
open CollectionMovement ContextualMemberTransfer ScopedCollectionMovement
open WeightedCollectionMoves (GradedAt transfer)

variable {lang : LanguageDef.Source} {free : FreeTypeContext} {perm : OperationalPermissions}

def scopedItem {s : Store Nat} {C : Type} (left right : ScopedCollectionMovement.Port lang free perm s)
    (tr : Transport) (permit : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (placement : CollectionMovement.Placement) {m : Move}
    (authorized : m ∈ proposals lang free tr permit left.point right.point choose placement)
    (apart : separated left.address right.address = true)
    (policy : TracedFiringPolicy.Strategy Nat C) (writer : Write Nat → StrategyReads.Q Nat Bool) :
    Checked.Item (Addressing.program (transferAt tr left.point right.point) permit choose placement) C where
  plan := Addressing.stagedMove ((proposals_exact ..).mp authorized).2.2.1 left.site right.site apart
  site := left.address
  policy := policy
  writer := writer

theorem scoped_performed {I K : Type} [Semiring K] [DecidableEq K] {Profile : I → Type}
    (s t : World I GradeKey K) (i : I)
    (left right : ScopedCollectionMovement.Port lang free perm s.data.storage)
    (tr : Transport) (permit : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (placement : CollectionMovement.Placement) {m : Move}
    (authorized : m ∈ proposals lang free tr permit left.point right.point choose placement)
    (apart : separated left.address right.address = true)
    (policy : TracedFiringPolicy.Strategy Nat (Profile i)) (writer : Write Nat → StrategyReads.Q Nat Bool)
    (choices : (j : I) → Checked.Item (Addressing.program (transferAt tr left.point right.point) permit choose placement) (Profile j))
    (picked : choices i = scopedItem left right tr permit choose placement authorized apart policy writer)
    (ask : I → Query GradeKey K)
    (k l : CollType) (xs ys : List Pattern) (cut : Nat) (coefficient : K)
    (leftShape : left.point.focus = .collection k xs none)
    (rightShape : right.point.focus = .collection l ys none)
    (linearLeft : k ≠ .hashSet) (linearRight : l ≠ .hashSet) (selected : m.origin = .slot cut)
    (leftWeight : GradedAt K (.collection k xs none))
    (rightWeight : GradedAt K (.collection l ys none))
    (leftGrades : ∀ j, s.grades (.member left.address j) = leftWeight.grade j)
    (rightGrades : ∀ j, s.grades (.member right.address j) = rightWeight.grade j)
    (requested : ask i = (plan left.address right.address cut xs ys placement).query coefficient)
    (success : perform choices ask s i = some t) :
    let localMove : m ∈ moves (transferAt tr left.point right.point) permit
        (.collection k xs none) (.collection l ys none) choose placement := by
      simpa only [leftShape,rightShape] using ((proposals_exact ..).mp authorized).2.2.1
    let out := transfer leftWeight rightWeight (transferAt tr left.point right.point) permit
      choose placement coefficient localMove
    Checked.Transition (choices i) i s.data t.data ∧
      Batch (LiveAddressed.grant s.data.storage (choices i)) s.data.storage
        [.put left.address (wire m.remaining),.put right.address (wire m.destination)] t.data.storage ∧
      HasType lang free left.host.bound (left.point.context.fill m.remaining) left.host.sort ∧
      HasType lang free right.host.bound (right.point.context.fill m.destination) right.host.sort ∧
      m.delivered.isWellScopedAt right.point.focusBound.length = true ∧
      (∀ j, t.grades (.member left.address j) = out.source.grade j) ∧
      (∀ j, t.grades (.member right.address j) = out.target.grade j) := by
  intro witnessed out
  have distinct : left.address ≠ right.address := by
    intro same
    have self : right.address.2.isPrefixOf right.address.2 = true :=
      List.isPrefixOf_iff_prefix.mpr ⟨[],by simp⟩
    simp [same,separated,self] at apart
  obtain ⟨_,answer,base,updated,_⟩ := (perform_exact choices ask).mp success
  have ran := (Checked.fire_exact ..).mp base
  have edits : (choices i).plan.edits =
      [.put left.address (wire m.remaining),.put right.address (wire m.destination)] := by
    rw [picked]
    rfl
  have batch := ran.commit.writes
  rw [edits] at batch
  obtain ⟨_,_,_,leftOK,rightOK⟩ := (proposals_exact ..).mp authorized
  have carried := ((moves_exact ..).mp witnessed).2.1
  refine ⟨ran,batch,left.filled_type _ leftOK,right.filled_type _ rightOK,
    delivered_scoped tr _ _ _ _ carried,?_⟩
  have answer' := congrArg (fun o => o.map (patch s.grades)) answer
  rw [requested,Plan.query_patches] at answer'
  rw [updated.trans (Option.some.inj answer').symm]
  exact readback left.address right.address distinct k l xs ys cut linearLeft linearRight leftWeight rightWeight
    (transferAt tr left.point right.point) permit choose placement coefficient witnessed selected
    s.grades leftGrades rightGrades

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves
