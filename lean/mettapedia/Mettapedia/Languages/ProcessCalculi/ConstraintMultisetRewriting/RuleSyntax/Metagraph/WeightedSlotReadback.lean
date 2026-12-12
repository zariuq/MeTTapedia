module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveWeightedSlotMoves
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedCollectionMoves

/-!
# Slot-shifting reads realize the selected weighted move

The address query is derived from the source length, chosen occurrence
and destination gap. Its simultaneous assignments are compared at
every member key against the existing erase, reindex and credit
operations. Slot length comes from the structural selection, not the
number of nonzero weights.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Publication (Address)
open CollectionRoutes (Selector)
open CollectionMovement CollectionGradeGeometry WeightedCollectionMoves

def gapIndex : Placement → Nat
  | .member => 0
  | .gap i => i

def plan (src dst : Address Nat) (spent : Nat) (xs ys : List Pattern) (placeAt : Placement) : Plan :=
  ⟨src,dst,spent,gapIndex placeAt,xs.length,ys.length⟩

private theorem target_bound {kind : CollType} {xs : List Pattern} {placement : Placement}
    {value next : Pattern} (linear : kind ≠ .hashSet)
    (chosen : place (.collection kind xs none) placement value = some next) :
    gapIndex placement ≤ xs.length := by
  cases kind <;> cases placement <;> simp_all [gapIndex,place]

private theorem slot_incoming (kind : CollType) (xs : List Pattern) (placement : Placement) (value : Pattern)
    (linear : kind ≠ .hashSet) :
    incoming (.collection kind xs none) placement value = .slot (gapIndex placement) := by
  cases kind <;> cases placement <;> simp_all [incoming,gapIndex]

private theorem after_gap (placement : Placement) (i : Nat) :
    afterPlace placement (.slot i) = .slot (if i < gapIndex placement then i else i+1) := by
  cases placement with
  | member => simp [afterPlace,gapIndex]
  | gap _ => rfl

private theorem after_class (placement : Placement) (v : Pattern) :
    afterPlace placement (.memberClass v) = .memberClass v := by
  cases placement <;> rfl

variable {K : Type} [Semiring K]

private theorem empty_beyond {k : CollType} {xs : List Pattern}
    (w : GradedAt K (.collection k xs none)) (j : Nat) (outside : xs.length ≤ j) :
    w.grade (.slot j) = 0 := by
  by_contra active
  have found := w.supported _ (Finsupp.mem_support_iff.mpr active)
  simp [memberAt,List.getElem?_eq_none outside] at found

theorem spent_value {from_ : Pattern} (w : GradedAt K from_) (picked : Pick) (used : Taken from_ picked)
    (cut j : Nat) (origin : picked.origin = .slot cut) :
    (spend w picked used).grade (.slot j) = w.grade (.slot (if j < cut then j else j+1)) := by
  by_cases lo : j < cut
  · have keeps : MemberId.slot j ≠ picked.origin := by rw [origin]; simp; omega
    simpa [origin,afterTake,lo] using spend_retains w picked used (.slot j) keeps
  · have keeps : MemberId.slot (j+1) ≠ picked.origin := by rw [origin]; simp; omega
    simpa [origin,afterTake,lo,show ¬ j+1 < cut by omega] using
      spend_retains w picked used (.slot (j+1)) keeps

theorem placed_value {k : CollType} {xs : List Pattern} {placement : Placement} {value next : Pattern}
    (w : GradedAt K (.collection k xs none)) (placed : Added (.collection k xs none) placement value next)
    (linear : k ≠ .hashSet) (credit : K) (j : Nat) :
    (give w placed credit).grade (.slot j) =
      if j = gapIndex placement then credit else w.grade (.slot (if j < gapIndex placement then j else j-1)) := by
  have key := slot_incoming k xs placement value linear
  by_cases same : j = gapIndex placement
  · rw [ite_eq_left same]
    have noOrigin : MemberId.slot j ∉ Set.range (afterPlace placement) := by
      rintro ⟨i,e⟩
      cases i with
      | slot n =>
        rw [after_gap] at e
        simp only [MemberId.slot.injEq] at e
        split at e <;> omega
      | memberClass a => rw [after_class] at e; cases e
    change (w.grade.mapDomain (afterPlace placement) +
      Finsupp.single (incoming (.collection k xs none) placement value) credit) (.slot j) = credit
    rw [Finsupp.add_apply,key,← same,Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _ noOrigin,zero_add]
  · have nz : MemberId.slot j ≠ .slot (gapIndex placement) := by simp [same]
    by_cases lo : j < gapIndex placement
    · simpa only [after_gap,ite_eq_left lo,ite_eq_right same,key,Finsupp.single_eq_of_ne nz,add_zero]
        using give_grade w placed credit (.slot j)
    · have sti : ¬ j-1 < gapIndex placement := by omega
      simpa only [after_gap,ite_eq_right lo,ite_eq_right same,ite_eq_right sti,
        show j-1+1 = j by omega,key,Finsupp.single_eq_of_ne nz,add_zero]
        using give_grade w placed credit (.slot (j-1))

variable [DecidableEq K]

/-- Every coefficient at the two moved ports is the independently
specified result of the same selected move. This also covers zero
cells and absent positions, not just coefficients in the support. -/
theorem readback (src dst : Address Nat) (distinct : src ≠ dst)
    (fromKind toKind : CollType) (xs ys : List Pattern) (cut : Nat)
    (linearFrom : fromKind ≠ .hashSet) (linearTo : toKind ≠ .hashSet)
    (left : GradedAt K (.collection fromKind xs none))
    (right : GradedAt K (.collection toKind ys none))
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (placement : Placement) (coefficient : K) {m : Move}
    (chosen : m ∈ moves carry grant (.collection fromKind xs none) (.collection toKind ys none) choose placement)
    (origin : m.origin = .slot cut) (g : Space K GradeKey)
    (leftGrades : ∀ i, g (.member src i) = left.grade i)
    (rightGrades : ∀ i, g (.member dst i) = right.grade i) :
    let out := transfer left right carry grant choose placement coefficient chosen
    let next := moved g (plan src dst cut xs ys placement) coefficient
    (∀ i, next (.member src i) = out.source.grade i) ∧
      (∀ i, next (.member dst i) = out.target.grade i) := by
  obtain ⟨matched,_,_,placed⟩ := (moves_exact ..).mp chosen
  have used := take_taken matched
  have added := placed_shape placed
  have located := taken_at_key used
  change memberAt (.collection fromKind xs none) m.origin = _ at located
  rw [origin] at located
  have srcOK : cut < xs.length := (List.getElem?_eq_some_iff.mp
    (by simpa only [memberAt,ite_eq_right linearFrom] using located)).1
  have dstOK := target_bound linearTo placed
  let p := plan src dst cut xs ys placement
  let q : K := coefficient * left.grade m.origin
  have pulled : coefficient * g (GradeKey.slot src cut) = q := by
    change coefficient * g (.member src (.slot cut)) = _
    rw [leftGrades, show q = coefficient * left.grade m.origin from rfl,origin]
  constructor
  · intro j
    change moved g p coefficient (.member src j) =
      (spend left ⟨m.origin,m.selected,m.remaining⟩ used).grade j
    cases j with
    | slot j =>
      change moved g p coefficient (GradeKey.slot p.src j) = _
      rw [Plan.source_value g p coefficient distinct srcOK dstOK]
      rw [spent_value left _ used cut j origin]
      change (if j < cut ∨ xs.length ≤ j then g (.member src (.slot j))
        else if j+1 = xs.length then 0 else g (.member src (.slot (j+1)))) =
        left.grade (.slot (if j < cut then j else j+1))
      by_cases lo : j < cut
      · simp [lo,leftGrades]
      · by_cases hi : xs.length ≤ j
        · simp [lo,hi,leftGrades,empty_beyond left j hi,empty_beyond left (j+1) (by omega)]
        · by_cases last : j+1 = xs.length
          · simp [lo,hi,last,empty_beyond left xs.length (Nat.le_refl _)]
          · simp [lo,hi,last,leftGrades]
    | memberClass a =>
      rw [Plan.untouched g p coefficient _ srcOK dstOK
        (fun _ => by simp [GradeKey.slot]),leftGrades]
      simpa [origin,afterTake] using (spend_retains left _ used (.memberClass a) (by simp [origin])).symm
  · intro j
    change moved g p coefficient (.member dst j) = (give right added q).grade j
    cases j with
    | slot j =>
      change moved g p coefficient (GradeKey.slot p.dst j) = _
      rw [Plan.target_value g p coefficient distinct srcOK dstOK,
        placed_value right added linearTo]
      change (if j < gapIndex placement ∨ ys.length < j then g (.member dst (.slot j))
        else if j = gapIndex placement then coefficient * g (GradeKey.slot src cut)
        else g (.member dst (.slot (j-1)))) = _
      by_cases lo : j < gapIndex placement
      · simp [lo,Nat.ne_of_lt lo,rightGrades]
      · by_cases hi : ys.length < j
        · have later : j ≠ gapIndex placement := by omega
          simp [lo,hi,later,rightGrades,empty_beyond right j (by omega),
            empty_beyond right (j-1) (by omega)]
        · simp [lo,hi,pulled,rightGrades]
    | memberClass a =>
      rw [Plan.untouched g p coefficient _ srcOK dstOK
        (fun _ => by simp [GradeKey.slot]),rightGrades]
      simpa [after_class,slot_incoming toKind ys placement m.delivered linearTo] using
        (give_grade right added q (.memberClass a)).symm

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveAddressed.Weighted.SlotMoves
