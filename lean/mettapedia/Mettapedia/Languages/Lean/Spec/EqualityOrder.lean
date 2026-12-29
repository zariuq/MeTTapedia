module

public import Mettapedia.Languages.Lean.Spec.EqualityExtensions
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyAgreement

/-!
# Installing Eq and Nat in either order

Both histories start with checked blocks, then check the other
family in the enlarged signature. Their agreement preserves the
full revised judgment in arbitrary local contexts. Two incompatible
sets of permissions for Nat, even in isolation, cannot be joined.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.EqualityModel.Order

open Revision Revision.Layout Revision.HistoryControls
open Revision.Controls (eqNew natSmall)
open NatWeakHead NatShapeLattice ShapeCalculus EqualityShapes
open _root_.Lean (Name)

abbrev forward := addFamily base largeNat
abbrev reverse := addFamily natTheory eqNew

private theorem table (r : Request) :
    admitted r = {admitted r with env := r.records.foldl Check.extendN Env.empty} := by
  rw [Check.extendN_eq]
  rfl

set_option maxHeartbeats 1800000 in
theorem checkNat : Core.checkBlock .standard base [] 60 largeNat = true := by
  rw [show base = _ from table eqNew]
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem checkEq : Core.checkBlock .standard natTheory [] 60 eqNew = true := by
  rw [show natTheory = _ from table largeNat]
  decide +kernel

variable {t : Theory} {r : Request}

theorem checked (ok : t.Valid) (yes : Core.checkBlock .standard t [] 60 r = true) :
    Family .standard t r ∧ Step .standard t (addFamily t r) :=
  ⟨Core.family_sound (eqL := []) (fun _ m => nomatch m) ((Bool.and_eq_true _ _).mp yes).1,
   Core.block_sound ok (eqL := []) (fun _ m => nomatch m) yes⟩

theorem base_history : History .standard base := first equality

theorem forward_history : History .standard forward :=
  base_history.step (checked base_history.valid checkNat).2

theorem reverse_history : History .standard reverse :=
  natTheory_history.step (checked natTheory_valid checkEq).2

theorem agreement : FamilyAgreement.Agreement forward reverse :=
  FamilyAgreement.both_orders Theory.init (checked Theory.init equality).1
    (checked Theory.init natural.1).1 base_history.valid natTheory_valid
    (checked base_history.valid checkNat).1 (checked natTheory_valid checkEq).1

theorem no_join :
    ¬ ∃ joined, Grows natTheory joined ∧ Grows (admitted natSmall) joined := by
  apply FamilyAgreement.conflict (n := natName)
    (x := {HistoryControls.plain with large := true}) (y := HistoryControls.plain)
  · rfl
  · rfl
  · decide

theorem from_eq : Grows base forward :=
  ((checked base_history.valid checkNat).2.preserves base_history.valid).1

theorem from_nat : Grows natTheory reverse :=
  ((checked natTheory_valid checkEq).2.preserves natTheory_valid).1

/-- No additional rule can be activated by the order of the two
declarations. Both traversals retain the same provenance tests. -/
theorem law_set {law : Equation} :
    forward.equations law ↔ law = eqIotaEqn ∨ law = natRecZeroEq ∨ law = natRecSuccEq := by
  constructor
  · intro active
    rcases (family_equations base_history.valid (checked base_history.valid checkNat).1
      forward_history.valid).mp active with earlier | fresh
    · exact .inl (base_law.mp earlier)
    obtain ⟨pair,member,rfl⟩ := List.mem_map.mp fresh
    have present := Request.member member
    rw [largeNat_computations_eq] at present
    exact .inr (by simpa using present)
  · rintro (eq | either)
    · exact from_eq.laws (base_law.mpr eq)
    exact (from_nat.trans agreement.backward).laws (natTheory_equations_iff.mpr either)

theorem opaque_forward {c : Name} {ci : ConstInfo} (hit : forward.visible.lookup c = some ci) :
    ci.deltaValue? = none := by
  change (forward.env.lookup c).map ConstInfo.hideProof = some ci at hit
  obtain ⟨entry,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  change (largeNat.records.foldl Env.extend base.env).lookup c = some entry at h
  rcases Env.lookup_foldl_extend h with ⟨member,rfl⟩ | prior
  · apply natTheory_no_delta (c := entry.name)
    change ((largeNat.records.foldl Env.extend Env.empty).lookup entry.name).map _ = _
    rw [Env.lookup_foldl_extend_of_mem (checked Theory.init natural.1).1.distinct member]
    rfl
  · apply base_opaque (c := c)
    change (base.env.lookup c).map _ = _
    rw [prior]
    rfl

theorem disabled (n : Name) :
    forward.allow Features.projections n = false ∧ forward.allow Features.eta n = false := by
  have left := base_flags n
  have right : natTheory.allow Features.projections n = false ∧
      natTheory.allow Features.eta n = false :=
    ⟨Bool.eq_false_iff.mpr natTheory_no_proj,Bool.eq_false_iff.mpr natTheory_no_eta⟩
  have split : forward.index n = base.index n ∨ forward.index n = natTheory.index n := by
    change largeNat.extend base.index n = _ ∨
      largeNat.extend base.index n = largeNat.extend Theory.empty.index n
    unfold Request.extend
    cases largeNat.lookup n
    · left; rfl
    · right; rfl
  unfold Theory.allow at *
  rcases split with past | recent
  · rw [past]
    exact left
  rw [recent]
  exact right

theorem forward_fragment : Fragment forward :=
  ⟨from_eq,forward_history.valid.hidden,fun _ _ h => opaque_forward h,
    fun n => (disabled n).1,fun n => (disabled n).2⟩

theorem reverse_fragment : Fragment reverse := by
  refine ⟨from_eq.trans agreement.forward,reverse_history.valid.hidden,?_,?_,?_⟩
  · intro c ci hit
    exact opaque_forward (agreement.backward.visible.lookup hit)
  · intro n
    rw [← agreement.allow]
    exact (disabled n).1
  · intro n
    rw [← agreement.allow]
    exact (disabled n).2

theorem joint : Model (WithRec naturals) forward ∧ Model (WithRec naturals) reverse :=
  ⟨with_naturals forward_fragment (from_nat.trans agreement.backward) (fun _ law => law_set.mp law),
   with_naturals reverse_fragment from_nat
     (fun _ law => law_set.mp (agreement.backward.laws law))⟩

theorem holds_in_both {U : Nat} {s : _root_.Lean.DefinitionSafety}
    {Γ : List LocalDecl} {x y T : Expr} :
    Derives forward U s Γ x y T ↔ Derives reverse U s Γ x y T :=
  agreement.same

end Mettapedia.Languages.Lean.Spec.EqualityModel.Order
