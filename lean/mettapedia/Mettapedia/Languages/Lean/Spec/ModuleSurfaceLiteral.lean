module

public import Mettapedia.Languages.Lean.Spec.ModuleSurface
public import Mettapedia.Languages.Lean.Spec.LiteralSeparation

/-!
# A sealed natural number

A definition of an arbitrary natural number is admitted in the ordinary
checked theory of naturals. A consumer of its statement can type the
name but cannot derive its conversion to any numeral. The negative
result concerns the full typed conversion relation, including arbitrary
intermediate terms and types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Literal

open _root_.Lean (Name)
open Lean4Lean (VLevel)
open NatWeakHead NatShapeLattice NatIffInversion InertShapeInversion NatLitArith
open Revision (Theory Derives Grows History Step)
open LiteralSeparation
open Revision.HistoryControls (largeNat)

def label : Name := `sealedValue
def reference : Expr := .const label []
def implementation (n : Nat) : ConstInfo := .defnInfo label 0 natE (litE n) .safe
def provider (n : Nat) : Theory := natTheory.append [implementation n]
def client : Theory := natTheory.append [.axiomInfo label 0 natE false]

private theorem differentName {a b : Name} (ne : nameEqB a b = false) : a ≠ b :=
  fun eq => by rw [nameEqB_iff.mpr eq] at ne; contradiction

private theorem fresh : natTheory.env.lookup label = none := by
  change (largeNat.records.foldl Env.extend Env.empty).lookup label = none
  rw [Env.lookup_foldl_extend_of_not_mem]
  · rfl
  · rw [largeNat_records_eq]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or]
    exact ⟨differentName (by decide), differentName (by decide),
      differentName (by decide), differentName (by decide)⟩

theorem admitted (n : Nat) : History AxiomPolicy.standard (provider n) := by
  have normal : isQuotFamily label = false := by
    rw [Check.isQuotFamily_eq]
    decide
  refine .step natTheory_history (.single (ci := implementation n) fresh normal ?_)
  exact .definition (by decide) (by intro h; cases h) (by intro l h; cases h) trivial
    nat_const_typed ((basis (.refl _) natTheory_closed).numeral n)

theorem unfolds (n : Nat) : Derives (provider n) 0 .safe [] reference (litE n) natE := by
  have found : (provider n).visible.lookup label = some (implementation n) := by
    change ((natTheory.env.extend (implementation n)).lookup (implementation n).name).map
      ConstInfo.hideProof = _
    rw [Env.lookup_extend_self]
    rfl
  exact .delta (ci := implementation n) (val := litE n) found (by simp [constAllowed, implementation, ConstInfo.isPartial, ConstInfo.isUnsafe]) rfl
    (by intro l h; cases h) trivial (by intro l h; cases h) rfl

def policy (c : Name) : Access := if c = label then .statement else .body

theorem projection (n : Nat) : view policy (provider n).env = client.env := by
  change view policy (natTheory.env.extend (implementation n)) =
    natTheory.env.extend (.axiomInfo label 0 natE false)
  unfold view Env.extend
  congr 1
  funext c
  by_cases h : c = label
  · subst c
    simp [policy, read, header, statement, implementation, ConstInfo.name,
      ConstInfo.uvars, ConstInfo.type, ConstInfo.isPartial, ConstInfo.isUnsafe]
  · change (if c = label then some (implementation n) else natTheory.env.lookup c).bind
      (read (policy c)) = if c = label then some (.axiomInfo label 0 natE false) else natTheory.env.lookup c
    rw [ite_eq_right h, ite_eq_right h]
    cases a : natTheory.env.lookup c <;> simp [policy, h, read]

theorem typed : Derives client 0 .safe [] reference reference natE := by
  have found : client.visible.lookup label = some (.axiomInfo label 0 natE false) := by
    change ((natTheory.env.extend (.axiomInfo label 0 natE false)).lookup
      (ConstInfo.axiomInfo label 0 natE false).name).map ConstInfo.hideProof = _
    rw [Env.lookup_extend_self]
    rfl
  exact .constDF found (by decide) (by intro l h; cases h) (by intro l h; cases h)
    (by intro l h; cases h) rfl List.Forall₂.nil

private def rank (n : Name) : Nat := if n = label then 1 else 0

private theorem covers {n : Name} {c : ConstInfo} (h : client.visible.lookup n = some c) :
    (n = label ∧ c = .axiomInfo label 0 natE false) ∨ natTheory.visible.lookup n = some c := by
  change ((natTheory.env.extend (.axiomInfo label 0 natE false)).lookup n).map ConstInfo.hideProof = _ at h
  by_cases he : n = label
  · subst n
    rw [Env.lookup_extend, ite_eq_left (show label = (ConstInfo.axiomInfo label 0 natE false).name from rfl)] at h
    exact .inl ⟨rfl,(Option.some.inj h).symm⟩
  · rw [Env.lookup_extend_ne _ _ he] at h
    exact .inr h

private theorem profile : LargeNatPropStructTheory client := by
  have new : ∀ c ∈ [ConstInfo.axiomInfo label 0 natE false], natTheory.env.lookup c.name = none := by
    intro c h
    obtain rfl := List.mem_singleton.mp h
    exact fresh
  have ok : client.Valid := natTheory_valid.append new (by simp) (by
    intro c h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨trivial, fun _ h => nomatch h⟩)
  refine ⟨rfl, Theory.grows_append new (by simp), ok.hidden, ?_, ?_, rank, 2, ?_, ?_, ?_⟩
  · intro n c h
    rcases covers h with ⟨_,rfl⟩ | before
    · rfl
    · exact natTheory_no_delta before
  · intro df
    refine Iff.trans ?_ natTheory_equations_iff
    exact ⟨fun ⟨p,h,_⟩ => ⟨p,h,natTheory_valid.active h⟩,
      fun ⟨p,h,_⟩ => ⟨p,h,ok.active h⟩⟩
  · intro n _ _
    unfold rank
    split <;> decide
  · intro c ci U ls h _ _ _ hn hz hs hr
    rcases covers h with ⟨rfl,rfl⟩ | before
    · have hlt : rank natName < rank label := by
        have away : natName ≠ label := differentName (by decide)
        simp [rank, away]
      have hit : (belowTheory client rank (rank label)).visible.lookup natName = some natInductInfo := by
        change (if decide (rank natName < rank label) then client.env.lookup natName else none).map
          ConstInfo.hideProof = _
        rw [ite_eq_left (decide_eq_true hlt)]
        exact (Theory.grows_append new (by simp)).visible.lookup natTheory_lookup_nat
      refine ⟨.succ .zero, ?_⟩
      have proof := Derives.constDF (U := U) (safety := .safe) (Γ := []) (ls := []) (ls' := [])
        hit (by decide) trivial (by intro _ h; cases h) (by intro _ h; cases h) rfl .nil
      simpa [ConstInfo.type, natE, natInductInfo, Expr.instL, VLevel.inst] using proof
    · rcases natTheory_visible_lookup before with ⟨same,_⟩ | ⟨same,_⟩ | ⟨same,_⟩ | ⟨same,_⟩
      · exact (hn same).elim
      · exact (hz same).elim
      · exact (hs same).elim
      · exact (hr same).elim
  · intro tn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ granted
    exact (natTheory_no_proj (n := tn) granted).elim

theorem no_numeral (k : Nat) (A : Expr) :
    ¬ Derives client 0 .safe [] reference (litE k) A := by
  intro derived
  have seen := (largeNatPropStruct_LE_Interp_sound profile derived (profile.levelScope .nil)
    (largeNatPropStruct_ctx_fits profile (U := 0) .nil)).1 (m := point k)
  have impossible := seen.mpr (point_observed.mpr rfl)
  rw [reference, stripExpr_const] at impossible
  have low := le_interp_nonNat_const_le (c := label)
    (differentName (by decide)) (differentName (by decide))
    (differentName (by decide)) (differentName (by decide)) impossible
  have other := (point_le (n := k) (k := k+1)).mp (TShape.le_trans low (TShape.bot_le _))
  exact Nat.ne_of_lt (Nat.lt_succ_self k) other

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Literal
