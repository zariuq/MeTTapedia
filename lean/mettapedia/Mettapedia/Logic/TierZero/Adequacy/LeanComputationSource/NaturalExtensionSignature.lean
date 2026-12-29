module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalExtensionTerms

/-!
# Signatures admitting a larger natural eliminator

Only the recursor changes its type and number of universe
parameters. All other declarations retain their types, and the
equations of the smaller theory remain available. No condition
is placed on new equations in the target.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives Grows)
open InversionTransfer
open NatWeakHead (natRecName)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace NaturalExtension

local notation "φ" => natSmallTranslate

open NatWeakHead (natTheory)

structure Extension (t u : Theory) : Prop where
  source : Grows natSmallTheory t
  target : Grows natTheory u
  closed : EnvClosed u.visible u.equations
  shared : ∀ ⦃n ci⦄, t.visible.lookup n = some ci → n ≠ natRecName →
    u.visible.lookup n = some ci ∧ φ ci.type = ci.type
  values : ∀ ⦃n ci v⦄, t.visible.lookup n = some ci → ci.deltaValue? = some v → φ v = v
  laws : ∀ ⦃df⦄, t.equations df →
    u.equations df ∧ φ df.lhs = df.lhs ∧ φ df.rhs = df.rhs ∧ φ df.type = df.type
  projections : ∀ ⦃n⦄, t.allow Features.projections n = true → u.allow Features.projections n = true
  eta : ∀ ⦃n⦄, t.allow Features.eta n = true → u.allow Features.eta n = true

theorem recursor : natSmallTheory.visible.lookup natRecName = some natSmallRecInfo := by
  change (natSmallTheory.env.lookup natRecName).map ConstInfo.hideProof = _
  change ((Revision.Controls.natSmall.records.foldl Env.extend Env.empty).lookup natRecName).map _ = _
  rw [natSmallTheory_records_eq]
  exact Env.lookup_hideProofs (Env.lookup_extend_self _ _)

variable {t u : Theory} {n : Name} {ci : ConstInfo} {Γ : List LocalDecl} {U : Nat}
    {ls ms : List VLevel} (move : Extension t u)
include move

theorem Extension.distinct (seen : t.visible.lookup n = some ci) (other : ci ≠ natSmallRecInfo) :
    n ≠ natRecName := by
  rintro rfl
  exact other (Option.some.inj (seen.symm.trans (move.source.visible.lookup recursor)))

theorem Extension.head (seen : t.visible.lookup n = some ci) (other : ci ≠ natSmallRecInfo) :
    n ≠ natRecName ∧ u.visible.lookup n = some ci ∧ φ ci.type = ci.type :=
  ⟨move.distinct seen other,move.shared seen (move.distinct seen other)⟩

theorem Extension.constant (seen : t.visible.lookup n = some ci) (safe : constAllowed .safe ci)
    (wf : ci.type.LevelWF ci.uvars) (left : ∀ l ∈ ls, l.WF U) (right : ∀ l ∈ ms, l.WF U)
    (len : ls.length = ci.uvars) (eq : List.Forall₂ (· ≈ ·) ls ms) :
    Derives u U .safe (mapCtx φ Γ) (φ (.const n ls)) (φ (.const n ms)) (φ (ci.type.instL ls)) := by
  by_cases same : n = natRecName
  · subst n
    obtain rfl := Option.some.inj (seen.symm.trans (move.source.visible.lookup recursor))
    exact ((smallToLarge U).map_derives (Γ := Γ)
      (.constDF recursor safe wf left right len eq)).weakenTheory move.target
  · obtain ⟨installed,fixed⟩ := move.shared seen same
    rw [name same,name same,syntax_action.levels,fixed]
    exact .constDF installed safe wf left right len eq

end NaturalExtension
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
