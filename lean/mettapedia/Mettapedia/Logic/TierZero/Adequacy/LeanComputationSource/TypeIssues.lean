module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFamilies
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Publication

/-!
# The intermediate signature of a declaration

For a family or quotient the intermediate theory contains all new
records and only the old equations. The remaining two kinds of
event do not add equations. This is the theory in which the type
of a proposed computation rule can be recovered independently.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows Derives)
open Revision.Core (Event)
open RevisionProducts (Formed)
open LeanDeclarations.Revised
open _root_.Lean (Name)

namespace TypeFormation

variable {t : Theory} {e : Event} {p : AxiomPolicy} {ci : ConstInfo} {n : Name} {df : Equation}

def stage (t : Theory) : Event → Theory
  | .quotient => Revision.quotientSignature t
  | .family r => Revision.signature t r
  | other => other.commit t

theorem finish (t : Theory) (e : Event) : Grows (stage t e) (e.commit t) := by
  cases e with
  | constant | simultaneous => exact .refl _
  | quotient => exact Theory.grows_register ..
  | family => exact Theory.grows_contribute ..

theorem visible (t : Theory) (e : Event) : (stage t e).visible = (e.commit t).visible := by
  cases e <;> rfl

theorem old (valid : t.Valid) (active : (stage t e).equations df) : t.equations df := by
  obtain ⟨o,seen,_⟩ := active
  have previous : t.registered o df := by cases e <;> exact seen
  exact ⟨o,previous,valid.active previous⟩

theorem extends_prior (valid : t.Valid) (step : Admits p t e) : Grows t (stage t e) := by
  cases e with
  | constant | simultaneous => exact (step.step.preserves valid).1
  | quotient => exact Revision.quotientGrows (quotient_iff.mp step).1
  | family => exact (family_iff.mp step).1.grows valid

theorem lawful (valid : t.Valid) (step : Admits p t e) : (stage t e).Valid := by
  cases e with
  | constant | simultaneous => exact (step.step.preserves valid).2
  | quotient => exact Revision.quotientValid valid (quotient_iff.mp step).1
  | family => exact (family_iff.mp step).1.valid valid

theorem new_rule (step : Admits p t e) (added : df ∈ e.rules t) :
    Theory.RuleTyped (stage t e) df := by
  cases e with
  | constant | simultaneous => cases added
  | quotient =>
    obtain rfl := List.mem_singleton.mp added
    exact (quotient_iff.mp step).2.toRuleTyped
  | family =>
    obtain ⟨⟨_,_⟩,atRow,rfl⟩ := List.mem_map.mp added
    exact (family_iff.mp step).2 _ (Revision.Layout.Request.member atRow)

theorem origin (valid : t.Valid) (step : Admits p t e)
    (found : (e.commit t).visible.lookup n = some ci) :
    t.visible.lookup n = some ci ∨ ∃ c ∈ records t e, ci = c.hideProof := by
  rw [Theory.visible,(step.step.preserves valid).2.revision] at found
  change ((e.commit t).env.lookup n).map ConstInfo.hideProof = some ci at found
  obtain ⟨c,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  rcases step.lookup_iff.mp hit with ⟨member,_⟩ | prior
  · exact .inr ⟨_,member,rfl⟩
  · rw [Theory.visible,valid.revision]
    exact .inl (Option.map_eq_some_iff.mpr ⟨_,prior,rfl⟩)

theorem ordinary (entry : Revision.Single p t ci) (allowed : constAllowed .safe ci.hideProof) :
    Formed t .safe ci.hideProof.uvars [] ci.hideProof.type := by
  cases entry with
  | @assumption n U A risk l _ _ _ typed =>
    cases risk with
    | false => exact ⟨l,typed⟩
    | true => cases allowed.1 rfl
  | definition _ _ _ _ formed _ | proof _ _ formed _ _ | opaqueValue _ _ _ formed _ =>
    exact ⟨_,formed⟩

theorem protected_member (pinned : p.allowUnsafe = false)
    (step : Admits p t e) (member : ci ∈ records t e) (family : isInductiveBlockMember ci.hideProof) :
    constAllowed .safe ci.hideProof := by
  cases e with
  | constant =>
    obtain rfl := List.mem_singleton.mp member
    cases (constant_iff.mp step).2.2 <;> cases family
  | simultaneous =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    cases family
  | quotient =>
    simp only [records,Revision.quotientConstants,quotInfos,List.tail_cons,List.mem_cons,
      List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> cases family
  | family =>
    have block := (family_iff.mp step).1
    obtain ⟨same,risk,partialFlag,_⟩ := public_flags block.shape member
    rw [same]
    exact ⟨fun h => (Bool.false_ne_true (pinned.symm.trans (block.permitted (risk.symm.trans h)))).elim,
      fun h => (Bool.false_ne_true (partialFlag.symm.trans h)).elim⟩

theorem protected_lookup (pinned : p.allowUnsafe = false) (issued : Revision.History p t)
    (found : t.visible.lookup n = some ci) (family : isInductiveBlockMember ci) :
    constAllowed .safe ci := by
  induction issued with
  | empty => cases found
  | step prior step ih =>
    obtain ⟨_,admitted,rfl⟩ := step_iff.mp step
    rcases origin prior.valid admitted found with existing | ⟨_,member,rfl⟩
    · exact ih existing
    · exact protected_member pinned admitted member family

end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
