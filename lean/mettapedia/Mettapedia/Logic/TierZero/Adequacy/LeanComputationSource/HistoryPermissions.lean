module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerCoverage
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorSupport

/-!
# Safe declarations and equations in revision histories

Disabling unsafe declarations protects the whole collection
of equations. Disabling partial declarations as well makes every
stored signature visible in a safe derivation. This applies to
arbitrary admitted blocks, including nested families.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.Core (Event)
open Revision.Layout (Request)
open LeanDeclarations.Revised (Admits)
open _root_.Lean (Name)

namespace NameCoverage

open LeanDeclarations.Revised (constant_iff family_iff simultaneous_iff step_iff records)

variable {p : AxiomPolicy} {t : Theory} {n : Name} {c : ConstInfo} {df : Equation}
    (pinned : p.allowUnsafe = false)

include pinned

theorem single_allowed (total : p.allowPartial = false) (step : Revision.Single p t c) :
    constAllowed .safe c.hideProof := by
  cases step with
  | assumption auth =>
    exact ⟨fun h => (Bool.false_ne_true (pinned.symm.trans (auth.2.1 h))).elim,by nofun⟩
  | proof => exact ⟨by nofun,by nofun⟩
  | opaqueValue auth =>
    exact ⟨fun h => (Bool.false_ne_true (pinned.symm.trans (auth h))).elim,by nofun⟩
  | @definition _ _ _ _ s _ notUnsafe permit =>
    cases s with
    | safe => exact ⟨by nofun,by nofun⟩
    | «partial» => exact (Bool.false_ne_true (total.symm.trans (permit rfl))).elim
    | «unsafe» => exact (notUnsafe rfl).elim

theorem member_allowed {e : Event} (total : p.allowPartial = false)
    (step : Admits p t e) (member : c ∈ records t e) : constAllowed .safe c.hideProof := by
  cases e with
  | constant =>
    obtain rfl := List.mem_singleton.mp member
    exact single_allowed pinned total (constant_iff.mp step).2.2
  | simultaneous U s ds =>
    have block := simultaneous_iff.mp step
    cases s with
    | safe => exact (block.safety rfl).elim
    | «partial» => exact (Bool.false_ne_true (total.symm.trans (block.allowPartial rfl))).elim
    | «unsafe» => exact (Bool.false_ne_true (pinned.symm.trans (block.allowUnsafe rfl))).elim
  | quotient =>
    simp only [records,Revision.quotientConstants,quotInfos,List.tail_cons,List.mem_cons,
      List.mem_nil_iff,or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact ⟨by nofun,by nofun⟩
  | family =>
    have block := (family_iff.mp step).1
    obtain ⟨same,risk,partialFlag,_⟩ := TypeFormation.public_flags block.shape member
    rw [same]
    exact ⟨fun h => (Bool.false_ne_true (pinned.symm.trans (block.permitted (risk.symm.trans h)))).elim,
      fun h => (Bool.false_ne_true (partialFlag.symm.trans h)).elim⟩

theorem visible_allowed (total : p.allowPartial = false) (history : Revision.History p t)
    (hit : t.visible.lookup n = some c) : constAllowed .safe c := by
  induction history with
  | empty => cases hit
  | step prior step ih =>
    obtain ⟨_,admitted,rfl⟩ := step_iff.mp step
    rcases TypeFormation.origin prior.valid admitted hit with before | ⟨_,member,rfl⟩
    · exact ih before
    exact member_allowed pinned total admitted member

theorem equation_allowed (history : Revision.History p t) (active : t.equations df) : eqAllowed .safe df := by
  induction history with
  | empty => obtain ⟨_,bad,_⟩ := active; cases bad
  | step prior step ih =>
    obtain ⟨e,admitted,rfl⟩ := step_iff.mp step
    rcases (admitted.equations_iff prior.valid).mp active with added | before
    · cases e with
      | constant | simultaneous => cases added
      | quotient => obtain rfl := List.mem_singleton.mp added; exact by nofun
      | family r =>
        obtain ⟨⟨_,_⟩,atRow,rfl⟩ := List.mem_map.mp added
        have member := Request.member atRow
        unfold Request.computations at member
        split at member
        · obtain ⟨_,_,_,_,eq⟩ := CallerLevels.equation_at (r := r) member
          rw [eq]
          exact fun risk => (Bool.false_ne_true (pinned.symm.trans ((family_iff.mp admitted).1.permitted risk))).elim
        · cases member
    exact ih before

variable {hidden : List Name} (history : Revision.History p t)
    (absent : ∀ n ∈ hidden, ¬ Active t n)
include history absent

theorem type_outside (total : p.allowPartial = false) (hit : t.visible.lookup n = some c) :
    c.type.mentions hidden = false := by
  have known := ((safe history pinned).constant hit (visible_allowed pinned total history hit)).2
  exact ConstructorSupport.outside (known.mono fun _ active h => absent _ h active)

theorem equation_outside (hit : t.equations df) :
    df.lhs.mentions hidden = false ∧ df.rhs.mentions hidden = false ∧ df.type.mentions hidden = false := by
  obtain ⟨l,r,ty⟩ := (safe history pinned).equation hit (equation_allowed pinned history hit)
  exact ⟨ConstructorSupport.outside (l.mono fun _ active h => absent _ h active),
    ConstructorSupport.outside (r.mono fun _ active h => absent _ h active),
    ConstructorSupport.outside (ty.mono fun _ active h => absent _ h active)⟩

end NameCoverage
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
