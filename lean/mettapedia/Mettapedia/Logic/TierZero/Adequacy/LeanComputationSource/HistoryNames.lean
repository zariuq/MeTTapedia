module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeHistory

/-!
# Names available after mixed declarations

An accessible signature, transparent value or active equation uses
only accessible names. First extend by the visible records. Then use
the two independently checked sides of each new equation in that
intermediate signature. The quotient lift uses equality, so that
name must also be permitted when quotients are installed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event)
open LeanDeclarations.Revised
open TypeFormation (Protected stage)
open QuotientReduction (installed_visible_quot)
open _root_.Lean (Name)

namespace NameCoverage

abbrev Active (t : Theory) := NameAvailable t.visible .safe

abbrev Bound (t : Theory) := NameSources (Active t) t.visible t.equations .safe

variable {p : AxiomPolicy} {t u : Theory} {e : Event}
    {ci : ConstInfo} {n : Name} {df : Equation}

theorem grow (more : Grows t u) (seen : Active t n) : Active u n :=
  seen.more more.visible.lookup

theorem initial : Bound .empty where
  constant := by intro _ _ hit; cases hit
  value := by intro _ _ _ hit; cases hit
  equation := by rintro _ ⟨_,bad,_⟩; cases bad

theorem quotient (ok : Protected t) (installed : t.revision.Installed t.env)
    (member : ci ∈ t.revision.quotientConstants) : ci.hideProof.type.NamesIn (Active t) := by
  obtain ⟨q,mk,_,_,_,_,_,_,_,_,_,_,eq,_⟩ := installed_visible_quot installed
  have nameQ : Active t quotName := ⟨_,q,by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]⟩
  have nameMk : Active t quotMkName := ⟨_,mk,by decide⟩
  have nameEq : Active t eqName := ⟨_,eq,ok installed _ eq⟩
  simp only [Revision.quotientConstants,quotInfos,List.tail_cons,List.mem_cons,
    List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp [ConstInfo.hideProof,ConstInfo.type,Revision.quotientType,canonicalQuotMkType,
      canonicalQuotLiftType,canonicalQuotIndType,Expr.NamesIn,nameQ,nameMk,nameEq]

theorem fresh (valid : t.Valid) (step : Admits p t e) (ok : Protected (e.commit t))
    (prior : NameSources (Active (e.commit t)) t.visible t.equations .safe)
    (member : ci ∈ records t e) (allowed : constAllowed .safe ci.hideProof) :
    ci.hideProof.type.NamesIn (Active (e.commit t)) := by
  cases e with
  | constant =>
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨_,typed⟩ := TypeFormation.ordinary (constant_iff.mp step).2.2 allowed
    exact ((typed.forget (fun _ => valid.hidden)).namesIn prior trivial).1
  | simultaneous U s ds =>
    have risk := (simultaneous_iff.mp step).safety
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    cases s with
    | safe => exact (risk rfl).elim
    | «partial» => exact (allowed.2 rfl rfl).elim
    | «unsafe» => cases allowed.1 rfl
  | quotient => exact quotient ok (quotient_iff.mp step).1.installed member
  | family r =>
    have block := (family_iff.mp step).1
    obtain ⟨same,risk,_⟩ := TypeFormation.public_flags block.shape member
    rw [same] at allowed ⊢
    have clean : r.isUnsafe = false :=
      Bool.eq_false_iff.mpr (fun bad => nomatch allowed.1 (risk.trans bad))
    have issued : ∀ c ∈ r.records, Active ((Event.family r).commit t) c.name := by
      intro c mem
      obtain ⟨clear,flag,partialFlag,_⟩ := TypeFormation.public_flags block.shape mem
      have hit := step.lookup_iff.mpr (.inl ⟨mem,rfl⟩)
      rw [Active,NameAvailable,Theory.visible,(step.step.preserves valid).2.revision]
      refine ⟨_,Env.lookup_hideProofs hit,?_⟩
      rw [clear]
      exact ⟨fun h => (Bool.false_ne_true (clean.symm.trans (flag.symm.trans h))).elim,
        fun h => (Bool.false_ne_true (partialFlag.symm.trans h)).elim⟩
    exact family valid block (by rw [Revision.Layout.Request.safety,clean]; exact prior) issued member

theorem staged (valid : t.Valid) (step : Admits p t e) (ok : Protected (e.commit t))
    (prior : Bound t) : NameSources (Active (e.commit t)) (stage t e).visible (stage t e).equations .safe := by
  have more := (step.step.preserves valid).1
  have known := prior.mono (Q := Active (e.commit t)) (fun _ h => grow more h)
  constructor
  · intro n c hit allowed
    rw [TypeFormation.visible] at hit
    refine ⟨⟨_,hit,allowed⟩,?_⟩
    rcases TypeFormation.origin valid step hit with old | ⟨_,member,rfl⟩
    · exact (known.constant old allowed).2
    exact fresh valid step ok known member allowed
  · intro n c v hit allowed body
    rw [TypeFormation.visible] at hit
    rcases TypedSpine.origin valid step hit allowed body with old | ⟨_,_,_,typed⟩
    · exact known.value old allowed body
    exact ((typed.forget (fun _ => valid.hidden)).namesIn known trivial).1
  · intro _ hit allowed
    exact known.equation (TypeFormation.old valid hit) allowed

theorem advance (valid : t.Valid) (step : Admits p t e) (ok : Protected (e.commit t))
    (prior : Bound t) : Bound (e.commit t) := by
  have here := staged valid step ok prior
  have closed := (TypeFormation.lawful valid step).hidden
  constructor
  · intro _ _ seen allowed
    rw [← TypeFormation.visible] at seen
    exact here.constant seen allowed
  · intro _ _ _ seen allowed body
    rw [← TypeFormation.visible] at seen
    exact here.value seen allowed body
  · intro df hit allowed
    rcases (step.equations_iff valid).mp hit with added | old
    · obtain ⟨_,left,right⟩ := TypeFormation.new_rule step added
      have risk : df.isUnsafe = false := Bool.eq_false_iff.mpr (fun bad => nomatch allowed bad)
      rw [risk,ite_eq_right Bool.false_ne_true] at left right
      have l := (left.forget (fun _ => closed)).namesIn here trivial
      have r := (right.forget (fun _ => closed)).namesIn here trivial
      exact ⟨l.1,r.1,l.2.2⟩
    exact here.equation ((TypeFormation.extends_prior valid step).laws old) allowed

theorem history (run : Revision.History p t) (ok : Protected t) : Bound t := by
  induction run with
  | empty => exact initial
  | step prior step ih =>
    obtain ⟨_,here,rfl⟩ := step_iff.mp step
    exact advance prior.valid here ok (ih (ok.restrict (here.step.preserves prior.valid).1))

theorem safe (run : Revision.History p t) (pinned : p.allowUnsafe = false) : Bound t :=
  history run (.of_history pinned run)

end NameCoverage
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
