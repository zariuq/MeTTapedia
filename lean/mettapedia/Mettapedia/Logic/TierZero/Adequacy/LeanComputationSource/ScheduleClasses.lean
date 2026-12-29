module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleLifts

/-!
# Quotient class formation and reduction after a schedule

The four names are located independently of any typing assumptions.
The computation rule needs agreement of the domains of two typings of
the same partial lift. Only the case of a published quotient requires
this condition.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open Files (Names)
open FieldIndices (Scope)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open ValueWords (reading)
open IssuedVocabulary (Preserves)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {e : Entry} {ci : ConstInfo} {U other : Nat} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω} {Γ : List LocalDecl}
    {h : T (Names N) Ω head}

open CodedDerivations
open Mettapedia.GSLT.LanguageDef

open QuotientAgreement (edition)

variable {l : T (Names N) Ω UnseenValues.level} {ed : T (Names N) Ω edition}

open TypedSpine (DeclaredDomains)
open ReadbackTerms (Entered)

variable {u v : VLevel}

variable [DecidableEq N]

variable {old : DeclarationOrder.Library N} {current : Theory}
    (prior : Continued M D f large xs old current)
include prior

theorem classes (U other : Nat)
    (domains : Entry.standard .quotient ∈ published xs →
      ∀ ⦃Γ u v⦄, Entered .introduced U (Active current) current .safe Γ →
        VLevel.WF U u → VLevel.WF U v →
        DeclaredDomains current U .safe Γ (.const quotLiftName [u,v])
          (canonicalQuotLiftType.instL [u,v])) :
    MixedDirectory.Classes (snapshot M (directory f large xs D) old current U) (reading (snapshot M (directory f large xs D) old current U) other)
      (FixedTarget.Named (snapshot M (directory f large xs D) old current U)) := by
  intro Ω env hs Γ h e l ed path ctx parent
  let R := snapshot M (directory f large xs D) old current U
  have layers := Preserves.layers (D := reading R other) path
  obtain ⟨used,u,wf,rfl,rfl,rfl,rfl⟩ := open_quotient
    (other := other) prior ctx.toState parent
  have found := (listed large D [] prior.assigned.distinct prior.order used).found
  obtain ⟨ty,ctor,lift,ind⟩ := found.under_quotient (M := M) (U := U) layers u
  have single : HeadDirectory.Good U [u] := List.forall_mem_singleton.mpr wf
  constructor
  · intro _ _
    exact prior.identify used
      (ci := .quotInfo quotName 1 Revision.v438.quotientType .type) List.mem_cons_self single rfl ty
  · exact prior.identify used (ci := .quotInfo quotMkName 1 canonicalQuotMkType .ctor)
      (.tail _ List.mem_cons_self) single rfl ctor
  · intro m self
    obtain ⟨v,_,valid,_,rfl,_⟩ := ctx.scale.compare ctx.locals self
    have pair : HeadDirectory.Good U [u,v] := by simp [HeadDirectory.Good,wf,valid]
    exact prior.identify used (ci := .quotInfo quotLiftName 2 canonicalQuotLiftType .lift)
      (.tail _ (.tail _ List.mem_cons_self)) pair rfl (lift v)
  · exact prior.identify used (ci := .quotInfo quotIndName 1 canonicalQuotIndType .ind)
      (.tail _ (.tail _ (.tail _ List.mem_cons_self))) single rfl ind
  · intro c ls m active valid same
    have law := prior.grows.laws (authorized_quotient large prior.order used).2.2
    have installed : current.revision.Installed current.env := by
      rw [← prior.grows.revision]
      exact (authorized_quotient large prior.order used).1.mono prior.grows.names
    have safe := TypeFormation.Protected.of_history rfl prior.history installed
    obtain ⟨q,mk,fn,_⟩ := QuotientReduction.installed_visible_quot installed
    have fnActive : Active current quotLiftName := ⟨_,fn,by decide⟩
    obtain ⟨v,right,rfl,rfl,_⟩ := lift_coordinates (M := M) (U := U)
      (Continued.layout (M := M) (D := directory f large xs D) (other := other) path)
      ctx.distinct fnActive found layers wf active valid same
    have history := prior.history
    have signature := TypedSpine.projected history prior.stable
    exact ⟨u,v,rfl,rfl,TypedSpine.lift_license (R := R) history.valid.hidden signature ctx.entered
      installed safe law ⟨_,q,by simp [constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial]⟩
      ⟨_,mk,by decide⟩ ty ctor (domains used ctx.entered wf right) wf right⟩

theorem directory_table (U other : Nat)
    (domains : Entry.standard .quotient ∈ published xs →
      ∀ ⦃Γ u v⦄, Entered .introduced U (Active current) current .safe Γ →
        VLevel.WF U u → VLevel.WF U v →
        DeclaredDomains current U .safe Γ (.const quotLiftName [u,v])
          (canonicalQuotLiftType.instL [u,v])) :
    MixedDirectory.Table (snapshot M (directory f large xs D) old current U) (reading (snapshot M (directory f large xs D) old current U) other)
      (FixedTarget.Named (snapshot M (directory f large xs D) old current U)) :=
  ⟨inferInstance,prior.lines U,family_directory prior U other,classes prior U other domains⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
