module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantArity

/-!
# Exact name and level bounds in a mixed history

Every accessible name has a use at any ambient universe count.
Conversely even a constant exposed through a local definition
must have its declared arity. These results do not depend on
stability of the projection guards under level substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open LeanDeclarations.Revised (step_iff records)
open Revision.Core (Event result)
open IndependentFamilies (Sequence)
open ReadbackTerms (Entered)
open IndependentWitnesses (Entry)
open TypeFormation (Protected)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace NameCoverage

variable {p : AxiomPolicy} {t : Theory} {U : Nat} {n : Name} {c : ConstInfo}
    {x y T : Expr} {P Q : Name → Prop} {Γ : List LocalDecl} {df : Equation}

theorem lookup {es : List Event} (valid : t.Valid) (accepted : Sequence p t es) :
    (result t es).env.lookup n = some c ↔
      (c ∈ es.flatMap (records t) ∧ c.name = n) ∨ t.env.lookup n = some c := by
  induction accepted with
  | empty => simp [result]
  | @next t e es here rest ih =>
    obtain ⟨more,next⟩ := here.step.preserves valid
    rw [result,List.foldl_cons,Event.next_eq]
    change (result (e.commit t) es).env.lookup n = some c ↔ _
    rw [ih next,here.lookup_iff,funext (PublicationOrder.same_records more),List.flatMap_cons,
      List.mem_append,or_and_right,or_assoc,or_left_comm]

theorem active_iff {es : List Event} (valid : t.Valid) (accepted : Sequence p t es) :
    Active (result t es) n ↔
      (∃ c ∈ es.flatMap (records t), c.name = n ∧ constAllowed .safe c.hideProof) ∨ Active t n := by
  simp only [Active,NameAvailable,Theory.visible,(accepted.grows valid).2.revision,valid.revision]
  constructor
  · rintro ⟨c,hit,allowed⟩
    change ((result t es).env.lookup n).map ConstInfo.hideProof = some c at hit
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp hit
    rcases (lookup valid accepted).mp read with ⟨mem,name⟩ | prior
    · exact .inl ⟨_,mem,name,allowed⟩
    exact .inr ⟨_,Env.lookup_hideProofs prior,allowed⟩
  · rintro (⟨c,mem,name,allowed⟩ | ⟨c,hit,allowed⟩)
    · exact ⟨_,Env.lookup_hideProofs ((lookup valid accepted).mpr (.inl ⟨mem,name⟩)),allowed⟩
    have old : t.visible.lookup n = some c := by rw [Theory.visible,valid.revision]; exact hit
    have new := (accepted.grows valid).1.visible.lookup old
    rw [Theory.visible,(accepted.grows valid).2.revision] at new
    exact ⟨_,new,allowed⟩

theorem retarget (ctx : Entered .introduced U P t .safe Γ) : Entered .introduced U Q t .safe Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at ctx
  induction ctx with
  | initial => exact .initial
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact .formed ih ty
  | inhabited _ typed ih => exact .inhabited ih typed
  | domain _ fn ih => exact .domain ih fn
  | defined _ typed ih => exact .defined ih typed

variable (run : Revision.History p t)
include run

theorem definition (hit : t.visible.lookup n = some c) (allowed : constAllowed .safe c)
    (body : c.deltaValue? = some x) : x.LevelWF c.uvars := by
  induction run with
  | empty => cases hit
  | step prior step ih =>
    obtain ⟨_,here,rfl⟩ := step_iff.mp step
    rcases TypedSpine.origin prior.valid here hit allowed body with old | ⟨_,_,_,typed⟩
    · exact ih old
    exact ((typed.forget (fun _ => prior.valid.hidden)).levelScope (by simp)).1

theorem equation (seen : t.equations df) :
    df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars := by
  induction run with
  | empty => obtain ⟨_,bad,_⟩ := seen; cases bad
  | step prior step ih =>
    obtain ⟨_,here,rfl⟩ := step_iff.mp step
    rcases (here.equations_iff prior.valid).mp seen with added | old
    · exact (TypeFormation.new_rule here added).levels
    exact ih old

variable (ok : Protected t)
include ok

theorem signature (hit : t.visible.lookup n = some c) (allowed : constAllowed .safe c) :
    c.type.LevelWF c.uvars := by
  induction run with
  | empty => cases hit
  | step prior step ih =>
    obtain ⟨_,here,rfl⟩ := step_iff.mp step
    rcases TypeFormation.origin prior.valid here hit with old | ⟨_,mem,rfl⟩
    · exact ih (ok.restrict (here.step.preserves prior.valid).1) old
    obtain ⟨_,typed⟩ := TypeFormation.fresh prior.valid ok here mem allowed
    have closed := (TypeFormation.lawful prior.valid here).hidden
    exact ((typed.forget (fun _ => closed)).levelScope (by simp)).1

theorem default_entry (hit : t.visible.lookup n = some c) (allowed : constAllowed .safe c) (U : Nat) :
    Entry t U .safe n (List.replicate c.uvars .zero) (List.replicate c.uvars .zero) c := by
  have scope : ∀ l ∈ List.replicate c.uvars VLevel.zero, l.WF U := by
    intro l mem
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    trivial
  exact ⟨hit,allowed,signature run ok hit allowed,scope,scope,List.length_replicate,
    forall₂_equiv_refl _⟩

variable (ctx : Entered .introduced U P t .safe Γ)
include ctx

theorem occurrence :
    (∃ ls y T, Revision.Derives t U .safe Γ (.const n ls) y T) ↔ Active t n := by
  constructor
  · rintro ⟨ls,y,T,proof⟩
    obtain ⟨_,entry⟩ := ConstantArity.entry run ctx proof
    exact ⟨_,entry.seen,entry.safe⟩
  · rintro ⟨c,hit,allowed⟩
    exact ⟨_,(ConstantArity.available run ctx).mpr ⟨_,default_entry run ok hit allowed U⟩⟩

theorem context : ContextNamesIn (Active t) Γ :=
  ReadbackContexts.names (fun _ => run.valid.hidden) (history run ok) (retarget ctx)

theorem names (proof : Revision.Derives t U .safe Γ x y T) :
    x.NamesIn (Active t) ∧ y.NamesIn (Active t) ∧ T.NamesIn (Active t) :=
  (proof.forget (fun _ => run.valid.hidden)).namesIn (history run ok) (context run ok ctx)

end NameCoverage
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
