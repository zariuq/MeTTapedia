module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryBinding
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleTerminals
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceDeclarations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingIff
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContributionGrowth

/-!
# An ordinary continuation of a scheduled library

A continuation keeps every earlier line. Its new names refer
to ordinary declarations printed in the common vocabulary.
The two coverage properties connect original source lines to
visible reference declarations in both directions. No conversion
or selection judgment is a field of this invariant.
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
open Revision (Theory Grows)
open _root_.Lean (Name)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {xs : List Command} {old : Library N} {t : Theory} {i : N} {S : Files.Says N}
    {ci : ConstInfo} {n : Name}

structure Continued (M : Places N) (D : Index N) (f : Key → N) (large : Bool)
    (xs : List Command) (old : Library N) (t : Theory) : Prop where
  assigned : Labels D f xs
  order : ordered [] xs = true
  unique : (old.map Prod.fst).Nodup
  history : Revision.History .standard t
  grows : Grows (finalTheory large xs) t
  laws : ∀ ⦃df⦄, t.equations df → (finalTheory large xs).equations df
  flags : ∀ ⦃g n⦄, t.allow g n = true → (finalTheory large xs).allow g n = true
  retains : after [] (article f large xs) ⊆ old
  issued : ∀ ⦃i S⦄, (i,S) ∈ old → (i,S) ∈ after [] (article f large xs) ∨
    ∃ ci, Binding M (directory f large xs D) (Active t) i S ci ∧
      t.visible.lookup ci.name = some ci.hideProof
  records : ∀ ⦃n c⦄, t.visible.lookup n = some c → (finalTheory large xs).visible.lookup n = some c ∨
    ∃ i S ci, (i,S) ∈ old ∧ Binding M (directory f large xs D) (Active t) i S ci ∧
      n = ci.name ∧ c = ci.hideProof

theorem Continued.initial (M : Places N) (assigned : Labels D f xs) (good : ordered [] xs = true)
    (large : Bool) :
    Continued M D f large xs (after [] (article f large xs)) (finalTheory large xs) :=
  ⟨assigned,good,ordered_lines large assigned.distinct good,(library large good).2.1,
    .refl _,fun _ h => h,fun _ _ h => h,List.Subset.refl _,
    fun _ _ h => .inl h,fun _ _ h => .inl h⟩

namespace Continued

variable (prior : Continued M D f large xs old t)
include prior

theorem direct : DirectSuffix f large xs old := by
  intro i line member
  rcases prior.issued member with scheduled | ⟨_,binding,seen⟩
  · exact .inl scheduled
  exact .inr (binding.link seen old 0).depth.ends

theorem active (hit : i ∈ old.map Prod.fst) :
    Active t ((directory f large xs D).refer i) := by
  obtain ⟨⟨a,line⟩,member,rfl⟩ := List.mem_map.mp hit
  rcases prior.issued member with original | ⟨_,atName,seen⟩
  · obtain ⟨e,used,rfl,rfl⟩ := line_at original
    have place := (listed large D [] prior.assigned.distinct prior.order used).found
    rw [place.reference]
    have publicName := included e
    rw [← exported large .empty] at publicName
    obtain ⟨c,entry,eq⟩ := List.mem_map.mp publicName
    rw [← eq]
    exact ⟨c,prior.grows.visible.lookup (stored large prior.order used entry),allowed large e entry⟩
  · rw [atName.name]
    exact ⟨_,seen,atName.safe⟩

theorem fresh (place : Direct (directory f large xs D) i n) (free : t.env.lookup n = none) :
    i ∉ old.map Prod.fst := by
  intro used
  have name := prior.active used
  rw [place.name] at name
  obtain ⟨_,hit,_⟩ := name
  rw [Theory.visible,prior.history.valid.revision] at hit
  change (t.env.lookup n).map ConstInfo.hideProof = some _ at hit
  rw [free] at hit
  cases hit

theorem address (known : Active t n) :
    DeclaringNames.Assigned (directory f large xs D).route.raw (directory f large xs D).refer n := by
  obtain ⟨ci,hit,legal⟩ := known
  rcases prior.records hit with earlier | ⟨_,_,_,_,binding,rfl,rfl⟩
  · exact prior.assigned.final large prior.order ⟨_,earlier,legal⟩
  · rw [DeclaringNames.Assigned,binding.label,binding.name]

theorem iff_header (used : Entry.standard .equivalence ∈ published xs) : IffInstalled t.visible := by
  obtain ⟨type,ctor⟩ := iff_installed large prior.order used
  exact ⟨prior.grows.visible.lookup type,prior.grows.visible.lookup ctor⟩

theorem proof_records : TypeGeneration.EquivalenceOnly t := by
  intro n enabled
  obtain ⟨used,rfl⟩ := fields large prior.order (.inl (prior.flags enabled))
  exact ⟨rfl,prior.iff_header used⟩

theorem stable : ProjectionUniverses.Stable t := by
  intro _ _ _ _ _ _ _ _ _ _ _ type enabled _ _ _ _ _ _ _ arity
  exact .inl (.inl (prior.proof_records.proof_records type enabled arity))

theorem generation : TypeGeneration.Generation t .safe :=
  .of_history prior.history prior.stable (.of_history rfl prior.history)

theorem extend (item : Binding M (directory f large xs D) (Active t) i S ci)
    (admitted : Admits .standard t (.constant ci)) :
    Continued M D f large xs ((i,S)::old) (t.append [ci]) := by
  have before := prior.history.valid
  obtain ⟨more,next⟩ := admitted.step.preserves before
  have grow : Grows t (t.append [ci]) := more
  have keep : ∀ n, Active t n → Active (t.append [ci]) n := by
    rintro n ⟨_,hit,safe⟩
    exact ⟨_,grow.visible.lookup hit,safe⟩
  have clear := prior.fresh item.toDirect (LeanDeclarations.Revised.constant_iff.mp admitted).1
  refine ⟨prior.assigned,prior.order,List.nodup_cons.mpr ⟨clear,prior.unique⟩,
    .step prior.history admitted.step,prior.grows.trans grow,?_,prior.flags,
    fun _ m => .tail _ (prior.retains m),?_,?_⟩
  · intro df law
    exact prior.laws (TypeFormation.old (t := t) (e := .constant ci) before law)
  · intro a line member
    rcases List.mem_cons.mp member with eq | oldItem
    · cases eq
      refine .inr ⟨ci,item.grow keep,?_⟩
      rw [Theory.visible,show (t.append [ci]).revision = .v438 from before.revision]
      exact Env.lookup_hideProofs (Env.lookup_extend_self _ _)
    · rcases prior.issued oldItem with first | ⟨_,given,hit⟩
      · exact .inl first
      exact .inr ⟨_,given.grow keep,grow.visible.lookup hit⟩
  · intro n info hit
    rcases PrintedNames.original before hit with ⟨rfl,rfl⟩ | existing
    · exact .inr ⟨i,S,ci,List.mem_cons_self,item.grow keep,rfl,rfl⟩
    rcases prior.records existing with first | ⟨a,s,c,member,binding,same,hidden⟩
    · exact .inl first
    exact .inr ⟨a,s,c,.tail _ member,binding.grow keep,same,hidden⟩

end Continued

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
