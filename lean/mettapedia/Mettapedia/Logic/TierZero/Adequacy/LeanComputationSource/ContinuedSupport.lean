module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleProposals

/-!
# Names and external scope through a mixed continuation

A typed constant has a signature at a vector of zero levels.
At a direct address its source spelling mentions the corresponding
name. Thus the syntactic name test at publication is equivalent
to freshness in the current theory, even for an earlier public
declaration which issued several names at once.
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
open Revision (Theory)
open _root_.Lean (Name)
open SelectedSpine (Host)
open Ordinary (context)
open DeclarationOrder (Library after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed PolicyFor)
open LeanDeclarations.Revised (Admits)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {old : Library N} {t : Theory} {i : N} {S : Files.Says N}
    {ci : ConstInfo} {n : Name}

open PrintedNames (Supported)
open Execution (Checks)
open OriginalArticle (Steps)
open LibraryRenaming (Scoped)

namespace Continued

variable (prior : Continued M D f large xs old t)
include prior

theorem supported (U : Nat) :
    Supported (old.map Prod.fst) t U .safe ((directory f large xs D).book.scope M U) := by
  let R := snapshot M (directory f large xs D) old t U
  have original := BranchSchedule.supported M D prior.assigned.distinct prior.order large U
  have keep : (after [] (article f large xs)).map Prod.fst ⊆ old.map Prod.fst :=
    fun _ m => by
      obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp m
      exact List.mem_map_of_mem (prior.retains hit)
  refine ⟨original.bound,original.level,?_,?_,?_,?_⟩
  · intro n ls c hit
    obtain ⟨a,v,_,seen,_⟩ := MixedHeaders.announce (R := R)
      prior.history.valid.hidden (prior.entries U) (hs := context N U) (.start (fun _ => rfl)) hit
    exact PrintedNames.signature_used _ M U n ls seen
  · intro n enabled
    have old := original.field (prior.flags enabled)
    exact ⟨fun _ m => keep (old.1 m),old.2⟩
  · intro hit n
    exact fun _ m => keep (original.number (prior.numbers hit) n m)
  · intro rev
    cases prior.history.valid.revision.symm.trans rev

theorem allowed (hit : t.visible.lookup n = some ci) : constAllowed .safe ci := by
  rcases prior.records hit with earlier | ⟨_,_,_,_,binding,_,rfl⟩
  · exact all_allowed large prior.order earlier
  exact binding.safe

theorem fresh_iff (place : Direct (directory f large xs D) i n) :
    i ∉ old.map Prod.fst ↔ t.env.lookup n = none := by
  refine ⟨?_,prior.fresh place⟩
  intro unused
  cases hit : t.env.lookup n with
  | none => rfl
  | some c =>
    have seen : t.visible.lookup n = some c.hideProof := by
      rw [Theory.visible,prior.history.valid.revision]
      exact Env.lookup_hideProofs hit
    have available := NameCoverage.default_entry prior.history (.of_history rfl prior.history)
      seen (prior.allowed seen) 0
    have supported := (prior.supported 0).name available
    rw [place.head,PrintedNames.constant] at supported
    exact (unused (supported List.mem_cons_self)).elim

end Continued

namespace Published

variable {ss : Steps N .open} (run : Published M D f large xs old t)
    (raw : Printed (Active t) ((directory f large xs D).book.scope M U) ci S)
    (authority : PolicyFor .standard .open ci) (coherent : SpineConditions large xs U t)
include run raw authority coherent

theorem single (F : Host N) :
    Scoped .open (old.map Prod.fst) S ∧ Execution.Uses F .open old S ↔
      Revision.Single .standard t ci := by
  have test := MixedFormation.selected (run.correspondence coherent 0) rfl F run.state.history.valid raw authority
  refine ⟨fun h => test.mp h.2,fun step => ⟨?_,test.mpr step⟩⟩
  exact PrintedNames.in_scope (fun _ m => (run.state.supported U).single run.state.generation raw step m) _

theorem assertion (F : Host N) :
    Checks F .open old (.require S :: ss) ↔ Revision.Single .standard t ci ∧ Checks F .open old ss := by
  rw [← run.single raw authority coherent F]
  constructor
  · intro h
    cases h with | require inside used tail => exact ⟨⟨inside,used⟩,tail⟩
  · exact fun h => .require h.1.1 h.1.2 h.2

theorem publication (site : Direct (directory f large xs D) i ci.name) (F : Host N) :
    Checks F .open old (.publish i S :: ss) ↔
      Admits .standard t (.constant ci) ∧ Checks F .open ((i,S)::old) ss := by
  have yes := run.single raw authority coherent F
  have fresh := run.state.fresh_iff site
  rw [LeanDeclarations.Revised.constant_iff]
  constructor
  · intro h
    obtain ⟨front,more⟩ := RelativeSelection.split M (xs := [.publish i S]) (ys := ss) run.state.unique h
    cases front with
    | publish clear inside used _ _ => exact ⟨⟨fresh.mp clear,authority.allowed,yes.mp ⟨inside,used⟩⟩,more⟩
  · rintro ⟨⟨free,_,step⟩,tail⟩
    obtain ⟨inside,used⟩ := yes.mpr step
    exact .publish (fresh.mpr free) inside used (.same _) tail

end Published

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
