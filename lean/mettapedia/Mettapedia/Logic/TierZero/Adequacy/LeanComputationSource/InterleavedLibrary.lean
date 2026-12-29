module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedTerms

/-!
# Forward conversion over the actual publication order

The old equations and the typed origins of earlier transparent
definitions can be reused after permuting the available library.
The temporary order used for the exchange proof is immaterial
to the comparison of typed terms.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open DeclarationOrder (Library)

namespace BranchSchedule

noncomputable section

open Revision.Core (result)

namespace Interleaving

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {all xs : List Command} {old now : Library N} {t : Theory} {i : N}
    {S : Files.Says N} {ci : ConstInfo} {n : Name}

open PrintedNames (Supported)
open MixedReadback (Forward)

theorem rearranged (prior : Continued M D f large xs old t) (perm : old.Perm now) :
    Continued M D f large xs now t where
  assigned := prior.assigned
  order := prior.order
  unique := (perm.map Prod.fst).nodup_iff.mp prior.unique
  history := prior.history
  grows := prior.grows
  laws := prior.laws
  flags := prior.flags
  retains _ h := perm.mem_iff.mp (prior.retains h)
  issued _ _ h := prior.issued (perm.mem_iff.mpr h)
  records _ _ h := by
    rcases prior.records h with earlier | ⟨i,S,item,member,rest⟩
    · exact .inl earlier
    exact .inr ⟨i,S,item,perm.mem_iff.mp member,rest⟩

namespace State

variable (site : State M D f large all xs old t)
include site

theorem continued : Continued M D f large xs old t := by
  obtain ⟨_,swap,run⟩ := site.sorted
  exact rearranged run.state swap.symm

theorem data (U : Nat) : ProofFields.LibraryData M old t U (D.book.scope M U) := by
  obtain ⟨_,swap,run⟩ := site.sorted
  rw [← site.prepared.fixed _ site.cut]
  apply site.continued.library_data
  intro n ci v us hit legal value wf length
  exact ((run.library_data U).definitions hit legal value wf length).reuse
    (fun _ m => swap.mem_iff.mpr m) (.start (fun _ => rfl))

theorem forward (U : Nat) : Forward (snapshot M D old t U) := by
  have separate := site.continued.separate U
  rw [site.prepared.fixed _ site.cut] at separate
  have data := site.data U
  exact ⟨fun _ => rfl,separate,data.entries,.inr ⟨rfl,rfl,data⟩⟩

theorem supported (U : Nat) :
    Supported (old.map Prod.fst) t U .safe (D.book.scope M U) := by
  have result := site.continued.supported U
  rwa [site.prepared.fixed _ site.cut] at result

end State

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
