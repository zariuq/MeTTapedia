module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointTransport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointBirths

/-! # Transport an entire original scoped and constrained execution
Each reached request is extracted by the target's own rule. The induction
keeps one permutation through all later solver cuts, not a fresh alignment
for every atom. The allow/refuse decision of a finite-budget target remains
the target solver's decision. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Ext)
open ScopedOpening.Activation (decl)
open ScopedOpening.Export (roots tag)
open ScopedOpening.Export.Ledger (Covers)
open ScopedEncoding (Scope)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "W" => Firings.Witness D O
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] (P : Program locals captures O I)

theorem word (π : Equiv.Perm Nat) {r out : R} {K final : Facts D} {w : List ((I × Nat) × W)}
    (actual : Firings.Execution (op P) r K w out final) (F : Finset Nat) (born : Born F w)
    (cov : Covers F r) (cov' : Covers (F.image π) (roots π r))
    (clean : ∀ e ∈ w, Sum.inl (P.data_.localOf e.1.1) ∉ supportArgs (P.data_.recipe e.1.1).us)
    (natural : ∀ e ∈ w, Respects P π e.1.1) :
    ∃ target, target.map Prod.fst = (w.map Prod.fst).map (tag π) ∧
      Firings.Execution (op P) (roots π r) (renameFacts π K) target (roots π out) (renameFacts π final) ∧
      Born (F.image π) target ∧ target.map (public_ P) = (w.map (public_ P)).map (moved P π) := by
  induction actual generalizing F with
  | nil => exact ⟨[],rfl,.nil ..,True.intro,rfl⟩
  | @cons r mid out K last z x rest initial later ih =>
    have newScope := born.1
    have nf : π z.2 ∉ F.image π := by simpa using newScope
    obtain ⟨both,other,y,step,req,obs⟩ := one P π z (natural (z,x) (List.mem_cons_self ..)) F (F.image π) initial cov cov'
      newScope nf (clean (z,x) (List.mem_cons_self ..))
    have carry : reqNames y.request ⊆ insert (π z.2) (F.image π) := by
      intro n hit
      rw [req] at hit
      have old := born.2.1 (request_image π x.request hit)
      rcases Finset.mem_insert.mp old with same|inF
      · exact Finset.mem_insert.mpr (.inl (by rw [← same,Equiv.apply_symm_apply]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,inF,π.apply_symm_apply n⟩)
    obtain ⟨next,ids,run_,fresh,seen⟩ := ih (insert z.2 F) born.2.2 both (by simpa only [Finset.image_insert] using other)
      (fun e h => clean e (List.mem_cons_of_mem _ h)) (fun e h => natural e (List.mem_cons_of_mem _ h))
    rw [Finset.image_insert] at fresh
    have nextK : Cut.full (renameFacts π K) y.request = renameFacts π (Cut.full K x.request) := req ▸ Renaming.full_renamed π K x.request
    rw [← nextK] at run_
    exact ⟨(tag π z,y)::next,by simp [ids],.cons step run_,⟨nf,carry,fresh⟩,by simp [obs,seen]⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
