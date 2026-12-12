module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointPlan

/-! # One certificate for live constraints and independent scoped activations
The scheduling pass is performed at the source's real cuts; the supply
pass transports that *same* witnessed computation. The target uses its
own matcher and solver. No equality of chronological effects, solver
budgets or helper frames is required or concluded. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Ext)
open ScopedOpening.Activation (decl)
open ScopedOpening.Export (roots tag futures)
open ScopedOpening.Export.Ledger (Covers)
open ScopedEncoding (Scope)
open History (facts)
open Cut (Equivalent Refines)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "State" => Firings.Cursor (decl locals captures) outer (I × Nat)
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "W" => Firings.Witness D O

private theorem refines_image (π : Equiv.Perm Nat) {a b : Facts D} (sub : Refines a b) :
    Refines (renameFacts π a) (renameFacts π b) := by
  intro Y t h sol
  let old := (futures π).symm h
  have back : futures π old=h := (futures π).apply_symm_apply h
  exact back ▸ (holds_future π old b).mpr (sub t old ((holds_future π old a).mp (back.symm ▸ sol)))

theorem equivalent_image (π : Equiv.Perm Nat) {a b : Facts D} (same : Equivalent a b) :
    Equivalent (renameFacts π a) (renameFacts π b) := ⟨refines_image π same.1,refines_image π same.2⟩

private theorem image_fixed (π : Equiv.Perm Nat) (F : Finset Nat) (fix_ : NameAlignment.Fixes π F) :
    F.image π=F := by
  ext n; constructor
  · intro h; obtain ⟨x,hit,rfl⟩ := Finset.mem_image.mp h; rwa [fix_ x hit]
  · intro h; exact Finset.mem_image.mpr ⟨n,h,fix_ n h⟩

variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq I] [DecidableEq O] [∀ s, DecidableEq (S.Op s)]
variable (P : Program locals captures O I) (cost : I × Nat → Cut.Budget)

theorem semantic (pol : Registry P) (s : State) (sites : List O) (caller : Finset Nat)
    (all : ∀ o t, s.roots o=some t → o ∈ sites)
    {w : List ((I × Nat) × W)} {out : R} {K : Facts D} {target swaps moves}
    (source : Firings.Execution (op P) s.roots (facts s.batches) w out K)
    (ok : check P cost pol s sites caller w target swaps=some moves) :
    let π := NameAlignment.perm moves
    freshIn (facts s.batches) w ∧
    ∃ other final, other.map Prod.fst=target ∧ Firings.Execution (op P) s.roots (facts s.batches) other (roots π out) final ∧
      Equivalent (renameFacts π K) final ∧ freshIn (facts s.batches) other ∧
      ((w.map (public_ P)).map (moved P π)).Perm (other.map (public_ P)) := by
  let F := reserve P s sites caller
  let π := NameAlignment.perm moves
  obtain ⟨fixed,born,ordered,plan,aligned,originals⟩ := evidence P cost pol s sites caller w ok
  have held : factNames (facts s.batches) ⊆ F := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have old := ScopedOpening.Export.Single.inventory_covers s.roots sites caller all
  have cover : Covers F s.roots := fun o t live name mem =>
    ScopedOpening.Export.Ledger.enlarge (Finset.Subset.trans (Finset.subset_union_left ..) (Finset.subset_union_left ..)) name
      (old o t live name mem)
  have dataFix := ScopedOpening.Export.Ledger.initial_fixed s.roots cover π fixed
  have infoFix := fixed_facts π (facts s.batches) (fun n h => fixed n (held h))
  have setFix := image_fixed π F fixed
  obtain ⟨orderedTrace,mid,ids,actual,equiv,perm⟩ := Firings.certified (op P) cost s source rfl swaps plan
  obtain ⟨safe,syntaxOk,policiesOk⟩ := originals orderedTrace perm ids
  obtain ⟨other,labels,run_,born',obs⟩ := word P π actual F safe cover
    (by rw [setFix,dataFix]; exact cover) syntaxOk policiesOk
  rw [ids,aligned] at labels
  rw [dataFix,infoFix] at run_
  rw [setFix] at born'
  exact ⟨born_fresh F _ _ held born,other,_,labels,run_,equivalent_image π equiv,born_fresh F _ _ held born',
    obs ▸ ((perm.map (public_ P)).map (moved P π))⟩

/-- Only records emitted by this call are compared. Earlier caller-visible
receipts may remain on the entry history; their scopes are still reserved. -/
def emitted (last : State) (n : Nat) := (last.history.take n).reverse

theorem checked (pol : Registry P) (s last : State) (sites : List O) (caller : Finset Nat)
    (all : ∀ o t, s.roots o=some t → o ∈ sites) (targetCost : I × Nat → Cut.Budget)
    {a b : List (I × Nat)} {swaps moves} (issued : Firings.play (op P) cost s a=(last,.complete))
    (ok : check P cost pol s sites caller (emitted last a.length) b swaps=some moves) :
    let π := NameAlignment.perm moves
    let reached := Firings.play (op P) targetCost s b
    freshIn (facts s.batches) (emitted last a.length) ∧
    ∃ targetWord final, targetWord.map Prod.fst=b ∧ freshIn (facts s.batches) targetWord ∧
      Equivalent (renameFacts π (facts last.batches)) final ∧
      (((emitted last a.length).map (public_ P)).map (moved P π)).Perm (targetWord.map (public_ P)) ∧
      match reached.2 with
      | .complete => reached.1.roots=roots π last.roots ∧ facts reached.1.batches=final ∧
          reached.1.history=targetWord.reverse++s.history
      | .stopped i why rest => why=.unresolved ∧ ∃ before e after_, targetWord=before++(i,e)::after_ ∧
          after_.map Prod.fst=rest ∧ reached.1.history=before.reverse++s.history := by
  obtain ⟨ws,ids,original,actual⟩ := Firings.completed (op P) cost s last a issued
  have emitted_ : emitted last a.length=ws := by simp [emitted,original,← ids]
  rw [emitted_] at ok ⊢
  obtain ⟨src,other,final,labels,run_,models,born,obs⟩ := semantic P cost pol s sites caller all actual ok
  refine ⟨src,other,final,labels,born,models,obs,?_⟩
  have reached := Firings.play_admitted (op P) targetCost s run_
  rw [labels] at reached
  cases h : Firings.play (op P) targetCost s b with
  | mk cursor term => rw [h] at reached; cases term <;> exact reached

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
