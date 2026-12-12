module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportCertificate

/-! # Entry inventory and physical witnesses for mixed runs
The list of occupied root identities may be sparse. Omitting a live
occurrence is not a certificate. No index of nested atoms is required:
scope support is computed from its actual term, including nested fields. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Activation (View PublicEvent decl key)
open ScopedEncoding (Scope)
open Publication (Store)
open ScopedTransfers.Physical (Model Represents Steps Knowledge)
open ScopedHeapTransfer (coded)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "W" => ScopedTransfers.Schedules.World S (decl locals captures) outer (I × Nat)

def inventory (r : R) (sites : List O) : Finset Nat :=
  ((sites.flatMap fun o => ((r o).map support).getD []).filterMap
    (fun x => match x with | .inl n => some n.scope | .inr _ => none)).toFinset

theorem inventory_covers (r : R) (sites : List O) (caller : Finset Nat)
    (all : ∀ o t, r o=some t → o ∈ sites) : Ledger.Covers (caller ∪ inventory r sites) r := by
  intro o t hit x mem
  cases x with
  | inr _ => trivial
  | inl v =>
    apply Finset.mem_union_right
    apply List.mem_toFinset.mpr
    apply List.mem_filterMap.mpr
    exact ⟨.inl v,List.mem_flatMap.mpr ⟨o,all o t hit,by simpa only [hit,Option.map_some,Option.getD_some] using mem⟩,rfl⟩

variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] [DecidableEq I]
theorem physical (P : Catalogue locals captures O I) (r : R) (F : Finset Nat) (world : Ledger.Covers F r)
    {a b moves swaps rigid} (ok : verify P r F a b swaps rigid=some moves) (law : ∀ z ∈ b, NaturalAt (NameAlignment.perm moves) (P.recipe z.1))
    {last : W} (ran : JointRound.run (ScopedTransfers.Schedules.step (original P)) ⟨r,[]⟩ a = some last)
    (hc : Presentation.Intrinsic.HeadPresentation (Ext S D)) (store : Store O) (k : Knowledge)
    (presents : Represents hc r store) (model : Model k) :
    ∃ left right stL stR kl kr, Steps hc (original P) store k left stL kl ∧ Steps hc (original P) store k right stR kr ∧
      left.map Prod.fst=a ∧ right.map Prod.fst=b ∧
      (right.map (display P)).Perm ((left.map (display P)).map (event P (NameAlignment.perm moves))) ∧
      (∀ o, stL.read (o,[]) = (last.roots o).map (coded hc) ∧
        stR.read (o,[]) = (last.roots o).map (fun t => coded hc (instantiate (action (NameAlignment.perm moves)) t))) ∧
      Model kl ∧ Model kr := by
  obtain ⟨out,ran',paired,hist⟩ := verified P r F world ok law ran
  obtain ⟨left,stL,kl,lp,ids,lh,rl,ml⟩ := ScopedTransfers.Physical.whole hc (original P) ⟨r,[]⟩ last a store k presents model ran
  obtain ⟨right,stR,kr,rp,ids',rh,rr,mr⟩ := ScopedTransfers.Physical.whole hc (original P) ⟨r,[]⟩ out b store k presents model ran'
  change (out.history.map (display P)).Perm ((last.history.map (display P)).map _) at hist
  simp only [lh,rh,List.append_nil,List.map_reverse] at hist
  have order := (List.reverse_perm (right.map (display P))).symm.trans (hist.trans
    ((List.reverse_perm (left.map (display P))).map (event P (NameAlignment.perm moves))))
  refine ⟨left,right,stL,stR,kl,kr,lp,rp,ids,ids',order,fun o => ⟨rl o,?_⟩,ml,mr⟩
  rw [rr o,paired]
  exact Option.map_map ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Single
