module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedJointCertificate

/-! # Check the combined result at the storage and future-model boundaries
A successful original run supplies its own canonical physical firings.
Only published occurrence roots are claimed, not stale storage slots,
physical insertion order, or the same solver cost. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedOpening (Ext)
open ScopedOpening.Activation (decl)
open ScopedOpening.Export (roots action futures future_value)
open ScopedTransfers.Physical (Steps Represents Model Knowledge)
open ScopedEncoding (Scope)
open ScopedHeapTransfer (coded)
open Cut (Equivalent)
variable {S : Signature} {L C O I Y : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
local notation "R" => ScopedOccurrences.Roots (S:=Ext S (decl locals captures)) outer
local notation "State" => Firings.Cursor (decl locals captures) outer (I × Nat)
local notation "W" => Firings.Witness D O

def effects (w : List ((I × Nat) × W)) := w.map (fun x => (x.1,x.2.entry))

variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] (P : Program locals captures O I)

theorem physical (hc : Presentation.Intrinsic.HeadPresentation (Ext S D)) {r out : R} {K final} {w}
    (run_ : Firings.Execution (op P) r K w out final) (st : Metagraph.Publication.Store O) (k : Knowledge)
    (rep : Represents hc r st) (model : Model k) :
    ∃ end_ k', Steps hc (ScopedOpening.Export.Single.original P.data_) st k (effects w) end_ k' ∧
      Represents hc out end_ ∧ Model k' := by
  induction run_ generalizing st k with
  | nil => exact ⟨st,k,.nil _ _,rep,model⟩
  | cons step _ ih =>
    obtain ⟨mid,km,one,bound,sat⟩ := ScopedTransfers.Physical.one hc _ rep model step.committed
    obtain ⟨last,kl,suffix_,bound',sat'⟩ := ih mid km bound sat
    exact ⟨last,kl,.cons one suffix_,bound',sat'⟩

omit [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O] in
theorem later_models (π : Equiv.Perm Nat) {K G : Facts D} (eq : Equivalent (renameFacts π K) G)
    (extra : Facts D) {next : Y → MetaArity S} (h : Assignment D next) :
    Holds h (K.add extra) ↔ Holds (futures π h) (G.add (renameFacts π extra)) := by
  rw [holds_add,holds_add,holds_future]
  apply and_congr_left; intro _
  exact (holds_future π h K).symm.trans ⟨eq.1 next _,eq.2 next _⟩

variable [DecidableEq I] [∀ s, DecidableEq (S.Op s)]
theorem original_stores (pol : Registry P) (cost targetCost : I × Nat → Cut.Budget) (s last other : State)
    (sites : List O) (caller : Finset Nat) (all : ∀ o t, s.roots o=some t → o ∈ sites)
    {a b swaps moves} (issued : Firings.play (op P) cost s a=(last,.complete))
    (ok : check P cost pol s sites caller (emitted last a.length) b swaps=some moves)
    (replayed : Firings.play (op P) targetCost s b=(other,.complete))
    (hc : Presentation.Intrinsic.HeadPresentation (Ext S D)) (st : Metagraph.Publication.Store O) (k : Knowledge)
    (rep : Represents hc s.roots st) (model : Model k) :
    ∃ left right kl kr,
      Steps hc (ScopedOpening.Export.Single.original P.data_) st k (effects (emitted last a.length)) left kl ∧
      Steps hc (ScopedOpening.Export.Single.original P.data_) st k (effects (emitted other b.length)) right kr ∧
      Model kl ∧ Model kr ∧ (∀ o, left.read (o,[]) = (last.roots o).map (coded hc) ∧
        right.read (o,[]) = (last.roots o).map (fun v => coded hc (instantiate (action (NameAlignment.perm moves)) v))) ∧
      ∀ (more : Facts D) (target : Y → MetaArity S) (h : Assignment D target),
        Holds h ((History.facts last.batches).add more) ↔ Holds (futures (NameAlignment.perm moves) h)
          ((History.facts other.batches).add (renameFacts (NameAlignment.perm moves) more)) := by
  obtain ⟨ws,ids,hist,ran⟩ := Firings.completed (op P) cost s last a issued
  obtain ⟨wt,ids',hist',ran'⟩ := Firings.completed (op P) targetCost s other b replayed
  obtain ⟨sl,kl,lp,rl,ml⟩ := physical P hc ran st k rep model
  obtain ⟨sr,kr,rp,rr,mr⟩ := physical P hc ran' st k rep model
  obtain ⟨_,_,endK,_,_,rel,_,compare⟩ := checked P cost pol s last sites caller all targetCost issued ok
  rw [replayed] at compare
  obtain ⟨roofs,final,_⟩ := compare
  refine ⟨sl,sr,kl,kr,by simpa [emitted,hist,← ids] using lp,by simpa [emitted,hist',← ids'] using rp,
    ml,mr,fun o => ⟨rl o,?_⟩,fun more target h => later_models _ (final.symm ▸ rel) more h⟩
  rw [rr o,roofs]
  exact Option.map_map ..

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Activations
