module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeCertificates

/-! # A certificate for two original executions
Start with the actual completed source, recover its original receipts, and
replay target labels with the target solver. A completed target preserves
the roots, the terminal models and the labelled receipts up to interchange.
An unfinished target retains a real prefix and is never reported as a
semantic guard refusal. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
open Mettapedia.OSLF.Binding
open ContextualFamily
open ScopedOpening (Ext)
open ScopedEncoding (Scope)
open History (facts)
open Cut (Budget Equivalent full)
variable {S : Signature} {V O I : Type} {d : V → MetaArity S} {outer : O → Scope (Ext S d)}
local notation "W" => Witness d O
variable [DecidableEq S.Srt] [DecidableEq V] [DecidableEq O] [∀ s, DecidableEq (S.Op s)]
variable (ops : I → Event d O) (cost : I → Budget)

theorem step_actual (s : Cursor d outer I) (i : I) {t : Cursor d outer I} (ok : step ops cost s i=.ok t) :
    ∃ w, Admitted s.roots t.roots (facts s.batches) (ops i) w ∧
      facts t.batches=full (facts s.batches) w.request ∧ t.history=(i,w)::s.history := by
  cases h : Publication.attempt s.roots s.saved (ops i).rule (ops i).extract (cost i) with
  | error why => simp [step,h] at ok
  | ok x =>
    obtain rfl : (⟨_,x.book,x.roots,(i,witness x)::s.history⟩ : Cursor d outer I)=t := by simpa [step,h] using ok
    exact ⟨_,issued_fires s.saved s.roots (ops i) _ h,rfl,rfl⟩

theorem completed (s t : Cursor d outer I) (word : List I) (ok : play ops cost s word=(t,.complete)) :
    ∃ ws, ws.map Prod.fst=word ∧ t.history=ws.reverse++s.history ∧
      Execution ops s.roots (facts s.batches) ws t.roots (facts t.batches) := by
  induction word generalizing s with
  | nil => cases ok; exact ⟨[],rfl,rfl,.nil ..⟩
  | cons i rest ih =>
    cases h : step ops cost s i with
    | error why => simp [play,h] at ok
    | ok mid =>
      obtain ⟨x,move,known,history⟩ := step_actual ops cost s i h
      obtain ⟨tail,ids,seen,run_⟩ := ih mid (by simpa only [play,h] using ok)
      rw [known] at run_
      exact ⟨(i,x)::tail,by simp [ids],by simpa [history,List.append_assoc] using seen,.cons move run_⟩

theorem checked (s last : Cursor d outer I) {source target : List I} (swaps : List Nat)
    (ok : PrefixExchange.certificate (oracle ops cost s) source swaps=some target)
    (original : play ops cost s source=(last,.complete)) :
    let reached := play ops cost s target
    match reached.2 with
    | .complete => reached.1.roots=last.roots ∧ Equivalent (facts last.batches) (facts reached.1.batches) ∧
      last.history.Perm reached.1.history
    | .stopped _ why _ => why=.unresolved := by
  obtain ⟨ws,ids,oldLog,run_⟩ := completed ops cost s last source original
  obtain ⟨newWord,endK,labels,targetRun,models,order⟩ := certified ops cost s run_ ids swaps ok
  have observed := play_admitted ops cost s targetRun
  rw [labels] at observed
  cases h : play ops cost s target with
  | mk reached end_ =>
    rw [h] at observed
    cases end_ with
    | stopped i why todo => exact observed.1
    | complete =>
      obtain ⟨roots,known,newLog⟩ := observed
      exact ⟨roots,known ▸ models,by rw [oldLog,newLog]; exact ((List.reverse_perm ws).trans (order.trans (List.reverse_perm newWord).symm)).append_right _⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.Firings
