module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpeningCertificates
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferRunPublication

/-! # Recover the selected physical firing from the original fresh activation
Attach each actual activation ticket to its event label and reuse the
existing publication theorem. No schema is reopened to infer these labels
from the final atom. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
open Mettapedia.OSLF.Binding
open ScopedEncoding (Scope)
open ScopedTransfers (Schedules.World Live.Entry)
open ScopedTransfers.Physical (Model Knowledge Steps Represents)
open Publication (Store)
variable {S : Signature} {L C O I : Type} {locals : L → MetaArity S} {captures : C → MetaArity S}
variable [DecidableEq S.Srt] [DecidableEq L] [DecidableEq C] [DecidableEq O]
variable {outer : O → Scope (Ext S (decl locals captures))}
local notation "D" => decl locals captures
variable (P : Program locals captures O I)

def ticketRule (z : I × Nat) := openRule (key z.2 (P.localOf z.1)) (P.schema z.1)
def asEvent (z : Raw D O I) := ((z.1,z.2.1),z.2.2)
def ticketed (s : Machine D outer I) : ScopedTransfers.Schedules.World S D outer (I × Nat) := ⟨s.roots,s.log.map asEvent⟩

variable (scopes : C → Finset Nat) (offer : Machine (decl locals captures) outer I → I → Nat)

/-- The labels consumed by the ordinary firing executor are the ones
returned by the allocator at each reached prefix. They are distinct in
ticket, regardless of repeated uses of the same stored equation. -/
theorem named_word {s t : Machine D outer I} {w : List I} (ok : JointRound.run (next P scopes offer) s w = some t) :
    ∃ tags : List (I × Nat), tags.map Prod.fst = w ∧ (tags.map Prod.snd).Nodup ∧
      (∀ tag ∈ tags, tag.2 ∉ s.reserved) ∧
      JointRound.run (ScopedTransfers.Schedules.step (ticketRule P)) (ticketed s) tags = some (ticketed t) := by
  induction w generalizing s with
  | nil => cases ok; exact ⟨[],rfl,.nil,by simp,rfl⟩
  | cons i rest ih =>
    cases h : next P scopes offer s i with
    | none => simp [JointRound.run,h] at ok
    | some mid =>
      obtain ⟨n,e,fresh,ledger,hist,issued⟩ := issued_fresh P scopes offer h
      obtain ⟨tail,ids,distinct,away,ran⟩ := ih (s:=mid) (by simpa [JointRound.run,h] using ok)
      refine ⟨(i,n)::tail,by simp [ids],?_,?_,?_⟩
      · rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,distinct⟩
        intro hit; obtain ⟨item,member,eq⟩ := List.mem_map.mp hit
        exact away item member (by rw [ledger,eq]; exact Finset.mem_insert_self ..)
      · intro tag member
        rcases List.mem_cons.mp member with rfl | old
        · exact fresh
        · intro before; exact away tag old (by rw [ledger]; exact Finset.mem_insert_of_mem before)
      · have step : ScopedTransfers.Schedules.step (ticketRule P) (ticketed s) (i,n) = some (ticketed mid) := by
          simp [ScopedTransfers.Schedules.step,ticketRule,ticketed,issued,hist,asEvent]
        simpa [JointRound.run,step] using ran

theorem physical_word (hc : Presentation.Intrinsic.HeadPresentation (Ext S D))
    {s t : Machine D outer I} {word : List I} (st : Store O) (k : Knowledge)
    (rep : Represents hc s.roots st) (model : Model k)
    (ran : JointRound.run (next P scopes offer) s word = some t) :
    ∃ events out k', Steps hc (ticketRule P) st k events out k' ∧
      (events.map (fun ev => ev.1.1)) = word ∧ (events.map (fun ev => ev.1.2)).Nodup ∧
      (ticketed t).history = events.reverse ++ (ticketed s).history ∧
      Represents hc t.roots out ∧ Model k' := by
  obtain ⟨tags,ids,distinct,_,actual⟩ := named_word P scopes offer ran
  obtain ⟨events,out,k',steps,names,hist,presents,model'⟩ :=
    ScopedTransfers.Physical.whole hc (ticketRule P) (ticketed s) (ticketed t) tags st k rep model actual
  rw [← names,List.map_map] at ids distinct
  exact ⟨events,out,k',steps,ids,distinct,hist,presents,model'⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Activation
