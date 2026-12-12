module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoParticipantCounts

/-! # Channel buckets of a heated closed ρ process

Buckets are keyed by the canonical channel, not the whole input, output,
body or payload. Their Cartesian product is the exact relation of possible
partners at that channel before a communication. -/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Canonical (canonicalize)
open CanonicalBag LanguageDefGSLT CanonicalReaction
open CanonicalReactionOccurrences.Enumeration (inputView outputView)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

def inKey (p : Pattern) := (inputView p).map (fun h => canonicalize h.channel)
def outKey (p : Pattern) := (outputView p).map (fun h => canonicalize h.channel)

def receivers (s : State) (v : ReadValue) (c : Pattern) :=
  s.present.filter fun o => inKey (canonicalize (read (v o))) = some c
def senders (s : State) (v : ReadValue) (c : Pattern) :=
  s.present.filter fun o => outKey (canonicalize (read (v o))) = some c

theorem roles_disjoint (s : State) (v : ReadValue) (c d : Pattern) :
    Disjoint (receivers s v c) (senders s v d) := by
  apply Finset.disjoint_left.mpr
  intro o i j
  obtain ⟨h,_,_⟩ := Option.map_eq_some_iff.mp (Finset.mem_filter.mp i).2
  obtain ⟨k,_,_⟩ := Option.map_eq_some_iff.mp (Finset.mem_filter.mp j).2
  have clash := h.shape.symm.trans k.shape
  simp [input,output] at clash

variable {s : State} {P : RhoProcess} {v : ReadValue}

/-- Build the ground rule of the chosen participants from their shapes,
including their own continuation and message. -/
theorem partners {c : Pattern} {i j : ℕ} (rep : RepresentsBy s P v)
    (hot : ∀ o ∈ s.present, spine (v o) = 0) :
    i ∈ receivers s v c ∧ j ∈ senders s v c ↔
      ∃ r : GroundComm, canonicalize r.inputChannel = c ∧ Ready s v ⟨i,j,r⟩ := by
  constructor
  · rintro ⟨hi,hj⟩
    obtain ⟨mi,ic⟩ := Finset.mem_filter.mp hi
    obtain ⟨mj,jc⟩ := Finset.mem_filter.mp hj
    obtain ⟨a,_,ca⟩ := Option.map_eq_some_iff.mp ic
    obtain ⟨b,_,cb⟩ := Option.map_eq_some_iff.mp jc
    have ip := prime_value (rep.closed i mi) (hot i mi)
    have op := prime_value (rep.closed j mj) (hot j mj)
    rw [a.shape] at ip
    rw [b.shape] at op
    refine ⟨⟨a.channel,b.channel,a.body,b.payload,ip,op,ca.trans cb.symm⟩,ca,mi,mj,?_,
      hot i mi,hot j mj,a.shape,b.shape⟩
    change i ≠ j
    rintro rfl
    exact Finset.disjoint_left.mp (roles_disjoint s v c c) hi hj
  · rintro ⟨r,h,rd⟩
    have ri : canonicalize (read (v i)) = input r.inputChannel r.body := rd.receiver_read
    have rj : canonicalize (read (v j)) = output r.outputChannel r.payload := rd.sender_read
    exact ⟨Finset.mem_filter.mpr ⟨rd.receiver_mem,by rw [ri]; exact congrArg some h⟩,
      Finset.mem_filter.mpr ⟨rd.sender_mem,by rw [rj]; exact congrArg some (r.channels.symm.trans h)⟩⟩

/-- This counts pairs of *physical* participants of compiled firings.
Members with different bodies or payloads need not be split into classes. -/
theorem channel_choices (rep : RepresentsBy s P v) (hot : ∀ o ∈ s.present, spine (v o) = 0)
    (c : Pattern) :
    let ij := (receivers s v c).product (senders s v c)
    ij.card = (receivers s v c).card * (senders s v c).card ∧
    ∀ i j, (i,j) ∈ ij ↔ (∃ t, Selected s i j t) ∧
      inKey (canonicalize (read (v i))) = some c ∧ outKey (canonicalize (read (v j))) = some c := by
  refine ⟨Finset.card_product .., fun i j => ?_⟩
  constructor
  · intro member
    have h := Finset.mem_product.mp member
    obtain ⟨r,_,ok⟩ := (partners rep hot).mp h
    exact ⟨ready_fires rep ok,(Finset.mem_filter.mp h.1).2,(Finset.mem_filter.mp h.2).2⟩
  · rintro ⟨⟨_,sel⟩,ci,cj⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(selected_live sel).1,ci⟩,
      Finset.mem_filter.mpr ⟨(selected_live sel).2,cj⟩⟩

end Mettapedia.GSLT.Compilation.Hosting.Soup.RhoOccurrenceAlignment
