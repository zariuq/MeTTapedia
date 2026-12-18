module

public import Mettapedia.Languages.MeTTa.Relay.Forecast
public import Mettapedia.Languages.MeTTa.Relay.SealedConsent

/-!
# Releasing a reviewed finding

A ballot pertains to one edition, not to an answer in isolation.
The result, its decisions and the observed typed replies are checked
against the catalogue; the original participant-labelled messages
determine who must consent. An independent reviewer holds another
seat. The public notice contains a reference and the returned index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Report

open Handler Channel Journal Diagnosis Forecast
open Consent SealedConsent
open Mettapedia.Machines.VersionedValidation.DeferredStep
open Mettapedia.CognitiveArchitecture.GodelClaw.GateChain

variable {Q W D A K : Type} {R : Q → Type}

structure Edition (W : Type) (R : Q → Type) where
  program : Program Q R ℕ
  models : List (World R)
  bound : ℕ
  strategy : Strategy R ℕ
  decoder : Decoder W R
  records : List (Adaptive.Event W R)
  result : ℕ

namespace Edition

def contributor : Adaptive.Event W R → Option ℕ
  | .read e => some e.message.sender
  | .chose _ _ => none

def authors (d : Edition W R) := (d.records.filterMap contributor).toFinset

/-- None is the referee. A contributor gets one seat for all their
occurrences, not one approval copied across different editions. -/
abbrev Seat (d : Edition W R) := Option (↥d.authors)

theorem author_iff (d : Edition W R) (n : ℕ) :
    n ∈ d.authors ↔ ∃ e, .read e ∈ d.records ∧ e.message.sender = n := by
  simp only [authors, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨e,he,h⟩
    cases e with
    | chose => contradiction
    | read e => exact ⟨e,he,Option.some.inj h⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨.read e,he,rfl⟩

def tape (d : Edition W R) := d.records.map Adaptive.Event.erase
def request (d : Edition W R) := (d.tape, d.result)

end Edition

variable [DecidableEq Q] [∀ q, DecidableEq (R q)]

structure Checked (d : Edition W R) where
  choices : List (Adaptive.Choice R ℕ)
  reviewed : Adaptive.review d.decoder 0 d.program d.records = some (.ret d.result, choices)
  coverage : Covers d.program d.bound 0 d.models
  forecast : Predicts d.models d.program d.strategy d.tape d.result

/-- An edition can be checked without trusting its planner or
assuming the observation is covered by the catalogue. -/
theorem checked_iff (d : Edition W R) :
    Nonempty (Checked d) ↔
      (∀ j : ℕ, ∀ w, d.models[j]? = some w → Correct w j d.program d.bound) ∧
      (∃ (j : ℕ) (w : World R), d.models[j]? = some w ∧ supportedBy w d.records) ∧
      ∃ xs, Adaptive.review d.decoder 0 d.program d.records = some (.ret d.result,xs) ∧
        Adaptive.audit d.strategy xs := by
  constructor
  · rintro ⟨c⟩
    have certified := (covers_iff ..).mp ⟨c.coverage⟩
    obtain ⟨fit, audit⟩ := (one_lookup d.strategy c.coverage c.reviewed).mp c.forecast
    exact ⟨by simpa using certified,fit,c.choices,c.reviewed,audit⟩
  · rintro ⟨all,fit,xs,cut,audit⟩
    obtain ⟨coverage⟩ := (covers_iff d.program d.bound 0 d.models).mpr (by simpa using all)
    exact ⟨xs,cut,coverage,(one_lookup d.strategy coverage cut).mpr ⟨fit,audit⟩⟩

section Publication

variable {d : Edition W R} {C : d.Seat → Type} {reference : ℕ}
    {gates : D → List (Gate (Tape R × ℕ))}

/-- One edition per reference in the panel. The payload is
immutable; the permissions and the issuing basis are not. -/
def release (d : Edition W R) (reference : ℕ) {C : d.Seat → Type} (s : Session C) :
    Option ((ℕ × ℕ) × Session C) :=
  if s.pending ∧ ∀ member, s.reply member = .agrees then
    some ((reference, d.result), {s with pending := false})
  else none

def Accounted (r : Roster d.Seat A K) (reference : ℕ)
    (log : List (Attempt d.Seat A K)) (member : d.Seat) : Prop :=
  (∃ cmd ∈ log, cmd.participant = member ∧ r.holds cmd.actor (r.address member) ∧
    cmd.plan = reference ∧ cmd.envelope = .yes ∧ cmd.intended = .yes) ∧
  (∀ cmd ∈ log, cmd.participant = member → cmd.intended ≠ .withdraw)

structure Mandate (d : Edition W R) (gates : D → List (Gate (Tape R × ℕ))) where
  finding : Checked d
  permit : LivePolicy.Permit gates d.request

variable [DecidableEq D] {m : Mandate d gates} {r : Roster d.Seat A K}
    {log : List (Attempt d.Seat A K)} {before : Scene C}
    {u v t : State (Session C)} {k : ℕ} {draft : Offer (Session C) (ℕ × ℕ)}
    {now : D} {notice : ℕ × ℕ}

/-- The public notice projects only the reference and result. The
justification remains at the panel, including the origin of each yes. -/
theorem at_release
    (ready : prepare (release d reference) u m.permit.number k = some draft)
    (later : Later u v) (history : Replies r reference before log v.data)
    (done : LivePolicy.commit m.permit now v draft = some (notice,t)) :
    notice = (reference,d.result) ∧ t.data.pending = false ∧ k ∈ t.spent ∧
    chainAllows (gates now) d.request = true ∧
    (∀ member, Accounted r reference log member) ∧
    Adaptive.audit d.strategy m.finding.choices ∧ cost d.tape ≤ d.bound ∧
    ∀ j : ℕ, (∃ w, d.models[j]? = some w ∧ supportedBy w d.records) ↔ j = d.result := by
  obtain ⟨same,won⟩ := LivePolicy.commit_iff.mp done
  obtain ⟨_,_,_,step,spent,_⟩ := current ready later won
  unfold release at step
  split at step
  · rename_i all
    obtain ⟨eq,s⟩ := Prod.mk.inj (Option.some.inj step)
    refine ⟨eq.symm, by rw [← s], spent, by rw [← same]; exact m.permit.evidence.yes, ?_,
      Forecast.unique m.finding.coverage m.finding.reviewed m.finding.forecast⟩
    exact fun member => ⟨origin history member (all.2 member),
      fun _ h who => not_withdrawn history member (all.2 member) h who⟩
  · contradiction

/-- An editor's change of mind cannot be repaired by finding an
alternative derivation or by replaying the mathematical article. -/
theorem withdrawn
    (ready : prepare (release d reference) u m.permit.number k = some draft)
    (later : Later u v) (member : d.Seat) (no : v.data.reply member ≠ .agrees) :
    LivePolicy.commit m.permit now v draft = none := by
  cases h : LivePolicy.commit m.permit now v draft with
  | none => rfl
  | some pair =>
    obtain ⟨_,_,_,step,_⟩ := current ready later (LivePolicy.commit_iff.mp h).2
    unfold release at step
    split at step
    · rename_i all
      exact False.elim (no (all.2 member))
    · contradiction

/-- Conversely, precisely the conditions for the panel to be able to
publish the finding at this cut, with fresh grant and ticket numbers. -/
theorem available (gates : D → List (Gate (Tape R × ℕ)))
    (d : Edition W R) (now : D) (reference g k : ℕ)
    {C : d.Seat → Type} (u : State (Session C)) :
    (∃ m : Mandate d gates, ∃ draft t, m.permit.number = g ∧
       prepare (release d reference) u g k = some draft ∧
       LivePolicy.commit m.permit now u draft = some ((reference,d.result),t)) ↔
    Nonempty (Checked d) ∧ chainAllows (gates now) d.request = true ∧
      g ∉ u.revoked ∧ k ∉ u.spent ∧ u.data.pending = true ∧
      ∀ member, u.data.reply member = .agrees := by
  constructor
  · rintro ⟨m,offer,t,rfl,ready,done⟩
    obtain ⟨same,won⟩ := LivePolicy.commit_iff.mp done
    obtain ⟨_,grant,fresh,step,_⟩ := current ready .refl won
    refine ⟨⟨m.finding⟩,by rw [← same]; exact m.permit.evidence.yes,grant,fresh,?_⟩
    unfold release at step
    split at step <;> first | assumption | contradiction
  · rintro ⟨⟨e⟩,yes,grant,fresh,ok⟩
    obtain ⟨offer,t,ready,won,_⟩ := (at_cut (release d reference) u g k (reference,d.result)
      {u.data with pending := false}).mpr ⟨grant,fresh,by simp [release,ok]⟩
    exact ⟨⟨e,⟨g,now,LivePolicy.approve yes⟩⟩,offer,t,rfl,ready,
      LivePolicy.commit_iff.mpr ⟨rfl,won⟩⟩

end Publication

namespace Controls

open Forecast.Controls

def field (w : World Bits) : Edition Bool Bits :=
  ⟨guess, [w], 1, preferLeft, decodeBit, light, 0⟩

def evidence : Checked (field bright) :=
  ⟨[],rfl,⟨⟨rfl⟩,()⟩,matching.2⟩

theorem no_explanation : ¬ Nonempty (Checked (field dark)) :=
  fun ⟨c⟩ => unmatched.2.2 c.forecast

abbrev Member := (field bright).Seat
def contributor : Member := some ⟨12,by decide⟩
def referee : Member := none
abbrev Options (_ : Member) := Bool
def before : Scene Options :=
  fun p => ⟨true,if p.isSome then 12 else 30,4,{false,true},{1}⟩
def queue (vote : Member → Reply) : State (Session Options) :=
  ⟨⟨before,vote,true⟩,2,∅,∅⟩

def docket : Roster Member (Option Member) Member :=
  ⟨id,Function.injective_id,fun actor key => actor = some key⟩
def yes (p : Member) : Attempt Member (Option Member) Member :=
  ⟨some p,p,p,40,.yes,.yes⟩

theorem votes : Replies docket 40 before [yes contributor,yes referee]
    (queue (fun _ => .agrees)).data := by
  have one := Replies.record (yes referee) .agrees
    (Replies.start (C := Options) (r := docket) (plan := 40) (before := before))
    ⟨rfl,rfl,rfl,rfl⟩ rfl
  have two := Replies.record (yes contributor) .agrees one ⟨rfl,rfl,rfl,rfl⟩ (by decide)
  have both : Function.update (Function.update (fun _ : Member => Reply.invited) referee .agrees)
      contributor .agrees = fun _ => .agrees := by
    funext p
    cases p with
    | none => decide
    | some x =>
      obtain ⟨a,ha⟩ := x
      simp [Edition.authors,field,light,Edition.contributor] at ha
      subst a
      exact Function.update_self ..
  simpa only [yes,both,queue] using two

def rules (d : ℕ) : List (Gate (Tape Bits × ℕ)) :=
  [fun x => x.2 == 0,fun _ => d != 1]

theorem live :
    ∃ m : Mandate (field bright) rules, ∃ draft t,
      m.permit.number = 2 ∧
      prepare (release (field bright) 40) (queue (fun _ => .agrees)) 2 7 = some draft ∧
      LivePolicy.commit m.permit 0 (queue (fun _ => .agrees)) draft = some ((40,0),t) :=
  (available ..).mpr ⟨⟨evidence⟩, rfl, by simp [queue], by simp [queue], rfl, fun _ => rfl⟩

theorem no_review :
    let wait := queue (fun p => if p.isSome then .agrees else .invited)
    prepare (release (field bright) 40) wait 2 7 = none := by
  intro wait
  have missing : ¬ (∀ p, wait.data.reply p = .agrees) := fun h =>
    (by decide : Reply.invited ≠ .agrees) (h referee)
  simp [prepare,release,missing]

end Controls

end Mettapedia.Languages.MeTTa.Relay.Report
