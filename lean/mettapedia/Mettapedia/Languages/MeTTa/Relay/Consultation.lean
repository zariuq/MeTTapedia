module

public import Mettapedia.Languages.MeTTa.Relay.Journal
public import Mettapedia.Languages.MeTTa.Relay.Channel
public import Mettapedia.Languages.MeTTa.Relay.LivePolicy

/-!
# Resuming a dependent consultation

The request fixes a reply type. A submitted message is retained with
its interpretation in that type and a position in the proposed inspection.
Acceptance for replay does not give a new right to publish.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Consultation

open Handler Channel

variable {Q A K W : Type} {R : Q → Type}

structure Entry (K W : Type) (R : Q → Type) where
  site : K
  question : Q
  message : Delivery W
  answer : R question

def Entry.event (e : Entry K W R) : Journal.Event R := .saw e.question (.ok e.answer)

def Fits (decode : Decoder W R) (e : Entry K W R) : Prop :=
  decode e.question e.message.payload = .ok e.answer

section Prefix

variable [DecidableEq Q]

def resume : Program Q R A → List (Entry K W R) → Option (Program Q R A)
  | p, [] => some p
  | .ask q k, e :: es =>
    if h : e.question = q then resume (k (h ▸ e.answer)) es else none
  | _, _ :: _ => none

theorem journal_suffix (p r : Program Q R A) (es : List (Entry K W R))
    (ok : resume p es = some r) (more : Journal.Tape R) :
    Journal.replay p (es.map Entry.event ++ more) = Journal.replay r more := by
  induction es generalizing p with
  | nil => simp [resume] at ok; subst r; rfl
  | cons e es ih =>
    cases p <;> try contradiction
    rename_i q k
    rcases e with ⟨i,u,d,v⟩
    by_cases h : u = q
    · subst u
      simp only [resume, ↓reduceDIte] at ok
      simpa [Journal.replay, Entry.event] using ih (k v) ok
    · simp [resume, h] at ok

section Review

variable [DecidableEq K] [∀ q, DecidableEq (R q)]

/-- Check only the prefix actually consumed, consulting the receiving
interpretation again for each occurrence. New future questions are legal. -/
def review (decode : Decoder W R) :
    Program Q R A → List K → List (Entry K W R) → Option (Program Q R A × List K)
  | p, sites, [] => some (p, sites)
  | .ask q k, i :: sites, e :: es =>
    if h : e.question = q then
      if i = e.site ∧ decode e.question e.message.payload = .ok e.answer then
        review decode (k (h ▸ e.answer)) sites es
      else none
    else none
  | _, _, _ :: _ => none

theorem review_exact (decode : Decoder W R) (p r : Program Q R A)
    (sites rest : List K) (es : List (Entry K W R)) :
    review decode p sites es = some (r,rest) ↔
      sites = es.map Entry.site ++ rest ∧ (∀ e ∈ es, Fits decode e) ∧ resume p es = some r := by
  induction es generalizing p sites with
  | nil => simp [review, resume, and_comm]
  | cons e es ih =>
    cases p <;> simp [review, resume]
    rename_i q k
    cases sites with
    | nil => simp [review]
    | cons i sites =>
      by_cases h : e.question = q
      · by_cases s : i = e.site
        · by_cases ok : Fits decode e
          · simp only [Fits] at ok
            simp [review, Fits, h, s, ok, ih]
          · simp only [Fits] at ok
            simp [review, Fits, h, s, ok]
        · simp [review, s]
      · simp [review, h]

theorem review_append (decode : Decoder W R) (p : Program Q R A)
    (sites : List K) (xs ys : List (Entry K W R)) :
    review decode p sites (xs ++ ys) =
      (review decode p sites xs).bind fun cut => review decode cut.1 cut.2 ys := by
  induction xs generalizing p sites with
  | nil => simp [review]
  | cons e xs ih =>
    cases p <;> cases sites <;> try rfl
    rename_i q k i sites
    simp only [review, List.cons_append]
    split <;> try rfl
    split <;> first | rfl | apply ih

theorem reinterpreted {old : Decoder W R} {p r : Program Q R A}
    {sites rest : List K} {es : List (Entry K W R)}
    (saved : review old p sites es = some (r,rest))
    (now : Decoder W R) (sites' rest' : List K) (r' : Program Q R A) :
    review now p sites' es = some (r',rest') ↔
      sites' = es.map Entry.site ++ rest' ∧ (∀ e ∈ es, Fits now e) ∧ r = r' := by
  rw [review_exact]
  rw [review_exact] at saved
  rw [saved.2.2, Option.some.injEq]

end Review

end Prefix

section Publication

open Mettapedia.CognitiveArchitecture.GodelClaw.GateChain
open Mettapedia.Machines.VersionedValidation.DeferredStep
open LivePolicy (Permit commit commit_iff)

variable {D : Type} {gates : D → List (Gate (K × Q))}
  {decode : Decoder W R} {site : K} {q : Q}

/-- A checked message and a particular proposal for this question.
A selection contains neither evidence of a future publication nor
an assumption that a participant keeps the invitation open. -/
structure Selection (decode : Decoder W R) (gates : D → List (Gate (K × Q)))
    (site : K) (q : Q) where
  permit : Permit gates (site, q)
  before : State (Cell W)
  message : Delivery W
  ticket : ℕ
  rule : Cell W → Option (Delivery W × Cell W)
  offer : Offer (Cell W) (Delivery W)
  admitted : issue decode q message = some rule
  pending : prepare rule before permit.number ticket = some offer

namespace Selection

variable [DecidableEq D] (a : Selection decode gates site q)

def release (now : D) (s : State (Cell W)) :
    Option (Entry K W R × State (Cell W)) := do
  let (d, t) ← commit a.permit now s a.offer
  match decode q d.payload with
  | .ok v => some (⟨site,q,d,v⟩,t)
  | _ => none

theorem available (now : D) (s : State (Cell W)) (later : Later a.before s) :
    (a.release now s).isSome = true ↔ a.permit.basis = now ∧ a.before.clock = s.clock ∧
      a.permit.number ∉ s.revoked ∧ a.ticket ∉ s.spent := by
  obtain ⟨hg, hk, hc, _⟩ := prepared a.pending
  constructor
  · intro ok
    cases run : commit a.permit now s a.offer with
    | none => simp [release, run] at ok
    | some data =>
      obtain ⟨d,t⟩ := data
      obtain ⟨same,delivery⟩ := commit_iff.mp run
      obtain ⟨cut,_,auth,fresh,_⟩ := (publish_iff ..).mp delivery
      exact ⟨same,hc.symm.trans cut,auth,hk ▸ fresh⟩
  rintro ⟨same,clock,auth,fresh⟩
  let t := {s with data := a.offer.target, clock := s.clock + 1,
                   spent := insert a.offer.ticket s.spent}
  have pub : publish s a.permit.number a.offer = some (a.offer.observed,t) :=
    (publish_iff ..).mpr ⟨hc.trans clock,hg,auth,by rwa [hk],rfl,rfl⟩
  have ok := (commit_iff (grant := a.permit) (now := now)).mpr ⟨same,pub⟩
  obtain ⟨_,_,_,⟨v,hv⟩,_⟩ := delivered a.admitted a.pending later pub
  simp [release, ok, hv]

theorem received {now : D} {s t : State (Cell W)} {e : Entry K W R}
    (later : Later a.before s) (won : a.release now s = some (e,t)) :
    chainAllows (gates now) (site,q) = true ∧
    commit a.permit now s a.offer = some (a.message,t) ∧
    ∃ r : R q, e = ⟨site,q,a.message,r⟩ ∧ decode q a.message.payload = .ok r := by
  cases h : commit a.permit now s a.offer with
  | none => simp [release,h] at won
  | some pair =>
    obtain ⟨d,u⟩ := pair
    obtain ⟨same,pub⟩ := commit_iff.mp h
    obtain ⟨_,_,_,⟨r,hr⟩,eq,_⟩ := delivered a.admitted a.pending later pub
    subst d
    simp [release,h,hr] at won
    obtain ⟨rfl,rfl⟩ := won
    exact ⟨by rw [← same]; exact a.permit.evidence.yes, rfl,r,rfl,hr⟩

theorem advance [DecidableEq Q] [DecidableEq K] [∀ q, DecidableEq (R q)]
    {now : D} {s t : State (Cell W)} {e : Entry K W R}
    {p : Program Q R A} {k : R q → Program Q R A}
    {sites rest : List K} {past : List (Entry K W R)}
    (saved : review decode p sites past = some (.ask q k,site :: rest))
    (later : Later a.before s) (won : a.release now s = some (e,t)) :
    ∃ r, decode q a.message.payload = .ok r ∧
      review decode p sites (past ++ [e]) = some (k r,rest) ∧
      ∀ tail, Journal.replay p ((past ++ [e]).map Entry.event ++ tail) = Journal.replay (k r) tail := by
  obtain ⟨_,_,r,recorded,hr⟩ := a.received later won
  have step : review decode p sites (past ++ [e]) = some (k r,rest) := by
    rw [review_append, saved, recorded]
    simp [review, hr]
  exact ⟨r,hr,step,journal_suffix _ _ _ ((review_exact ..).mp step).2.2⟩

/-- A competing publication (including withdrawal) at or after
selection retires this offer, even after further world edits. -/
theorem superseded {X : Type} {s u v : State (Cell W)} {other : Offer (Cell W) X}
    {g : ℕ} {x : X} (earlier : Later a.before s)
    (wins : publish s g other = some (x, u)) (later : Later u v) (now : D) :
    a.release now v = none := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (publish_iff ..).mp wins
  have before := (evolution earlier).1
  have past : s.clock + 1 ≤ v.clock := (evolution later).1
  have old := a.available now v
    ((earlier.tail (Edit.rewrite s other.target)).tail (Edit.consume _ other.ticket) |>.trans later)
  cases eq : a.release now v with
  | none => rfl
  | some _ =>
    have impossible := (old.mp (by rw [eq]; rfl)).2.1
    omega

end Selection

end Publication

end Mettapedia.Languages.MeTTa.Relay.Consultation
