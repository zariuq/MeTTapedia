module

public import Mettapedia.Machines.VersionedValidation.DeferredStep
public import Mathlib.Data.Fintype.EquivFin

/-!
# Replacing an intention under a shared allowance

A task has one current question, regardless of how many workers hold
proposals. Replacing the question is a paid transition, including
when the new question is identical. Checking the answer is not part
of that transition. The final publication needs a separate permission
for that question, its answer, its turn and a still current basis.

We count accepted transitions. No bound on silent work or on the
response time of an external service is assumed or obtained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.TaskCredit

open DeferredStep

inductive Task (Q A : Type) where
  | live (left : ℕ) (last : Option Q)
  | stopped
  | sent (answer : A)
  deriving DecidableEq

inductive Action (Q A : Type) where
  | ask (next : Q)
  | stop
  | send (left : ℕ) (question : Q) (answer : A)
  deriving DecidableEq

variable {Q A D : Type}

/-- Specification by the enabled changes of one task. No requirement
on the origin or similarity of a replacement question. -/
inductive Acts (accepts : Q → A → Prop) :
    Task Q A → Action Q A → Task Q A → Prop where
  | ask (n last q) : Acts accepts (.live (n+1) last) (.ask q) (.live n (some q))
  | stop (n last) : Acts accepts (.live n last) .stop .stopped
  | send {q a} (n) : accepts q a → Acts accepts (.live n (some q)) (.send n q a) (.sent a)

inductive Authorized (accepts : Q → A → Prop) : Action Q A → Prop where
  | ask (q) : Authorized accepts (.ask q)
  | stop : Authorized accepts .stop
  | send {q a} (n) : accepts q a → Authorized accepts (.send n q a)

def requiresBasis : Action Q A → Bool
  | .send .. => true
  | _ => false

variable [DecidableEq Q]

/-- Selection does not itself run or check the proposed computation. -/
def select (op : Action Q A) : Task Q A → Option (Action Q A × Task Q A)
  | .live n last =>
    match op with
    | .ask q => match n with
      | 0 => none
      | k+1 => some (op, .live k (some q))
    | .stop => some (op, .stopped)
    | .send k q a =>
      if k = n ∧ last = some q then some (op, .sent a) else none
  | _ => none

variable {P : Q → A → Prop} {s t : Task Q A} {op next : Action Q A}

theorem Acts.offer (step : Acts P s op t) :
    Authorized P op ∧ select op s = some (op,t) := by
  cases step with
  | ask => exact ⟨.ask _,rfl⟩
  | stop => exact ⟨.stop,rfl⟩
  | send n ok => exact ⟨.send n ok,by simp [select]⟩

theorem explains (auth : Authorized P op) (chosen : select op s = some (next,t)) :
    op = next ∧ Acts P s next t := by
  cases s with
  | sent | stopped => contradiction
  | live n last =>
    cases auth with
    | ask q =>
      cases n with
      | zero => contradiction
      | succ k =>
        cases chosen
        exact ⟨rfl,.ask ..⟩
    | stop =>
      cases chosen
      exact ⟨rfl,.stop ..⟩
    | send k ok =>
      simp only [select] at chosen
      split at chosen
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        cases chosen
        exact ⟨rfl,.send _ ok⟩
      contradiction

variable [DecidableEq D] {accepts : D → Q → A → Prop} {basis live : D}
  {origin now after : State (Task Q A)} {g k supplied : ℕ}
  {draft : Offer (Task Q A) (Action Q A)}

def settle (basis live : D) (now : State (Task Q A)) (g : ℕ)
    (draft : Offer (Task Q A) (Action Q A)) :=
  if requiresBasis draft.observed = true → basis = live then publish now g draft else none

omit [DecidableEq Q] in
theorem settle_iff :
    settle basis live now supplied draft = some (next,after) ↔
      (requiresBasis next = true → basis = live) ∧
        publish now supplied draft = some (next,after) := by
  unfold settle
  constructor
  · split
    case isFalse => simp
    rename_i ok
    intro posted
    have same := ((publish_iff ..).mp posted).2.2.2.2.1
    exact ⟨same ▸ ok,posted⟩
  rintro ⟨ok,posted⟩
  have same := ((publish_iff ..).mp posted).2.2.2.2.1
  rw [same, ite_eq_left ok]
  exact posted

omit [DecidableEq Q] [DecidableEq D] in
theorem Acts.refresh (step : Acts (accepts basis) s op t)
    (same : requiresBasis op = true → basis = live) : Acts (accepts live) s op t := by
  cases step with
  | ask => exact .ask ..
  | stop => exact .stop ..
  | send n ok =>
    obtain rfl := same rfl
    exact .send n ok

/-- No race is resolved by comparing the computed answers. Both the
current task state and the original right must support the step. -/
theorem delayed (permit : Authorized (accepts basis) op)
    (issued : prepare (select op) origin g k = some draft)
    (past : Later origin now) (posted : settle basis live now supplied draft = some (next,after)) :
    op = next ∧ Acts (accepts live) now.data next after.data ∧
    supplied = g ∧ g ∉ now.revoked ∧ k ∉ now.spent ∧ Later now after ∧
    ∀ future, Later after future → ∀ other (d : D), settle basis d future other draft = none := by
  obtain ⟨stable,pub⟩ := settle_iff.mp posted
  obtain ⟨byWhom,active,free,step,_,later⟩ := current issued past pub
  obtain ⟨rfl,allowed⟩ := explains permit step
  have nowAllowed := allowed.refresh stable
  refine ⟨rfl,nowAllowed,byWhom,active,free,later,?_⟩
  intro future more other d
  unfold settle
  rw [cannot_replay pub more other]
  simp

/-- At the time of selection this protocol also realizes every
permitted move, including a stop with credits still left. -/
theorem realizes (law : D → Q → A → Prop) (b : D)
    (s : State (Task Q A)) (g k : ℕ) (op : Action Q A) (target : Task Q A) :
    (Authorized (law b) op ∧
      ∃ p u, prepare (select op) s g k = some p ∧
        settle b b s g p = some (op,u) ∧ u.data = target) ↔
    g ∉ s.revoked ∧ k ∉ s.spent ∧ Acts (law b) s.data op target := by
  have own (p : Offer (Task Q A) (Action Q A)) : settle b b s g p = publish s g p := by
    simp [settle]
  simp only [own, at_cut]
  constructor
  · rintro ⟨auth,live,available,selected⟩
    exact ⟨live,available,(explains auth selected).2⟩
  rintro ⟨live,available,h⟩
  exact ⟨h.offer.1,live,available,h.offer.2⟩

/-- A schedule lists successful actions and their interpretation at
commit. Its policies may depend on all preceding observations. -/
inductive Schedule {S : Type} (action : D → S → Action Q A → S → Prop) :
    S → List (D × Action Q A) → S → Prop where
  | nil (s : S) : Schedule action s [] s
  | more {s t u : S} {d a events} : action d s a t → Schedule action t events u →
      Schedule action s ((d,a)::events) u

/-- Selection may have occurred earlier, even alongside another
proposal. Between accepted turns the surroundings may spend tickets
or revoke grants; any actual task change must occur in the schedule. -/
def Staged (law : D → Q → A → Prop) (d : D)
    (s : State (Task Q A)) (a : Action Q A) (u : State (Task Q A)) :=
  ∃ b origin current g k p supplied, Later s current ∧ s.data = current.data ∧
    Authorized (law b) a ∧ prepare (select a) origin g k = some p ∧
    Later origin current ∧ settle b d current supplied p = some (a,u)

variable {events : List (D × Action Q A)}

theorem project (path : Schedule (Staged accepts) now events after) :
    Schedule (fun d => Acts (accepts d)) now.data events after.data := by
  induction path with
  | nil => exact .nil _
  | more step _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,same,auth,issued,past,ok⟩ := step
    exact .more (same.symm ▸ (delayed auth issued past ok).2.1) ih

theorem implement (law : D → Q → A → Prop) (initial : State (Task Q A))
    (path : Schedule (fun d => Acts (law d)) initial.data events t) :
    ∃ final, Schedule (Staged law) initial events final ∧ final.data = t := by
  generalize he : initial.data = start at path
  induction path generalizing initial with
  | nil => exact ⟨_, .nil _, he⟩
  | @more s v u d a tail step _ ih =>
    subst s
    obtain ⟨g,hg⟩ := Infinite.exists_notMem_finset initial.revoked
    obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset initial.spent
    obtain ⟨auth,p,current,prep,ok,eq⟩ := (realizes law d initial g k a v).mpr ⟨hg,hk,step⟩
    obtain ⟨final,rest,last⟩ := ih current eq
    exact ⟨final,.more ⟨d,initial,initial,g,k,p,g,.refl,rfl,auth,prep,.refl,ok⟩ rest,last⟩

/-- Exact observable schedules. The reverse implication chooses fresh
grants and tickets, not particular identities supplied by a caller. -/
theorem schedules (law : D → Q → A → Prop) (initial : State (Task Q A)) :
    (∃ final, Schedule (Staged law) initial events final ∧ final.data = t) ↔
      Schedule (fun d => Acts (law d)) initial.data events t := by
  constructor
  · rintro ⟨_,path,rfl⟩
    exact project path
  exact implement law initial

omit [DecidableEq D] [DecidableEq Q] in
theorem Schedule.snoc {S : Type} {step : D → S → Action Q A → S → Prop}
    {x y : S} {d : D} {a : Action Q A} :
    Schedule step x (events ++ [(d,a)]) y ↔
      ∃ z, Schedule step x events z ∧ step d z a y := by
  induction events generalizing x with
  | nil =>
    constructor
    · intro p
      cases p with
      | more h t => cases t; exact ⟨_, .nil _, h⟩
    rintro ⟨z,p,h⟩
    cases p
    exact .more h (.nil _)
  | cons head more ih =>
    constructor
    · intro p
      cases p with
      | more h t =>
        obtain ⟨z,u,last⟩ := ih.mp t
        exact ⟨z,.more h u,last⟩
    rintro ⟨z,p,h⟩
    cases p with
    | more s t => exact .more s (ih.mpr ⟨z,t,h⟩)

def requests (A : Type) (qs : List (D × Q)) : List (D × Action Q A) :=
  qs.map fun (d,q) => (d,.ask q)

def latest (previous : Option Q) (qs : List (D × Q)) : Option Q :=
  qs.foldl (fun _ x => some x.2) previous

variable {m n : ℕ} {first last : Option Q}
omit [DecidableEq D] [DecidableEq Q] in
theorem running :
    Schedule (fun d => Acts (accepts d)) (.live m first) events (.live n last) ↔
      ∃ qs, events = requests A qs ∧ m = n + qs.length ∧ last = latest first qs := by
  constructor
  · intro p
    induction events using List.reverseRecOn generalizing n last with
    | nil =>
      cases p
      exact ⟨[],rfl,rfl,rfl⟩
    | append_singleton before e ih =>
      obtain ⟨d,a⟩ := e
      obtain ⟨z,prior,h⟩ := Schedule.snoc.mp p
      cases h with
      | ask n prev q =>
        obtain ⟨qs,rfl,count,top⟩ := ih prior
        exact ⟨qs ++ [(d,q)], by simp [requests], by simp; omega, by simp [latest]⟩
  rintro ⟨qs,rfl,rfl,rfl⟩
  induction qs generalizing first with
  | nil => exact .nil _
  | cons e tail ih =>
    rw [List.length_cons,← Nat.add_assoc]
    exact .more (.ask _ _ e.2) (ih (first := some e.2))

/-- A published answer comes from the last paid question, at its
actual remaining credit and a basis accepting that answer. There
can be no later question, even with a new right for the same task. -/
theorem sent_iff {a : A} (start : now.data = .live m none) :
    (∃ final, Schedule (Staged accepts) now events final ∧ final.data = .sent a) ↔
      ∃ qs d n q, events = requests A qs ++ [(d,.send n q a)] ∧
        m = n + qs.length ∧ latest none qs = some q ∧ accepts d q a := by
  rw [schedules,start]
  constructor
  · intro p
    cases events using List.reverseRecOn with
    | nil => cases p
    | append_singleton before e =>
      obtain ⟨d,a⟩ := e
      obtain ⟨z,prior,h⟩ := Schedule.snoc.mp p
      cases h with
      | @send q a n ok =>
        obtain ⟨qs,rfl,count,top⟩ := running.mp prior
        exact ⟨qs,d,n,q,rfl,count,top.symm,ok⟩
  rintro ⟨qs,d,n,q,rfl,count,last,ok⟩
  exact Schedule.snoc.mpr ⟨_,running.mpr ⟨qs,rfl,count,last.symm⟩,.send n ok⟩

theorem stopped_iff (start : now.data = .live m none) :
    (∃ final, Schedule (Staged accepts) now events final ∧ final.data = .stopped) ↔
      ∃ qs d, events = requests A qs ++ [(d,.stop)] ∧ qs.length ≤ m := by
  rw [schedules,start]
  constructor
  · intro p
    cases events using List.reverseRecOn with
    | nil => cases p
    | append_singleton before e =>
      obtain ⟨d,a⟩ := e
      obtain ⟨z,prior,h⟩ := Schedule.snoc.mp p
      cases h with
      | stop n prev =>
        obtain ⟨qs,rfl,count,_⟩ := running.mp prior
        exact ⟨qs,d,rfl,by omega⟩
  rintro ⟨qs,d,rfl,le⟩
  exact Schedule.snoc.mpr ⟨_,running.mpr ⟨qs,rfl,by omega,rfl⟩,.stop (m - qs.length) _⟩

def remaining : Task Q A → ℕ
  | .live n _ => n + 1
  | _ => 0

omit [DecidableEq D] [DecidableEq Q] in
theorem Acts.decrease (step : Acts P s op t) : remaining t < remaining s := by
  cases step <;> simp [remaining]

omit [DecidableEq D] [DecidableEq Q] in
theorem bounded (path : Schedule (fun d => Acts (accepts d)) s events t) :
    events.length + remaining t ≤ remaining s := by
  induction path with
  | nil => simp
  | more step _ ih =>
    have := step.decrease
    rw [List.length_cons]
    omega

/-- At most m paid attempts and one terminal action. This applies to
any mixture of strategies and to all orders of competing drafts. -/
theorem allowance (path : Schedule (Staged accepts) now events after)
    (start : now.data = .live m first) : events.length ≤ m + 1 := by
  have bound := bounded (project path)
  rw [start,remaining] at bound
  exact Nat.le_trans (Nat.le_add_right _ _) bound

theorem sharp (law : D → Q → A → Prop) (b : D) (q : Q)
    (start : now.data = .live m none) :
    ∃ tr final, Schedule (Staged law) now tr final ∧ tr.length = m+1 ∧ final.data = .stopped := by
  let qs := List.replicate m (b,q)
  have size : qs.length = m := List.length_replicate ..
  obtain ⟨final,history,endState⟩ :=
    (stopped_iff (accepts := law) (events := requests A qs ++ [(b,.stop)]) start).mpr
      ⟨qs,b,rfl,size.le⟩
  exact ⟨_,final,history,by simp [requests,size],endState⟩

omit [DecidableEq Q] in
/-- Competing proposals need not have the same grant, ticket or
payload. Once one commits, no other at its original cut can follow. -/
theorem competition {other : Offer (Task Q A) (Action Q A)}
    (same : other.cut = draft.cut)
    (used : settle basis live now supplied draft = some (next,after))
    {future : State (Task Q A)} (later : Later after future) (g' : ℕ) (d d' : D) :
    settle d d' future g' other = none := by
  have past := (evolution later).1
  obtain ⟨cut,_,_,_,_,target⟩ := (publish_iff ..).mp (settle_iff.mp used).2
  rw [target] at past
  change now.clock + 1 ≤ future.clock at past
  cases e : settle d d' future g' other with
  | none => rfl
  | some res =>
    obtain ⟨x,u⟩ := res
    have := ((publish_iff ..).mp (settle_iff.mp e).2).1
    omega

end Mettapedia.Machines.VersionedValidation.TaskCredit
