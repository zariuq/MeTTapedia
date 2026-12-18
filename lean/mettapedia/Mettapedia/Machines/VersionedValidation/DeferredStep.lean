module

public import Mettapedia.Machines.VersionedValidation.ReadAuthority
public import Mathlib.Data.Finset.Basic

/-!
# Deferred publication of an already selected transition

A read can prepare a whole successor, not just an answer. When can an
executor install the saved successor without repeating the search? The
store stamp covers *all* data of the operation, including negative tests.
Revocation and consumption are separate observations. A generation belongs
to one grant, even if a later grant authorizes the same program.

This is the whole-store form of validation. It deliberately refuses some
harmless edits. Comparing only the output of the search would be unsound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.DeferredStep

open ReadAuthority (check check_ok_iff)

structure State (S : Type) where
  data : S
  clock : ℕ
  revoked : Finset ℕ
  spent : Finset ℕ
  deriving DecidableEq

/-- A proposal identity is distinct from the grant that issued it.
The observation can be dependent evidence; it need not identify a rule. -/
structure Offer (S X : Type) where
  grant : ℕ
  ticket : ℕ
  cut : ℕ
  observed : X
  target : S
  deriving DecidableEq

variable {S X : Type}

/-- One step of the surrounding world. Authority updates do not need to
advance the store clock. There is no rule undoing consumption or revocation. -/
inductive Edit : State S → State S → Prop
  | rewrite (s : State S) (d : S) :
    Edit s {s with data := d, clock := s.clock + 1}
  | revoke (s : State S) (g : ℕ) :
    Edit s {s with revoked := insert g s.revoked}
  | consume (s : State S) (k : ℕ) :
    Edit s {s with spent := insert k s.spent}

abbrev Later (s t : State S) := Relation.ReflTransGen Edit s t

theorem evolution {s t : State S} (h : Later s t) :
    s.clock ≤ t.clock ∧ (s.clock = t.clock → s.data = t.data) ∧
    s.revoked ⊆ t.revoked ∧ s.spent ⊆ t.spent := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl, fun _ h => h, fun _ h => h⟩
  | tail _ step ih =>
    obtain ⟨le, same, revoked, spent⟩ := ih
    cases step with
    | rewrite => exact ⟨Nat.le.step le, fun eq => False.elim
        (Nat.ne_of_lt (Nat.lt_succ_of_le le) eq), revoked, spent⟩
    | revoke => exact ⟨le, same, fun _ mem => Finset.mem_insert_of_mem (revoked mem), spent⟩
    | consume => exact ⟨le, same, revoked, fun _ mem => Finset.mem_insert_of_mem (spent mem)⟩

/-- The selected program need not decide whether some other run exists. -/
def prepare (pick : S → Option (X × S)) (s : State S) (g k : ℕ) : Option (Offer S X) :=
  if g ∈ s.revoked ∨ k ∈ s.spent then none
  else (pick s.data).map fun (x, next) => ⟨g, k, s.clock, x, next⟩

inductive Port where
  | data | grant | ticket

def entry (p : Offer S X) : Port → Option ℕ
  | .data => some p.cut
  | .grant => some p.grant
  | .ticket => some p.ticket

def active (s : State S) (g k : ℕ) : Port → Option ℕ
  | .data => some s.clock
  | .grant => if g ∈ s.revoked then none else some g
  | .ticket => if k ∈ s.spent then none else some k

def valid (s : State S) (g : ℕ) (p : Offer S X) :=
  check (entry p) (active s g p.ticket) [.data, .grant, .ticket]

theorem valid_iff (s : State S) (g : ℕ) (p : Offer S X) :
    valid s g p = .ok () ↔
      p.cut = s.clock ∧ p.grant = g ∧ g ∉ s.revoked ∧ p.ticket ∉ s.spent := by
  rw [valid, check_ok_iff]
  by_cases revoked : g ∈ s.revoked <;> by_cases spent : p.ticket ∈ s.spent <;>
    simp [entry, active, revoked, spent, eq_comm]

/-- Classifying a publication as a write even when the data are equal
protects occurrence-sensitive clients against delete/reinsert. -/
def publish (s : State S) (g : ℕ) (p : Offer S X) : Option (X × State S) :=
  match valid s g p with
  | .ok _ => some (p.observed, {s with data := p.target, clock := s.clock + 1,
                                       spent := insert p.ticket s.spent})
  | .error _ => none

theorem publish_iff (s : State S) (g : ℕ) (p : Offer S X) (x : X) (t : State S) :
    publish s g p = some (x,t) ↔
      p.cut = s.clock ∧ p.grant = g ∧ g ∉ s.revoked ∧ p.ticket ∉ s.spent ∧
      p.observed = x ∧ t = {s with data := p.target, clock := s.clock + 1,
                                    spent := insert p.ticket s.spent} := by
  have ok := valid_iff s g p
  simp only [← and_assoc] at ok
  rw [← and_assoc, ← and_assoc, ← and_assoc, ← ok]
  cases h : valid s g p <;> simp [publish, h, eq_comm]

theorem prepared {pick : S → Option (X × S)} {s : State S} {g k : ℕ}
    {p : Offer S X} (h : prepare pick s g k = some p) :
    p.grant = g ∧ p.ticket = k ∧ p.cut = s.clock ∧
    pick s.data = some (p.observed,p.target) := by
  unfold prepare at h
  split at h
  · contradiction
  · cases e : pick s.data with
    | none => simp [e] at h
    | some pair =>
      obtain ⟨x, d⟩ := pair
      simp only [e, Option.map_some, Option.some.injEq] at h
      subst p
      simp

/-- After an arbitrary history, publication has the same selected
observation *and successor* as a fresh interpretation of the program.
The executor only inspects the three stamps. -/
theorem current {pick : S → Option (X × S)} {s t u : State S} {g k supplied : ℕ}
    {p : Offer S X} {x : X} (issued : prepare pick s g k = some p)
    (trace : Later s t) (ok : publish t supplied p = some (x,u)) :
    supplied = g ∧ g ∉ t.revoked ∧ k ∉ t.spent ∧
    pick t.data = some (x,u.data) ∧ k ∈ u.spent ∧ Later t u := by
  obtain ⟨hg, hk, hc, run⟩ := prepared issued
  obtain ⟨cut, rfl, auth, unused, rfl, rfl⟩ := (publish_iff ..).mp ok
  subst g k
  have stable := (evolution trace).2.1 (hc.symm.trans cut)
  refine ⟨rfl, auth, unused, ?_, Finset.mem_insert_self .., ?_⟩
  · simpa only [← stable] using run
  · exact (Relation.ReflTransGen.single (Edit.rewrite t p.target)).tail
      (Edit.consume _ p.ticket)

/-- Spending is permanent, even when later edits restore the original data. -/
theorem cannot_replay {t u v : State S} {p : Offer S X} {g : ℕ} {x : X}
    (ok : publish t g p = some (x,u)) (later : Later u v) (offered : ℕ) :
    publish v offered p = none := by
  obtain ⟨_, _, _, _, _, rfl⟩ := (publish_iff ..).mp ok
  have mem := (evolution later).2.2.2 (Finset.mem_insert_self p.ticket t.spent)
  cases eq : publish v offered p with
  | none => rfl
  | some z =>
    obtain ⟨y, w⟩ := z
    exact False.elim (((publish_iff ..).mp eq).2.2.2.1 mem)

theorem at_cut (pick : S → Option (X × S)) (s : State S) (g k : ℕ) (x : X) (d : S) :
    (∃ p t, prepare pick s g k = some p ∧ publish s g p = some (x,t) ∧ t.data = d) ↔
      g ∉ s.revoked ∧ k ∉ s.spent ∧ pick s.data = some (x,d) := by
  constructor
  · rintro ⟨p, t, issued, result, rfl⟩
    obtain ⟨_, a, b, step, _⟩ := current issued .refl result
    exact ⟨a, b, step⟩
  · rintro ⟨a, b, step⟩
    refine ⟨⟨g,k,s.clock,x,d⟩, ⟨d,s.clock + 1,s.revoked,insert k s.spent⟩, ?_, (publish_iff ..).mpr ⟨rfl,rfl,a,b,rfl,rfl⟩, rfl⟩
    simp [prepare, a, b, step]

namespace Controls

def ready : State (List ℕ) := ⟨[42,42],0,∅,∅⟩

def take : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | x :: tail => some (x,tail)

def first : Offer (List ℕ) ℕ := ⟨0,9,0,42,[42]⟩

theorem issued : prepare take ready 0 9 = some first := by decide
theorem applies : publish ready 0 first = some (42,⟨[42],1,∅,{9}⟩) := by decide

theorem returned_content :
    let back := {ready with clock := 2}
    Later ready back ∧ take back.data = take ready.data ∧ publish back 0 first = none := by
  exact ⟨(Relation.ReflTransGen.single (Edit.rewrite ready [17])).tail
    (Edit.rewrite _ [42,42]), rfl, by decide⟩

theorem equal_grants :
    (prepare take ready 1 11).map Offer.observed = some first.observed ∧
    publish ready 1 first = none ∧ publish {ready with revoked := {0}} 0 first = none := by
  decide

end Controls

end Mettapedia.Machines.VersionedValidation.DeferredStep
