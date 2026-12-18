module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundTables
public import Mettapedia.Machines.VersionedValidation.DeferredStep
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Publishing a round from a table of partial results

A round is requested for a collection of distinct grant instances. Each
coordinate is a partial deterministic operation on the chosen observation
of the store. Different derivations of the same store need not be distinct
operations. The result below is not valid for an observer of those derivations.

A table has one row per subset of grants. Every edge into a row must
produce its saved state. No canonical enumeration of the subsets or of the
predecessors is imposed. Publication additionally checks the version, every
grant, and the identity of the offered batch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.JointPublication

open Mettapedia.Machines.VersionedValidation.DeferredStep
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound

variable {S : Type} {fire : S → ℕ → Option S} {s : S} {batch : Finset ℕ}


structure Plan (S : Type) where
  grants : Finset ℕ
  ticket : ℕ
  version : ℕ
  target : S
  deriving DecidableEq

def draft [DecidableEq S] (fire : S → ℕ → Option S) (s : State S) (b : Finset ℕ)
    (key : ℕ) : Option (Plan S) :=
  if b.Nonempty ∧ Disjoint b s.revoked ∧ key ∉ s.spent ∧ check fire s.data b = true then
    (face fire s.data b).map fun out => ⟨b, key, s.clock, out⟩
  else none

def publishRound (s : State S) (authority : Finset ℕ) (p : Plan S) : Option (State S) :=
  if p.grants = authority ∧ s.clock = p.version ∧ Disjoint authority s.revoked ∧
       p.ticket ∉ s.spent then
    some {s with data := p.target, clock := s.clock + 1, spent := insert p.ticket s.spent}
  else none

theorem published_iff (s t : State S) (p : Plan S) (g : Finset ℕ) :
    publishRound s g p = some t ↔
      p.grants = g ∧ s.clock = p.version ∧ Disjoint g s.revoked ∧ p.ticket ∉ s.spent ∧
      t = {s with data := p.target, clock := s.clock + 1, spent := insert p.ticket s.spent} := by
  simp [publishRound, eq_comm, and_assoc]

theorem exact_at_cut [DecidableEq S] (fire : S → ℕ → Option S) (s : State S)
    (b : Finset ℕ) (key : ℕ) (target : S) :
    (∃ p t, draft fire s b key = some p ∧ publishRound s b p = some t ∧ t.data = target) ↔
      b.Nonempty ∧ Disjoint b s.revoked ∧ key ∉ s.spent ∧
        ∃ table, Agrees fire s.data b table ∧ table b = target := by
  constructor
  · rintro ⟨p, t, prep, done, ht⟩
    unfold draft at prep
    split at prep
    · rename_i h
      obtain ⟨row, good⟩ := (admits_iff ..).mpr h.2.2.2
      rw [good.canonical (Finset.Subset.refl _)] at prep
      cases prep
      obtain ⟨_, _, _, _, rfl⟩ := (published_iff ..).mp done
      exact ⟨h.1, h.2.1, h.2.2.1, row, good, ht⟩
    · contradiction
  · rintro ⟨ne, permitted, fresh, row, good, rfl⟩
    refine ⟨⟨b, key, s.clock, row b⟩,
      ⟨row b, s.clock + 1, s.revoked, insert key s.spent⟩, ?_, ?_, rfl⟩
    · rw [draft, ite_eq_left ⟨ne, permitted, fresh, (admits_iff ..).mp ⟨row,good⟩⟩,
          good.canonical (Finset.Subset.refl _)]
      rfl
    · exact (published_iff ..).mpr ⟨rfl, rfl, permitted, fresh, rfl⟩

/-- Later publication preserves the actual result for *every* order of
the original grants; not just for the order the checker happened to try. -/
theorem serializable [DecidableEq S] {start current finish : State S}
    {p : Plan S} {k : ℕ} {actual : Finset ℕ}
    (issued : draft fire start batch k = some p)
    (edits : Later start current) (done : publishRound current actual p = some finish) :
    batch = actual ∧ Disjoint batch current.revoked ∧ k ∈ finish.spent ∧
    ∀ order : List ℕ, order.Nodup → order.toFinset = batch →
      run fire current.data order = some finish.data := by
  unfold draft at issued
  split at issued
  · rename_i h
    obtain ⟨tab, ok⟩ := (admits_iff ..).mpr h.2.2.2
    rw [ok.canonical (Finset.Subset.refl _)] at issued
    cases issued
    obtain ⟨ha, clock, active, _, rfl⟩ := (published_iff ..).mp done
    change batch = actual at ha
    subst actual
    refine ⟨rfl, active, Finset.mem_insert_self .., ?_⟩
    intro order nd hb
    have same := (evolution edits).2.1 clock.symm
    rw [← same, ok.ordered order nd (by rw [hb]), hb]
  · contradiction

theorem irrevocable {s t u : State S} {p : Plan S}
    (accepted : publishRound s batch p = some t) (changes : Later t u) (grants : Finset ℕ) :
    publishRound u grants p = none := by
  obtain ⟨_, _, _, _, rfl⟩ := (published_iff ..).mp accepted
  have memory := (evolution changes).2.2.2 (Finset.mem_insert_self p.ticket s.spent)
  simp [publishRound, memory]



namespace Fund

abbrev Store := ℕ × Finset ℕ

/-- Each action spends a token and records the recipient. There is no
distinguished token in this observer, but recipient identities do matter. -/
def pay (state : Store) (i : ℕ) : Option Store :=
  match state.1 with
  | 0 => none
  | n + 1 => some (n, insert i state.2)

def book (coins : ℕ) (members : Finset ℕ) : Store :=
  (coins - members.card, members)

theorem covered (coins : ℕ) (b : Finset ℕ) (enough : b.card ≤ coins) :
    Agrees pay (coins, ∅) b (book coins) := by
  refine ⟨by simp [book], ?_⟩
  intro prior subset i hi
  obtain ⟨mem, fresh⟩ := Finset.mem_sdiff.mp hi
  have le := Finset.card_le_card (Finset.insert_subset mem subset)
  rw [Finset.card_insert_of_notMem fresh] at le
  simp only [pay, book, Finset.card_insert_of_notMem fresh]
  have h : coins - prior.card = coins - (prior.card + 1) + 1 := by omega
  rw [h]

theorem conservation (s t : Store) (order : List ℕ) (ok : run pay s order = some t) :
    order.length + t.1 = s.1 := by
  induction order generalizing s with
  | nil => simp only [run, Option.some.injEq] at ok; simp [ok]
  | cons i xs ih =>
    obtain ⟨n, names⟩ := s
    cases n with
    | zero => simp [run, pay] at ok
    | succ n =>
      have h := ih (n, insert i names) ok
      simp only [List.length_cons]
      simp only at h
      omega

theorem feasible (coins : ℕ) (b : Finset ℕ) :
    check pay (coins, ∅) b = true ↔ b.card ≤ coins := by
  constructor
  · intro yes
    obtain ⟨tab, ok⟩ := (admits_iff ..).mpr yes
    have result := conservation _ _ _ (ok.ordered (b.sort (· ≤ ·))
      (Finset.sort_nodup ..) (by simp))
    simp only [Finset.length_sort] at result
    omega
  · exact fun h => (admits_iff ..).mp ⟨_, covered coins b h⟩

def initial (n : ℕ) : State Store := ⟨(n,∅),0,∅,∅⟩

theorem commit_exact (n : ℕ) (b : Finset ℕ) (ticket : ℕ) (out : Store) :
    (∃ p t, draft pay (initial n) b ticket = some p ∧
        publishRound (initial n) b p = some t ∧ t.data = out) ↔
      b.Nonempty ∧ b.card ≤ n ∧ out = book n b := by
  rw [exact_at_cut]
  constructor
  · rintro ⟨ne, _, _, table, witness, rfl⟩
    have le := (feasible n b).mp ((admits_iff ..).mp ⟨table, witness⟩)
    have one : face pay (n, ∅) b = some (table b) := witness.canonical (Finset.Subset.refl _)
    have other := (covered n b le).canonical (Finset.Subset.refl _)
    exact ⟨ne, le, Option.some.inj (one.symm.trans other)⟩
  · rintro ⟨ne, le, rfl⟩
    exact ⟨ne, by simp [initial], by simp [initial], _, covered n b le, rfl⟩

theorem two_tokens :
    check pay (2,∅) {0,1} = true ∧ check pay (2,∅) {0,2} = true ∧
      check pay (2,∅) {1,2} = true ∧ check pay (2,∅) {0,1,2} ≠ true := by
  simp only [ne_eq, feasible]
  decide

end Fund

end Mettapedia.Languages.MeTTa.Relay.JointPublication
