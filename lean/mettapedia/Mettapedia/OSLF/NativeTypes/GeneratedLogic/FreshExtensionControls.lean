module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.FreshExtension

/-!
# A bag of requests and receipts

A ticket bearing an atom may be filed once. In the extension an outstanding
request can become a ticket bearing a fresh atom. Old bags are the ones
without outstanding requests. Their forward observations are unchanged
even though a ticket which used to have no predecessor now has one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Allocation.Controls

inductive Entry
  | request
  | ticket (name : ℕ)
  | filed (name : ℕ)
  deriving DecidableEq

open Entry

abbrev Bag := Multiset Entry

def Entry.names : Entry → Finset ℕ
  | .request => ∅
  | .ticket n | .filed n => {n}

def Entry.label : Entry → String
  | .request => "request"
  | .ticket n => "ticket" ++ toString n
  | .filed n => "filed" ++ toString n

/-- A homogeneous parallel bag. Each process is its own presentation
as a singleton. Constructor observations identify individual entries. -/
def desk : NativeStructure Bag where
  step p l q := (l = .any ∨ l = .rule 0) ∧
    ∃ (n : ℕ) (rest : Bag), p = ticket n ::ₘ rest ∧ q = filed n ::ₘ rest
  built p name ps := ∃ x : Entry, p = {x} ∧ name = x.label ∧ ps = []
  split whole k p q := k = .hashBag ∧ whole = p + q
  empty p k := k = .hashBag ∧ p = 0
  single p k x := k = .hashBag ∧ p = x
  body _ _ := False
  multiBody _ _ _ := False
  bound _ _ := False
  typed _ type := type = .base "Bag"
  named p term := ∃ x : Entry, p = {x} ∧ term = .apply x.label []
  same := Eq
  apply p q := p + q
  inRelation p name := ∃ x ∈ p, x.label = name

def tickets : Allocation ℕ Bag where
  request p k := p = {Entry.request} ∧ k = fun n => {ticket n}
  parallel := (· + ·)
  support p := p.toFinset.biUnion Entry.names
  policy w a := a ∉ w
  rule := 1

theorem supported : tickets.Supported desk where
  ordinary := by
    rintro _ _ _ ⟨_, n, rest, rfl, rfl⟩
    simp [tickets, Multiset.toFinset_cons, Entry.names]
  parts := by
    rintro _ _ _ ⟨_, rfl⟩
    simp [tickets, Finset.union_biUnion]
  parallel := by
    intro p q
    simp [tickets, Finset.union_biUnion]
  request := by
    rintro _ _ ⟨rfl, rfl⟩ a
    simp [tickets, Entry.names]

def Old (p : Bag) : Prop := Entry.request ∉ p

theorem generated : desk.Generated Old where
  step := by
    rintro _ _ _ _ past ⟨_, n, rest, rfl, rfl⟩
    simpa [Old] using past
  built := by
    rintro _ _ _ _ ⟨_, _, _, rfl⟩
    simp
  split := by
    rintro _ _ _ _ past ⟨_, rfl⟩
    simpa [Old] using past
  single := by
    rintro _ _ _ past ⟨_, rfl⟩
    exact past
  body := by intro _ _ _ body; cases body
  multiBody := by intro _ _ _ _ body; cases body
  apply := by
    intro p q first second
    simp [desk, Old, show Entry.request ∉ p from first, show Entry.request ∉ q from second]

theorem old_forward (w : Finset ℕ) {p : Bag} (old : Old p) (φ : Formula 0) (forward : φ.forward = true) :
    desk.sat Env.closed φ p ↔ (tickets.running desk).sat Env.closed φ (w, p) := by
  apply Allocation.forward_iff generated _ w old φ forward
  rintro p k h ⟨rfl, _⟩
  exact h (Multiset.mem_singleton.mpr rfl)

theorem ready : tickets.Ready desk {Entry.request} (fun n => {ticket n}) :=
  .root ⟨rfl, rfl⟩

theorem ticket_is_old (a : ℕ) : Old {ticket a} := by simp [Old]

/-- At the same old ticket the past changes. -/
theorem past_changes (a : ℕ) :
    ¬ desk.sat Env.closed (.sometimeBefore .any .top) {ticket a} ∧
      (tickets.running desk).sat Env.closed (.sometimeBefore .any .top) ({a}, {ticket a}) := by
  refine incoming_issue (w := ∅) ready (a := a) (by simp) (by simp [tickets]) ?_
  rintro p ⟨_, n, rest, _, eq⟩
  have inside : filed n ∈ ({ticket a} : Bag) := by rw [eq]; exact Multiset.mem_cons_self ..
  simp at inside

/-- The two requests may be served in either order. The equal final
multisets still contain two individual tickets. -/
theorem independent :
    let start : Finset ℕ × Bag := (∅, {Entry.request} + {Entry.request})
    let first : Finset ℕ × Bag := ({0}, {ticket 0} + {Entry.request})
    let second : Finset ℕ × Bag := ({1}, {Entry.request} + {ticket 1})
    let finish : Finset ℕ × Bag := ({0, 1}, {ticket 0} + {ticket 1})
    tickets.Step desk start .any first ∧ tickets.Step desk first .any finish ∧
    tickets.Step desk start .any second ∧ tickets.Step desk second .any finish := by
  apply issue_square (w := ∅) (a := 0) (b := 1) _ _ ready ready (by simp) (by simp)
    (by decide) (by simp [tickets]) (by simp [tickets])
  · exact fun _ _ => ⟨rfl, rfl⟩
  · intro w a b ha _ ne
    exact fun h => (Finset.mem_insert.mp h).elim ne ha

theorem distinct_choices :
    (tickets.running desk).sat Env.closed (.atLeast 2 .forward .any .top) (∅, {Entry.request}) :=
  two_choices (a := 0) (b := 1) ready (by simp) (by simp) (by decide)
    (by simp [tickets]) (by simp [tickets])

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Allocation.Controls
