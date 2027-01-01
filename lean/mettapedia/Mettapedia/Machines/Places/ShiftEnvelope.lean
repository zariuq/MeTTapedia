module

public import Mettapedia.Machines.Places.ShiftOrigin

/-!
# Filtering inverse shift queries

A generation records the smallest and largest shifted addresses, the
greatest displacement, and a set of marks. A mark may represent many
addresses. The summary rules out probes but never supplies a result.
Reservations for arithmetic overflow are separate from membership.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ShiftOrigin

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

variable {Bit H : Type}

structure Entry (H : Type) where
  address : Nat
  source : Term H
  base : Nat
  gap : Nat

def Entry.Valid (resolve : Nat → Term H) (e : Entry H) :=
  resolve e.address = Term.lift e.base e.gap e.source

/-- A later shift in the earlier gap can be recorded at the original
source. No argument of the source needs to be inspected. -/
theorem Entry.extend {resolve : Nat → Term H} {e : Entry H}
    (valid : e.Valid resolve) (next d extra : Nat) (lo : e.base ≤ d)
    (hi : d ≤ e.base + e.gap)
    (made : resolve next = Term.lift d extra (resolve e.address)) :
    Entry.Valid resolve { e with address := next, gap := e.gap + extra } := by
  show resolve next = Term.lift e.base (e.gap + extra) e.source
  rw [made, valid, combine _ _ _ _ _ lo hi]

structure Request where
  address : Nat
  depth : Nat
  count : Nat
  extra : Nat

def Serves (e : Entry H) (q : Request) : Prop :=
  e.address = q.address ∧ e.base ≤ q.depth ∧ q.depth + q.count ≤ e.base + e.gap

theorem resume {e : Entry H} {q : Request} {resolve : Nat → Term H}
    (valid : e.Valid resolve) (yes : Serves e q) (args : List (Term H))
    (length : args.length = q.count) :
    edit q.depth q.extra args (resolve q.address) =
      Term.lift e.base (e.gap - q.count + q.extra) e.source := by
  rw [← yes.1, valid, ← length]
  exact inside _ _ _ _ _ _ yes.2.1 (by rw [length]; exact yes.2.2)

theorem fits {e : Entry H} {q : Request} (yes : Serves e q)
    (max : Nat) (room : e.gap + q.extra ≤ max) :
    q.count ≤ e.gap ∧ e.gap - q.count + q.extra ≤ max := by
  unfold Serves at yes
  omega

structure Envelope (Bit : Type) where
  active : Bool
  low : Nat
  high : Nat
  width : Nat
  marked : Bit → Bool

namespace Envelope

def reset : Envelope Bit := ⟨false, 0, 0, 0, fun _ => false⟩

variable (hash : Nat → Bit)

def Holds (s : Envelope Bit) (e : Entry H) : Prop :=
  s.active ∧ s.low ≤ e.address ∧ e.address ≤ s.high ∧ e.gap ≤ s.width ∧ s.marked (hash e.address)

def Possible (s : Envelope Bit) (q : Request) : Prop :=
  s.active ∧ s.low ≤ q.address ∧ q.address ≤ s.high ∧ q.count ≤ s.width ∧
    s.marked (hash q.address)

def Covers (s : Envelope Bit) (rows : List (Entry H)) : Prop :=
  ∀ e ∈ rows, Holds hash s e

theorem reset_covers : Covers (H := H) hash reset [] := by simp [Covers]

/-- Every exact hit survives the filter. A collision, a stale bit after
eviction and a displacement belonging to another address are all harmless. -/
theorem no_false_negative {s : Envelope Bit} {e : Entry H} {q : Request}
    (stored : Holds hash s e) (hit : Serves e q) : Possible hash s q := by
  rcases stored with ⟨active, lo, hi, width, marked⟩
  rcases hit with ⟨addr, left, right⟩
  exact ⟨active, addr ▸ lo, addr ▸ hi, by omega, addr ▸ marked⟩

/-- This is the least conservative probe gate using only these upper
bounds. For every admitted request there exists an individual entry
compatible with exactly that information which would answer it. -/
theorem possible_iff (s : Envelope Bit) (q : Request) :
    Possible hash s q ↔ ∃ e : Entry H, Holds hash s e ∧ Serves e q := by
  constructor
  · rintro ⟨active, lo, hi, width, marked⟩
    exact ⟨⟨q.address, .idx 0, q.depth, q.count⟩,
      ⟨active, lo, hi, width, marked⟩, rfl, le_rfl, le_rfl⟩
  · rintro ⟨_, stored, hit⟩
    exact no_false_negative hash stored hit

variable [DecidableEq Bit]

def add (s : Envelope Bit) (e : Entry H) : Envelope Bit where
  active := true
  low := if s.active then min s.low e.address else e.address
  high := max s.high e.address
  width := max s.width e.gap
  marked b := s.marked b || decide (b = hash e.address)

theorem grows {s : Envelope Bit} (e : Entry H) (live : s.active) :
    (add hash s e).low ≤ s.low ∧ s.high ≤ (add hash s e).high ∧
    s.width ≤ (add hash s e).width ∧
    ∀ b, s.marked b → (add hash s e).marked b := by
  simp [add, live]
  exact fun _ seen => Or.inl seen

theorem put (s : Envelope Bit) (e : Entry H) : Holds hash (add hash s e) e := by
  cases h : s.active <;> simp [Holds, add, h]

theorem keep {s : Envelope Bit} (e : Entry H) {old : Entry H}
    (kept : Holds hash s old) : Holds hash (add hash s e) old := by
  obtain ⟨low, high, width, marked⟩ := grows hash e kept.1
  exact ⟨rfl, low.trans kept.2.1, kept.2.2.1.trans high,
    kept.2.2.2.1.trans width, marked _ kept.2.2.2.2⟩

/-- Slots can be replaced arbitrarily. A reset instead starts with
the empty table. No old certificate may enter the next generation. -/
theorem write {s : Envelope Bit} {rows after : List (Entry H)}
    (prior : Covers hash s rows) (e : Entry H) (retained : after ⊆ e :: rows) :
    Covers hash (add hash s e) after := by
  intro x mem
  rcases List.mem_cons.mp (retained mem) with rfl | old
  · exact put hash s _
  · exact keep hash _ (prior _ old)

omit [DecidableEq Bit] in
theorem skip {s : Envelope Bit} {rows : List (Entry H)} {q : Request}
    (current : Covers hash s rows) (filtered : ¬Possible hash s q) :
    ∀ e ∈ rows, ¬Serves e q :=
  fun e mem ok => filtered (no_false_negative hash (current e mem) ok)

end Envelope

namespace Controls

def first : Entry Nat := ⟨4, .idx 2, 1, 3⟩
def second : Entry Nat := ⟨12, .idx 0, 0, 1⟩
def mark (i : Nat) := i % 4
def state := Envelope.add mark (Envelope.add mark .reset first) second

theorem collision :
    Envelope.Possible mark state ⟨8, 1, 2, 0⟩ ∧
    ¬Serves first ⟨8, 1, 2, 0⟩ ∧ ¬Serves second ⟨8, 1, 2, 0⟩ := by
  simp [Envelope.Possible, Serves, state, Envelope.add, Envelope.reset, first, second, mark]

theorem reset_cannot_keep : ¬ Envelope.Holds mark .reset first := by
  simp [Envelope.Holds, Envelope.reset]

/-- A stored term can permit an edit outside the uniform interval. -/
theorem broader_for_this_term :
    edit 5 0 [.idx 11] (Term.lift 1 1 (.idx 0 : Term Nat)) = .idx 0 ∧
    ¬(∀ args : List (Term Nat), args.length = 1 → ∀ t,
      edit 5 0 args (Term.lift 1 1 t) = Term.lift 1 (1 - 1 + 0) t) := by
  constructor
  · rfl
  · rw [universal_iff]
    decide

end Controls

end Mettapedia.Machines.Places.ShiftOrigin
