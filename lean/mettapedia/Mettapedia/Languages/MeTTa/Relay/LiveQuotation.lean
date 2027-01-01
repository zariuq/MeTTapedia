module

public import Mettapedia.Languages.MeTTa.Relay.LocalDemand

/-!
# Opening a saved program in a revised world

A quotation preserves syntax. What licenses reusing the behavior of an
earlier opening? A consumer can see each projected answer and the state
at that point, then change the state before the next answer. It can emit
any finite list. We reduce quantification over all such consumers to sets
of ordered observations indexed by state updates alone.

The work list is the actual remaining computation at a cut. We compare
completion after any number of further steps, with the prefix retained.
Internal steps and intermediate deadlines are outside this observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LiveQuotation

open Handler Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.SharedFilter

variable {Q A S V B : Type} {R : Q → Type}

def record (see : A → V) (next : V → S → S) (a : A) (s : S) :=
  ([(see a, s)], next (see a) s)

def readBack (k : V → Visit S B) (r : List (V × S) × S) :=
  (r.1.flatMap (fun x => (k x.1 x.2).1), r.2)

variable (h : Host R S) (see : A → V)

theorem replay (k : V → Visit S B) (p : Program Q R A) (s : S) :
    drive h (fun a => k (see a)) p s =
      readBack k (drive h (record see (fun v u => (k v u).2)) p s) := by
  induction p generalizing s with
  | ret a => simp [drive, readBack, record]
  | fail => rfl
  | ask q f ih => exact ih _ _
  | choose p q ip iq =>
    simp only [drive, thenVisit, ip, iq, readBack, List.flatMap_append]

theorem replay_pending (k : V → Visit S B) (todo : List (Program Q R A)) (s : S) :
    drain h (fun a => k (see a)) todo s =
      readBack k (drain h (record see (fun v u => (k v u).2)) todo s) := by
  induction todo generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [drain, thenVisit, replay h see k, ih, readBack, List.flatMap_append]

/-- Every revision still compatible with the assumptions of a saved question
contributes a possible observation. Duplicates inside that observation remain. -/
def possible (allowed : Set (Host R S)) (todo : List (Program Q R A)) (s : S)
    (next : V → S → S) : Set (List (V × S) × S) :=
  {row | ∃ g ∈ allowed, drain g (record see next) todo s = row}

/-- A fresh choice of host for pending work is sound exactly when every
possible transcript still agrees with the original. The original host need
not itself remain possible. The right side includes clients that filter,
duplicate, or modify the world between answers. -/
theorem reuse_iff (allowed : Set (Host R S)) (todo : List (Program Q R A)) (s : S) :
    (∀ next, possible see allowed todo s next ⊆ {drain h (record see next) todo s}) ↔
      ∀ g ∈ allowed, ∀ (Z : Type) (k : V → Visit S Z) (sent : List Z) (m n : Nat),
        let out := fun a => k (see a)
        let saved : Cursor R A S Z := ⟨todo, s, sent⟩
        complete g out (resume g out m saved) = complete h out (resume h out n saved) := by
  constructor
  · intro rows g member Z k sent m n
    dsimp only
    rw [interrupt, interrupt]
    have same : drain g (record see (fun v u => (k v u).2)) todo s =
        drain h (record see (fun v u => (k v u).2)) todo s :=
      rows _ ⟨g, member, rfl⟩
    simp only [complete, replay_pending _ see k, same]
  · intro clients next row witness
    obtain ⟨g, member, rfl⟩ := witness
    have same := clients g member (V × S) (fun v u => ([(v, u)], next v u)) [] 0 0
    dsimp only at same
    rw [interrupt, interrupt] at same
    rw [Set.mem_singleton_iff]
    simp only [complete, List.nil_append] at same
    exact same

/-- On one pure reply the general test reduces to the constant updates
used by LocalDemand. No fixed choice of subsequent state is privileged. -/
theorem one_iff (task : LocalDemand.Task R A) (s : S) :
    (∀ next, drive h (record see next) task.run s =
      ([(see task.data, s)], next (see task.data) s)) ↔ LocalDemand.Inert h see task s := by
  constructor
  · intro rows t
    exact rows (fun _ _ => t)
  · intro quiet next
    exact (LocalDemand.data_iff h see task s).mp quiet (V × S)
      (fun v u => ([(v,u)], next v u))

namespace Examples

/-- One revision answers a lookup directly. The other also records a delivery. -/
def lookup (post : Bool) : Host (fun _ : Unit => Nat) Nat :=
  fun _ s => (0, if post then s+1 else s)

def saved : Program Unit (fun _ => Nat) Nat := .ask () .ret

/-- Looking only at returned values misses the change for *every* initial count. -/
theorem same_value (s : Nat) :
    (drive (lookup false) (fun x n => ([x], n)) saved s).1 =
      (drive (lookup true) (fun x n => ([x], n)) saved s).1 := by
  simp [lookup, drive, saved]

theorem visible_delivery (s : Nat) (next : Nat → Nat → Nat) :
    drive (lookup false) (record id next) saved s ≠
      drive (lookup true) (record id next) saved s := by
  intro same
  have seen := congrArg (fun r : List (Nat × Nat) × Nat => r.1.head?.map Prod.snd) same
  exact Nat.succ_ne_self s (Option.some.inj seen.symm)

/-- Reading the same bit on opposite sides of the second reply. -/
def bit : Host (fun _ : Unit => Bool) Bool := fun _ s => (s,s)

def early : Program Unit (fun _ => Bool) Bool :=
  .choose (.ret false) (.ask () fun x => .choose (.ret true) (.ret x))

def late : Program Unit (fun _ => Bool) Bool :=
  .choose (.ret false) (.choose (.ret true) (.ask () .ret))

theorem constants_miss (s t : Bool) :
    LocalDemand.probe bit id early s t = LocalDemand.probe bit id late s t := by
  simp [LocalDemand.probe, drive, thenVisit, early, late, bit]

theorem changing_separates (s : Bool) :
    drive bit (record id (fun x _ => x)) early s ≠
      drive bit (record id (fun x _ => x)) late s := by
  simp [drive, thenVisit, early, late, bit, record]

end Examples
end Mettapedia.Languages.MeTTa.Relay.LiveQuotation
