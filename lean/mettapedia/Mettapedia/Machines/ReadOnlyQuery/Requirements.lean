module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Which answers survive filling previously empty cells?

A caller requests a list of entries, each subject to its own test.
All present and allowed gives a lasting yes. One present but forbidden
entry gives a lasting no. A hole without such a conflict is exactly the
case that must stay open, provided each requested key can be filled
with some acceptable value. The latter condition is needed for the
converse only.

The query may stop at the first conflict. Stopping at the first hole
would miss a later conflict. Retaining an answer here does not require
retaining the sequence of reads that produced it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Requirements

universe u v
variable {K : Type u} {V : Type v}

abbrev Store (K : Type u) (V : Type v) := K → Option V

def Grows (a b : Store K V) : Prop :=
  ∀ ⦃k x⦄, a k = some x → b k = some x

def Holds (allow : K → V → Bool) (a : Store K V) (ks : List K) : Prop :=
  ∀ k ∈ ks, ∃ x, a k = some x ∧ allow k x = true

def Conflict (allow : K → V → Bool) (a : Store K V) (ks : List K) : Prop :=
  ∃ k ∈ ks, ∃ x, a k = some x ∧ allow k x = false

inductive Answer where
  | ready
  | blocked
  | pending
  deriving DecidableEq

def scan (allow : K → V → Bool) : Bool → List K → Program K (Option V) Answer
  | gap, [] => .pure (if gap then .pending else .ready)
  | gap, k :: ks => .read k fun
      | none => scan allow true ks
      | some x => if allow k x then scan allow gap ks else .pure .blocked

def ask (allow : K → V → Bool) (a : Store K V) (ks : List K) :=
  (run a (scan allow false ks)).answer

variable {a b : Store K V} {allow : K → V → Bool} {ks : List K}

theorem scan_ready (gap : Bool) :
    (run a (scan allow gap ks)).answer = .ready ↔ gap = false ∧ Holds allow a ks := by
  induction ks generalizing gap with
  | nil => cases gap <;> simp [scan, run, Holds]
  | cons k ks ih =>
    cases seen : a k with
    | none => simp [scan, run, seen, ih, Holds]
    | some x =>
      cases ok : allow k x <;> simp [scan, run, seen, ok, ih, Holds]

theorem scan_blocked (gap : Bool) :
    (run a (scan allow gap ks)).answer = .blocked ↔ Conflict allow a ks := by
  induction ks generalizing gap with
  | nil => cases gap <;> simp [scan, run, Conflict]
  | cons k ks ih =>
    cases seen : a k with
    | none => simp [scan, run, seen, ih, Conflict]
    | some x =>
      cases ok : allow k x <;> simp [scan, run, seen, ok, ih, Conflict]

theorem ready : ask allow a ks = .ready ↔ Holds allow a ks := by
  simp only [ask, scan_ready, true_and]

theorem blocked : ask allow a ks = .blocked ↔ Conflict allow a ks :=
  scan_blocked false

theorem pending :
    ask allow a ks = .pending ↔ ¬ Holds allow a ks ∧ ¬ Conflict allow a ks := by
  rw [← ready, ← blocked]
  cases ask allow a ks <;> simp

theorem Holds.more (h : Holds allow a ks) (more : Grows a b) : Holds allow b ks := by
  intro k hk
  obtain ⟨x,seen,ok⟩ := h k hk
  exact ⟨x,more seen,ok⟩

theorem Conflict.more (h : Conflict allow a ks) (more : Grows a b) : Conflict allow b ks := by
  obtain ⟨k,hk,x,seen,no⟩ := h
  exact ⟨k,hk,x,more seen,no⟩

theorem keep (more : Grows a b) (settled : ask allow a ks ≠ .pending) :
    ask allow b ks = ask allow a ks := by
  cases h : ask allow a ks with
  | ready => exact ready.mpr ((ready.mp h).more more)
  | blocked => exact blocked.mpr ((blocked.mp h).more more)
  | pending => contradiction

theorem Conflict.impossible (h : Conflict allow a ks) : ¬ Holds allow a ks := by
  rw [← ready, blocked.mpr h]
  exact Answer.noConfusion

/-- Fill just the requested holes. The construction imposes no
conditions at keys outside the question. -/
theorem fill (possible : ∀ k ∈ ks, ∃ x, allow k x = true) (clear : ¬ Conflict allow a ks) :
    ∃ b, Grows a b ∧ Holds allow b ks ∧ ∀ k, k ∉ ks → b k = a k := by
  classical
  let b : Store K V := fun k =>
    if h : k ∈ ks then (a k).or (some (possible k h).choose) else a k
  refine ⟨b, ?_, ?_, ?_⟩
  · intro k x seen
    simp [b, seen]
  · intro k hk
    cases seen : a k with
    | some x =>
      exact ⟨x,by simp [b,hk,seen], Bool.eq_true_of_not_eq_false fun bad =>
        clear ⟨k,hk,x,seen,bad⟩⟩
    | none =>
      exact ⟨(possible k hk).choose, by simp [b,hk,seen], (possible k hk).choose_spec⟩
  · intro k out
    simp [b,out]

/-- Maximal region for publishing the current yes or no once and
keeping it in every extension. -/
theorem permanent (possible : ∀ k ∈ ks, ∃ x, allow k x = true) :
    (∀ b, Grows a b → (Holds allow b ks ↔ Holds allow a ks)) ↔ ask allow a ks ≠ .pending := by
  constructor
  · intro stable gap
    obtain ⟨no,clear⟩ := pending.mp gap
    obtain ⟨b,more,ok,_⟩ := fill possible clear
    exact no ((stable b more).mp ok)
  · intro known b more
    rw [← ready, ← ready, keep more known]

end Mettapedia.Machines.ReadOnlyQuery.Requirements
