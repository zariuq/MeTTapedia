module

public import Mettapedia.Machines.ScopedCommitReturns

/-!
# The two readers of an observed choice

A suspended call reads its operands at the saved substitution on retry.
A debugger holding its frame can inspect the operands at the current
substitution too. The same slot can have different values at those
two boundaries. The root condition below is exact for these observations
and respects both order and repeated argument positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ObservedChoices

open ScopedCommit

structure Choice where
  serial : Nat
  args : List Nat
  named : Bool
  deriving DecidableEq

/-- A saved substitution is indexed by the choice serial. None denotes
the current substitution. -/
abbrev Root := Option Nat × Nat
abbrev Store (V : Type) := Root → V

def roots (c : Choice) : List Root :=
  c.args.map (fun x => (some c.serial, x)) ++
    if c.named then c.args.map (fun x => (none, x)) else []

variable {V : Type}

def inspect (s : Store V) (c : Choice) : List V × Option (List V) :=
  (c.args.map (fun x => s (some c.serial, x)),
    if c.named then some (c.args.map (fun x => s (none, x))) else none)

theorem readable_iff (s t : Store V) (c : Choice) :
    inspect s c = inspect t c ↔ ∀ r ∈ roots c, s r = t r := by
  cases c with
  | mk id xs named =>
    cases named <;>
      simp [inspect, roots, List.map_inj_left, List.mem_append, List.mem_map, or_imp,
        forall_and]

/-- Every saved argument is needed at its own mark. Only inspected
calls contribute a second list of roots for the present. -/
theorem collection_exact (s t : Store V) (stack : List Choice) :
    stack.map (inspect s) = stack.map (inspect t) ↔
      ∀ r ∈ stack.flatMap roots, s r = t r := by
  rw [List.map_inj_left]
  constructor
  · intro same r mem
    obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp mem
    exact (readable_iff s t c).mp (same c hc) r hr
  · intro same c hc
    exact (readable_iff s t c).mpr fun r hr =>
      same r (List.mem_flatMap.mpr ⟨c,hc,hr⟩)

def lookup (stack : List Choice) (serial : Nat) : Option Choice :=
  stack.find? (fun c => c.serial == serial)

theorem retained_after_cut (newer older : List Choice) (serial : Nat)
    (absent : ∀ c ∈ newer, c.serial ≠ serial) :
    lookup (retainBottom older.length (newer ++ older)) serial =
      lookup (newer ++ older) serial := by
  have missed : lookup newer serial = none :=
    List.find?_eq_none.mpr fun c hc => by simp [absent c hc]
  rw [retainBottom_append]
  unfold lookup at *
  simp [List.find?_append, missed]

theorem gone_after_cut (newer older : List Choice) (serial : Nat)
    (fresh : ∀ c ∈ older, c.serial < serial) :
    lookup (retainBottom older.length (newer ++ older)) serial = none := by
  rw [retainBottom_append]
  exact List.find?_eq_none.mpr fun c hc => by simp [Nat.ne_of_lt (fresh c hc)]

theorem later_push (older : List Choice) (later : Choice) (serial : Nat)
    (gone : lookup older serial = none) (fresh : serial < later.serial) :
    lookup (later :: older) serial = none := by
  simpa [lookup, Nat.ne_of_gt fresh] using gone

def saved : Store Nat := fun _ => 0
def bound : Store Nat := fun r => if r.1.isNone then 1 else 0
def earlier : Store Nat := fun r => if r.1.isSome then 1 else 0

theorem omitting_current_loses_answer :
    (inspect saved ⟨3,[1],true⟩).1 = (inspect bound ⟨3,[1],true⟩).1 ∧
    inspect saved ⟨3,[1],true⟩ ≠ inspect bound ⟨3,[1],true⟩ := by decide

theorem omitting_retry_loses_alternative :
    (inspect saved ⟨3,[1],true⟩).2 = (inspect earlier ⟨3,[1],true⟩).2 ∧
    inspect saved ⟨3,[1],true⟩ ≠ inspect earlier ⟨3,[1],true⟩ := by decide

theorem unobserved_requires_only_retry (slots : List Nat) (id : Nat) :
    inspect saved ⟨id,slots,false⟩ = inspect bound ⟨id,slots,false⟩ := by
  simp [inspect, saved, bound]

/-- Recording a source position for a successful empty arm does not
introduce a new proof or consume any of the caller's alternatives. -/
theorem empty_site_keeps_success {L W R : Type} (left : Body L W) (state : L)
    (yes : Success L W R) (no cut : Failure W R) (world : W) :
    eval (.choice left .done) state yes no cut world =
      eval left state yes (yes state no) cut world := by
  simp [eval]

end Mettapedia.Machines.ObservedChoices
