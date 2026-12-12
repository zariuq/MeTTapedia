module

public import Mettapedia.Machines.BoundedProbeTable

/-! # Control bytes and exact pointer lookup

A control column describes occupancy and a lossy fingerprint. A read may
stop at the first vacant slot or skip a slot with an incompatible control.
Compatible controls require the full identity comparison. The cost below
counts payload reads, not control reads or machine instructions. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PointerControlProbe

variable {Key : Type*}

def control (tag : Key → Nat) : Option Key → Nat
  | none => 0
  | some k => tag k + 1

def charge (answer : Bool × Nat) : Bool × Nat :=
  (answer.1, answer.2 + 1)

variable [DecidableEq Key]

/-- Reference: every inspected slot loads its payload, including a vacancy. -/
def eager (slots : Nat → Option Key) (key : Key) : List Nat → Bool × Nat
  | [] => (false, 0)
  | i :: rest => match slots i with
    | none => (false, 1)
    | some stored => if stored = key then (true, 1) else charge (eager slots key rest)

/-- The eager reader and this reader use the same search order. The latter
opens a payload only when the separate control column admits it. -/
def probe (tag : Key → Nat) (controls : Nat → Nat) (slots : Nat → Option Key)
    (key : Key) : List Nat → Bool × Nat
  | [] => (false, 0)
  | i :: rest =>
    if controls i = 0 then (false, 0)
    else if controls i = tag key + 1 then
      match slots i with
      | none => (false, 1)
      | some stored => if stored = key then (true, 1)
        else charge (probe tag controls slots key rest)
    else probe tag controls slots key rest

theorem exact_and_no_more_payloads (tag : Key → Nat) (controls : Nat → Nat)
    (slots : Nat → Option Key) (key : Key) (order : List Nat)
    (rep : ∀ i ∈ order, controls i = control tag (slots i)) :
    (probe tag controls slots key order).1 = (eager slots key order).1 ∧
      (probe tag controls slots key order).2 ≤ (eager slots key order).2 := by
  induction order with
  | nil => simp [probe, eager]
  | cons i ord ih =>
      have here := rep i (by simp)
      obtain ⟨answers, reads⟩ := ih (fun j hj => rep j (by simp [hj]))
      cases cell : slots i with
      | none => simp [probe, eager, here, cell, control]
      | some stored =>
          by_cases eq : stored = key
          · simp [probe, eager, here, cell, control, eq]
          · by_cases sameTag : tag stored = tag key
            · simpa [probe, eager, here, cell, control, eq, sameTag, charge] using
                And.intro answers (Nat.succ_le_succ reads)
            · simpa [probe, eager, here, cell, control, eq, sameTag, charge] using
                And.intro answers (Nat.le_succ_of_le reads)

/-- A cyclic placement asks the same probe ranks; controls do not move a
key's home or change which vacancy ends its search. -/
theorem placement_observation {K : Type} [DecidableEq K] (table : BoundedProbeTable.Table K)
    (home tag : K → Nat) (controls : Nat → Nat) (key : K) (fuel : Nat)
    (holds : ∀ p < table.cap, controls p = control tag (table.slots p)) :
    let order := (List.range fuel).map (BoundedProbeTable.at_ table home key)
    (probe tag controls table.slots key order).1 = (eager table.slots key order).1 ∧
      (probe tag controls table.slots key order).2 ≤ (eager table.slots key order).2 := by
  apply exact_and_no_more_payloads
  intro i known
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp known
  apply holds
  exact Nat.mod_lt _ table.cap_pos

theorem collision_is_not_identity :
    probe (fun _ : Nat => 0) (fun _ => 1) (fun _ => some 3) 2 [0] = (false, 1) := by
  decide

theorem stale_empty_loses_a_live_key :
    (probe (fun _ : Nat => 0) (fun _ => 0) (fun _ => some 2) 2 [0]).1 ≠
      (eager (fun _ => some 2) 2 [0]).1 := by decide

end Mettapedia.Machines.PointerControlProbe
