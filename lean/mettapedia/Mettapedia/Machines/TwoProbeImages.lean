module

public import Mettapedia.Machines.ImageMinimum
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Card

/-!
# Comparing suspended terms with two probes

Full ordered keys are compared at both addresses. A miss takes the
first vacant address, or replaces the entry at the first address if
both were occupied. Any placement is permitted, including two equal
addresses. An eligibility test decides which keys warrant probing.
The table stays cold through the first split and may skip a further
fixed number of eligible pairs before the first probe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.TwoProbe

variable {V T L Slot K : Type}

structure Routes (K Slot : Type) where
  home : K → Slot
  next : K → Slot

abbrev Cells (K Slot : Type) := Slot → Option K

variable [DecidableEq K] [DecidableEq Slot] (r : Routes K Slot)
    {table : Cells K Slot} {p q : K}

def probe (cells : Cells K Slot) (q : K) : Bool :=
  decide (cells (r.home q) = some q) || decide (cells (r.next q) = some q)

omit [DecidableEq Slot] in
theorem probe_iff :
    probe r table q ↔ table (r.home q) = some q ∨ table (r.next q) = some q := by
  simp [probe]

omit [DecidableEq K] [DecidableEq Slot] in
def destination (cells : Cells K Slot) (q : K) : Slot :=
  if (cells (r.home q)).isNone then r.home q
  else if (cells (r.next q)).isNone then r.next q else r.home q

def put (cells : Cells K Slot) (q : K) :=
  if probe r cells q then cells else Function.update cells (destination r cells q) (some q)

theorem read_after : probe r (put r table q) q := by
  unfold put
  split
  · assumption
  apply (probe_iff r).mpr
  unfold destination
  split
  · left; exact Function.update_self ..
  split
  · right; exact Function.update_self ..
  · left; exact Function.update_self ..

theorem retained {a : Slot} (hit : put r table q a = some p) :
    p = q ∨ table a = some p := by
  unfold put at hit
  split at hit
  · exact Or.inr hit
  by_cases same : a = destination r table q
  · rw [same,Function.update_self] at hit
    exact Or.inl (Option.some.inj hit.symm)
  exact Or.inr ((Function.update_of_ne same ..).symm.trans hit)

/-- Which previous entries survive an insertion, including collisions. -/
theorem survives {a : Slot} (ne : p ≠ q) :
    put r table q a = some p ↔ table a = some p ∧ (probe r table q ∨ a ≠ destination r table q) := by
  unfold put
  split
  · simp [*]
  · rename_i miss
    by_cases same : a = destination r table q
    · simp [miss,same,Ne.symm ne]
    · simp [miss,same,Function.update_of_ne]

/-- No counter is needed before the first split. A delay of zero
enables probing on the very next eligible request. -/
inductive Phase
  | linear
  | defer (left : Nat)
  deriving DecidableEq

def ready (eligible : Bool) : Phase → Bool
  | .defer 0 => eligible
  | _ => false

def advance (delay : Nat) (eligible : Bool) (children : Nat) : Phase → Phase
  | .linear => if 1 < children then .defer delay else .linear
  | .defer n => .defer (if eligible then n-1 else n)

abbrev Storage (V Slot : Type) := Phase × Cells (V × V) Slot

variable [DecidableEq V] (slots : Routes (V × V) Slot)
    (eligible : V × V → Bool) (delay : Nat)

def policy : History V (Storage V Slot) where
  start := (.linear, fun _ => none)
  entries s := {p | ∃ a, s.2 a = some p}
  empty p := by simp
  find s q :=
    if ready (eligible q) s.1 && probe slots s.2 q then some q else none
  found := by
    intro s p q found
    split at found
    · rename_i ok
      cases found
      rcases (probe_iff slots).mp (Bool.and_eq_true_iff.mp ok).2 with hit | hit
      · exact ⟨_, hit⟩
      · exact ⟨_, hit⟩
    · contradiction
  record s p children :=
    (advance delay (eligible p) children.length s.1,
     if ready (eligible p) s.1 then put slots s.2 p else s.2)
  kept := by
    rintro s p q children ⟨a,hit⟩
    change (if ready (eligible q) s.1 then put slots s.2 q else s.2) a = some p at hit
    split at hit
    · exact (retained slots hit).imp_right fun old => ⟨a,old⟩
    · exact Or.inr ⟨a,hit⟩

theorem exact_keys : (policy slots eligible delay).Exact := by
  rintro a b ⟨s,hit⟩
  simp only [policy] at hit
  split at hit
  · cases hit; rfl
  · contradiction

theorem capacity [Fintype Slot] : (policy slots eligible delay).Capacity (Fintype.card Slot) := by
  intro s
  refine ⟨(Finset.univ.image s.2).eraseNone,
    (Finset.card_eraseNone_le _).trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ)), ?_⟩
  rintro p ⟨i,hit⟩
  exact Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hit⟩)

theorem agreement (M : Machine T V L) (test : T → T → Bool) (refl : ∀ t, test t t)
    (room fuel : Nat) (x y : V) :
    (if M.attempt (policy slots eligible delay) room fuel x y then true
      else test (M.read x) (M.read y)) = test (M.read x) (M.read y) :=
  M.compare_exact _ ((exact_keys slots eligible delay).safe M) test refl room fuel x y

end Mettapedia.Machines.ImageAgreement.TwoProbe
