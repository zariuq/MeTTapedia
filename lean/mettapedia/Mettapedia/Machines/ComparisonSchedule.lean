module

public import Mettapedia.Machines.ComparisonMeeting

/-!
# Cost of two searches that meet

The two sides can take turns in any order inside a round. A new
round offers sixteen times as much to each side. The search stops
as soon as a probe recognizes a place reached on the other side.

One side may be far beyond the meeting by then. What bounds its
work is the progress on the side that arrives last. The bound
counts the initial allowance, missed service before the last round,
excess work on the other side, and extra work such as failed
attempts separately. No bound on a machine instruction count is
assumed or implied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ComparisonMarks

variable {V : Type}

/-- The side and comparison are those of the visit. A charge is the
work on this way since its previous visit. Other work can include
an interrupted step which will have to start over. -/
structure Arrival (V : Type) where
  visit : Visit V
  charge : Nat
  extra : Nat

abbrev Turn (V : Type) := List (Arrival V)

namespace Turn

def paid (serial : Nat) (side : Bool) (t : Turn V) : Nat :=
  (t.map fun a => if a.visit.serial = serial ∧ a.visit.side = side then a.charge else 0).sum

def total (t : Turn V) : Nat := (t.map fun a => a.charge + a.extra).sum

def other (serial : Nat) (t : Turn V) : Nat :=
  (t.map fun a => if a.visit.serial = serial then a.extra else a.charge + a.extra).sum

theorem paid_append (serial : Nat) (side : Bool) (x y : Turn V) :
    paid serial side (x ++ y) = paid serial side x + paid serial side y := by
  simp only [paid, List.map_append, List.sum_append]

theorem account (serial : Nat) (side : Bool) (t : Turn V) :
    total t = paid serial side t + paid serial (!side) t + other serial t := by
  induction t with
  | nil => simp [total, paid, other]
  | cons a t ih =>
    simp only [total, paid, other, List.map_cons, List.sum_cons] at *
    by_cases h : a.visit.serial = serial <;> cases side <;> cases h' : a.visit.side <;>
      simp only [h, h', and_true, and_false, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ite_true, not_false_eq_true,
        ite_eq_right] at * <;> omega

/-- The total allowance on a single side in the rounds that ended. -/
def budget : Nat → Nat → Nat
  | _, 0 => 0
  | q, n+1 => q + budget (16*q) n

/-- The current round, which can still stop early. -/
def current : Nat → Nat → Nat
  | q, 0 => q
  | q, n+1 => current (16*q) n

theorem geometric (q n : Nat) :
    budget q n + current q n = q + 16 * budget q n := by
  induction n generalizing q with
  | zero => simp [budget, current]
  | succ n ih =>
    rw [current, budget]
    have := ih (16*q)
    omega

/-- Sum deficits and overruns per round, before they can cancel. -/
def short (serial : Nat) (side : Bool) : Nat → List (Turn V) → Nat
  | _, [] => 0
  | q, t :: ts => q - paid serial side t + short serial side (16*q) ts

def excess (serial : Nat) (side : Bool) : Nat → List (Turn V) → Nat
  | _, [] => 0
  | q, t :: ts => paid serial side t - q + excess serial side (16*q) ts

theorem balance (serial : Nat) (side : Bool) (q : Nat) (rs : List (Turn V)) :
    paid serial side rs.flatten + short serial side q rs =
      budget q rs.length + excess serial side q rs := by
  induction rs generalizing q with
  | nil => simp [paid, short, budget, excess]
  | cons t ts ih =>
    rw [List.flatten_cons, paid_append, short, List.length_cons, budget, excess]
    have := ih (16*q)
    omega

theorem excess_last (serial : Nat) (side : Bool) (q : Nat) (rs : List (Turn V)) (t : Turn V) :
    excess serial side q (rs ++ [t]) =
      excess serial side q rs + (paid serial side t - current q rs.length) := by
  induction rs generalizing q with
  | nil => simp [current, excess]
  | cons r rs ih =>
    rw [List.cons_append, excess, excess, List.length_cons, current, ih]
    omega

/-- The earlier rounds and the last part are disjoint. Deficits are
only charged on the way still needed at the last visit. -/
theorem bill (serial : Nat) (last : Bool) (q : Nat) (rs : List (Turn V)) (t : Turn V) :
    let path := rs.flatten ++ t
    total path ≤ q + 17 * paid serial last path + 16 * short serial last q rs +
      excess serial (!last) q (rs ++ [t]) + other serial path := by
  dsimp only
  rw [account serial last, excess_last, paid_append, paid_append]
  have := geometric q rs.length
  have service := balance serial last q rs
  have earlier := balance serial (!last) q rs
  omega

/-- A retained meeting at the final probe certifies a common reduct.
In the comparison against the path lengths, the *earlier* arrival's
cost is measured only up to the intersection. -/
theorem meeting [DecidableEq V] {step : V → V → Prop} {source : Starts V}
    {slot : Address V} {cap serial : Nat} {side : Bool} (q : Nat)
    (rs : List (Turn V)) (t before between : Turn V) (x y : Arrival V)
    (splitPath : rs.flatten ++ t = before ++ x :: (between ++ [y]))
    (a : x.visit.serial = serial) (b : y.visit.serial = serial)
    (first : x.visit.side = side) (last : y.visit.side = !side)
    (common : x.visit.value = y.visit.value) (active : serial < cap)
    (away : ∀ v ∈ between, Untouched slot cap (slot (label cap serial side) x.visit.value) v.visit)
    (legal : ∀ v ∈ rs.flatten ++ t, v.visit.reached step source) :
    let path := rs.flatten ++ t
    let dist := max (paid serial side (before ++ [x])) (paid serial (!side) path)
    search slot cap serial (fun _ => none) (path.map Arrival.visit) = true ∧
    Relation.Join (Relation.ReflTransGen step) (source serial false) (source serial true) ∧
    dist ≤ total path ∧
    total path ≤ q + 17 * dist + 16 * short serial (!side) q rs +
      excess serial side q (rs ++ [t]) + other serial path := by
  have kept : Retained slot cap serial ((rs.flatten ++ t).map Arrival.visit) := by
    refine ⟨before.map Arrival.visit, between.map Arrival.visit, [], side, x.visit.value, ?_, active, ?_⟩
    · have l : x.visit = ⟨serial,side,x.visit.value⟩ := by rw [← a, ← first]
      have r : y.visit = ⟨serial,!side,x.visit.value⟩ := by rw [b.symm, last.symm, common]
      rw [splitPath, List.map_append, List.map_cons, List.map_append, List.map_singleton, r, l]
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact away v hv
  refine ⟨detected kept _, retained_sound ?_ kept, ?_, ?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact legal v hv
  · have parts : rs.flatten ++ t = (before ++ [x]) ++ (between ++ [y]) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using splitPath
    rw [account serial side, parts, paid_append serial side (before ++ [x])]
    omega
  · have limit := bill serial (!side) q rs t
    simp only [Bool.not_not] at limit
    omega

end Turn

end Mettapedia.Machines.ComparisonMarks
