module

public import Mettapedia.Machines.ComparisonMarks

/-!
# An intersection that survives replacement

A probe precedes the write for its own side. A mark of the other
side need last only until that probe. Interleaved comparisons may
occupy unrelated cells and may overwrite either mark afterwards.
The first theorem licenses the positive answer on an arbitrary
transition relation. The second isolates the retention needed for
a particular intersection to be found.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ComparisonMarks

open Relation

variable {V : Type} {step : V → V → Prop} {source : Starts V}
    {slot : Address V} {cap serial : Nat} {t : Table V}

/-- A search sees all writes but returns only its own successful
probes. Other searches can also find a meeting during the interval. -/
def search [DecidableEq V] (slot : Address V) (cap serial : Nat) (t : Table V) :
    List (Visit V) → Bool
  | [] => false
  | v :: vs =>
    (v.serial == serial && found slot cap t v) || search slot cap serial (put slot cap t v) vs

theorem search_sound [DecidableEq V] {vs : List (Visit V)}
    (tracking : Tracks step source cap t)
    (legal : ∀ v ∈ vs, v.reached step source) (yes : search slot cap serial t vs = true) :
    Join (ReflTransGen step) (source serial false) (source serial true) := by
  induction vs generalizing t with
  | nil => simp [search] at yes
  | cons v vs ih =>
    have moved := legal v List.mem_cons_self
    simp only [search, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at yes
    rcases yes with ⟨rfl, hit⟩ | later
    · exact shared tracking moved hit
    · exact ih (place tracking moved _) (fun u h => legal u (List.mem_cons_of_mem _ h)) later

/-- Processing a prefix can only add to the possibilities of a
successful probe, once the state at the end of the prefix is fixed. -/
theorem append [DecidableEq V] (before : List (Visit V)) {rest : List (Visit V)}
    (hit : search slot cap serial (before.foldl (put slot cap) t) rest = true) :
    search slot cap serial t (before ++ rest) = true := by
  induction before generalizing t with
  | nil => exact hit
  | cons v vs ih =>
    rw [List.cons_append, search, Bool.or_eq_true]
    exact .inr (ih hit)

def Untouched (slot : Address V) (cap address : Nat) (v : Visit V) : Prop :=
  v.own cap = 0 ∨ slot (v.own cap) v.value ≠ address

theorem preserved {i : Nat} {moves : List (Visit V)}
    (none : ∀ v ∈ moves, Untouched slot cap i v) :
    moves.foldl (put slot cap) t i = t i := by
  induction moves generalizing t with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, ih (fun u h => none u (List.mem_cons_of_mem _ h))]
    rcases none v List.mem_cons_self with inactive | other
    · simp [put, inactive]
    · by_cases off : v.own cap = 0 <;> simp [put, other, off]

def Retained (slot : Address V) (cap serial : Nat) (trace : List (Visit V)) : Prop :=
  ∃ (before between after : List (Visit V)) (side : Bool) (x : V),
    trace = before ++ ⟨serial,side,x⟩ :: (between ++ ⟨serial,!side,x⟩ :: after) ∧
    serial < cap ∧ ∀ v ∈ between, Untouched slot cap (slot (label cap serial side) x) v

theorem detected [DecidableEq V] {vs : List (Visit V)}
    (kept : Retained slot cap serial vs) (start : Table V) :
    search slot cap serial start vs = true := by
  obtain ⟨before, between, after, side, x, rfl, lt, away⟩ := kept
  have neq : label cap serial side ≠ 0 := by cases side <;> simp [label, lt]
  apply append before
  rw [search, Bool.or_eq_true]
  right
  apply append between
  rw [search, Bool.or_eq_true]
  left
  simp only [found, Visit.other, Bool.not_not, beq_self_eq_true, Bool.true_and,
    decide_eq_true_eq]
  refine ⟨neq, ?_⟩
  rw [preserved away]
  simp [put, Visit.own, neq]

/-- Every retained meeting is real, including when a later visit
on either side would obscure it in a comparison of the two ends. -/
theorem retained_sound [DecidableEq V] {vs : List (Visit V)}
    (legal : ∀ v ∈ vs, v.reached step source) (kept : Retained slot cap serial vs) :
    Join (ReflTransGen step) (source serial false) (source serial true) :=
  search_sound (initial _ _ _) legal (detected kept _)

namespace Controls

def collide : Address Nat := fun _ _ => 0
def left : Visit Nat := ⟨0,false,9⟩
def right : Visit Nat := ⟨0,true,9⟩
def inside : Visit Nat := ⟨1,true,9⟩
def blank : Table Nat := fun _ => none

theorem before_other_side_moves :
    search collide 2 0 blank [left,right,inside] = true := by decide

theorem evicted :
    search collide 2 0 blank [left,inside,right] = false := by decide

theorem later_intersection :
    search collide 2 0 blank [left,inside,right,⟨0,false,10⟩,⟨0,true,10⟩] = true := by decide

theorem no_reassignment :
    search collide 1 1 blank [left,inside] = false := by decide

/-- A wrapping counter lets a nested caller borrow another
comparison's mark even though the two beginnings are distinct. -/
def wrapped (n : Nat) (v : Visit Nat) : Visit Nat := { v with serial := v.serial % n }

theorem reused_number :
    search collide 1 0 blank ([left,inside].map (wrapped 1)) = true ∧
    search collide 2 0 blank [left,inside] = false := by decide

end Controls

end Mettapedia.Machines.ComparisonMarks
