module

public import Mettapedia.Machines.Cursor.GroupedInputs

/-!
# Presenting equal terms with independent labels

A label stream can be sparse. Its entries for one key are in consumption
order, interleaved with those for other keys. A separate forward scan for
each occurrence reads the label at its ordinal amongst equal keys. The
grouped reader instead builds queues of physical positions and visits each
label once, dispatching it to the next position of the same key.

The source convention counts later equal rows. A state groups equal rows
and counts earlier rows of the run. A missing label uses the default. A
supplied zero label is data.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.OccurrenceSpellings

open GroupedInputs

variable {K V : Type} [DecidableEq K]

/-- Earlier entries come first, even when two labels coincide. -/
def labels (k : K) (xs : List (K × V)) :=
  xs.filterMap fun e => if e.1 = k then some e.2 else none

def pending (key : Nat → K) (rows : List Nat) (k : K) : List Nat :=
  build (fun i => .own (key i)) rows (.own k)

theorem pending_eq (key : Nat → K) (rows : List Nat) (k : K) :
    pending key rows k = rows.filter (fun i => decide (key i = k)) := by
  rw [pending, build_exact _ _ _ (by simp)]
  simp

/-- Each nonempty queue loses just its head on a hit. -/
def assign : List (K × V) → (K → List Nat) → Nat → Option V
  | [], _ => fun _ => none
  | (k, v) :: rest, q =>
    match q k with
    | [] => assign rest q
    | r :: rs =>
      let next := assign rest (Function.update q k rs)
      fun i => if i = r then some v else next i

/-- One position traced through the label scan. Its row number
cannot also be assigned by another queue. -/
theorem ordinal (xs : List (K × V)) (q : K → List Nat) {k : K} {i : Nat}
    (prior tail : List Nat) (atRow : q k = prior ++ i :: tail) (fresh : i ∉ prior)
    (other : ∀ l, l ≠ k → i ∉ q l) :
    assign xs q i = (labels k xs)[prior.length]? := by
  induction xs generalizing q prior with
  | nil => simp [assign, labels]
  | cons p xs ih =>
    obtain ⟨l,v⟩ := p
    by_cases same : l = k
    · subst l
      cases prior with
      | nil => simp [assign, atRow, labels]
      | cons j js =>
        obtain ⟨ne, miss⟩ : i ≠ j ∧ i ∉ js := by simpa using fresh
        have step := ih (Function.update q k (js ++ i :: tail)) js
          (by simp) miss (fun a h => by simpa [h] using other a h)
        simpa [assign, atRow, ne, labels] using step
    · cases h : q l with
      | nil => simpa [assign, h, labels, same] using ih q prior atRow fresh other
      | cons j js =>
        have distinct := other l same
        rw [h] at distinct
        obtain ⟨ne, miss⟩ : i ≠ j ∧ i ∉ js := by simpa using distinct
        have step := ih (Function.update q l js) prior (by simpa [Ne.symm same] using atRow)
          fresh (by
            intro a ha
            by_cases eq : a = l
            · subst a; simpa using miss
            · simpa [eq] using other a ha)
        simpa [assign, h, labels, ne, same] using step

theorem at_position (key : Nat → K) (xs : List (K × V)) (before after : List Nat)
    (i : Nat) (fresh : i ∉ before) :
    assign xs (pending key (before ++ i :: after)) i =
      (labels (key i) xs)[(before.filter fun j => decide (key j = key i)).length]? := by
  apply ordinal xs _ _ (pending key after (key i))
  · simp [pending_eq]
  · exact fun h => fresh (List.mem_filter.mp h).1
  · intro l different h
    rw [pending_eq] at h
    exact different (of_decide_eq_true (List.mem_filter.mp h).2).symm

/-- Labels were prepended, hence the later occurrences consume first. -/
theorem source (key : Nat → K) (xs : List (K × V)) (before after : List Nat)
    (i : Nat) (fresh : i ∉ after) :
    assign xs (pending key (before ++ i :: after).reverse) i =
      (labels (key i) xs)[(after.filter fun j => decide (key j = key i)).length]? := by
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [at_position key xs _ _ _ (by simpa using fresh), List.filter_reverse, List.length_reverse]

/-- For a grouped view, the initial before the current run is free of
this key. There is no ordering assumption on any of the other keys. -/
theorem run (key : Nat → K) (xs : List (K × V)) (initial earlier after : List Nat)
    (i : Nat) (fresh : i ∉ initial ++ earlier)
    (absent : ∀ j ∈ initial, key j ≠ key i) (same : ∀ j ∈ earlier, key j = key i) :
    assign xs (pending key (initial ++ earlier ++ i :: after)) i =
      (labels (key i) xs)[earlier.length]? := by
  rw [at_position key xs _ _ _ fresh, List.filter_append]
  have clear : (initial.filter fun j => decide (key j = key i)) = [] :=
    List.filter_eq_nil_iff.mpr fun j h => by simp [absent j h]
  have entire : (earlier.filter fun j => decide (key j = key i)) = earlier :=
    List.filter_eq_self.mpr fun j h => by simp [same j h]
  rw [clear, entire, List.nil_append]

/-- A separated second run would reset its rank and ask for the first
label again. Queue consumption is then the wrong convention. -/
theorem separated_runs :
    let key := fun i : Nat => i % 2
    let xs : List (Nat × Nat) := [(0, 9), (0, 5)]
    assign xs (pending key [0,1,2]) 2 ≠ (labels (key 2) xs)[0]? := by decide

theorem default_only_on_miss :
    let a := assign [(true,0)] (pending (fun _ => true) [0,1])
    (a 0).getD 8 = 0 ∧ (a 1).getD 8 = 8 := by decide

end Mettapedia.Machines.Cursor.OccurrenceSpellings
