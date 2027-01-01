module

public import Mettapedia.Machines.AdaptiveSlice
public import Mettapedia.Machines.SpeculativePublication

/-!
# Trying a later block before its turn

Some machines can prepare an entire block from its declared interface.
Before a preceding obligation is settled, even a normally terminating
question could diverge. Run the trial for a finite window. Keep only a
finished success. At a barrier, a failed trial or an unfinished trial,
settle the earlier work before doing any more.

The window may depend on the block and the predicted table. It does
not change the actual allowance. The coordinator can still refuse a
finished candidate or stop with a resource reason. Table updates may
add a whole family of names or withdraw entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProvisionalBlocks

open SpeculativePublication

variable {K V Q S A R P O : Type}

abbrev Image (K V : Type) := K → V

/-- On acceptance the visible effect is determined by the block. The
private state and the reply may depend on the whole candidate. -/
structure Protocol (K V Q S A R P O : Type) where
  machine : AdaptiveSlice.Machine Q S K V
  result : S → Except R A
  allowance : Q → Nat
  effect : Image K V → Q → Image K V
  authorize : Image K V × P → Q → A → Nat → Except (Issue R) (P × O)

variable (d : Protocol K V Q S A R P O)

def inspect (v : Image K V) (q : Q) (n : Nat) : Except R (Option (A × Nat)) :=
  let done := (d.machine.observe v n (d.machine.start q)).answer
  if done.2 < n then (d.result done.1).map fun a => some (a, done.2)
  else .ok none

def check (s : Image K V × P) (q : Q) := inspect d s.1 q (d.allowance q)

def publish : Accept (Image K V × P) Q (Option (A × Nat)) O R :=
  fun s q proposal =>
    match proposal with
    | none => .error (.unavailable .exhausted)
    | some (a,cost) => do
      let (next,out) ← d.authorize s q a cost
      return ((d.effect s.1 q,next),out)

theorem final_inspection (v : Image K V) (q : Q) {n m : Nat}
    (le : n ≤ m) (finished : (d.machine.observe v n (d.machine.start q)).answer.2 < n) :
    inspect d v q m = inspect d v q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  have stable := d.machine.stable k (ReadOnlyQuery.run_agrees _ _) finished
  simp [inspect, stable, finished, lt_of_lt_of_le finished (Nat.le_add_right n k)]

/-- Neither a speculative refusal nor an expired trial reports a
source error. Both send the job back to the ordered path. -/
def tryBlock (v : Image K V) (q : Q) (cap : Nat) : Option (A × Nat) :=
  match inspect d v q (min cap (d.allowance q)) with
  | .ok result => result
  | .error _ => none

theorem kept {v : Image K V} {q : Q} {cap : Nat} {item : A × Nat}
    (ok : tryBlock d v q cap = some item) :
    item.2 < cap ∧ ∀ priv : P, check d (v,priv) q = .ok (some item) := by
  let n := min cap (d.allowance q)
  have read : inspect d v q n = .ok (some item) := by
    unfold tryBlock at ok
    split at ok
    · next eq => rwa [ok] at eq
    · contradiction
  have finish : (d.machine.observe v n (d.machine.start q)).answer.2 < n := by
    by_contra slow
    simp [inspect, slow] at read
  have main := (final_inspection d v q (Nat.min_le_right _ _) finish).trans read
  refine ⟨?_, fun _ => main⟩
  simp only [inspect, finish, ↓reduceIte] at read
  cases h : d.result (d.machine.observe v n (d.machine.start q)).answer.1 with
  | error e => simp [h, Except.map] at read
  | ok r =>
    simp [h, Except.map] at read
    subst item
    exact lt_of_lt_of_le finish (Nat.min_le_left _ _)

abbrev Window (K V Q : Type) := Image K V → Q → Nat

def ahead (window : Window K V Q) (v : Image K V) : List (Job Q) → List (A × Nat)
  | [] => []
  | j :: jobs =>
    if j.barrier || j.stopped.isSome then [] else
    match tryBlock d v j.query (window v j.query) with
    | none => []
    | some a => a :: ahead window (d.effect v j.query) jobs

def drain (i : Nat) (s : Image K V × P) :
    List (Job Q) → List (A × Nat) → Result (Image K V × P) O R
  | [], _ => ⟨s,[],none⟩
  | j :: jobs, [] => serial (publish d) (check d) i s (j :: jobs)
  | j :: jobs, (candidate,cost) :: rest =>
    match d.authorize s j.query candidate cost with
    | .error why => ⟨s,[],some (i,why)⟩
    | .ok (priv,o) =>
      let suffix := drain (i+1) (d.effect s.1 j.query,priv) jobs rest
      { suffix with outputs := o :: suffix.outputs }

theorem ordered (window : Window K V Q) (i : Nat) (s : Image K V × P) (jobs : List (Job Q)) :
    drain d i s jobs (ahead d window s.1 jobs) = serial (publish d) (check d) i s jobs := by
  induction jobs generalizing i s with
  | nil => rfl
  | cons j jobs ih =>
    rw [ahead]
    split
    · rfl
    · next running =>
      cases attempted : tryBlock d s.1 j.query (window s.1 j.query) with
      | none => rfl
      | some pair =>
        obtain ⟨candidate,cost⟩ := pair
        have checked : check d s j.query = .ok (some (candidate,cost)) :=
          (kept d attempted).2 s.2
        have unbroken : j.stopped = none := by
          cases h : j.stopped <;> simp_all only [Option.isSome_some, Bool.or_true, not_true_eq_false]
        rw [serial, checked]
        cases resp : d.authorize s j.query candidate cost with
        | error why => simp [drain, invoke, unbroken, publish, resp]
        | ok pair =>
          obtain ⟨priv,out⟩ := pair
          simp [drain, invoke, unbroken, publish, resp, ih]

theorem same_result (mode : Publication) (window : Window K V Q) (s : Image K V × P)
    (jobs : List (Job Q)) :
    finish mode s (drain d 0 s jobs (ahead d window s.1 jobs)) =
      finish mode s (serial (publish d) (check d) 0 s jobs) := by
  rw [ordered]

end Mettapedia.Machines.ProvisionalBlocks
