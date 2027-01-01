module

public import Mettapedia.GSLT.Contracts.OccurrenceObservers

/-!
# Three questions about one space

A Boolean test, a first answer and a match with at most one row
impose different requirements. Answers produced by the template
may themselves be absent. Occurrences with equal values still
count separately.

Scanning can stop at an unknown fit or an incomplete end. A result
of none declines the shortcut. A result of some [] establishes
absence. A first match can be established before the scan ends.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.GSLT.Contracts.OccurrenceObservers


namespace Scan

variable {R A : Type}

/-- A partial identifier comparison can request general matching. -/
def scan (first finished : Bool) (fit : R → Option Bool) : List R → Option (List R)
  | [] => if finished then some [] else none
  | x :: xs =>
    match fit x with
    | none => none
    | some false => scan first finished fit xs
    | some true =>
      if first then some [x]
      else match scan first finished fit xs with
        | some [] => some [x]
        | _ => none

def Sound (fit : R → Option Bool) (accept : R → Bool) : Prop :=
  ∀ x b, fit x = some b → accept x = b

variable {fit : R → Option Bool} {accept : R → Bool} {xs ys tail : List R}
    {first finished : Bool}

/-- Any suffix still compatible with the observed prefix. -/
theorem exact_result (ok : Sound fit accept)
    (got : scan first finished fit xs = some ys)
    (endSeen : finished = true → tail = []) :
    ys.length ≤ 1 ∧ ys =
      if first then ((xs ++ tail).filter accept).take 1 else (xs ++ tail).filter accept := by
  induction xs generalizing ys with
  | nil =>
    cases finished with
    | false => cases got
    | true =>
      have e := endSeen rfl
      simp [scan] at got
      subst ys
      simp [e]
  | cons x xs ih =>
    rw [scan] at got
    cases f : fit x with
    | none => rw [f] at got; cases got
    | some flag =>
      rw [f] at got
      have rule := ok x flag f
      cases flag with
      | false =>
        simpa [List.filter_cons,rule] using ih got
      | true =>
        cases first with
        | true =>
          simp only [↓reduceIte, Option.some.injEq] at got
          subst ys
          simp [rule]
        | false =>
          cases e : scan false finished fit xs with
          | none => rw [e] at got; cases got
          | some rest =>
            rw [e] at got
            cases rest with
            | cons => cases got
            | nil =>
              have none : (xs ++ tail).filter accept = [] := (ih e).2.symm
              have same : [x] = ys := Option.some.inj got
              subst ys
              simp [rule,none]

/-- Every definitive comparison can be made without skipping a
possible match. Under that condition the shortcut is complete
precisely for the demand it was designed for. -/
theorem available (accept : R → Bool) (xs : List R) (first : Bool) :
    (scan first true (some ∘ accept) xs).isSome = true ↔
      first = true ∨ (xs.filter accept).length ≤ 1 := by
  have ok : Sound (some ∘ accept) accept := fun _ _ h => Option.some.inj h
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    cases flag : accept x with
    | false => simpa [scan,flag] using ih
    | true =>
      cases first with
      | true => simp [scan,flag]
      | false =>
        cases e : scan false true (some ∘ accept) xs with
        | none =>
          simp [e] at ih
          simp [scan,flag,e]
          obtain ⟨y,mem⟩ := List.exists_mem_of_length_pos (lt_trans (by decide : 0 < 1) ih)
          exact ⟨y, List.mem_filter.mp mem⟩
        | some ys =>
          have full : ys = xs.filter accept := by
            simpa using (exact_result ok e (tail := []) (fun _ => rfl)).2
          cases ys <;> simp [scan,flag,e,← full]

/-- A nonempty template at each row makes it safe to test for a row
instead of producing and then testing the answers. -/
def Productive (f : R → List A) : Prop := ∀ row, f row ≠ []

theorem first_productive {f : R → List A} (ok : Productive f) (xs : List R) :
    observe .first ((xs.take 1).map f) = observe .first (xs.map f) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases h : f x with
    | nil => exact (ok x h).elim
    | cons => simp [observe,h]; rfl

theorem presence_productive {f : R → List A} (ok : Productive f) (xs : List R) :
    (!xs.isEmpty) = observe .presence (xs.map f) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases h : f x with
    | nil => exact (ok x h).elim
    | cons => simp [observe,h]

/-- A single fitting occurrence is sufficient for all answers, even
if the template drops it or produces several results. -/
theorem singleton_order {all : List R} (eq : ys.Perm all) (few : ys.length ≤ 1) :
    ys = all := by
  cases ys with
  | nil => exact (List.perm_nil.mp eq.symm).symm
  | cons y ys =>
    cases ys with
    | nil => exact (List.perm_singleton.mp eq.symm).symm
    | cons => simp at few

theorem any_order {all : List R} {f : R → List A} (ok : Productive f)
    (same : ((xs ++ tail).filter accept).Perm all)
    (sound : Sound fit accept) (got : scan true finished fit xs = some ys)
    (endSeen : finished = true → tail = []) :
    (!ys.isEmpty) = observe .presence (all.map f) := by
  have answer := (exact_result sound got endSeen).2
  rw [← presence_productive ok]
  have equal := same.length_eq
  rw [answer]
  cases e : (xs ++ tail).filter accept <;> rw [e] at equal <;> cases all <;> simp at equal ⊢

theorem ordered {all : List R} {f : R → List A} (ok : Productive f)
    (same : (xs ++ tail).filter accept = all)
    (sound : Sound fit accept) (got : scan true finished fit xs = some ys)
    (endSeen : finished = true → tail = []) :
    observe .first (ys.map f) = observe .first (all.map f) := by
  have answer := (exact_result sound got endSeen).2
  rw [answer,same]
  exact first_productive ok all

theorem unique {all : List R} (f : R → List A)
    (same : ((xs ++ tail).filter accept).Perm all)
    (sound : Sound fit accept) (got : scan false finished fit xs = some ys)
    (endSeen : finished = true → tail = []) :
    observe .ordered (ys.map f) = observe .ordered (all.map f) := by
  obtain ⟨len,eq⟩ := exact_result sound got endSeen
  have rows : ys.Perm all := by rw [eq]; exact same
  rw [singleton_order rows len]

theorem unfinished :
    scan true false (fun _ : ℕ => some true) [7] = some [7] ∧
    scan false false (fun _ : ℕ => some true) [7] = none ∧
    scan false true (fun _ : ℕ => some true) [7,7] = none ∧
    scan true true (fun _ : ℕ => none) [7] = none := by decide

theorem discarded :
    let f := fun x : ℕ => if x = 0 then [] else [x]
    observe .first ([0].map f) ≠ observe .first ([0,1].map f) ∧
      (![0].isEmpty) ≠ observe .presence ([0].map f) := by
  change (none : Option ℕ) ≠ some 1 ∧ true ≠ false
  decide

end Scan

end Mettapedia.Machines.TIsa.Questions
