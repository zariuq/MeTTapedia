module

public import Mettapedia.Machines.TIsa.Realization.Checked

/-!
# Choosing among admitted machine paths

The direct implementation is a candidate. Adding another realization
preserves the meaning and cannot increase the selected price for the
same input, target family and cost model. A proposal with a failed
precondition contributes no candidate. Keeping the incumbent on ties
makes the choice stable under an irrelevant extension.

The minimum concerns the stated price. An instruction count is not
a bound on elapsed time. The last theorem gives a safe rule for using
price intervals when error bounds are available.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Realization

open CheckedRealizations (Target)
open _root_.CategoryTheory

/-- All candidates use the same family of machines, with different
programs and placements permitted. The two equivalences prevent a change
of interface from hiding part of the promised observation. -/
structure Candidate {Image : Type} (arch : Image → Target) {A B : Type}
    (meaning : A → B) (x : A) where
  image : Image
  runs : Runs (arch image)
  entry : Port (arch image)
  exit : Port (arch image)
  input : A ≃ entry.Value
  output : exit.Value ≃ B
  path : Quiver.Path entry exit
  initial : entry.site.Input
  ready : entry.shows initial.val (input x)
  computes : output (word path (input x)) = meaning x

namespace Candidate

variable {Image A B : Type} {arch : Image → Target} {meaning : A → B} {x : A}

def segment (c : Candidate arch meaning x) : Segment c.entry.site c.exit.site :=
  letI : Runs (arch c.image) := c.runs
  machine c.path

def instructions (c : Candidate arch meaning x) := c.segment.cost c.initial

/-- The selected word-level behavior is realized by execution of the
actual number of instructions attached to the path. -/
theorem executes (c : Candidate arch meaning x) :
    (arch c.image).steps c.instructions c.initial.val = some (c.segment.arrive c.initial).val ∧
    c.exit.shows (c.segment.arrive c.initial).val (c.output.symm (meaning x)) := by
  let _ : Runs (arch c.image) := c.runs
  refine ⟨c.segment.executes c.initial, ?_⟩
  have observed := related c.path c.initial (c.input x) c.ready
  rw [← c.computes, Equiv.symm_apply_apply]
  exact observed

end Candidate

namespace Selection

variable {C : Type*}

def choose (price : C → ℕ) (best : C) : List (Option C) → C
  | [] => best
  | none :: xs => choose price best xs
  | some x :: xs => choose price (if price x < price best then x else best) xs

theorem append (price : C → ℕ) (best : C) (xs ys : List (Option C)) :
    choose price best (xs ++ ys) = choose price (choose price best xs) ys := by
  induction xs generalizing best with
  | nil => rfl
  | cons x _ ih => cases x <;> simp only [List.cons_append,choose] <;> exact ih _

theorem offered (price : C → ℕ) (best : C) (xs : List (Option C)) :
    choose price best xs = best ∨ some (choose price best xs) ∈ xs := by
  induction xs generalizing best with
  | nil => exact .inl rfl
  | cons x xs ih =>
    cases x with
    | none => exact (ih best).imp_right (List.mem_cons_of_mem _)
    | some x =>
      rw [choose]
      rcases ih (if price x < price best then x else best) with e | e
      · rw [e]
        split
        · exact .inr List.mem_cons_self
        · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem _ e)

theorem minimum (price : C → ℕ) (best : C) (xs : List (Option C)) :
    price (choose price best xs) ≤ price best ∧
      ∀ c, some c ∈ xs → price (choose price best xs) ≤ price c := by
  induction xs generalizing best with
  | nil => simp [choose]
  | cons x xs ih =>
    cases x with
    | none => simpa [choose] using ih best
    | some x =>
      rw [choose]
      let y := if price x < price best then x else best
      have l : price y ≤ price best := by unfold y; split <;> omega
      have r : price y ≤ price x := by unfold y; split <;> omega
      refine ⟨(ih y).1.trans l,?_⟩
      intro c member
      rcases List.mem_cons.mp member with h | h
      · cases h
        exact (ih y).1.trans r
      · exact (ih y).2 c h

/-- Extension means retaining each earlier available candidate. Neither
list order nor the number of duplicate proposals affects this bound. -/
theorem extend (price : C → ℕ) (best : C) {xs ys : List (Option C)}
    (keep : ∀ c, some c ∈ xs → some c ∈ ys) :
    price (choose price best ys) ≤ price (choose price best xs) := by
  rcases offered price best xs with h | h
  · rw [h]
    exact (minimum price best ys).1
  · exact (minimum price best ys).2 _ (keep _ h)

theorem unchanged (price : C → ℕ) (best : C) {xs : List (Option C)}
    (noBetter : ∀ c, some c ∈ xs → price best ≤ price c) : choose price best xs = best := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have tail := ih (fun d hd => noBetter d (List.mem_cons_of_mem _ hd))
    cases c with
    | none => exact tail
    | some c =>
      simp [choose,not_lt.mpr (noBetter c List.mem_cons_self),tail]

variable {Image A B : Type} {arch : Image → Target} {meaning : A → B} {x : A}

/-- Include placement, exit adaptation and any other charged work in
the price of each candidate. The call site chooses the same units for
all paths. -/
theorem direct (baseline : Candidate arch meaning x)
    (offers : List (Option (Candidate arch meaning x)))
    (extra : Candidate arch meaning x → ℕ) :
    let price := fun c : Candidate arch meaning x => c.instructions + extra c
    let selected := choose price baseline offers
    (arch selected.image).steps selected.instructions selected.initial.val =
      some (selected.segment.arrive selected.initial).val ∧
    selected.exit.shows (selected.segment.arrive selected.initial).val
      (selected.output.symm (meaning x)) ∧
    price selected ≤ price baseline :=
  ⟨(Candidate.executes _).1,(Candidate.executes _).2,(minimum (fun c : Candidate arch meaning x => c.instructions + extra c) baseline offers).1⟩

/-- A noisy benchmark can suggest improvement where the true cost
increased. Admit a change only on separated bounds. -/
def cautious (lower upper : C → ℕ) (best : C) : List (Option C) → C
  | [] => best
  | none :: xs => cautious lower upper best xs
  | some x :: xs => cautious lower upper (if upper x < lower best then x else best) xs

theorem bounded (price lower upper : C → ℕ) (certified : ∀ c, lower c ≤ price c ∧ price c ≤ upper c)
    (best : C) (xs : List (Option C)) :
    price (cautious lower upper best xs) ≤ price best := by
  induction xs generalizing best with
  | nil => exact le_rfl
  | cons x _ ih =>
    cases x with
    | none => exact ih best
    | some x =>
      rw [cautious]
      split
      · rename_i h
        exact (ih x).trans (((certified x).2.trans (le_of_lt h)).trans (certified best).1)
      · exact ih best

end Selection
end Mettapedia.Machines.TIsa.Realization
