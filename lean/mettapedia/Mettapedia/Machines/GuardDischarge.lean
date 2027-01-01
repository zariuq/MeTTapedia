module

public import Mettapedia.GSLT.Control.DispatchMachine
public import Mettapedia.Machines.GuardClassification

/-!
# Omitting a Boolean premise at an ordered dispatch point

Only the worlds that can reach the occurrence matter. A pending
candidate does not advance. Exhaustion can retain effects of failed
attempts, depending on the selected isolation. A trial whose matching
test is its only possible failure can establish a later complementary
test, provided the observation is preserved between the occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardDischarge

open Mettapedia.GSLT.GuardedResolution
open Mettapedia.GSLT.PrefixVerdicts (Verdict)

variable {N W A : Type} {i : Isolation}

def guarded (p : W → Bool) (a : Arm N W A) : Arm N W A :=
  { a with guard := fun w => if p w then a.guard w else .no }

def Known (i : Isolation) (before : List (Arm N W A)) (p : W → Bool) :=
  ∀ w v, resolve i before w = (.exhausted,v) → p v = true

theorem same {before : List (Arm N W A)} {p q : W → Bool}
    (agree : ∀ w v, resolve i before w = (.exhausted,v) → p v = q v)
    (a : Arm N W A) (after : List (Arm N W A)) (w : W) :
    resolve i (before ++ guarded p a :: after) w =
      resolve i (before ++ guarded q a :: after) w := by
  rw [resolve_append,resolve_append]
  obtain ⟨out,v,hit⟩ : ∃ out v, resolve i before w = (out,v) := ⟨_,_,rfl⟩
  rw [hit]
  cases out with
  | exhausted => simp only [resolve,guarded,agree w v hit]
  | _ => rfl

theorem remove {before : List (Arm N W A)} {p : W → Bool}
    (known : Known i before p) (a : Arm N W A) (after : List (Arm N W A)) (w : W) :
    resolve i (before ++ guarded p a :: after) w = resolve i (before ++ a :: after) w := by
  have eq := same (q := fun _ => true) known a after w
  exact eq

/-- The converse uses a continuation which immediately commits. -/
theorem remove_iff [Nonempty N] [Nonempty A] (before : List (Arm N W A)) (p : W → Bool) :
    (∀ a after w, resolve i (before ++ guarded p a :: after) w =
        resolve i (before ++ a :: after) w) ↔ Known i before p := by
  refine ⟨?_,remove⟩
  intro erase w v hit
  obtain ⟨n⟩ := ‹Nonempty N›
  obtain ⟨x⟩ := ‹Nonempty A›
  let signal : Arm N W A := ⟨n,fun _ => .yes,fun _ z => (some x,z)⟩
  have eq := erase signal [] w
  rw [resolve_append,resolve_append,hit] at eq
  cases b : p v with
  | false => simp [guarded,resolve,signal,b] at eq
  | true => rfl

/-- If the test succeeds, the earlier trial cannot fail for another
reason, such as a repeated variable or another unsolved premise. -/
def CommitsWhen (i : Isolation) (a : Arm N W A) (p : W → Bool) :=
  ∀ w, p w = true → a.guard w = .yes ∧ ∃ x v, a.attempt i w = (some x,v)

/-- Intervening state changes need preserve only the fact consumed
at the later position. -/
theorem by_failure {previous : Arm N W A} {p q : W → Bool}
    (commit : CommitsWhen i previous p) (before between : List (Arm N W A))
    (preserved : ∀ w v, p w = false → resolve i between w = (.exhausted,v) → q v = true) :
    Known i (before ++ guarded p previous :: between) q := by
  intro w v endAt
  rw [resolve_append] at endAt
  obtain ⟨out,r,start⟩ : ∃ out r, resolve i before w = (out,r) := ⟨_,_,rfl⟩
  rw [start] at endAt
  cases out with
  | exhausted =>
    cases matched : p r with
    | false =>
      apply preserved r v matched
      simpa only [guarded,resolve,matched,Bool.false_eq_true,↓reduceIte] using endAt
    | true =>
      obtain ⟨passed,x,t,got⟩ := commit r matched
      simp only [guarded,resolve,matched,↓reduceIte,passed,got] at endAt
      cases endAt
  | _ => cases endAt

theorem private_failures (arms : List (Arm N W A)) (w v : W)
    (ended : resolve .speculative arms w = (.exhausted,v)) : w = v := by
  induction arms with
  | nil => exact (Prod.mk.inj ended).2
  | cons a rest ih =>
    rw [resolve] at ended
    cases g : a.guard w with
    | pending => simp [g] at ended
    | no => exact ih (by simpa only [g] using ended)
    | yes =>
      obtain ⟨out,w',hit⟩ : ∃ out w', a.attempt .speculative w = (out,w') := ⟨_,_,rfl⟩
      cases out with
      | none => exact ih (by simpa only [g,hit,Isolation.afterFailure] using ended)
      | some x => simp [g,hit] at ended

/-- Equality may be nonreflexive, for example on exceptional numeric
values. Negation here is the Boolean complement of the same observation. -/
theorem reversed {V : Type} (eq : V → V → Bool) (swap : ∀ x y, eq x y = eq y x)
    (x y : W → V) (polarity : Bool) {previous : Arm N W A}
    (commit : CommitsWhen .speculative previous (fun w => eq (x w) (y w) == polarity))
    (before between : List (Arm N W A)) :
    Known .speculative (before ++
        guarded (fun w => eq (x w) (y w) == polarity) previous :: between)
      (fun w => eq (y w) (x w) == !polarity) := by
  apply by_failure commit
  intro w v miss ending
  obtain rfl := private_failures between _ _ ending
  rw [swap]
  revert miss
  cases polarity <;> cases eq (x w) (y w) <;> decide

open GuardBitmap in
theorem finite {V Tag : Type} [DecidableEq Tag] (view : V → Option (Key Tag))
    (eq : V → V → Bool) (valid : Recognizes view eq) (read : W → V) (keys : List V)
    (before : List (Arm N W A)) (a : Arm N W A) (after : List (Arm N W A)) (w : W) :
    resolve i (before ++ guarded (fun v => !keys.any (eq (read v))) a :: after) w =
      resolve i (before ++ guarded
        (fun v => !(rejects view eq (group view keys) (read v))) a :: after) w := by
  apply same
  intro _ v _
  rw [exact_group _ _ valid]

end Mettapedia.Machines.GuardDischarge
