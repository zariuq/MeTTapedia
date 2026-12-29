module

public import Mettapedia.Machines.ObservedChoices

/-!
# A saved slot and a live alternative

A commit can reach a slot below another reader. The saved position
still belongs to the reader. A debugger, a determinism check and the
owner of a cleanup observe just the remaining alternatives.

Stacks below have the most recent slot first. Each slot contains an
independent restoration record. A barrier separates the segment above
a cleanup or a handler from its caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RetiredChoices

open ObservedChoices

structure Slot (Mark : Type) where
  saved : Mark
  pending : Option Choice

variable {M W R : Type}

def retire (gone : Nat → Bool) (slot : Slot M) : Slot M :=
  { slot with pending := slot.pending.filter (fun c => !gone c.serial) }

def visible (stack : List (Slot M)) : List Choice := stack.filterMap Slot.pending

/-- Look down only as far as the nearest live choice or the
handler. The rest of the caller is not searched. -/
def top : List (Slot M) → Option Choice
  | [] => none
  | s :: more => match s.pending with
    | some c => some c
    | none => top more

theorem top_exact (xs : List (Slot M)) : top xs = (visible xs).head? := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases h : s.pending <;> simp [top, visible, h, ih]

theorem marks_stable (gone : Nat → Bool) (xs : List (Slot M)) :
    (xs.map (retire gone)).map Slot.saved = xs.map Slot.saved := by
  simp [List.map_map, Function.comp_def, retire]

theorem ordered_retirement (gone : Nat → Bool) (xs : List (Slot M)) :
    visible (xs.map (retire gone)) = (visible xs).filter (fun c => !gone c.serial) := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    unfold visible at *
    cases h : s.pending with
    | none => simp [retire, h, ih]
    | some c =>
      cases e : gone c.serial <;> simp [retire, h, Option.filter, e, ih]

theorem above_barrier (gone : Nat → Bool) (above below : List (Slot M)) :
    visible (above.map (retire gone) ++ below) =
      (visible above).filter (fun c => !gone c.serial) ++ visible below := by
  rw [← ordered_retirement]
  exact List.filterMap_append

/-- A cleanup is due at exit exactly when no live alternative is
left above its marker. It may have a nonempty array of saved slots. -/
theorem exit_now (gone : Nat → Bool) (xs : List (Slot M)) :
    top (xs.map (retire gone)) = none ↔ ∀ c ∈ visible xs, gone c.serial = true := by
  rw [top_exact, ordered_retirement]
  simp

/-- A retry interpreter can step over a retired record in place.
Restoration on the way to a real alternative is local to that
alternative. It must not change the outside world at a retired slot. -/
def replay (run : Choice → (W → R) → W → R) (endOfStack : W → R) :
    List (Slot M) → W → R
  | [] => endOfStack
  | s :: xs => match s.pending with
    | none => replay run endOfStack xs
    | some c => run c (replay run endOfStack xs)

theorem replay_visible (run : Choice → (W → R) → W → R) (endOfStack : W → R)
    (xs : List (Slot M)) :
    replay run endOfStack xs = (visible xs).foldr run endOfStack := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases h : s.pending <;> simp [replay, visible, h, ih]

theorem replay_after_commit (gone : Nat → Bool) (above below : List (Slot M))
    (run : Choice → (W → R) → W → R) (endOfStack : W → R) :
    replay run endOfStack (above.map (retire gone) ++ below) =
      ((visible above).filter (fun c => !gone c.serial)).foldr run
        (replay run endOfStack below) := by
  rw [replay_visible, above_barrier, List.foldr_append, replay_visible]

def last : Slot Nat := ⟨7,some ⟨3,[],false⟩⟩

theorem storage_can_outlive_its_alternative :
    [retire (· == 3) last].length = 1 ∧ top [retire (· == 3) last] = none := by decide

/-- An explicit fail can have the same eventual answers as a
retired choice and keep a cleanup pending until backtracking. -/
theorem failure_is_still_a_choice :
    let fail := fun (_ : Choice) (retry : Nat → Nat) => retry
    replay fail id [last] 0 = replay fail id [retire (· == 3) last] 0 ∧
    top [last] ≠ top [retire (· == 3) last] := by decide

end Mettapedia.Machines.RetiredChoices
