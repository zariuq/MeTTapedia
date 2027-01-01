module

public import Mettapedia.Machines.Cursor.LetMemoization
public import Mettapedia.Machines.Cursor.LetPlacement

/-!
# Reusing a row expression when only its value is invariant

A producer's row type can carry an invariant of the input. The reference
inspects each requested row. The candidate implementation builds a value
lazily, once, and retains each occurrence of the row. Compare the replies
and resumption state at every request boundary. The charge for computing
a value is observable separately and need not agree.

Here the expression and the builder are total pure functions. The result
does not license skipping an effect, a divergent subcall or a choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.LetRowInvariant

open LetMemoization
open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Search)

variable {Row Value : Type}

/-- Reference provider. Unlike a constant builder it has access to the
entire current row when computing the second projection. -/
def perRow (eval : Row → Value) : Provider (Sequence.protocol (Row × Value)) where
  State _ _ := List Row
  step rows _ := match rows with
    | [] => ⟨none, []⟩
    | row :: rest => ⟨some (row, eval row), rest⟩

def evaluations (eval : Row → Value) : Charge (perRow eval) :=
  fun rows _ => if rows.isEmpty then 0 else 1

variable (eval : Row → Value) (build : Unit → Value)

/-- Compare the two algorithms by forgetting the saved value, leaving
the entire stream of unconsumed occurrences intact. -/
def reuse (law : ∀ row, eval row = build ()) :
    Hom (memoized (Row := Row) build) (perRow eval) :=
  (refinement build).comp {
    map := fun rows => rows
    step := by
      intro _ _ rows request
      cases rows with
      | nil => rfl
      | cons row rest => simp [repeated, perRow, law row] }

/-- No other expression can justify this provider change on all inputs.
Even a single request to a fresh one-row cursor reveals the result. -/
theorem reuse_iff :
    (∃ h : Hom (memoized (Row := Row) build) (perRow eval),
      ∀ rows : List Row, h.map (base := ()) (index := ()) (start build rows) = rows) ↔
    ∀ row, eval row = build () := by
  constructor
  · rintro ⟨h, init⟩ row
    have e := h.step (base := ()) (index := ()) (start build [row]) ()
    rw [init] at e
    have reply := congrArg (fun p => p.1) e
    change some (row, build ()) = some (row, eval row) at reply
    exact congrArg Prod.snd (Option.some.inj reply.symm)
  · exact fun law => ⟨reuse eval build law, fun _ => rfl⟩

variable {Return : Unit → Unit → Type}

/-- The output and any pending continuation agree for adaptive clients,
including ones which terminate without ever asking for a second row. -/
theorem observation (law : ∀ row, eval row = build ())
    (C : Client (P := Sequence.protocol (Row × Value)) (Return := Return))
    (fuel : Nat) (state : Packet (memoized build) C ()) :
    (reuse eval build law).outcome C
        (advance (memoized build) C (memoizedCalls build) fuel state).2 =
      (advance (perRow eval) C (evaluations eval) fuel
        ((reuse eval build law).packet C state)).2 ∧
    (advance (memoized build) C (memoizedCalls build) fuel state).1 ≤ 1 :=
  ⟨Hom.advance C (reuse eval build law) _ _ fuel state,
    builder_calls_le_one build C fuel state⟩

/-- Exact evaluation count for every prefix. A saved value costs no more
builder invocations, even after resumption. With no saved value the first
actual source evaluation is the unique charge. -/
theorem charges (law : ∀ row, eval row = build ())
    (C : Client (P := Sequence.protocol (Row × Value)) (Return := Return))
    (fuel : Nat) (state : Packet (memoized build) C ()) :
    (advance (memoized build) C (memoizedCalls build) fuel state).1 =
      if state.2.2.2.saved.isSome then 0 else
        min 1 (advance (perRow eval) C (evaluations eval) fuel
          ((reuse eval build law).packet C state)).1 := by
  let h := reuse eval build law
  induction fuel generalizing state with
  | zero => simp [advance]
  | succ fuel ih =>
    rcases state with ⟨index, control, rows, cell⟩
    cases layer : C.str () index control with
    | mk shape children =>
      cases shape with
      | inl result => simp [advance, Hom.packet, layer]
      | inr request =>
        simp only [advance, Hom.packet, layer]
        rw [← h.step (rows, cell) request]
        have next := ih ⟨_, children ((memoized build).step (rows, cell) request).1,
          ((memoized build).step (rows, cell) request).2⟩
        rw [next]
        cases rows with
        | nil =>
          simp only [h, reuse, Hom.comp, refinement, memoizedCalls, evaluations,
            List.isEmpty_nil, Bool.true_or, ↓reduceIte, Nat.zero_add, memoized, Hom.packet]
          rfl
        | cons r rs =>
          cases saved : cell.saved <;>
            simp [h, reuse, Hom.comp, refinement, memoizedCalls, evaluations, memoized, saved]

/-- The same law allows moving the result through a shared-world search.
State changes in candidate generation or the body are still observed. -/
theorem placement {World Answer : Type} (law : ∀ row, eval row = build ())
    (candidates : Search World Row) (body : Row → Value → Search World Answer) :
    LetPlacement.inner candidates (fun r => LetPlacement.yieldOne (eval r)) body =
      LetPlacement.outer candidates (LetPlacement.yieldOne (build ())) body :=
  LetPlacement.row_invariant_hoist candidates eval _ law body

end Mettapedia.Machines.Cursor.LetRowInvariant
