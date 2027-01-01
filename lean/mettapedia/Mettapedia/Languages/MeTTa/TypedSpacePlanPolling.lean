module

public import Mettapedia.Languages.MeTTa.TypedSpacePlan
public import Mettapedia.Machines.Cursor.PollingSnapshot

/-!
# Index admission on a typed snapshot

An index need only contain hits among the inhabitants of the row type.
On every such snapshot the indexed cursor retains the exact answer
sequence, including multiplicity. For first-answer demand, the physical
suffix is filtered, so its future visible answers must be compared.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.TypedSpacePlan

open SpaceKindEngine SpaceKindRefinement SpaceKindTheories SpacePlanBasis

universe u v w i j
variable {α : Type u} {T U : α → Prop} {xs ys : List α} {x : α}
  {P R : Plan α} {cmd : Command α} {E : Engine.{u,v} α}

def Covers (T : α → Prop) (accept candidate : α → Bool) : Prop :=
  ∀ x, T x → accept x = true → candidate x = true

variable {accept candidate : α → Bool}

theorem Covers.weaken (covers : Covers U accept candidate) (sub : ∀ a, T a → U a) :
    Covers T accept candidate := fun a typed => covers _ (sub a typed)

theorem Covers.compose {next : α → Bool} (one : Covers T accept candidate)
    (two : Covers T candidate next) : Covers T accept next :=
  fun a h hit => two a h (one a h hit)

theorem Covers.keep (covers : Covers T accept candidate) (typed : Valid T xs) :
    (xs.filter candidate).filter accept = xs.filter accept := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro a mem
  cases h : accept a with
  | false => simp
  | true => simp [covers a (typed a mem) h]

theorem Valid.filter (typed : Valid T xs) (candidate : α → Bool) :
    Valid T (xs.filter candidate) :=
  fun a found => typed a (List.mem_filter.mp found).1

theorem select_iff (T : α → Prop) (accept candidate : α → Bool) :
    (∀ xs, Valid T xs → (xs.filter candidate).filter accept = xs.filter accept) ↔
      Covers T accept candidate := by
  constructor
  · intro preserve x typed hit
    have same := preserve [x] ((valid_single ..).mpr typed)
    cases h : candidate x <;> simp [h, hit] at same ⊢
  · exact fun safe _ h => safe.keep h

section Cursor

open Mettapedia.Machines.Cursor.Polling

variable {A : Type} {T : A → Prop} {accept candidate : A → Bool}

/-- Completeness and exact cost in physical polling units. The final
probe certifies exhaustion even when the candidate set is empty. -/
theorem poll_iff (T : A → Prop) (accept candidate : A → Bool) :
    (∀ xs, Valid T xs →
      let ys := xs.filter candidate
      Reads (Snapshot.scan accept) .all ys (ys.length+1) (xs.filter accept) .exhausted [] ∧
        ys.length + 1 ≤ xs.length + 1) ↔ Covers T accept candidate := by
  rw [← select_iff]
  constructor
  · intro h xs valid
    exact ((Snapshot.all accept _).unique (h xs valid).1).2.1
  · intro keep xs valid ys
    have seen := Snapshot.all accept (xs.filter candidate)
    rw [keep xs valid] at seen
    exact ⟨seen, Nat.succ_le_succ (List.length_filter_le ..)⟩

theorem finish_iff (covers : Covers T accept candidate) {xs : List A} (valid : Valid T xs)
    (fuel n : Nat) (ys : List A) :
    start (Snapshot.scan accept) .all fuel (xs.filter candidate) =
        result (Snapshot.scan accept) .all n ys .exhausted [] ↔
      (xs.filter candidate).length + 2 ≤ fuel ∧
        n = (xs.filter candidate).length+1 ∧ ys = xs.filter accept := by
  rw [Snapshot.finish_iff, covers.keep valid]

/-- Selection keeps the first result and its exact visible suffix.
The cursor's new physical gap is the retained part of the old gap. -/
theorem earliest (covers : Covers T accept candidate) {before tail : List A} {a : A}
    (valid : Valid T (before ++ a :: tail))
    (miss : ∀ x ∈ before, accept x = false) (hit : accept a = true)
    (fuel n : Nat) (ys rest : List A) :
    (start (Snapshot.scan accept) .first fuel ((before ++ a :: tail).filter candidate) =
        result (Snapshot.scan accept) .first n ys .cut rest ↔
      (before.filter candidate).length + 2 ≤ fuel ∧
        n = (before.filter candidate).length + 1 ∧ ys = [a] ∧ rest = tail.filter candidate) ∧
    (tail.filter candidate).filter accept = tail.filter accept ∧
    (before.filter candidate).length ≤ before.length := by
  have kept := covers a (valid a (List.mem_append_right _ List.mem_cons_self)) hit
  have later : Valid T tail :=
    fun x m => valid x (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  rw [List.filter_append, List.filter_cons_of_pos kept]
  exact ⟨Snapshot.earliest accept _ _ _ (fun x seen => miss x (List.mem_filter.mp seen).1)
    hit _ _ _ _, covers.keep later, List.length_filter_le ..⟩

/-- After arbitrary admitted writes, the actual observed rows of a
plan satisfy the exact cursor readout law. -/
theorem after_edits [DecidableEq A] {E : Engine.{0,v} A} {P : Plan A} {s : E.State}
    {cs : List (Command A)} (laws : E.BagLaws) (closed : Closed T P)
    (start : Valid T (E.rows s)) (admitted : ∀ c ∈ cs, Allowed T c)
    (covers : Covers T accept candidate) :
    let xs := (P.over E).behaviourFrom s cs
    Reads (Snapshot.scan accept) .all (xs.filter candidate) ((xs.filter candidate).length+1)
      (xs.filter accept) .exhausted [] :=
  ((poll_iff ..).mpr covers _ (closed.observation laws start admitted)).1

end Cursor

end Mettapedia.Languages.MeTTa.TypedSpacePlan
