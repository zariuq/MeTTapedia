module

public import Mettapedia.GSLT.Memo.Recursion
public import Mettapedia.Machines.Step.RegionStamps

/-!
# Dynamic read footprints in a changing world

Only the old execution is needed to validate a read-only decision tree:
agreement along its old path forces the new run onto that same path. For a
nested reader the footprint includes the reads behind each answer it used,
even when that answer was obtained without running the inner reader again.
The history instance validates set membership, not occurrence identity.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Memo.ReadFootprints

variable {L V A K B : Type*}

theorem trace_agrees (p : Calls L V A) (old now : L → V)
    (atRead : ∀ l ∈ p.trace old, now l = old l) :
    p.trace now = p.trace old := by
  induction p with
  | pure _ => rfl
  | call l next ih =>
    have head := atRead l (List.mem_cons_self ..)
    simp only [Calls.trace, head]
    exact congrArg (List.cons l) (ih (old l) fun x hx => atRead x (List.mem_cons_of_mem _ hx))

/-- In read order, including repeated reads and negative lookups (if the
oracle returns absence). The lookup keys themselves need not be known in advance. -/
def nestedReads (outer : Calls K A B) (inner : K → Calls L V A) (w : L → V) : List L :=
  (outer.trace (fun k => (inner k).run w)).flatMap fun k => (inner k).trace w

theorem nested_agrees (outer : Calls K A B) (inner : K → Calls L V A)
    (old now : L → V) (atRead : ∀ l ∈ nestedReads outer inner old, now l = old l) :
    outer.run (fun k => (inner k).run now) = outer.run (fun k => (inner k).run old) ∧
      nestedReads outer inner now = nestedReads outer inner old := by
  let touched := outer.trace (fun k => (inner k).run old)
  have localRead (k : K) (hk : k ∈ touched) (l : L) (hl : l ∈ (inner k).trace old) :
      now l = old l := atRead l (List.mem_flatMap.mpr ⟨k, hk, hl⟩)
  have localResult (k : K) (hk : k ∈ touched) :
      (inner k).run now = (inner k).run old := (inner k).run_congr (localRead k hk)
  refine ⟨outer.run_congr localResult, ?_⟩
  unfold nestedReads
  rw [trace_agrees outer _ _ localResult]
  exact List.flatMap_congr fun k hk => trace_agrees (inner k) old now (localRead k hk)

open Mettapedia.Machines.Step.RegionStamps

/-- One last-write stamp for a region enclosing the actual nested reads
validates their results under an arbitrary suffix of writes. -/
theorem nested_at_stamp [DecidableEq L] (outer : Calls K A B) (inner : K → Calls L Bool A)
    (history : List (Write L)) (tick : ℕ) (region : L → Prop) [DecidablePred region]
    (valid : stamp region history ≤ tick)
    (covers : ∀ l ∈ nestedReads outer inner (fun k => decide (k ∈ content (history.take tick))), region l) :
    let before := fun k => decide (k ∈ content (history.take tick))
    let after := fun k => decide (k ∈ content history)
    outer.run (fun k => (inner k).run after) = outer.run (fun k => (inner k).run before) ∧
      nestedReads outer inner after = nestedReads outer inner before := by
  apply nested_agrees
  intro l hl
  apply decide_eq_decide.mpr
  have h := content_append_of_quiet region (history.take tick) (history.drop tick)
    ((stamp_le_iff_quiet region history tick).mp valid) l (covers l hl)
  rwa [List.take_append_drop] at h

private def chooseRead : Calls Bool Bool Bool :=
  .call false fun gate => if gate then .call true Calls.pure else .pure false

-- A write beyond an untaken branch does not matter. Once that branch is
-- taken, dropping the leaf from a nested entry's receipt can serve a stale value.
example : chooseRead.trace (fun _ => false) = [false] ∧
    chooseRead.run (fun _ => false) = chooseRead.run id := by decide

example : let outer : Calls Unit Bool Bool := .call () Calls.pure
    nestedReads outer (fun _ => chooseRead) (fun _ => true) = [false, true] ∧
      outer.run (fun _ => chooseRead.run (fun _ => true)) ≠
        outer.run (fun _ => chooseRead.run Bool.not) := by decide

#print axioms nested_agrees
#print axioms nested_at_stamp
end Mettapedia.GSLT.Memo.ReadFootprints
