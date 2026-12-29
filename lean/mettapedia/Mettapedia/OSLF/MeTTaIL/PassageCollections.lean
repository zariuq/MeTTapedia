module

public import Mettapedia.OSLF.MeTTaIL.PassageComparison

/-!
# Transporting all members or the whole collection

A passage can move a collection as a whole precisely when it can
start from the empty collection, if one requires agreement with moving
every member on every list. The restriction matters for a blocked
passage and for an operand that needs more ambient scope.

The final comparisons are for the existing reference reader at a
premise port and at the result of a rule. The input must actually
supply a sequence of the specified kind.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies

open Syntax Match ReferenceStep

def ready (op : Passage) := (op.act (.collection .vec [] none)).isSome

theorem ready_iff (op : Passage) : ready op ↔
    ∃ a, analyse op = some a ∧ a.threshold = 0 := by
  rw [ready, ← analyse_exact]
  cases h : analyse op with
  | none => simp [run]
  | some a =>
    simp [run, Analysis.act, Pattern.looseBVarRange, Pattern.looseBVarRangeList,
      PartialAssignment.act, reads, readList]

theorem distributed_iff (op : Passage) : ready op ↔
    ∀ k xs tail, op.act (.collection k xs tail) =
      (xs.mapM op.act).map (fun ys => .collection k ys tail) := by
  constructor
  · intro h k xs tail
    obtain ⟨a, read, zero⟩ := (ready_iff op).mp h
    have acts : op.act = a.action.act := by
      funext t
      rw [← analyse_exact, read]
      simp [run, Analysis.act, zero]
    rw [acts]
    exact a.action.collection k xs tail
  · intro all
    rw [ready, all]
    rfl

theorem move_collection (d e : ℕ) (k : CollType) (xs : List Pattern) (tail : Option String) :
    moveBVars d e (.collection k xs tail) =
      (xs.mapM (moveBVars d e)).map (fun ys => .collection k ys tail) := by
  have move : (PartialAssignment.movement d e).act = moveBVars d e :=
    funext (PartialAssignment.movement_exact _ _)
  rw [← move]
  exact PartialAssignment.collection _ k xs tail

theorem resolved_threshold (f : Frame) (bs : Bindings) (p : Passage) {a : Analysis}
    (read : analyse (f.resolveUse bs p) = some a) : a.threshold = 0 := by
  cases p with
  | blocked => cases read
  | keep | move =>
    simp [Frame.resolveUse, analyse] at read
    subst a
    rfl
  | apply ds d xs e args outer =>
    rw [Frame.resolveUse] at read
    cases fields : f.expressions bs e args with
    | none => simp [fields, analyse] at read
    | some ys =>
      simp only [fields, analyse, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
      obtain ⟨indices, _, read⟩ := read
      split at read
      · cases read
        simp [Analysis.applying, Analysis.minimum]
      · contradiction

/-- A resolved application supplies its actual operands' ambient scope.
Only failure to form the passage can still prevent distribution. -/
theorem ready_resolved (f : Frame) (bs : Bindings) (p : Passage) :
    ready (f.resolveUse bs p) ↔ (analyse (f.resolveUse bs p)).isSome := by
  rw [ready_iff, Option.isSome_iff_exists]
  exact ⟨fun ⟨a,h,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨a,h,resolved_threshold _ _ _ h⟩⟩

abbrev produced (f : Frame) (bs : Bindings) (x : String) (path : List ℕ) (d : ℕ) :=
  f.resolveUse bs (f.production x path d)

variable {x : String} {k : CollType} {xs : List Pattern} {f : Frame} {bs : Bindings}
    {path : List ℕ} {d : ℕ}

theorem finishRest_of_members (found : bs.lookup x = some (.collection k xs none))
    (ok : ready (produced f bs x path d)) :
    f.finishRest bs path d k (some x) = xs.mapM (produced f bs x path d).act := by
  rw [Frame.finishRest, Frame.conclusion, found]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [(distributed_iff _).mp ok]
  cases result : xs.mapM (produced f bs x path d).act <;> simp [closedElements]

theorem rest_of_members (port : ℕ) (found : bs.lookup x = some (.collection k xs none)) :
    f.rest port bs k path d (some x) =
      (xs.mapM (f.sending bs port x path d).act).map (fun ys => (ys, none)) := by
  unfold Bindings.lookup at found
  obtain ⟨⟨key, value⟩, got, same⟩ := Option.map_eq_some_iff.mp found
  change value = _ at same
  subst value
  rw [Frame.rest, got]
  simp [restContribution]

/-- Agreement of the two resolved passages can be checked once, before
selecting any sequence of members. -/
theorem finishRest_of_request {port : ℕ} {other : List ℕ} {e : ℕ}
    (found : bs.lookup x = some (.collection k xs none))
    (ok : ready (produced f bs x path d))
    (same : difference (f.sending bs port x other e) (produced f bs x path d) = none) :
    f.rest port bs k other e (some x) =
      (f.finishRest bs path d k (some x)).map fun ys => (ys, none) := by
  rw [rest_of_members port found, finishRest_of_members found ok, (difference_none _ _).mp same]

end Mettapedia.OSLF.MeTTaIL.OccurrenceDependencies
