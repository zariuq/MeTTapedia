module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeScopeRenaming

/-!
# Corresponding source cursors keep their scope addresses

Variable names in a saved template and addresses of live scopes
are different coordinates. Changing the first does not change
which scope a returning child reads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame Schedule renameFrame)
open HERawRangeContinuation (scope_contains_renamed)

def SavedParent.rename (p : Equiv.Perm String) : SavedParent → SavedParent
  | .fixed value => .fixed (value.rename p)
  | .capture surplus => .capture (surplus.map (Value.rename p))
  | .unparented => .unparented

def Finish.rename (p : Equiv.Perm String) : Finish → Finish
  | .functionResult status => .functionResult status
  | .callResult invocation address => .callResult (invocation.rename p) address
  | .rangeResult saved address => .rangeResult (saved.rename p) address
  | .operandResult parent depth => .operandResult (parent.map (SavedParent.rename p)) depth
  | .root => .root

@[simp] theorem Finish.sharedScope_renamed (p : Equiv.Perm String) (finish : Finish) :
    (finish.rename p).sharedScope = finish.sharedScope := by
  cases finish <;> rfl

@[simp] theorem Finish.isRoot_renamed (p : Equiv.Perm String) (finish : Finish) :
    (finish.rename p).isRoot = finish.isRoot := by
  cases finish <;> rfl

def Cursor.rename (p : Equiv.Perm String) (cursor : Cursor) : Cursor :=
  ⟨cursor.atom.rename p,cursor.outside.map p,cursor.chains.map (Chain.rename p),cursor.finish.rename p⟩

theorem Cursor.atRoot_renamed (p : Equiv.Perm String) (cursor : Cursor) :
    (cursor.rename p).atRoot = cursor.atRoot := by
  simp only [Cursor.atRoot, Cursor.rename, Finish.isRoot_renamed, List.isEmpty_map]

theorem Cursor.reachedOutside_renamed (p : Equiv.Perm String) (cursor : Cursor) (shared : SharedScopes) :
    (cursor.rename p).reachedOutside (shared.map (List.map p)) = (cursor.reachedOutside shared).map (List.map p) := by
  simp only [Cursor.reachedOutside, Cursor.rename, Finish.sharedScope_renamed]
  cases cursor.finish.sharedScope with
  | none => rfl
  | some address => exact List.getElem?_map ..

theorem Cursor.returnScope_renamed (p : Equiv.Perm String) (cursor : Cursor) (shared : SharedScopes) :
    (cursor.rename p).returnScope (shared.map (List.map p)) = (cursor.returnScope shared).map (List.map p) := by
  cases saved : cursor.chains with
  | nil =>
    simpa only [Cursor.returnScope, Cursor.rename, saved, List.map_nil] using cursor.reachedOutside_renamed p shared
  | cons first later => simp only [Cursor.returnScope, Cursor.rename, saved, List.map_cons, Chain.rename, Option.map_some]

theorem Cursor.Exits.renamed (p : Equiv.Perm String) {cursor : Cursor} {shared : SharedScopes}
    {frame kept : Frame} {schedule : Schedule} {value projected : Value}
    (exited : cursor.Exits shared frame schedule value projected kept) :
    (cursor.rename p).Exits (shared.map (List.map p)) (renameFrame p frame) (schedule.rename p)
      (value.rename p) (projected.rename p) (renameFrame p kept) := by
  unfold Cursor.Exits at exited ⊢
  rw [cursor.atRoot_renamed, cursor.returnScope_renamed]
  by_cases root : cursor.atRoot = true
  · simp only [root, ite_true] at exited ⊢
    rcases exited with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right root] at exited ⊢
    cases live : cursor.returnScope shared with
    | none => simp [live] at exited
    | some names =>
      simp only [live] at exited
      simp only [Option.map_some, scope_contains_renamed]
      exact exited.renamed p

/-- In the absence of an intervening chain, arrival reads the addressed
scope, not the scope copied into the cursor when it was installed. -/
theorem range_arrival_scope {cursor : Cursor} {saved : Chain} {address : Nat}
    (generated : cursor.finish = .rangeResult saved address) (empty : cursor.chains = [])
    (shared : SharedScopes) : cursor.returnScope shared = shared[address]? := by
  simp only [Cursor.returnScope, empty, Cursor.reachedOutside, generated, Finish.sharedScope]

#print axioms Cursor.reachedOutside_renamed
#print axioms Cursor.returnScope_renamed
#print axioms Cursor.Exits.renamed
#print axioms range_arrival_scope

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames
