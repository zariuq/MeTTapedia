module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage
public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameTransitions

import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage
import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrameTransitions
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! # The guarded controller preserves readable states

Constructor-word coverage proves that every demanded child exists at its
declared sort. A returned operand restores the caller's sort, including
when the next visit addresses a different child. At root contractions the
source guest supplies subject reduction.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax
open Control.LocalStrategy (Item Word Offer inspect)
open ConstructorEquality (Object)
open ConstructorEquality.Wire (signature)

private theorem selected_typed {p mode sort root head xs k} (source : LocalVisits p mode)
    (obj : Object (signature p.presentation) sort (.apply head xs))
    (stack : TypedStack p mode root sort k) (plan : Plan p mode head) {i field}
    (visit : plan.visits[i]? = some field) :
    ∃ s, selected p plan i visit sort xs k = .ok s ∧
      TypedState p mode root (.eval s.sort s.child (s.saved :: k)) := by
  obtain ⟨port,child,available,childTyped,savedTyped⟩ := source.operand obj plan visit
  have picked := Option.attach_eq_some xs[port.index.val]? ⟨child,available⟩
  simp only [selected,port.read,bind,Except.bind,picked]
  exact ⟨_,rfl,.eval childTyped (.push savedTyped stack)⟩

/-- Every occurrence offered by the independent guest scanner retains
the constructor sort of its input. -/
def RootsPreserve (p : Program) : Prop :=
  ∀ {sort t w u}, Object (signature p.presentation) sort t →
    (w,u) ∈ p.interface.roots t → Object (signature p.presentation) sort u

private theorem terminal_offer (p : Program) (mode : String) (t : Pattern) {word : Word}
    (tail : word = [] ∨ word = [.root]) :
    inspect p.interface mode t word = .value ∨ inspect p.interface mode t word = .stuck ∨
      ∃ first more, inspect p.interface mode t word = .root first more ∧
        p.interface.roots t = first :: more := by
  have empty : inspect p.interface mode t [] = .value ∨ inspect p.interface mode t [] = .stuck := by
    simp only [inspect]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases tail with rfl | rfl
  · exact empty.imp_right Or.inl
  · cases menu : p.interface.roots t with
    | nil =>
      have closed : p.interface.closed t = true := rfl
      have resume : inspect p.interface mode t [.root] = inspect p.interface mode t [] := by
        simp only [inspect,menu,closed,ite_true]
      rw [resume]
      exact empty.imp_right Or.inl
    | cons first more => exact Or.inr (Or.inr ⟨first,more,by simp [inspect,menu],rfl⟩)

private theorem finishes_typed {p mode root sort t word k} (roots : RootsPreserve p)
    (obj : Object (signature p.presentation) sort t) (stack : TypedStack p mode root sort k)
    (tail : word = [] ∨ word = [.root]) :
    ∃ f, finishes p mode sort t word k = .ok f ∧
      ∀ s ∈ f.exits.nodes, TypedState p mode root s := by
  have offered := terminal_offer p mode t tail
  unfold finishes
  split
  · refine ⟨_,rfl,?_⟩
    intro s same
    obtain rfl : s = .ret sort t k := List.mem_singleton.mp same
    exact .ret obj stack
  · rename_i first more seen
    have menu : p.interface.roots t = first :: more := by
      rcases offered with yes | no | ⟨hit,next,read,knows⟩
      · rw [seen] at yes; contradiction
      · rw [seen] at no; contradiction
      · rw [seen] at read
        cases read
        exact knows
    refine ⟨_,rfl,?_⟩
    intro s mem
    change s ∈ (first::more).map (fun row => State.eval sort row.2 k) at mem
    obtain ⟨⟨w,u⟩,inside,rfl⟩ := List.mem_map.mp mem
    exact .eval (roots obj (menu.symm ▸ inside)) stack
  · exact ⟨_,rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  · rename_i seen
    simp [seen] at offered
  · rename_i next place rest seen
    simp [seen] at offered

/-- The source controller can always make its next decision at a sorted
state in the admitted class. Its entire menu consists of readable states.
The proof uses the source subject-reduction law only at guest contractions. -/
theorem TypedState.route {p mode root state} (typed : TypedState p mode root state)
    (source : LocalVisits p mode) (roots : RootsPreserve p) :
    ∃ r, Frames.route p mode state = .ok r ∧
      ∀ s ∈ r.exits.nodes, TypedState p mode root s := by
  cases typed with
  | @eval sort t k obj stack =>
    cases obj with
    | @app head _ _ xs decl args =>
      have obj := Object.app decl args
      obtain ⟨plan⟩ := source.plan obj
      simp only [Frames.route,plan.read,bind,Except.bind]
      split
      · rename_i field visit
        obtain ⟨s,writes,valid⟩ := selected_typed source obj stack plan visit
        rw [writes]
        refine ⟨_,rfl,?_⟩
        intro v mem
        obtain rfl : v = .eval s.sort s.child (s.saved :: k) := List.mem_singleton.mp mem
        exact valid
      · obtain ⟨f,writes,valid⟩ := finishes_typed roots obj stack plan.terminal
        rw [writes]
        exact ⟨_,rfl,valid⟩
  | reduce plan obj stack =>
    obtain ⟨f,writes,valid⟩ := finishes_typed roots obj stack plan.terminal
    simp only [Frames.route,writes,bind,Except.bind]
    exact ⟨_,rfl,valid⟩
  | ret obj stack =>
    cases stack with
    | halt =>
      refine ⟨_,rfl,?_⟩
      intro s mem
      obtain rfl := List.mem_singleton.mp mem
      exact .done_ obj
    | push frame outer =>
      have rebuilt := frame.put obj
      cases frame with
      | @suspend g _ plan j field visited port left right child position originally =>
        simp only [Frames.route,plan.read,bind,Except.bind]
        split
        · split
          · rename_i next visit
            obtain ⟨s,writes,valid⟩ := selected_typed source rebuilt outer plan visit
            rw [writes]
            refine ⟨_,rfl,?_⟩
            intro v mem
            obtain rfl := List.mem_singleton.mp mem
            exact valid
          · rename_i last
            refine ⟨_,rfl,?_⟩
            intro v mem
            obtain rfl := List.mem_singleton.mp mem
            simpa only [plan.end_ last,Saved.put,fill] using TypedState.reduce plan rebuilt outer
        · rename_i impossible
          exact False.elim (impossible True.intro)
  | done_ _ => exact ⟨_,rfl,fun _ h => False.elim (List.not_mem_nil h)⟩

theorem TypedState.read_successors {p mode root state} (typed : TypedState p mode root state)
    (source : LocalVisits p mode) (roots : RootsPreserve p) :
    ∃ r, Frames.route p mode state = .ok r ∧
      ∀ s ∈ r.exits.nodes, readState p mode root (s.wire root) = .ok s := by
  obtain ⟨r,menu,taking⟩ := typed.route source roots
  exact ⟨r,menu,fun s enabled => (taking s enabled).read⟩

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames

end
