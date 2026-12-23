module

public import Mettapedia.Validation.Lean.PeTTa.PairStore

/-!
# Fresh numbers and insertion of pairs

The source queries a pair by its two fields. A hit returns the old
identifier without writes. A miss takes precisely the previous counter,
increments it once and appends exactly one row. The same allocator is
also used to reserve term identifiers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

open Serial (rowsAt replaceRows)

namespace Intern
namespace Syntax

def getNext := form "get-state" [.symbol "&kernel:next"]
def setNext := form "change-state!" [.symbol "&kernel:next", .var "after"]
def nextCode (wild : Atom) := form "let*" [.expression [
  .expression [.var "n", getNext], .expression [.var "after", RecordSyntax.increment],
  .expression [wild, setNext]], .var "n"]

def request := form "kernel:fresh" []
def fields := form "Pair" [.var "a", .var "b", .var "n"]
def store := form "add-atom" [.symbol "&kernel:pairs", fields]
def insert (wild : Atom) := form "let*" [.expression [
  .expression [.var "n", request], .expression [wild, store]], .var "n"]
def query := form "collapse" [form "match" [.symbol "&kernel:pairs", fields, .var "n"]]
def pairCode (wild : Atom) := casesOn query [
  (singletonPattern (.var "n"), .var "n"),
  (.expression [], insert wild)]

def env (x y : Atom) : Subst := [("b", y), ("a", x)]

end Syntax

structure Code (p : Program) : Prop where
  fresh : ∃ wild, Definition p "kernel:fresh" [] (Syntax.nextCode wild)
  insert : ∃ wild, Definition p "kernel:pair" [.var "a", .var "b"] (Syntax.pairCode wild)

variable {p : Program} {s t : State} {m q : Table} {a x y : Atom}

def advance (s : State) (m : Table) := s.putCell "&kernel:next" (number (m.next+1))

theorem Code.allocate (code : Code p) (view : Holds m s)
    (run : Invokes p s "kernel:fresh" [] t [a]) :
    t = advance s m ∧ a = number m.next := by
  obtain ⟨wild, fn⟩ := code.fresh
  have act := fn.invoked (b := []) (by simp [matchValue.matchValues]) run
  have unfoldLets := Gives.lets (e := form "let" [.var "n", Syntax.getNext,
    form "let" [.var "after", RecordSyntax.increment,
      form "let" [wild, Syntax.setNext, .var "n"]]]) act rfl
  obtain ⟨u, n, b, read, bound, step⟩ := Gives.bind unfoldLets
  obtain ⟨got, same⟩ := read.get
  have value := Option.some.inj (got.symm.trans view.cell)
  subst u n
  obtain ⟨v, next, b', sum, bindNext, update⟩ := Gives.bind step
  obtain ⟨same, eq⟩ := increment_value (Serial.bound_variable bound) sum
  subst v next
  obtain ⟨w, ack, b'', write, ignored, finish⟩ := Gives.bind update
  obtain ⟨put, _⟩ := Gives.put write
  have toSet : applySubst b' (.var "after") = number (m.next+1) := by
    simp [applySubst, Serial.bound_variable bindNext]
  rw [toSet] at put
  have still := Serial.binding_preserves bindNext _ _ (Serial.bound_variable bound)
  obtain ⟨same, out⟩ := finish.lookup (Serial.binding_preserves ignored _ _ still)
  exact ⟨same.trans put, out⟩

theorem Holds.advance (view : Holds m s) : Holds m.reserve (Intern.advance s m) where
  toValid := view.toValid.reserve
  cell := by with_unfolding_all rfl
  rows := view.rows

def pairHits (s : State) (x y : Atom) : List Atom :=
  (rowsAt s pairSlot).filterMap fun row =>
    (matchValue (Syntax.env x y) Syntax.fields row).map fun env => applySubst env (.var "n")

theorem read_pairs (p : Program) (s : State) (x y : Atom) :
    Returns p s (Syntax.env x y) Syntax.query s [.expression (pairHits s x y)] :=
  Returns.query (rows := rowsAt s pairSlot) (Returns.symbol _ _ _ "&kernel:pairs") rfl
    (fun env => applySubst env (.var "n")) (fun _ env _ => Returns.variable p s env "n")

theorem Holds.query (view : Holds m s) (x y : Atom) :
    pairHits s x y = find m.links x y := by
  unfold pairHits
  rw [view.rows]
  generalize m.links = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [find, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    simp [Syntax.env, Syntax.fields, Link.row, form, matchValue, matchValue.matchValues,
      Mettapedia.Languages.ProcessCalculi.MORK.matchAtom, Subst.lookup, applySubst]
    split_ifs <;> simp_all

def allocatePair (s : State) (m : Table) (x y : Atom) : State :=
  replaceRows (advance s m) pairSlot
    (rowsAt s pairSlot ++ [Link.row ⟨x, y, m.next⟩])

theorem Holds.allocated (view : Holds m s) (missing : find m.links x y = []) :
    Holds (m.push x y) (allocatePair s m x y) where
  toValid := view.toValid.push missing
  cell := by with_unfolding_all rfl
  rows := by simp [allocatePair, Serial.rows_replace, view.rows, Table.push]

theorem Code.dispatch (code : Code p) : FunctionAt p "kernel:pair" 2 := by
  obtain ⟨_, fn⟩ := code.insert
  exact fn.dispatch

private theorem Code.miss (code : Code p) (view : Holds m s) {ignored : Atom}
    (create : Gives p s (Syntax.env x y) (Syntax.insert ignored) t a) :
    t = allocatePair s m x y ∧ a = number m.next := by
  have act := Gives.lets (e := form "let" [.var "n", Syntax.request,
    form "let" [ignored, Syntax.store, .var "n"]]) create rfl
  obtain ⟨u, n, b, fresh, bound, next⟩ := Gives.bind act
  obtain ⟨_, fn⟩ := code.fresh
  have called : Invokes p s "kernel:fresh" [] u [n] := ⟨_, _, fn.dispatch.enter rfl fresh⟩
  obtain ⟨rfl, rfl⟩ := code.allocate view called
  obtain ⟨v, ack, b', write, discard, result⟩ := Gives.bind next
  obtain ⟨inserted, _⟩ := Gives.insert pairSlot write
  have left := Serial.binding_preserves bound "a" x rfl
  have right := Serial.binding_preserves bound "b" y rfl
  have id := Serial.bound_variable bound
  have row : applySubst b Syntax.fields = Link.row ⟨x,y,m.next⟩ := by
    simp [Syntax.fields, Link.row, form, applySubst, applySubst.applySubstList, left, right, id]
  rw [row] at inserted
  have placed : allocatePair s m x y = v := Option.some.inj inserted
  obtain ⟨same, out⟩ := result.lookup (Serial.binding_preserves discard _ _ id)
  exact ⟨same.trans placed.symm, out⟩

inductive Step (m : Table) (s : State) (x y : Atom) : Table → State → Atom → Prop
  | hit {c : Atom} : Linked m x y c → Step m s x y m s c
  | miss : find m.links x y = [] →
      Step m s x y (m.push x y) (allocatePair s m x y) (number m.next)

theorem Step.holds (step : Step m s x y q t a) (view : Holds m s) : Holds q t := by
  cases step with
  | hit => exact view
  | miss h => exact view.allocated h

theorem Step.grows (step : Step m s x y q t a) : Grows m q := by
  cases step with
  | hit => exact .refl _
  | miss => exact .push _ _ _

theorem Step.linked (step : Step m s x y q t a) : Linked q x y a := by
  cases step with
  | hit h => exact h
  | miss => exact ⟨m.next, by simp [Table.push], rfl⟩

theorem Step.unchanged (step : Step m s x y q t a) (slot : NamedSpaces.Name)
    (other : slot ≠ pairSlot) : rowsAt t slot = rowsAt s slot := by
  cases step with
  | hit => rfl
  | miss => rw [allocatePair, Serial.rows_replace, ite_eq_right other]; rfl

theorem Step.cell (step : Step m s x y q t a) (name : String)
    (other : name ≠ "&kernel:next") : t.cells name = s.cells name := by
  cases step with
  | hit => rfl
  | miss => simp [allocatePair, advance, replaceRows, NamedSpaces.Store.putCell, other]

theorem Code.intern (code : Code p) (view : Holds m s)
    (run : Invokes p s "kernel:pair" [x,y] t [a]) :
    ∃ q, Step m s x y q t a := by
  obtain ⟨wild, fn⟩ := code.insert
  obtain ⟨u, rows, b, body, read, selected, call⟩ :=
    Gives.casesOn (fn.binary_vars (by decide) run)
  have readback := read_pairs p s x y
  rw [view.query] at readback
  obtain ⟨same, eq⟩ := read.identify readback
  cases eq
  subst u
  rcases Serial.select_cons selected with ⟨hit, rfl⟩ | ⟨_, last⟩
  · obtain ⟨v, eq, binding⟩ := Serial.singleton_match hit
    obtain ⟨same, answer⟩ := call.lookup (Serial.matched_variable binding)
    subst t a
    exact ⟨m, .hit (linked_of_found eq)⟩
  · obtain ⟨empty, rfl⟩ := Serial.select_single last
    obtain ⟨noneFound, rfl⟩ := Serial.match_empty empty
    obtain ⟨rfl, rfl⟩ := code.miss view call
    exact ⟨_, .miss (Atom.expression.inj noneFound)⟩

/-- Effects shared by operations which may intern pairs but perform no
other writes. -/
structure Extension (m : Table) (s : State) (q : Table) (t : State) : Prop where
  view : Holds q t
  grows : Grows m q
  rows : ∀ slot, slot ≠ pairSlot → rowsAt t slot = rowsAt s slot
  cells : ∀ name, name ≠ "&kernel:next" → t.cells name = s.cells name

theorem Step.extension (step : Step m s x y q t a) (view : Holds m s) : Extension m s q t :=
  ⟨step.holds view, step.grows, step.unchanged, step.cell⟩

theorem Extension.refl (view : Holds m s) : Extension m s m s :=
  ⟨view, Grows.refl m, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Extension.trans {r : Table} {u : State} (h : Extension m s q t)
    (j : Extension q t r u) : Extension m s r u :=
  ⟨j.view, h.grows.trans j.grows, fun k n => (j.rows k n).trans (h.rows k n),
    fun k n => (j.cells k n).trans (h.cells k n)⟩

theorem Code.reused (code : Code p) (view : Holds m s) {c : Atom}
    (known : Linked m x y c) (run : Invokes p s "kernel:pair" [x,y] t [a]) :
    t = s ∧ a = c := by
  obtain ⟨q, step⟩ := code.intern view run
  cases step with
  | hit h => exact ⟨rfl, h.unique view.toValid known⟩
  | miss none => rw [known.key view.toValid] at none; contradiction

end Intern

end Mettapedia.Validation.Lean.PeTTa
