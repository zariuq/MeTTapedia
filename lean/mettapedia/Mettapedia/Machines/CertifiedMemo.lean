module

public import Std.Data.HashMap

/-!
# Memoization with checked keys and exact results

Use the address of a shared object to find a candidate. The key can
include more information than the object, such as a binder depth.
Check the full key before using the stored proof of the result.

The caller observes the result of a pure function. Different cache
contents, allocation patterns or collisions can change the work.
The continuation returns a value in a subsingleton type. This lets
the table remain local to the computation, with the independence
proof required by Lean's `withPtrAddr` at each lookup.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CertifiedMemo

variable {K V : Type} {f : K → V} {x : K} {v w : V}

structure Cell (f : K → V) where
  key : K
  value : V
  correct : value = f key

abbrev Table (f : K → V) := Std.HashMap USize (Cell f)

def find (dec : DecidableEq K) (table : Table f) (slot : USize) (x : K) :
    Option {y : V // y = f x} := do
  let some cell := table[slot]? | none
  match dec cell.key x with
  | .isFalse _ => none
  | .isTrue same => some ⟨cell.value,cell.correct.trans (congrArg f same)⟩

theorem hit (dec : DecidableEq K) (table : Table f) (slot : USize) (entry : Cell f) :
    (find dec (table.insert slot entry) slot entry.key).map Subtype.val = some entry.value := by
  simp only [find,Std.HashMap.getElem?_insert_self]
  split
  · contradiction
  · rfl

theorem collision (dec : DecidableEq K) (table : Table f) (slot : USize) (entry : Cell f)
    (different : entry.key ≠ x) : find dec (table.insert slot entry) slot x = none := by
  simp only [find,Std.HashMap.getElem?_insert_self]
  split
  · rfl
  · contradiction

/-- A computation of `v` whose intermediate results may be shared. -/
structure Run (f : K → V) (v : V) where
  apply : ∀ {R : Type}, [Subsingleton R] → Table f →
    (Table f → (result : V) → result = v → R) → R

namespace Run

@[inline] def pure (v : V) : Run f v :=
  ⟨fun table k => k table v rfl⟩

@[inline] def cast (same : v = w) (op : Run f v) : Run f w :=
  ⟨fun table k => op.apply table fun t result ok => k t result (ok.trans same)⟩

@[inline] def map (g : V → V) (op : Run f v) : Run f (g v) :=
  ⟨fun table k => op.apply table fun t result ok => k t (g result) (congrArg g ok)⟩

@[inline] def pair (g : V → V → V) (left : Run f v) (right : Unit → Run f w) :
    Run f (g v w) :=
  ⟨fun table k => left.apply table fun t a l =>
    (right ()).apply t fun u b r => k u (g a b) (by rw [l,r])⟩

@[inline] def bind (first : Run f v) (thenRun : (a : V) → a = v → Run f w) : Run f w :=
  ⟨fun table k => first.apply table fun t a ok => (thenRun a ok).apply t k⟩

/-- A suggested slot need not be unique, stable or accurate. -/
def atSlot (dec : DecidableEq K) (slot : USize) (x : K)
    (miss : Unit → Run f (f x)) : Run f (f x) where
  apply table k :=
    match find dec table slot x with
    | some ans => k table ans.val ans.property
    | none => (miss ()).apply table fun t y ok => k (t.insert slot ⟨x,y,ok⟩) y ok

@[inline] def visit {A : Type} (dec : DecidableEq K) (owner : A) (x : K)
    (miss : Unit → Run f (f x)) : Run f (f x) where
  apply table k :=
    withPtrAddr owner (fun slot => (atSlot dec slot x miss).apply table k)
      (fun _ _ => Subsingleton.elim _ _)

def result (op : Run f v) (table : Table f := {}) : {y : V // y = v} :=
  letI : Subsingleton {y : V // y = v} := ⟨fun a b =>
    Subtype.ext (a.property.trans b.property.symm)⟩
  op.apply table fun _ y ok => ⟨y,ok⟩

theorem independent (one two : Run f v) (a b : Table f) :
    (one.result a).val = (two.result b).val :=
  (one.result a).property.trans (two.result b).property.symm

end Run
end Mettapedia.Machines.CertifiedMemo
