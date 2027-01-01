module

public import Mettapedia.Languages.MeTTa.HE.ReturnLists

/-!
# List operands at the boundary of an HE call

In a prepared untyped call with the ordinary structural operations,
an expression can be held as an operand or read at undefined demand.
The two uses have different postconditions even for the same binding.
These transfer laws expose the actual HE steps, including the empty
split and the local allowances of the continuation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Returns

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open LiteralList (Literals Inactive Named)
open TupleProjection (tuple)

inductive Slot where
  | ready
  | list

/-- Classify a whole set of alternatives. An empty set supplies no
argument, whereas the empty expression is a real argument. -/
def projectable : Info → Option Slot
  | .unknown => none
  | .cases f m =>
    if f .scalar || f .variableValue then none else
    match m with
    | .literal => some .list
    | .exact => some .ready
    | .absent => if f .emptyTuple then some .ready else none
    | _ => none

theorem projectable_iff (q : Info) :
    (∃ i, projectable q = some i) ↔ q ≠ ⊥ ∧ q ≤ listLimit := by
  cases q with
  | unknown => rw [limit_form]; exact iff_of_false (by simp [projectable]) (fun h => h.2)
  | cases f m =>
    have zero : Info.cases f m = ⊥ ↔
        f .scalar = false ∧ f .variableValue = false ∧ f .emptyTuple = false ∧
          m = .absent := by
      change Info.cases f m = Info.cases ⊥ .absent ↔ _
      rw [Info.cases.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl,rfl⟩
      · rintro ⟨a,b,c,rfl⟩
        exact ⟨funext (by intro i; cases i <;> assumption), rfl⟩
    rw [list_iff, ne_eq,zero]
    cases m <;> simp [projectable]
    grind

/-- The gate admits every nonvoid summary that guarantees the shape,
including arbitrary mixtures of the three list cases. -/
theorem projectable_exact (d : GroundedDispatch) (q : Info) :
    (∃ i, projectable q = some i) ↔
      q ≠ ⊥ ∧ ∀ a, Possible d q a → ListValue d a := by
  rw [projectable_iff,greatest]

variable {q : Info} {d : GroundedDispatch} {s : Space}
  {a : Atom} {i : Slot} {A : Type} {x : GroundedValue}

theorem Possible.list (h : Possible d q a) (hit : projectable q = some i) :
    ListValue d a := list_value ((projectable_iff _).mp ⟨_,hit⟩).2 h

theorem Possible.read (h : Possible d q a) (hit : projectable q = some i)
    (named : Named s) : StructuralRead.Value s d a (LiteralList.fields a + 4) := by
  obtain ⟨xs,rfl,ok⟩ := h.list hit
  simpa [LiteralList.fields,tuple] using LiteralList.own named ok

/-- A new list is unmarked. Reading it as a value and passing it
directly agree for every continuation under the fragment's guards. -/
theorem Possible.cons (h : Possible d q a) (hit : projectable q = some i)
    (named : Named s) (head : Inactive d x) (live : List Atom) (b : Bindings)
    {fuel : ℕ} (enough : LiteralList.fields a + 5 ≤ fuel) :
    ∃ out, Origin d out (.marked .literal) ∧
      minimalStep s d (.expression [.symbol "cons-atom",.grounded x,a]) b
        (fuel+1) live = [(out,b)] ∧
      ∀ (reuse : Bool) (k : Atom → Bindings → ℕ → List A),
        LiteralList.put s d live fuel reuse (.grounded x) a b k =
          k out b (LiteralList.price reuse (LiteralList.fields a + 1)) := by
  obtain ⟨xs,rfl,ok⟩ := h.list hit
  have count : LiteralList.fields (tuple xs) = xs.length := by simp [LiteralList.fields,tuple]
  rw [count] at enough ⊢
  refine ⟨tuple (x :: xs),.literal (Literals.cons head ok),?_,?_⟩
  · simp only [tuple,List.map_cons]
    rw [minimalStep]
  · exact fun reuse => LiteralList.put_list s d live fuel reuse named
      (Literals.cons head ok) b enough

/-- Projection binds a scalar and a newly collected suffix. The
suffix carries its own shape evidence even though the collected
origin alone would provide no projection guarantee. -/
theorem Possible.decons (h : Possible d q a) (hit : projectable q = some i)
    (nonempty : a ≠ tuple []) (named : Named s) (live : List Atom) (b : Bindings)
    {fuel : ℕ} (enough : LiteralList.fields a + 3 ≤ fuel) :
    ∃ (hd : GroundedValue) (tl : Atom), Inactive d hd ∧ ListValue d tl ∧
      Origin d tl (.marked .collected) ∧
      minimalStep s d (.expression [.symbol "decons-atom",a]) b (fuel+1) live =
        [(.expression [.grounded hd,tl],b)] ∧
      ∀ (reuse : Bool) (k : Atom → Atom → Bindings → ℕ → List A),
        LiteralList.split s d live fuel reuse a b k =
          k (.grounded hd) tl b (LiteralList.price reuse (LiteralList.fields a)) := by
  obtain ⟨xs,rfl,ok⟩ := h.list hit
  cases xs with
  | nil => contradiction
  | cons hd tl =>
    have count : LiteralList.fields (tuple (hd :: tl)) = 1 + tl.length := by
      simp [LiteralList.fields,tuple, Nat.add_comm]
    rw [count] at enough ⊢
    refine ⟨hd,tuple tl,ok.parts.1,⟨tl,rfl,ok.parts.2⟩,.other (by decide) _,?_,?_⟩
    · simp only [tuple,List.map_cons]
      rw [minimalStep]
    · exact fun reuse => LiteralList.split_list s d live fuel reuse named ok b (by omega)

theorem split_empty (b : Bindings) (live : List Atom) (fuel : ℕ) (reuse : Bool)
    (k : Atom → Atom → Bindings → ℕ → List A) :
    LiteralList.split s d live fuel reuse (tuple []) b k = [] := by
  unfold LiteralList.split
  simp only [tuple,List.map_nil]
  rw [minimalStep]
  · rfl
  all_goals simp

theorem bad_tail :
    projectable (Info.flag .emptyTuple) = some .ready ∧
    projectable (Info.flag .scalar) = none ∧
    projectable (Info.flag .scalar ⊔ Info.marked .literal) = none ∧
    projectable (Info.marked .collected) = none ∧
    projectable ⊥ = none ∧
    ¬ ListValue d (.grounded (.int 42)) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨xs,eq,_⟩; cases eq

end Mettapedia.Languages.MeTTa.HE.Returns
