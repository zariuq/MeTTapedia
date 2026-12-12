module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.CalleeDemand

/-!
# When the closed guards of a typed call can be erased

For fixed delivered arguments, each closed declaration gives each body
answer a weight. The weights of the distinct declarations add, including
when two different declarations admit the same answer. The body bag is
preserved exactly when this sum is one for each answer it produces.
The statement about written calls requires eager argument delivery.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ClosedGuardErasure

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls

structure ClosedArrow where
  parameters : List (Ty Empty)
  result : Ty Empty

def ClosedArrow.row (type : ClosedArrow) : Ty String :=
  arrow (type.parameters.map Ty.lift) type.result.lift

variable (Γ : Decls) (kind : Atom → String)

noncomputable def resultWeight (type : Ty Empty) (answer : Atom) : Nat :=
  if ResultGuarded type.lift then guardCount (info Γ answer) type (kind answer) else 1

noncomputable def ClosedArrow.weight (type : ClosedArrow) (values : List Atom) (answer : Atom) : Nat :=
  argCount Γ kind type.parameters values * resultWeight Γ kind type.result answer

noncomputable def weight (types : List ClosedArrow) (values : List Atom) (answer : Atom) : Nat :=
  (types.map fun type => type.weight Γ kind values answer).sum

private theorem count_weighted_body (answers : Multiset Atom) (factor : Atom → Nat) (answer : Atom) :
    (answers.bind fun value => factor value • ({value} : Multiset Atom)).count answer =
      factor answer * answers.count answer := by
  induction answers using Multiset.induction_on with
  | empty => simp
  | cons value tail ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, Multiset.count_nsmul, Multiset.count_cons]
    by_cases same : value = answer
    · subst value
      simp [Nat.mul_add, Nat.add_comm]
    · simp [Ne.symm same]

theorem count_closed_guard (type : ClosedArrow) (body : List Atom → Multiset Atom)
    (values : List Atom) (answer : Atom) :
    (chainCall Γ kind body type.row values).count answer =
      type.weight Γ kind values answer * (body values).count answer := by
  rw [ClosedArrow.row, chainCall_closed, Multiset.count_nsmul, ClosedArrow.weight, Nat.mul_assoc]
  congr 1
  have one (value : Atom) :
      (if ResultGuarded type.result.lift then
          guardCount (info Γ value) type.result (kind value) • ({value} : Multiset Atom)
        else {value}) = resultWeight Γ kind type.result value • {value} := by
    unfold resultWeight
    split_ifs <;> simp
  simp only [one, count_weighted_body]

private theorem count_distinct_rows (types : List ClosedArrow) (body : List Atom → Multiset Atom)
    (values : List Atom) (answer : Atom) :
    (((types.map ClosedArrow.row : List (Ty String)) : Multiset (Ty String)).bind
      fun row => chainCall Γ kind body row values).count answer =
      weight Γ kind types values answer * (body values).count answer := by
  induction types with
  | nil => simp [weight]
  | cons first later ih =>
    change ((Multiset.cons first.row (later.map ClosedArrow.row : List (Ty String))).bind
      fun row => chainCall Γ kind body row values).count answer = _
    rw [Multiset.cons_bind, Multiset.count_add, count_closed_guard, ih]
    simp [weight, Nat.add_mul]

theorem count_typed_closed {rows : List (Ty String)} {types : List ClosedArrow}
    (inventory : dedupAlpha rows = types.map ClosedArrow.row) (body : List Atom → Multiset Atom)
    (values : List Atom) (answer : Atom) :
    (typedCall Γ kind body rows values).count answer =
      weight Γ kind types values answer * (body values).count answer := by
  unfold typedCall
  rw [inventory]
  exact count_distinct_rows Γ kind types body values answer

/-- Erasure has an exact test at fixed delivered arguments. The requirement
is on every body answer with positive multiplicity. -/
theorem erasure_iff {rows : List (Ty String)} {types : List ClosedArrow}
    (inventory : dedupAlpha rows = types.map ClosedArrow.row) (body : List Atom → Multiset Atom)
    (values : List Atom) :
    typedCall Γ kind body rows values = body values ↔
      ∀ answer ∈ body values, weight Γ kind types values answer = 1 := by
  constructor
  · intro equal answer present
    have countSame := congrArg (Multiset.count answer) equal
    rw [count_typed_closed Γ kind inventory] at countSame
    apply Nat.mul_right_cancel (Multiset.count_pos.mpr present)
    rwa [one_mul]
  · intro all
    apply Multiset.ext.mpr
    intro answer
    rw [count_typed_closed Γ kind inventory]
    by_cases present : answer ∈ body values
    · rw [all answer present, one_mul]
    · simp [Multiset.count_eq_zero_of_notMem present]

/-- Lift the per-tuple law through the ordinary argument evaluation.
This preserves the pure answer bag at the written call. -/
theorem host_erasure {rows : List (Ty String)} {types : List ClosedArrow}
    (inventory : dedupAlpha rows = types.map ClosedArrow.row) (noRaw : ¬RawDemand rows)
    (eval : Atom → Multiset Atom) (body : List Atom → Multiset Atom) (args : List Atom)
    (all : ∀ values ∈ evalArgs eval args, ∀ answer ∈ body values,
      weight Γ kind types values answer = 1) :
    hostRoute Γ kind eval body rows args = (evalArgs eval args).bind body := by
  rw [← nativeRoute_eq_hostRoute Γ kind eval body rows args noRaw]
  unfold nativeRoute
  split
  · rfl
  · exact Multiset.bind_congr fun values present =>
      (erasure_iff Γ kind inventory body values).mpr (all values present)

/-- Exact multiplicity at a written call. The sum retains multiplicity
in the delivered argument tuples as well as in the body's answers. -/
theorem written_count {rows : List (Ty String)} {types : List ClosedArrow}
    (inventory : dedupAlpha rows = types.map ClosedArrow.row) (typed : rows ≠ [])
    (noRaw : ¬RawDemand rows) (eval : Atom → Multiset Atom) (body : List Atom → Multiset Atom)
    (args : List Atom) (answer : Atom) :
    (hostRoute Γ kind eval body rows args).count answer =
      ((evalArgs eval args).map fun values =>
        weight Γ kind types values answer * (body values).count answer).sum := by
  rw [← nativeRoute_eq_hostRoute Γ kind eval body rows args noRaw, nativeRoute, ite_eq_right typed,
    Multiset.count_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro values _
  exact count_typed_closed Γ kind inventory body values answer

namespace Controls

def first : ClosedArrow := ⟨[.sym "%Undefined%"], .sym "%Undefined%"⟩
def second : ClosedArrow := ⟨[.sym "_"], .sym "%Undefined%"⟩

private theorem first_weight (values : Atom) (answer : Atom) :
    first.weight Γ kind [values] answer = 1 := by
  simp [first, ClosedArrow.weight, argCount, demand, Unchecked, ResultGuarded, resultWeight, Ty.lift]

private theorem second_weight (values : Atom) (answer : Atom) :
    second.weight Γ kind [values] answer = 1 := by
  simp [second, ClosedArrow.weight, argCount, demand, Unchecked, ResultGuarded, resultWeight, Ty.lift]

theorem repeated_declaration_leaves_body_multiplicity (body : List Atom → Multiset Atom)
    (value : Atom) : typedCall Γ kind body [first.row, first.row] [value] = body [value] := by
  have inventory : dedupAlpha [first.row, first.row] = [first].map ClosedArrow.row := by decide
  apply (erasure_iff Γ kind inventory body [value]).mpr
  intro answer present
  simp [weight, first_weight]

/-- Distinct rows can both be transparent individually and still multiply
the answer count if the caller runs the per-row protocol. -/
theorem distinct_passing_declarations_repeat_body (body : List Atom → Multiset Atom)
    (value : Atom) : typedCall Γ kind body [first.row, second.row] [value] = 2 • body [value] := by
  have inventory : dedupAlpha [first.row, second.row] =
      [first, second].map ClosedArrow.row := by decide
  apply Multiset.ext.mpr
  intro answer
  rw [count_typed_closed Γ kind inventory, Multiset.count_nsmul]
  simp [weight, first_weight, second_weight]

end Controls

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ClosedGuardErasure
