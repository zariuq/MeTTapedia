module

public import Mettapedia.Machines.ConstraintPropagation.OrderedAnswers

/-!
# A selector returns one complete occurrence

An occurrence includes its residual data. A caller may test that data
after the choice. This need not agree with keeping only the inputs that
pass the test and selecting from those. We characterise exactly when the
test can move, with no associativity or commutativity assumption.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.SelectedOccurrences

open OrderedAnswers

variable {A W : Type*}

def Picks (join : A → A → A) : Prop := ∀ a b, join a b = a ∨ join a b = b

def add (join : A → A → A) : Option A → A → Option A
  | none, a => some a
  | some b, a => some (join b a)

theorem origin {join : A → A → A} (pick : Picks join) (xs : List A) (s : Option A)
    (a : A) (out : xs.foldl (add join) s = some a) :
    s = some a ∨ a ∈ xs := by
  induction xs generalizing s with
  | nil => exact .inl out
  | cons x xs ih =>
    rcases ih (add join s x) out with hit | later
    · cases s with
      | none => exact .inr (List.mem_cons.mpr (.inl (Option.some.inj hit).symm))
      | some b =>
        have result : join b x = a := Option.some.inj hit
        rcases pick b x with old | new
        · exact .inl (congrArg some (old.symm.trans result))
        · exact .inr (List.mem_cons.mpr (.inl (result.symm.trans new)))
    · exact .inr (List.mem_cons_of_mem _ later)

theorem selected_origin {join : A → A → A} (pick : Picks join)
    (w : W) (inputs : Rows W A) (a : A)
    (read : some a ∈ resolve w (retain (add join) none inputs)) :
    a ∈ resolve w inputs := by
  rw [resolve_fold, List.mem_singleton] at read
  exact (origin pick _ _ _ read.symm).resolve_left (by simp)

theorem pair {join : A → A → A} (pick : Picks join) (ok : A → Bool)
    (keeps : ∀ a b, ok (join a b) = (ok a || ok b)) (s : Option A) (x : A) :
    (add join s x).filter ok =
      if ok x then add join (s.filter ok) x else s.filter ok := by
  cases s with
  | none => cases hx : ok x <;> simp [add, hx]
  | some y =>
    have h := keeps y x
    rcases pick y x with chosen | chosen <;> rw [chosen] at h <;>
      cases hx : ok x <;> cases hy : ok y <;> simp_all [add, Option.filter]

theorem commute {join : A → A → A} (pick : Picks join) (ok : A → Bool)
    (keeps : ∀ a b, ok (join a b) = (ok a || ok b)) (xs : List A) (s : Option A) :
    (xs.foldl (add join) s).filter ok = (xs.filter ok).foldl (add join) (s.filter ok) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, pair pick ok keeps, List.filter_cons]
    split <;> rfl

/-- Two occurrences suffice to decide the optimisation for all ordered
inputs. The test can move exactly when the selector always prefers a
passing operand to a failing one. -/
theorem move_iff {join : A → A → A} (pick : Picks join) (ok : A → Bool) :
    (∀ xs : List A, (xs.foldl (add join) none).filter ok =
      (xs.filter ok).foldl (add join) none) ↔
    ∀ a b, ok (join a b) = (ok a || ok b) := by
  constructor
  · intro move a b
    have result := congrArg Option.isSome (move [a,b])
    cases ha : ok a <;> cases hb : ok b <;> cases hc : ok (join a b) <;>
      simp_all [add]
  · intro keeps xs
    simpa using commute pick ok keeps xs none

theorem in_world {join : A → A → A} (pick : Picks join) (ok : A → Bool)
    (w : W) :
    (∀ inputs : Rows W A,
      (resolve w (retain (add join) none inputs)).map (fun s => s.filter ok) =
        [((resolve w inputs).filter ok).foldl (add join) none]) ↔
    ∀ a b, ok (join a b) = (ok a || ok b) := by
  rw [← move_iff pick ok]
  constructor
  · intro h xs
    have r := h (certain xs)
    simpa only [resolve_fold, resolve_certain, List.map_singleton, List.cons.injEq,
      and_true] using r
  · intro h inputs
    rw [resolve_fold, List.map_singleton, h]

open Classical in
/-- At fixed value the allowed tests distinguish different conditions. -/
theorem distinguish {V E : Type*} (value : V) (left right : Set E) :
    (∀ e, (if e ∈ left then some value else none) =
          (if e ∈ right then some value else none)) ↔ left = right := by
  classical
  constructor
  · intro same
    ext e
    specialize same e
    by_cases h : e ∈ left <;> by_cases k : e ∈ right <;> simp_all
  · intro same
    simp [same]

/-- Rejecting the first result must not turn its fallback into an answer. -/
theorem first_example :
    let join := fun a _ : Nat × Bool => a
    let ok := fun x : Nat × Bool => x.2
    let inputs := [(7,false), (7,true)]
    (inputs.foldl (add join) none).filter ok = none ∧
    (inputs.filter ok).foldl (add join) none = some (7,true) := by
  decide

theorem prefer_example (xs : List (Nat × Bool)) :
    let join := fun a b : Nat × Bool => if a.2 then a else b
    let ok := fun x : Nat × Bool => x.2
    (xs.foldl (add join) none).filter ok = (xs.filter ok).foldl (add join) none := by
  intro join ok
  have pick : Picks join := by
    intro a b
    simp only [join]
    split <;> simp
  apply (move_iff pick ok).mpr _ xs
  intro a b
  cases h : a.2 <;> simp [ok,join,h]

end Mettapedia.Machines.ConstraintPropagation.SelectedOccurrences
