module

public import Mettapedia.Machines.OrderedPatternQuery

/-!
# An indexed space question in a prepared computation

A row can have zero, one or several binding refinements. A cheap
comparison that cannot decide the row returns control to the caller.
It does not count as a miss. Only the complete source has authority
over the order and multiplicity of the refinements.

This module supplies two scans. One stops at the first fitting
occurrence. The other needs to distinguish an empty bag, a singleton
and a bag containing several occurrences. The latter observation is
invariant under a change of enumeration order, including for duplicate
values. The former need not be.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open OrderedPatternQuery

inductive Fit (A : Type) where
  | miss
  | hit (payload : A)
  | defer
  deriving DecidableEq

/-- A decision justifies either zero or one local answer. An undecided
row places no restriction on the language's matcher. -/
inductive Represents {A : Type} : Fit A → List A → Prop
  | miss : Represents .miss []
  | hit (x) : Represents (.hit x) [x]
  | defer (xs) : Represents .defer xs

inductive Bucket (A : Type) where
  | empty
  | one (payload : A)
  | several
  deriving DecidableEq

variable {Row A B : Type}

def summarize (first : Bool) : List A → Bucket A
  | [] => .empty
  | x :: xs => if first || xs.isEmpty then .one x else .several

/-- The suffix after the first hit only needs to find a second one.
The return value none asks for a full evaluator. -/
def scan (probe : Row → Fit A) (first : Bool) : List Row → Option (Bucket A)
  | [] => some .empty
  | i :: rest =>
    match probe i with
    | .miss => scan probe first rest
    | .defer => none
    | .hit x =>
      if first then some (.one x) else
        match scan probe true rest with
        | none => none
        | some .empty => some (.one x)
        | some _ => some .several

variable {probe : Row → Fit A} {xs ys : List A} {rows : List Row}
    {first : Bool} {answer : Bucket A}

theorem Represents.missed (h : Represents .miss xs) : xs = [] := by cases h; rfl

theorem Represents.found {x : A} (h : Represents (.hit x) xs) : xs = [x] := by cases h; rfl

theorem order_free (eq : xs.Perm ys) : summarize false xs = summarize false ys := by
  induction eq with
  | nil => rfl
  | swap => rfl
  | trans _ _ left right => exact left.trans right
  | @cons x as bs tail =>
    have lengths := tail.length_eq
    cases as <;> cases bs <;> first | rfl | simp at lengths

theorem single_iff {x : A} : summarize false xs = .one x ↔ xs = [x] := by
  match xs with
  | [] => simp [summarize]
  | [_] => simp [summarize]
  | _ :: _ :: _ => simp [summarize]

theorem empty_iff : summarize first xs = .empty ↔ xs = [] := by
  cases xs with
  | nil => simp [summarize]
  | cons => simp only [summarize]; split <;> simp

theorem first_iff {x : A} : summarize true xs = .one x ↔ ∃ tail, xs = x :: tail := by
  cases xs <;> simp [summarize]

/-- Every delivered result, including an empty one, has the intended
meaning. Indeterminate suffixes after a decisive prefix are immaterial. -/
theorem scan_sound {hits : Row → List A}
    (accurate : ∀ i ∈ rows, Represents (probe i) (hits i))
    (complete : scan probe first rows = some answer) :
    summarize first (rows.flatMap hits) = answer := by
  induction rows generalizing first answer with
  | nil => exact Option.some.inj complete
  | cons i rows rest =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp accurate
    rw [scan] at complete
    rw [List.flatMap_cons]
    cases h : probe i <;> rw [h] at here complete
    case defer => contradiction
    case miss =>
      have no := here.missed
      rw [no, List.nil_append]
      exact rest later complete
    case hit x =>
      have one := here.found
      rw [one, List.singleton_append]
      cases first with
      | true => exact Option.some.inj complete
      | false =>
        simp only [Bool.false_eq_true, ite_false] at complete
        cases status : scan probe true rows with
        | none => rw [status] at complete; contradiction
        | some result =>
          have known := rest later status
          rw [status] at complete
          rw [← known] at complete
          cases out : rows.flatMap hits <;> rw [out] at complete <;> exact Option.some.inj complete

/-- The order-independent result also applies to an index that skips
misses and visits the other candidates in a different order. -/
theorem indexed {hits : Row → List A}
    (accurate : ∀ i ∈ rows, Represents (probe i) (hits i))
    (enumeration : (rows.flatMap hits).Perm xs)
    (complete : scan probe false rows = some answer) :
    summarize false xs = answer :=
  (order_free enumeration).symm.trans (scan_sound accurate complete)

/-- An instantiation for the ordered member matcher. Each occurrence
starts with the caller's original bindings. -/
theorem member {m : Matcher Row A} {seed : A}
    (accurate : ∀ i ∈ rows, Represents (probe i) (m i seed))
    (complete : scan probe first rows = some answer) :
    summarize first (memberAnswers m rows seed) = answer :=
  scan_sound (hits := fun i => m i seed) accurate complete

end Mettapedia.Machines.PreparedQuery
