module

public import Mettapedia.Machines.TypeMemo

/-!
# The independent demands of checking and computing a type

A checked expression need not have its type stored. Conversely, a type
obtained by following the head of an application need not certify the
expression. A client may ask for either observation, or both. The
answer includes the underlying procedure's diagnostic on failure.

The bit belongs to a query key with its complete scope. It cannot
certify an open expression under a different assignment to that key.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TypeMemo.Demand

inductive Ask where
  | preview
  | validate
  | infer
  deriving DecidableEq

def Ask.check : Ask → Bool
  | .preview => false
  | _ => true

def Ask.want : Ask → Bool
  | .validate => false
  | _ => true

structure Row (T : Type) where
  verified : Bool
  known : Option T

variable {K T V E : Type}

def empty : Row T := ⟨false, none⟩

def Good (a : Procedure K T V E) (k : K) (row : Row T) : Prop :=
  (row.verified = true → ∃ t, a.infer k true = .ok t) ∧
  (∀ t, row.known = some t → a.infer k false = .ok t)

theorem empty_good (a : Procedure K T V E) (k : K) : Good a k empty := by
  simp [Good, empty]

/-- A validation call reports success without returning the computed type. -/
def project (want : Bool) : Except E T → Except E (Option T)
  | .error e => .error e
  | .ok t => .ok (if want then some t else none)

def reference (a : Procedure K T V E) (k : K) (q : Ask) :=
  project q.want (a.infer k q.check)

structure Outcome (E T : Type) where
  answer : Except E (Option T)
  row : Row T
  checks : Nat
  types : Nat

def enough (row : Row T) (q : Ask) : Bool :=
  (!q.check || row.verified) && (!q.want || row.known.isSome)

/-- A miss requests just the new information. When the type alone
has already been obtained, validation is still required. -/
def missing (row : Row T) (q : Ask) : Ask :=
  if !q.check || row.verified then .preview
  else if !q.want || row.known.isSome then .validate
  else .infer

/-- Some checkers can report the type cheaply while validating. This
schedule requests no such extra result. -/
def resolve (a : Procedure K T V E) (test : K → Except E (Option T))
    (k : K) (q : Ask) (row : Row T) : Outcome E T :=
  if enough row q then ⟨.ok (if q.want then row.known else none), row, 0, 0⟩
  else
    let need := missing row q
    let result := match need with
      | .validate => test k
      | .preview => project true (a.infer k false)
      | .infer => project true (a.infer k true)
    let costs := (need.check.toNat, need.want.toNat)
    match result with
    | .error e => ⟨.error e, row, costs.1, costs.2⟩
    | .ok learned =>
      let updated := { verified := row.verified || need.check, known := learned.or row.known : Row T }
      ⟨.ok (if q.want then updated.known else none), updated, costs.1, costs.2⟩

variable {a : Procedure K T V E} {k : K} {row : Row T} {test : K → Except E (Option T)}

theorem preview_agrees (valid : Good a k row) (checked : row.verified = true) :
    a.infer k true = a.infer k false := by
  obtain ⟨t, yes⟩ := valid.1 checked
  rw [yes, a.forget yes]

theorem resolve_spec (q : Ask) (valid : Good a k row)
    (test_ok : test k = reference a k .validate) :
    let r := resolve a test k q row
    r.answer = reference a k q ∧ Good a k r.row := by
  dsimp only
  rcases row with ⟨verified, known⟩
  cases h : a.infer k true with
  | ok t =>
    have prev := a.forget h
    cases verified <;> cases known with
    | none =>
      cases q <;> simp [resolve, enough, missing, test_ok, reference, Ask.check,
        Ask.want, h, prev, project, Good, Option.or]
    | some u =>
      have same := valid.2 u rfl
      rw [prev] at same
      cases same
      cases q <;> simp [resolve, enough, missing, test_ok, reference, Ask.check,
        Ask.want, h, prev, project, Good, Option.or]
  | error err =>
    have no : verified = false := by
      cases verified with
      | false => rfl
      | true =>
        obtain ⟨_,yes⟩ := valid.1 rfl
        rw [h] at yes
        contradiction
    subst verified
    cases known with
    | some t =>
      have prev := valid.2 t rfl
      cases q <;> simp [resolve, enough, missing, test_ok, reference, Ask.check, Ask.want,
        h, prev, project, Good]
    | none =>
      cases prev : a.infer k false <;> cases q <;>
        simp [resolve, enough, missing, test_ok, reference, Ask.check, Ask.want,
          h, prev, project, Good, Option.or]

end Mettapedia.Machines.TypeMemo.Demand
