module

public import Mettapedia.Machines.PreparedSelection

/-!
# When the result of a match may be projected early

The body of a successful match can produce no answers or several.
The first *row* need not produce the first *answer*. On a fixed
input the exact requirement is that a failed first body has no
successful successor. A Boolean client needs only an answer
somewhere whenever a row matches. When this fact is unavailable
one may instead require a singleton and actually run the body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

variable {Row A B : Type} {q : Demand} {xs : List A} {a : Option A} {body : A → List B}

inductive Result (B : Type) where
  | values (rows : List B)
  | truth (answer : Bool)
  deriving DecidableEq

/-- The caller sees the results of all the successful activations. -/
def observe (q : Demand) (body : A → List B) (xs : List A) : Result B :=
  let values := xs.flatMap body
  match q with
  | .one => .values values
  | .first => .values (values.take 1)
  | .any => .truth (!values.isEmpty)

/-- Only the first two modes demand the returned bindings. -/
def resume (q : Demand) (body : A → List B) (a : Option A) : Result B :=
  match q with
  | .one => .values (a.toList.flatMap body)
  | .first => .values ((a.toList.flatMap body).take 1)
  | .any => .truth a.isSome

inductive Permitted (body : A → List B) (xs : List A) : Demand → Prop
  | one : Permitted body xs .one
  | first : (∀ x rest, xs = x :: rest → body x = [] → rest.flatMap body = []) →
      Permitted body xs .first
  | any : (xs ≠ [] → xs.flatMap body ≠ []) → Permitted body xs .any

/-- Uniform nonemptiness is sufficient even with duplicate outputs. -/
theorem permitted (yes : ∀ x ∈ xs, body x ≠ []) (q : Demand) : Permitted body xs q := by
  cases q with
  | one => exact .one
  | first =>
    refine .first ?_
    rintro x rest rfl wrong
    exact (yes x List.mem_cons_self wrong).elim
  | any =>
    apply Permitted.any
    cases xs with
    | nil => exact fun ne => (ne rfl).elim
    | cons x rest =>
      intro _ empty
      rw [List.flatMap_cons, List.append_eq_nil_iff] at empty
      exact yes x List.mem_cons_self empty.1

theorem first_body (xs : List B) (ys : List B) :
    xs.take 1 = (xs ++ ys).take 1 ↔ (xs = [] → ys = []) := by
  cases xs <;> cases ys <;> simp

theorem resume_iff (given : Meaning q xs a) :
    resume q body a = observe q body xs ↔ Permitted body xs q := by
  cases q with
  | one =>
    rw [show xs = a.toList from given]
    exact iff_of_true rfl .one
  | first =>
    change xs.head? = a at given
    subst a
    cases xs with
    | nil => exact iff_of_true rfl (.first (by simp))
    | cons x rest =>
      simp only [resume, observe, List.head?_cons, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Result.values.injEq, first_body]
      constructor
      · intro failed
        apply Permitted.first
        intro y ys same
        obtain ⟨rfl, rfl⟩ := List.cons.inj same
        exact failed
      · intro ok
        cases ok with
        | first h => exact h x rest rfl
  | any =>
    change xs.isEmpty = a.isNone at given
    cases xs with
    | nil =>
      cases a with
      | none => exact iff_of_true rfl (.any (fun no => (no rfl).elim))
      | some => contradiction
    | cons x rest =>
      cases a with
      | none => contradiction
      | some =>
        change Result.truth true = .truth (!((x :: rest).flatMap body).isEmpty) ↔ _
        constructor
        · intro ok
          apply Permitted.any
          intro _ no
          simp [no] at ok
        · intro ok
          cases ok with
          | any h =>
            have ne := h (by simp)
            cases e : (x :: rest).flatMap body with
            | nil => contradiction
            | cons => rfl

theorem downgrade (given : Meaning .one xs a) :
    resume .first body a = observe .first body xs := by
  rw [show xs = a.toList from given]
  rfl

/-- The concrete branch of the ordered member matcher. A candidate
enumeration may reorder observations but must preserve multiplicity. -/
theorem answered {m : OrderedPatternQuery.Matcher Row A} {seed : A}
    {cheap direct : Row → Fit A} {index order : List Row}
    (indexed : ∀ i ∈ index, Represents (cheap i) (m i seed))
    (ordered : ∀ i ∈ order, Represents (direct i) (m i seed))
    (same : (OrderedPatternQuery.memberAnswers m index seed).Perm
      (OrderedPatternQuery.memberAnswers m order seed))
    (found : ask q cheap direct index order = some a) :
    resume q body a = observe q body (OrderedPatternQuery.memberAnswers m order seed) ↔
      Permitted body (OrderedPatternQuery.memberAnswers m order seed) q :=
  resume_iff (ask_sound (hits := fun i => m i seed) indexed ordered same found)

end Mettapedia.Machines.PreparedQuery
