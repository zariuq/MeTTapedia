module

public import Mettapedia.Languages.Lean.Spec.Versions.ConversionReuse
public import Mettapedia.Languages.Lean.Spec.Versions.DependentSpine

/-!
# Comparing through a proposed argument

A computation can wait for an argument even when another representative
of that argument would compute. Congruence permits this change only at
the actual function domain. For a dependent function, the intermediate
type is the codomain instantiated with the *original* argument.

A proposal supplies no authority. The four ordinary questions below
check the function, the argument comparison, the result type and the
remaining computation. They can be answered independently in the same
context, with the permissions of the same theory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Conversion

open Lean4Lean (VLevel)
open Check

structure Replacement where
  domain : Expr
  body : Expr
  argument : Expr
  level : VLevel

namespace Replacement

variable {t : Theory} {eqs : List Equation} {n m : Nat} {q : Query} {r : Replacement}

def requests (r : Replacement) (q : Query) (f x : Expr) : List Query :=
  [ { q with left := f, right := f, type := .forallE r.domain r.body },
    { q with left := x, right := r.argument, type := r.domain },
    { q with left := r.body.inst x, right := q.type, type := .sort r.level },
    { q with left := .app f r.argument } ]

/-- Combine evidence from the original question's context. A change to
the result type cannot substitute for checking the original argument. -/
theorem assemble {f x : Expr} (head : q.left = .app f x)
    (answers : ∀ task ∈ requests r q f x, Fact t task) : Fact t q := by
  simp only [requests, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at answers
  unfold Fact
  rw [head]
  exact .trans (.defeqDF answers.2.2.1 (.appDF answers.1 answers.2.1)) answers.2.2.2

def checkAll (t : Theory) (eqs : List Equation) (n : Nat) : List Query → Res Unit
  | [] => .ok ()
  | h :: rest => (ask t eqs h n).bind fun _ => checkAll t eqs n rest

theorem all_iff (jobs : List Query) :
    checkAll t eqs n jobs = .ok () ↔ ∀ job ∈ jobs, ask t eqs job n = .ok () := by
  induction jobs with
  | nil => simp [checkAll]
  | cons h rest ih =>
    simp only [checkAll, List.mem_cons, forall_eq_or_imp, ← ih]
    cases ask t eqs h n <;> simp [Res.bind]

theorem settled {jobs : List Query} (more : n ≤ m) (done : checkAll t eqs n jobs ≠ .out) :
    checkAll t eqs m jobs = checkAll t eqs n jobs := by
  induction jobs with
  | nil => rfl
  | cons h rest ih =>
    rw [checkAll] at done ⊢
    rw [checkAll]
    have first : ask t eqs h n ≠ .out := by
      intro out
      rw [out] at done
      exact done rfl
    rw [final more first]
    cases e : ask t eqs h n <;> rw [e] at done
    · exact ih done
    · rfl
    · contradiction

/-- Try one explicitly supplied replacement, without deciding by
syntactic comparison of the two argument representations. -/
def attempt (t : Theory) (eqs : List Equation) (q : Query) (n : Nat) (r : Replacement) : Res Unit :=
  match q.left with
  | .app f x => checkAll t eqs n (requests r q f x)
  | _ => .no

theorem attempt_typed (laws : ∀ df ∈ eqs, t.equations df)
    (yes : attempt t eqs q n r = .ok ()) : Fact t q := by
  unfold attempt at yes
  split at yes
  · rename_i f x head
    exact assemble (r := r) head fun job mem => typed laws ((all_iff _).mp yes job mem)
  · contradiction

/-- A direct answer stands. A direct refusal lets the proposer try
another argument. Exhaustion stays visible to the caller. -/
def search (t : Theory) (eqs : List Equation) (q : Query) (n : Nat) (r : Replacement) : Res Unit :=
  (ask t eqs q n).orElse fun _ => attempt t eqs q n r

theorem sound (laws : ∀ df ∈ eqs, t.equations df)
    (found : search t eqs q n r = .ok ()) : Fact t q := by
  rcases Res.orElse_eq_ok found with direct | next
  · exact typed laws direct
  · exact attempt_typed laws next

/-- In a checked history the result also has the original typed
equality judgment, with precisely the equations visible at that point. -/
theorem typed_result {policy : AxiomPolicy} (history : History policy t)
    (laws : ∀ df ∈ eqs, t.equations df) (yes : search t eqs q n r = .ok ()) :
    TypedDefEq true t.guard t.visible t.equations q.levels q.safety q.context
      q.left q.right q.type :=
  history.typed (sound laws yes)

theorem stable (more : n ≤ m) (done : search t eqs q n r ≠ .out) :
    search t eqs q m r = search t eqs q n r := by
  unfold search at done ⊢
  have first : ask t eqs q n ≠ .out := by
    intro out
    rw [out] at done
    exact done rfl
  rw [final more first]
  cases e : ask t eqs q n <;> rw [e] at done
  · rfl
  · simp only [Res.orElse, attempt] at done ⊢
    split at done
    · exact settled more done
    · rfl
  · contradiction

/-- Later arguments are compared in order, at the result type verified
above. The replacement does not change the remaining telescope. -/
theorem continue_spine {xs ys : List Expr} {T : Expr}
    (laws : ∀ df ∈ eqs, t.equations df) (yes : search t eqs q n r = .ok ())
    (suffix : ApplicationSpine (Derives t q.levels q.safety q.context) q.type xs ys T) :
    Derives t q.levels q.safety q.context (q.left.appN xs) (q.right.appN ys) T :=
  Derives.spine (sound laws yes) suffix

/-- A refusal at any fuel precludes a direct success at every fuel.
It does not preclude the typed judgment, as the controls exhibit. -/
theorem never_direct (refusal : ask t eqs q n = .no) (m : Nat) :
    ask t eqs q m ≠ .ok () := by
  intro yes
  rcases Nat.le_total n m with increase | decrease
  · rw [refused refusal increase] at yes
    contradiction
  · rw [final decrease (by rw [yes]; nofun), yes] at refusal
    contradiction

/-- Failure of a required comparison rules out this particular
proposal, even if a different proposal could solve the same question. -/
theorem missing_link {f x : Expr} {job : Query}
    (head : q.left = .app f x) (needed : job ∈ requests r q f x)
    (failed : ask t eqs job n = .no) (fuel : Nat) :
    attempt t eqs q fuel r ≠ .ok () := by
  intro ok
  rw [attempt, head] at ok
  exact never_direct failed fuel ((all_iff _).mp ok job needed)

theorem no_route {f x : Expr} {job : Query} (direct : ask t eqs q m = .no)
    (head : q.left = .app f x) (needed : job ∈ requests r q f x)
    (failed : ask t eqs job n = .no) (fuel : Nat) :
    search t eqs q fuel r ≠ .ok () := by
  intro success
  rcases Res.orElse_eq_ok success with prior | via
  · exact never_direct direct fuel prior
  · exact missing_link head needed failed fuel via

end Replacement
end Mettapedia.Languages.Lean.Spec.Revision.Conversion
