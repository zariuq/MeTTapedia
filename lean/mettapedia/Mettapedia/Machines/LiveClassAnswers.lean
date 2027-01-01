module

public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Committed answers with one live membership question

After resolving definitions and accounting for all observable links,
a test on a rigid input is either fixed, an effect-free question to a
live unary relation, or opaque. The first matching alternative commits.
An opaque action can fail with effects. This prevents prediction beyond
it. A later branch can only be used after disproving the earlier tests.

There is a sharp information bound for a single membership decision.
If its continuations disagree, even an adaptive program must inspect the
current bit on every invocation in the independent-coordinate model.
With the same answer either way no such probe is necessary. A stamped
snapshot or prior information about the relation changes the interface.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.LiveClassAnswers

open ReadOnlyQuery

variable {X K A : Type}

/-- A fixed test on the input, a relation to query or an unmodelled suffix. -/
inductive Arm (X K A : Type) where
  | fixed (test : X → Bool) (value : A)
  | member (key : X → K) (value : A)
  | opaqueCase

/-- An outcome may include all remaining answers and effects. -/
def source (row : K → Bool) (x : X) (unknown : List (Arm X K A) → A) :
    List (Arm X K A) → A
  | [] => unknown []
  | .opaqueCase :: tail => unknown (.opaqueCase :: tail)
  | .fixed test a :: tail => if test x then a else source row x unknown tail
  | .member key a :: tail => if row (key x) then a else source row x unknown tail

/-- The portion before an opaque suffix. A missing prediction asks for
ordinary execution from the beginning with the same input. -/
def plan (x : X) : List (Arm X K A) → Program K Bool (Option A)
  | [] => .pure none
  | .opaqueCase :: _ => .pure none
  | .fixed test a :: tail => if test x then .pure (some a) else plan x tail
  | .member key a :: tail => .read (key x) fun yes =>
      if yes then .pure (some a) else plan x tail

theorem sound (row : K → Bool) (x : X) (unknown : List (Arm X K A) → A)
    (xs : List (Arm X K A)) (a : A)
    (hit : (run row (plan x xs)).answer = some a) :
    source row x unknown xs = a := by
  induction xs with
  | nil => simp [plan, run] at hit
  | cons head tail ih =>
    cases head with
    | opaqueCase => simp [plan, run] at hit
    | fixed test value =>
      cases h : test x <;> simp [source, plan, run, h] at hit ⊢
      · exact ih hit
      · exact hit
    | member key value =>
      cases h : row (key x) <;> simp [source, plan, run, h] at hit ⊢
      · exact ih hit
      · exact hit

/-- Pure facts are used only for existence under the immediate commit.
Two matching rows still select the same single result. -/
theorem first_fact [DecidableEq X] (x : X) (facts : List X) (hit miss : A) :
    ((facts.filter (· == x)).map (fun _ => hit)).headD miss =
      if x ∈ facts then hit else miss := by
  induction facts with
  | nil => simp
  | cons y ys ih =>
    by_cases h : y = x
    · simp [h]
    · simpa [h, Ne.symm h] using ih

variable [DecidableEq K] [DecidableEq A]

def select (key : K) (hit miss : A) (row : K → Bool) : A :=
  if row key then hit else miss

def ask (key : K) (hit miss : A) : Program K Bool A :=
  if hit = miss then .pure miss
  else .read key (fun b => .pure (if b then hit else miss))

omit [DecidableEq K] in
theorem correct (key : K) (hit miss : A) (row : K → Bool) :
    (run row (ask key hit miss)).answer = select key hit miss row := by
  by_cases h : hit = miss <;> simp [ask, run, select, h]

omit [DecidableEq A] in
theorem necessary (key : K) (hit miss : A) (different : hit ≠ miss) (q : Program K Bool A)
    (right : ∀ row, (run row q).answer = select key hit miss row) (row : K → Bool) :
    key ∈ (run row q).reads.map Prod.fst := by
  apply must_read_changed _ q right row key (!(row key))
  cases h : row key <;> simp [select, h, different, Ne.symm different]

theorem minimum (key : K) (hit miss : A) (q : Program K Bool A)
    (right : ∀ row, (run row q).answer = select key hit miss row) (row : K → Bool) :
    (run row (ask key hit miss)).reads.length ≤ (run row q).reads.length := by
  by_cases h : hit = miss
  · simp [ask, h, run]
  have present := necessary key hit miss h q right row
  cases eq : (run row q).reads with
  | nil => simp [eq] at present
  | cons => simp [ask, h, run]

theorem update_matters :
    (run (fun _ : Bool => false) (ask true 3 8)).answer = 8 ∧
    (run (fun _ : Bool => true) (ask true 3 8)).answer = 3 := by decide

theorem earlier_wins :
    (run (fun _ : Bool => true)
      (plan true [.fixed id 4, .member id 7])).answer = some 4 := by decide

theorem no_shortcut :
    (run (fun _ : Bool => true)
      (plan true [.opaqueCase, .member id 7])).answer = none := by decide

end Mettapedia.Machines.LiveClassAnswers
