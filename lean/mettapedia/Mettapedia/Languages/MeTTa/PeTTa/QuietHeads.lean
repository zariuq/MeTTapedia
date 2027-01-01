module

public import Mettapedia.GSLT.Compilation.AnswerSearch.Arity
public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietBranches

/-!
# Static function visibility at a PeTTa delimiter

This is a view of the head only. It retains exactly the information used
by the written `ends`, `missing`, and `direct` rules. Dynamic choices do
not reveal their selected branch. A lexical hole holds an evaluated
value. It differs from source syntax that quotes a function name.

A width is an available arity, so multiple widths may be possible.
The `exactly` guard gives priority to an exact call before looking for a
positive residual. A comparison with unguarded subtraction shows why
this matters when the same head has several arities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.QuietCalls

open Mettapedia.GSLT.Compilation.AnswerSearch
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.ConstraintTypes (Trace)

variable {W A B F E : Type}

/-- A hole filled by a binder is opaque at the static visibility test. -/
structure Held where
  argument : Atom

inductive Tail where
  | bind | letStar | progn | prog1 | once | quoteWord | matchLocal | matchSpace
  deriving DecidableEq, Repr

/-- Only head-relevant structure. A conditional remains computed even
when its two branches would name the same word. -/
inductive Head (W : Type) where
  | word (name : W)
  | lambda (width : Nat)
  | app (head : Head W) (arguments : List Atom)
  | endAt (form : Tail) (result : Head W)
  | held (value : Held)
  | computed

inductive Bindings (W : Type) where
  | done (head : Head W)
  | next (value : Atom) (rest : Held → Bindings W)

inductive Scoped (W : Type) where
  | now (head : Head W)
  | withValue (body : Held → Scoped W)
  | guard (x y : Atom) (rest : Scoped W)

def Bindings.finalHead : Bindings W → Head W
  | .done h => h
  | .next x rest => (rest ⟨x⟩).finalHead

def Scoped.finalHead : Scoped W → Head W
  | .now h => h
  | .withValue body => (body ⟨.expression []⟩).finalHead
  | .guard _ _ rest => rest.finalHead

def Head.letOne (rhs : Atom) (body : Held → Head W) : Head W := .endAt .bind (body ⟨rhs⟩)
def Head.letMany (bs : Bindings W) : Head W := .endAt .letStar bs.finalHead
def Head.matched (body : Scoped W) : Head W := .endAt .matchLocal body.finalHead
def Head.inSpace (body : Scoped W) : Head W := .endAt .matchSpace body.finalHead
def Head.quote (name : W) : Head W := .endAt .quoteWord (.word name)
def Head.once (h : Head W) : Head W := .endAt .once h

def Head.last : List (Head W) → Head W
  | [] => .computed
  | [h] => .endAt .progn h
  | _ :: b :: more => last (b :: more)

def Head.initial : List (Head W) → Head W
  | [] => .computed
  | h :: _ => .endAt .prog1 h

inductive Left : Nat → List Atom → Nat → Prop where
  | all (n) : Left n [] n
  | more {n m ts} (a : Atom) (rest : Left n ts m) : Left (n+1) (a :: ts) m

theorem left_iff (n m : Nat) (args : List Atom) : Left n args m ↔ n = args.length + m := by
  constructor
  · intro h
    induction h with
    | all => simp
    | more _ _ ih => rw [List.length_cons]; omega
  · intro eq
    induction args generalizing n with
    | nil =>
      simp at eq
      subst n
      exact .all _
    | cons a xs ih =>
      rw [List.length_cons] at eq
      obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨xs.length + m, by omega⟩
      exact .more a (ih k (by omega))

inductive Ends : Head W → Head W → Prop where
  | terminal (form : Tail) (h : Head W) : Ends (.endAt form h) h

/-- Negation is local to the already derived head. The inductive evidence
retains all its possible widths, so an exact hit cannot be hidden by
selecting one convenient witness of a larger arity. -/
inductive Available (arity : W → List Nat) : Head W → (Nat → Prop) → Prop where
  | word (name) : Available arity (.word name) (fun n => n ∈ arity name)
  | lambda (n) : Available arity (.lambda n) (fun m => m = n)
  | partialCall {h widths} (args : List Atom) (previous : Available arity h widths) :
      Available arity (.app h args) (fun m =>
        (¬ ∃ n, widths n ∧ Left n args 0) ∧ 0 < m ∧ ∃ n, widths n ∧ Left n args m)
  | atEnd {t h widths} (last : Ends t h) (next : Available arity h widths) :
      Available arity t widths
  | computed : Available arity .computed (fun _ => False)
  | held (x) : Available arity (.held x) (fun _ => False)

def Missing (arity : W → List Nat) (h : Head W) (n : Nat) : Prop :=
  ∃ widths, Available arity h widths ∧ widths n

def Exactly (arity : W → List Nat) (h : Head W) (args : List Atom) : Prop :=
  ∃ n, Missing arity h n ∧ Left n args 0

inductive Direct (arity : W → List Nat) : Head W → Prop where
  | word (name : W) : Direct arity (.word name)
  | function {h n} (known : Missing arity h n) : Direct arity h

def residual (widths : List Nat) (args : List Atom) : List Nat :=
  (widths.filter (fun n => args.length < n)).map (· - args.length)

theorem residual_iff (ws : List Nat) (args : List Atom) (m : Nat) :
    m ∈ residual ws args ↔ 0 < m ∧ ∃ n ∈ ws, Left n args m := by
  simp only [residual, List.mem_map, List.mem_filter, decide_eq_true_eq, left_iff]
  constructor
  · rintro ⟨n, ⟨mem, lt⟩, rfl⟩
    exact ⟨by omega, n, mem, by omega⟩
  · rintro ⟨lt, n, mem, eq⟩
    exact ⟨n, ⟨mem, by omega⟩, by omega⟩

inductive Priority where
  | allResiduals
  | exactFirst
  deriving DecidableEq, Repr

def partialWidths (policy : Priority) (ws : List Nat) (args : List Atom) : List Nat :=
  if policy = .exactFirst ∧ args.length ∈ ws then [] else residual ws args

def widths (policy : Priority) (arity : W → List Nat) : Head W → List Nat
  | .word name => arity name
  | .lambda n => [n]
  | .app h args => partialWidths policy (widths policy arity h) args
  | .endAt _ h => widths policy arity h
  | .computed | .held _ => []

def showsWord (policy : Priority) (arity : W → List Nat) (h : Head W) : Bool :=
  match h with
  | .word _ => true
  | _ => !(widths policy arity h).isEmpty

variable {arity : W → List Nat} {h : Head W} {n : Nat}

theorem availability (arity : W → List Nat) (h : Head W) :
    ∃ p, Available arity h p := by
  induction h with
  | word name => exact ⟨_, .word name⟩
  | lambda n => exact ⟨_, .lambda n⟩
  | app _ ts ih =>
    obtain ⟨_, evidence⟩ := ih
    exact ⟨_, .partialCall ts evidence⟩
  | endAt form t ih =>
    obtain ⟨_, evidence⟩ := ih
    exact ⟨_, .atEnd (.terminal form t) evidence⟩
  | held x => exact ⟨_, .held x⟩
  | computed => exact ⟨_, .computed⟩

theorem Available.exact {p : Nat → Prop} (evidence : Available arity h p) :
    ∀ n, p n ↔ n ∈ widths .exactFirst arity h := by
  induction evidence with
  | word name => exact fun _ => Iff.rfl
  | lambda m => simp [widths]
  | partialCall args _ ih =>
    intro m
    simp only [ih, widths, partialWidths, true_and, left_iff, Nat.add_zero, exists_eq_right]
    split
    · rename_i hit
      simp [hit]
    · rename_i miss
      simp [miss, residual_iff, left_iff]
  | atEnd last _ ih => cases last; exact ih
  | computed | held => simp [widths]

theorem missing_iff (arity : W → List Nat) (h : Head W) (n : Nat) :
    Missing arity h n ↔ n ∈ widths .exactFirst arity h := by
  constructor
  · rintro ⟨p, evidence, found⟩
    exact (evidence.exact n).mp found
  · intro found
    obtain ⟨p, evidence⟩ := availability arity h
    exact ⟨p, evidence, (evidence.exact n).mpr found⟩

theorem exactly_iff (arity : W → List Nat) (h : Head W) (args : List Atom) :
    Exactly arity h args ↔ args.length ∈ widths .exactFirst arity h := by
  simp [Exactly, left_iff, missing_iff]

theorem missing_partial (arity : W → List Nat) (h : Head W) (args : List Atom) (m : Nat) :
    Missing arity (.app h args) m ↔
      ¬ Exactly arity h args ∧ 0 < m ∧ ∃ n, Missing arity h n ∧ Left n args m := by
  simp only [missing_iff, widths, exactly_iff, partialWidths, true_and]
  split <;> simp_all [residual_iff]

theorem direct_iff (arity : W → List Nat) (h : Head W) :
    Direct arity h ↔ showsWord .exactFirst arity h = true := by
  constructor
  · intro found
    cases found with
    | word => rfl
    | function known =>
      have present := (missing_iff ..).mp known
      have ne : widths .exactFirst arity h ≠ [] :=
        List.ne_nil_of_mem present
      cases h <;> simp [showsWord, *]
  · intro seen
    have fromWidth (ne : widths .exactFirst arity h ≠ []) : Direct arity h := by
      obtain ⟨n, known⟩ := List.exists_mem_of_ne_nil _ ne
      exact .function ((missing_iff ..).mpr known)
    cases h with
    | word => exact .word _
    | lambda | app | endAt | held | computed => apply fromWidth; simpa [showsWord] using seen

theorem quiet_iff (arity : W → List Nat) (h : Head W) :
    ¬ Direct arity h ↔ showsWord .exactFirst arity h = false := by
  rw [direct_iff]
  simp

/-- Exact-call priority retains a possible partial function exactly when
the application scheduler returns its unique waiting action. -/
theorem partial_iff_wait (ws : List Nat) (ts : List Atom) :
    partialWidths .exactFirst ws ts ≠ [] ↔ Arity.dispatch ws ts = [.wait] := by
  rw [Arity.wait_iff]
  have larger : residual ws ts ≠ [] ↔ ∃ n ∈ ws, ts.length < n := by
    constructor
    · intro nonempty
      obtain ⟨m, found⟩ := List.exists_mem_of_ne_nil _ nonempty
      obtain ⟨positive, n, known, rest⟩ := (residual_iff ..).mp found
      rw [left_iff] at rest
      exact ⟨n, known, by omega⟩
    · rintro ⟨n, known, lt⟩
      apply List.ne_nil_of_mem (a := n - ts.length)
      exact (residual_iff ..).mpr ⟨by omega, n, known, (left_iff ..).mpr (by omega)⟩
  by_cases exact : ts.length ∈ ws <;> simp [partialWidths, exact, larger]

/-- Every static derivation agrees on the whole set of possible widths.
This determines the truth value of the exactness guard. -/
theorem Available.unique {p q : Nat → Prop} (x : Available arity h p) (y : Available arity h q) :
    p = q := by
  funext n
  exact propext ((x.exact n).trans (y.exact n).symm)

theorem direct_partial_iff (arity : W → List Nat) (h : Head W) (ts : List Atom) :
    Direct arity (.app h ts) ↔ Arity.dispatch (widths .exactFirst arity h) ts = [.wait] := by
  rw [direct_iff, ← partial_iff_wait]
  simp [showsWord, widths]

theorem exact_result_hidden {args : List Atom} (hit : Exactly arity h args) :
    ¬ Direct arity (.app h args) := by
  rw [direct_partial_iff, Arity.wait_iff]
  exact fun waits => waits.1 ((exactly_iff ..).mp hit)

namespace Controls

def table : String → List Nat
  | "g" => [1]
  | "pair" => [2]
  | "both" => [1,2]
  | _ => []

theorem literal_or_variable :
    Direct table (.letOne (.symbol "value") (fun _ => .word "g")) ∧
    ¬ Direct table (.letOne (.symbol "g") Head.held) ∧
    Direct table (.once (.quote "g")) ∧
    ¬ Direct table (.once .computed) := by
  simp only [direct_iff]
  decide

theorem nested_heads :
    Direct table (.letMany (.next (.symbol "x") (fun _ => .done (.word "pair")))) ∧
    ¬ Direct table (.letMany (.next (.symbol "g") (fun x => .done (.held x)))) ∧
    Direct table (.inSpace (.withValue (fun _ => .now (.lambda 2)))) ∧
    ¬ Direct table (.matched (.withValue (fun x => .now (.held x)))) ∧
    Direct table (.last [.computed, .word "pair"]) ∧
    ¬ Direct table (.initial [.computed, .word "pair"]) := by
  simp only [direct_iff]
  decide

theorem overloaded (x : Atom) :
    let h := Head.app (.word "both") [x]
    showsWord .allResiduals table h = true ∧ ¬ Direct table h ∧
      Arity.dispatch (table "both") [x] = [.invoke] := by
  simp only [quiet_iff]
  exact ⟨rfl, rfl, rfl⟩

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.QuietCalls
