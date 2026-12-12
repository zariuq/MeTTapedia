module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturnRenaming
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay

/-!
# Closure of a table with scoped fresh premises

The finite body keeps the fresh subcall separate from its continuation.
It records one qualified opening. The table view can decode a closed key
back into the request's scope. A scan must account for every demand it
reaches, including the demands of a representative with no answer.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.FreshCallClosure

open CallReturn
open CallTableReplay (Scan Snapshot)

variable {Request Value Test RuleId : Type}

structure View (Request Value : Type) where
  contains : Request → Bool
  read : Request → List Value

def View.ofSnapshot {Key Stored : Type} [DecidableEq Key] (snapshot : Snapshot Key Stored)
    (key : Request → Key) (decode : Request → Stored → Option Value) : View Request Value where
  contains q := snapshot.requests.contains (key q)
  read q := (snapshot.read (key q)).filterMap (decode q)

/-- Outside the retained demand set the interpretation makes no negative
    claim. Checking demand closure discharges that freedom at each read. -/
def View.answer (view : View Request Value) (request : Request) (value : Value) : Prop :=
  view.contains request = true → value ∈ view.read request

inductive FiniteBody (Request Value Test : Type) where
  | refuse
  | yield (value : Value)
  | check (test : Test) (rest : FiniteBody Request Value Test)
  | invoke (request : Request) (resume : Value → FiniteBody Request Value Test)
  | fresh (name : Nat) (opened rest : FiniteBody Request Value Test)

def FiniteBody.scan (view : View Request Value) (test : Test → Bool) :
    FiniteBody Request Value Test → Scan Request Value
  | .refuse => ⟨[], []⟩
  | .yield value => ⟨[], [value]⟩
  | .check guard rest => if test guard then scan view test rest else ⟨[], []⟩
  | .invoke q resume =>
      let next := (view.read q).map fun reply => scan view test (resume reply)
      ⟨q :: next.flatMap Scan.requests, next.flatMap Scan.replies⟩
  | .fresh _ opened rest =>
      let child := scan view test opened
      if child.replies.isEmpty then ⟨child.requests, []⟩
      else
        let next := scan view test rest
        ⟨child.requests ++ next.requests, next.replies⟩

inductive Qualified (view : View Request Value) (tests : Test → Prop) (test : Test → Bool) :
    Body Request Value Test → FiniteBody Request Value Test → Prop where
  | refuse : Qualified view tests test .refuse .refuse
  | yield (value : Value) : Qualified view tests test (.yield value) (.yield value)
  | check {g source built} (later : tests g → Qualified view tests test source built) :
      Qualified view tests test (.check g source) (.check g built)
  | invoke {q resume built} (later : ∀ v ∈ view.read q, Qualified view tests test (resume v) (built v)) :
      Qualified view tests test (.invoke q resume) (.invoke q built)
  | fresh {branch rest name opened later}
      (representative : FreshRepresentative tests view.answer branch name)
      (child : Qualified view tests test (branch name) opened)
      (afterOpening : (opened.scan view test).replies ≠ [] → Qualified view tests test rest later) :
      Qualified view tests test (.fresh branch rest) (.fresh name opened later)

private theorem replies_of_holds {view : View Request Value} {tests : Test → Prop} {test : Test → Bool}
    (exactTest : ∀ g, test g = true ↔ tests g) {source : Body Request Value Test}
    {built : FiniteBody Request Value Test} (qualified : Qualified view tests test source built) {value : Value}
    (reached : ∀ q ∈ (built.scan view test).requests, view.contains q = true)
    (holds : source.holdsIn tests view.answer value) : value ∈ (built.scan view test).replies := by
  induction qualified generalizing value with
  | refuse => exact False.elim holds
  | yield output => simpa [FiniteBody.scan, Body.holdsIn, eq_comm] using holds
  | check later ih =>
      obtain ⟨passed, holds⟩ := holds
      have guard := (exactTest _).mpr passed
      simpa only [FiniteBody.scan, guard, ite_true] using
        ih passed (by simpa only [FiniteBody.scan, guard, ite_true] using reached) holds
  | @invoke q resume built later ih =>
      obtain ⟨reply, known, continued⟩ := holds
      have asked : view.contains q = true := reached q (by simp [FiniteBody.scan])
      have present := known asked
      have covered : ∀ sub ∈ ((built reply).scan view test).requests, view.contains sub = true := by
        intro sub called
        apply reached sub
        simp only [FiniteBody.scan, List.mem_cons, List.mem_flatMap, List.mem_map]
        exact .inr ⟨_, ⟨reply, present, rfl⟩, called⟩
      simp only [FiniteBody.scan, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨reply, present, rfl⟩, ih reply present covered continued⟩
  | @fresh branch rest name opened later representative child afterOpening ihChild ihRest =>
      obtain ⟨opening, tail⟩ := holds
      have covered : ∀ sub ∈ (opened.scan view test).requests, view.contains sub = true := by
        intro sub called
        apply reached sub
        simp only [FiniteBody.scan]
        split
        · exact called
        · exact List.mem_append_left _ called
      obtain ⟨reply, run⟩ := representative.cofinite_iff.mp opening
      have found := ihChild covered run
      have existsReply : (opened.scan view test).replies ≠ [] := fun empty => by simp [empty] at found
      have nonempty : (opened.scan view test).replies.isEmpty = false := by
        cases replies : (opened.scan view test).replies with
        | nil => exact False.elim (existsReply replies)
        | cons => rfl
      have coveredTail : ∀ sub ∈ (later.scan view test).requests, view.contains sub = true := by
        intro sub called
        apply reached sub
        simp only [FiniteBody.scan, nonempty, Bool.false_eq_true, ite_false]
        exact List.mem_append_right _ called
      simpa only [FiniteBody.scan, nonempty, Bool.false_eq_true, ite_false] using
        ihRest existsReply coveredTail tail

def FiniteBody.closedAt [DecidableEq Value] (view : View Request Value) (test : Test → Bool)
    (q : Request) (built : FiniteBody Request Value Test) : Bool :=
  let observed := built.scan view test
  observed.requests.all view.contains && observed.replies.all ((view.read q).contains ·)

/-- Every source clause of a retained request has a qualified scan.
    Its demands and replies must stay within the delivered table. -/
def Closed [DecidableEq Value] (program : Program Request Value Test RuleId)
    (view : View Request Value) (test : Test → Bool) : Prop :=
  ∀ q id source, view.contains q = true → program.entry q id source →
    ∃ built, Qualified view program.holds test source built ∧ built.closedAt view test q = true

theorem complete [DecidableEq Value] {program : Program Request Value Test RuleId}
    {view : View Request Value} {test : Test → Bool} (exactTest : ∀ g, test g = true ↔ program.holds g)
    (closed : Closed program view test) {q : Request} {value : Value} {trace}
    (evaluated : Evaluation program (.call q) value trace) (reached : view.contains q = true) :
    value ∈ view.read q := by
  apply (Evaluation.sound program (answers := view.answer) ?_ evaluated) reached
  intro q id source reply entry holds present
  obtain ⟨built, qualified, validated⟩ := closed q id source present entry
  simp only [FiniteBody.closedAt, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at validated
  exact validated.2 reply (replies_of_holds exactTest qualified validated.1 holds)

theorem exact_at [DecidableEq Value] {program : Program Request Value Test RuleId}
    {view : View Request Value} {test : Test → Bool} (exactTest : ∀ g, test g = true ↔ program.holds g)
    (closed : Closed program view test) {q : Request} (reached : view.contains q = true)
    (supported : ∀ v ∈ view.read q, ∃ trace, Evaluation program (.call q) v trace) (value : Value) :
    value ∈ view.read q ↔ ∃ trace, Evaluation program (.call q) value trace :=
  ⟨supported value, fun ⟨_, run⟩ => complete exactTest closed run reached⟩

/-- A supported, closed table of qualified fresh representatives computes
the least-model answers in the receiving scope. -/
theorem exact_at_leastModel [DecidableEq Value] {program : Program Request Value Test RuleId}
    {view : View Request Value} {test : Test → Bool} (exactTest : ∀ g, test g = true ↔ program.holds g)
    (closed : Closed program view test) {q : Request} (reached : view.contains q = true)
    (supported : ∀ v ∈ view.read q, ∃ trace, Evaluation program (.call q) v trace) (value : Value) :
    value ∈ view.read q ↔ program.leastModel q value :=
  (exact_at exactTest closed reached supported value).trans (program.leastModel_iff_derivable q value).symm

#print axioms exact_at

end Mettapedia.GSLT.Compilation.Hosting.Premises.FreshCallClosure
