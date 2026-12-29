module

public import Mettapedia.Validation.Lean.PeTTa.End
public import Mettapedia.Languages.MeTTa.PeTTa.Serial.ArgumentTrace

/-!
# The record loop of the decoded-file driver

A record is supplied by the file. The kernel either stores it or poses
a question. Only a settled question increments the declaration count.
Induction on the remaining file recovers every message used by the driver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

def record (r : Atom) := form "Record" [r]
def stored : Atom := .symbol "Stored"

namespace RecordSyntax

def readLine := form "kernel:hear"
  [record (form "check:as-record" [form "check:decoded" [.var "line"]])]
def skip := form "check:lines" [.var "policy", .var "more", .var "n", .var "source"]
def increment := form "+" [.var "n", number 1]
def progress := form "check:lines" [.var "policy", .var "more", increment, .var "rest"]
def solveGoal := form "check:proof" [.var "policy", .var "goal", .var "source"]
def failed := form "Unproved" [.var "n", form "check:kind" [.var "goal"],
  form "check:name" [.var "goal"]]
def reject := form "Refused" [.var "n", .var "line"]
def decline := form "Declined" [.var "n", form "AxiomPolicy" [form "check:spelled" [.var "c"]]]
def conflict (unknown : Atom) :=
  casesOn (form "collapse" [form "kernel:conflict" [.var "goal"]])
    [(singletonPattern (Effects.boolean true), reject), (unknown, failed)]
def discharge (failure unknown : Atom) :=
  casesOn (form "collapse" [solveGoal])
    [(singletonPattern (form "Proved" [.var "rest"]), progress),
     (singletonPattern (.symbol "Refuted"), reject),
     (singletonPattern WitnessSyntax.barred, decline),
     (failure, conflict unknown)]
def alternatives (failedProof unknown failedRead : Atom) : Cases := [
  (singletonPattern stored, skip), (singletonPattern (.var "goal"), discharge failedProof unknown),
  (failedRead, reject)]
def process (failedProof unknown failedRead : Atom) :=
  casesOn (form "collapse" [readLine]) (alternatives failedProof unknown failedRead)
def lines (failedProof unknown failedRead : Atom) := casesOn (.var "lines") [
  (.expression [], form "check:end" [.var "n"]),
  (form "cons" [.var "line", .var "more"], process failedProof unknown failedRead)]
def inputs := [Atom.var "policy", .var "lines", .var "n", .var "source"]

def env (policy : Atom) (rs ws : List Atom) (n : Nat) : Subst :=
  [("source", supplied ws), ("n", number n), ("lines", .expression rs), ("policy",policy)]
def reading (policy r : Atom) (rs ws : List Atom) (n : Nat) : Subst :=
  ("more", .expression rs) :: ("line", r) :: env policy (r :: rs) ws n
def proving (policy goal r : Atom) (rs ws : List Atom) (n : Nat) : Subst :=
  ("goal", goal) :: reading policy r rs ws n

end RecordSyntax

open RecordSyntax

structure RecordCode (p : Program) : Prop where
  witness : WitnessCode p
  finish : EndCode p
  loop : ∃ f u g, Definition p "check:lines" inputs (lines f u g)
  decode : Definition p "check:decoded" [.var "record"] (.var "record")
  prepare : Definition p "check:as-record" [.var "record"] (.var "record")
  recordData : Serial.callable p "Record" = false
  declinedData : Serial.callable p "Declined" = false
  unprovedData : Serial.callable p "Unproved" = false

variable {p : Program} {s t : State} {r a g ans policy : Atom} {n : Nat} {b : Subst}
  {rs ws : List Atom}

/-- Each step of the relation carries the kernel's own answer. Only
declaration groups require witnesses. -/
inductive Reads (p : Program) (policy : Atom) : State → List Atom → List Atom → Nat → State → Prop
  | endFile (s : State) : Reads p policy s [] [] 0 s
  | store {s u t : State} {r : Atom} {rs ws : List Atom} {n : Nat} :
      Invokes p s "kernel:hear" [record r] u [stored] →
      Reads p policy u rs ws n t → Reads p policy s (r :: rs) ws n t
  | declare {s u v t : State} {r goal : Atom} {rs used ws : List Atom} {n : Nat} :
      Invokes p s "kernel:hear" [record r] u [goal] → goal ≠ stored →
      Settles p policy u goal used v → Reads p policy v rs ws n t →
      Reads p policy s (r :: rs) (used ++ ws) (n+1) t

theorem Reads.witnesses (h : Reads p policy s rs ws n t) : ∀ a ∈ ws, (route a).isSome := by
  induction h with
  | endFile => simp
  | store _ _ ih => exact ih
  | declare _ _ settled _ ih =>
    intro a ha
    exact (List.mem_append.mp ha).elim (settled.only_witnesses a) (ih a)

theorem Reads.bound (h : Reads p policy s rs ws n t) : n ≤ rs.length := by
  induction h with
  | endFile => rfl
  | store _ _ ih => exact Nat.le_succ_of_le ih
  | declare _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem RecordCode.function (code : RecordCode p) : FunctionAt p "check:lines" 4 := by
  obtain ⟨_, _, _, source⟩ := code.loop
  exact source.dispatch

theorem identity_call {head : String}
    (eq : Definition p head [.var "record"] (.var "record"))
    (called : Invokes p s head [r] t [a]) : t = s ∧ a = r :=
  Gives.lookup (eq.unary_var called) rfl

theorem RecordCode.read (code : RecordCode p) (run : Gives p s (reading policy r rs ws n) readLine t a) :
    Invokes p s "kernel:hear" [record r] t [a] := by
  obtain ⟨u, message, built, heard⟩ := code.witness.hear.unary_inv rfl run
  obtain ⟨x, arg, eq⟩ := Gives.unary rfl code.recordData built
  obtain ⟨v, y, early, later⟩ := code.prepare.dispatch.unary_inv rfl arg
  have decoded := Gives.argument early code.decode.dispatch rfl (v := r) rfl
  obtain ⟨same, actual⟩ := identity_call code.decode decoded
  subst v y
  obtain ⟨same, actual⟩ := identity_call code.prepare later
  subst u x message
  exact heard

theorem increment_value (found : b.lookup "n" = some (number n))
    (run : Gives p s b increment t a) : t = s ∧ a = number (n+1) := by
  obtain ⟨u, left, v, right, arg, one, sum⟩ := Gives.binary_builtin run rfl rfl rfl rfl rfl
  obtain ⟨same, eq⟩ := arg.lookup found
  subst u left
  obtain ⟨same, eq⟩ := one.grounded
  subst v right
  change Except.ok (ε := Effects.Fault) (s, [number (n+1)]) = .ok (t, [a]) at sum
  cases sum
  exact ⟨rfl, rfl⟩

theorem RecordCode.arguments {x y z : Atom} (code : RecordCode p)
    (run : Gives p s b (form "check:lines" [.var "policy",x,y,z]) t a)
    (found : b.lookup "policy" = some policy) :
    ∃ u v w i j k, Gives p s b x u i ∧ Gives p u b y v j ∧ Gives p v b z w k ∧
      Invokes p w "check:lines" [policy,i,j,k] t [a] := by
  obtain ⟨w,vs,args,call⟩ := code.function.operands rfl rfl run
  obtain ⟨_,_,_,rfl,first,rest⟩ := args.first
  obtain ⟨rfl,rfl⟩ := first.lookup found
  obtain ⟨_,_,_,rfl,left,tail⟩ := rest.first
  obtain ⟨_,_,_,rfl,middle,last⟩ := tail.first
  obtain ⟨_,_,_,rfl,right,empty⟩ := last.first
  cases empty
  exact ⟨_,_,_,_,_,_,left,middle,right,call⟩

private theorem skipped (code : RecordCode p)
    (run : Gives p s (reading policy r rs ws n) skip t ans) :
    Invokes p s "check:lines" [policy,.expression rs, number n, supplied ws] t [ans] := by
  obtain ⟨u, v, w, first, second, third, r1, r2, r3, call⟩ := code.arguments (policy := policy) run rfl
  obtain ⟨rfl, rfl⟩ := r1.lookup (v := .expression rs) rfl
  obtain ⟨rfl, rfl⟩ := r2.lookup (v := number n) rfl
  obtain ⟨rfl, rfl⟩ := r3.lookup (v := supplied ws) rfl
  exact call

private theorem counted {rest : List Atom} (code : RecordCode p)
    (run : Gives p s (("rest", supplied rest) :: proving policy g r rs ws n) progress t ans) :
    Invokes p s "check:lines" [policy,.expression rs, number (n+1), supplied rest] t [ans] := by
  obtain ⟨u, v, w, first, second, third, r1, r2, r3, call⟩ := code.arguments (policy := policy) run rfl
  obtain ⟨rfl, rfl⟩ := r1.lookup (v := .expression rs) rfl
  obtain ⟨rfl, rfl⟩ := increment_value (n := n) rfl r2
  obtain ⟨rfl, rfl⟩ := r3.lookup (v := supplied rest) rfl
  exact call

private theorem discharged {f unknown : Atom} (code : RecordCode p)
    (success : ReportsSuccess ans)
    (run : Gives p s (proving policy g r rs ws n) (discharge f unknown) t ans) :
    ∃ u used rest, ws = used ++ rest ∧ Settles p policy s g used u ∧
      Invokes p u "check:lines" [policy,.expression rs, number (n+1), supplied rest] t [ans] := by
  obtain ⟨u, values, bound, action, tried, selected, response⟩ := Gives.collectCases run
  rcases Serial.select_cons selected with ⟨one, rfl⟩ | ⟨_, fail⟩
  · obtain ⟨item, rfl, pattern⟩ := Serial.singleton_match one
    obtain ⟨left, rfl, capture⟩ := Serial.capture_form (by decide) pattern
    have proposed := three_arguments code.witness.function rfl tried
      (x := policy) (y := g) (z := supplied ws) rfl rfl rfl
    obtain ⟨used, rest, cut, provedEq, done⟩ := code.witness.settles proposed
    subst left
    have envEq := Serial.fresh_value (by rfl) capture
    subst bound
    exact ⟨u, used, rest, cut, done, counted code response⟩
  · rcases Serial.select_cons fail with ⟨_,rfl⟩ | ⟨_,more⟩
    · exact (success.other (by decide) rfl code.finish.refusedData response).elim
    rcases Serial.select_cons more with ⟨_,rfl⟩ | ⟨_,last⟩
    · exact (success.other (by decide) rfl code.declinedData response).elim
    obtain ⟨_,rfl⟩ := Serial.select_single last
    obtain ⟨_,_,_,_,_,chosen,diagnostic⟩ := Gives.collectCases response
    rcases Serial.select_cons chosen with ⟨_,rfl⟩ | ⟨_,openGoal⟩
    · exact (success.other (by decide) rfl code.finish.refusedData diagnostic).elim
    obtain ⟨_,rfl⟩ := Serial.select_single openGoal
    exact (success.other (by decide) rfl code.unprovedData diagnostic).elim

private theorem enter {f u k : Atom} (source : Definition p "check:lines" inputs (lines f u k))
    (run : Invokes p s "check:lines" [policy,.expression rs, number n, supplied ws] t [ans]) :
    Gives p s (env policy rs ws n) (lines f u k) t ans := by
  refine source.invoked ?_ run
  simp only [inputs,matchValue.matchValues,Serial.match_fresh (b := []) (name := "policy") rfl,
    bind,Option.bind,Serial.match_fresh (b := [("policy",policy)]) (name := "lines") rfl,
    Serial.match_fresh (b := [("lines",.expression rs),("policy",policy)]) (name := "n") rfl,
    Serial.match_fresh (b := [("n",number n),("lines",.expression rs),("policy",policy)])
      (name := "source") rfl,env]

/-- A provisional success at the record loop identifies a complete read of
the remaining suffix, an exact split of the witnesses, and a final answer
from the kernel. -/
theorem RecordCode.complete (code : RecordCode p) (success : ReportsSuccess ans)
    (run : Invokes p s "check:lines" [policy,.expression rs, number n, supplied ws] t [ans]) :
    ∃ used rest declared final, ws = used ++ rest ∧ Reads p policy s rs used declared final ∧
      Finished p final (n + declared) t ans := by
  induction rs generalizing n s ws with
  | nil =>
    obtain ⟨f, unknown, g, source⟩ := code.loop
    have body := enter source run
    obtain ⟨u, value, bound, action, arg, chosen, closing⟩ := Gives.casesOn body
    obtain ⟨same, eq⟩ := arg.lookup (v := .expression []) rfl
    subst u value
    have selected : SpaceSemantics.selectCase (env policy [] ws n) (.expression [])
        [(.expression [], form "check:end" [.var "n"]),
         (form "cons" [.var "line", .var "more"], process f unknown g)] =
        some (env policy [] ws n, form "check:end" [.var "n"]) := by with_unfolding_all rfl
    cases Option.some.inj (chosen.symm.trans selected)
    have last := Gives.argument closing code.finish.function rfl (v := number n) rfl
    exact ⟨[], ws, 0, s, rfl, .endFile _, code.finish.finish success last⟩
  | cons r rs ih =>
    obtain ⟨f, unknown, g, source⟩ := code.loop
    have body := enter source run
    obtain ⟨u, value, bound, action, arg, chosen, step⟩ := Gives.casesOn body
    obtain ⟨same, eq⟩ := arg.lookup (v := .expression (r :: rs)) rfl
    subst u value
    have selected : SpaceSemantics.selectCase (env policy (r :: rs) ws n) (.expression (r :: rs))
        [(.expression [], form "check:end" [.var "n"]),
         (form "cons" [.var "line", .var "more"], process f unknown g)] =
        some (reading policy r rs ws n, process f unknown g) := by with_unfolding_all rfl
    cases Option.some.inj (chosen.symm.trans selected)
    obtain ⟨mid, reply, after, branch, read, picked, progress⟩ := Gives.collectCases step
    unfold alternatives at picked
    rcases Serial.select_cons picked with ⟨first, rfl⟩ | ⟨another, tail⟩
    · obtain ⟨a, rfl, matched⟩ := Serial.singleton_match first
      obtain ⟨rfl, rfl⟩ := Serial.match_symbol matched
      obtain ⟨used, rest, k, final, cut, acceptedRest, finish⟩ := ih (skipped code progress)
      exact ⟨used, rest, k, final, cut, .store (code.read read) acceptedRest, finish⟩
    · rcases Serial.select_cons tail with ⟨second, rfl⟩ | ⟨_, fail⟩
      · obtain ⟨goal, rfl, assigned⟩ := Serial.singleton_match second
        have pending : goal ≠ stored := by
          intro same
          subst goal
          have ok : matchValue (reading policy r rs ws n) (singletonPattern stored) (.expression [stored]) =
              some (reading policy r rs ws n) := by with_unfolding_all rfl
          cases another.symm.trans ok
        have environment := Serial.fresh_value (by rfl) assigned
        subst after
        obtain ⟨next, used, rest, cut, answered, more⟩ := discharged code success progress
        obtain ⟨spent, left, k, final, cutRest, acceptedRest, finish⟩ := ih more
        refine ⟨used ++ spent, left, k+1, final, ?_, .declare (code.read read) pending
          answered acceptedRest, ?_⟩
        · rw [cut, cutRest, List.append_assoc]
        · rwa [show n + (k+1) = n+1 + k by omega]
      · obtain ⟨_, rfl⟩ := Serial.select_single fail
        exact (success.other (by decide) rfl code.finish.refusedData progress).elim

end Mettapedia.Validation.Lean.PeTTa
