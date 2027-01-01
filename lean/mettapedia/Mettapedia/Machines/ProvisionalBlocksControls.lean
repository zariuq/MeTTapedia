module

public import Mettapedia.Machines.ProvisionalBlocks

/-!
# Provisional blocks with dependencies and a nonterminating suffix

A pending declaration advertises its value before authorization. A
later question can use it in the provisional table. No result or cost
after the first bad declaration appears in the published prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProvisionalBlocks.Controls

open SpeculativePublication

inductive Command where
  | define (key value : Nat) (allowed : Bool)
  | ask (key : Nat)
  | loop

inductive State where
  | input (q : Command)
  | read (value : Nat)
  | found (value : Nat)
  | missing (key : Nat)

inductive Problem where
  | unknown (key : Nat)
  | denied (key : Nat)
  | unfinished
  deriving DecidableEq, Repr

def machine : Protocol Nat (Option Nat) Command State Nat Problem Nat Nat where
  machine := {
    start := State.input
    advance := fun
      | .input (.define _ x _) => .pure (some (.found x))
      | .input (.ask k) => .read k fun
        | .some x => .pure (some (.read x))
        | .none => .pure (some (.missing k))
      | .read x => .pure (some (.found (x + 1)))
      | .input .loop => .pure (some (.input .loop))
      | _ => .pure none }
  result
    | .found v => .ok v
    | .missing k => .error (.unknown k)
    | _ => .error .unfinished
  allowance _ := 8
  effect v q :=
    match q with
    | .define k x _ => Function.update v k (some x)
    | _ => v
  authorize s q value cost :=
    match q with
    | .define k _ false => .error (.refused (.denied k))
    | _ => .ok (s.2 + cost, value)

def blank : Image Nat (Option Nat) := fun _ => none
def give (x : Nat) (ok : Bool) : Job Command := {query := .define 5 x ok}
def ask : Job Command := {query := .ask 5}
def forever : Job Command := {query := .loop}
def work (window : Nat) (jobs : List (Job Command)) :=
  ahead machine (fun _ _ => window) blank jobs
def run (window : Nat) (jobs : List (Job Command)) :=
  drain machine 0 (blank,0) jobs (work window jobs)

/-- Only the later lookup runs out of its two-step trial. Its ordered
execution still uses the earlier definition and costs two steps. -/
theorem later_allowed :
    work 2 [give 12 true, ask] = [(12,1)] ∧
    work 3 [give 12 true, ask] = [(12,1),(13,2)] ∧
    (run 2 [give 12 true, ask]).outputs = [12,13] ∧
    (run 2 [give 12 true, ask]).state.2 = 3 ∧
    (run 2 [give 12 true, ask]).fault = none := by
  decide +kernel

theorem rejected_prefix :
    let jobs := [give 12 false, ask, forever]
    work 4 jobs = [(12,1),(13,2)] ∧
    (run 4 jobs).outputs = [] ∧
    (run 4 jobs).state.1 5 = none ∧
    (run 4 jobs).fault = some (0, .refused (.denied 5)) := by
  decide +kernel

theorem three_stops :
    work 4 [ask] = [] ∧ work 4 [forever] = [] ∧
    (run 4 [ask]).fault = some (0, .refused (.unknown 5)) ∧
    (run 4 [forever]).fault = some (0, .unavailable .exhausted) ∧
    (run 4 [give 3 true, {ask with stopped := some .interrupted}]).fault =
      some (1, .unavailable .interrupted) := by
  decide +kernel

theorem later_barrier :
    work 4 [give 1 true, {ask with barrier := true}, give 3 true] = [(1,1)] ∧
    (run 4 [give 1 true, {ask with barrier := true}, give 3 true, ask]).outputs = [1,2,3,4] := by
  decide +kernel

end Mettapedia.Machines.ProvisionalBlocks.Controls
