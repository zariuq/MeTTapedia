module

public import Mettapedia.Languages.MeTTa.PeTTa.QuietHeads
public import Mettapedia.Languages.MeTTa.PeTTa.DispatchErrorScope
public import Mettapedia.Languages.MeTTa.PeTTa.DynamicRecovery

/-!
# Error placement in higher-order PeTTa calls

The argument producer, arity test and callee alternatives are different
places. A run-time callee can recover body faults while leaving operand
faults and failure of the initial arity test to the caller. The outer
delimiter also meets errors that arise at nested application sites.

The two policies of interest agree for one body path. With multiple
paths they give the established ordered cutoff and branch-local
interpretations. This file connects them to the abstract trace laws
and to the arity and recovery rules of the unifying source semantics.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.QuietCalls

open Mettapedia.GSLT.Compilation.AnswerSearch
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.ConstraintTypes (Trace)

variable {W A B F E : Type}

open Quiet (Run Policy Stop)
open SpaceSemantics (Program Equation)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)

def mode (priority : Priority) (arity : W → List Nat) (hidden : Policy) (h : Head W) : Policy :=
  if showsWord priority arity h then .direct else hidden

def evaluate (priority : Priority) (arity : W → List Nat) (hidden : Policy) (h : Head W)
    (operands : Run A F E) (body : A → List (Run B F E)) : Run B F E :=
  Quiet.call (mode priority arity hidden h) operands body

theorem direct_call {arity : W → List Nat} {h : Head W} (known : Direct arity h)
    (hidden : Policy) (operands : Run A F E) (body : A → List (Run B F E)) :
    evaluate .exactFirst arity hidden h operands body =
      operands.bind (fun x => Quiet.chain (body x)) := by
  rw [evaluate, mode, (direct_iff ..).mp known]
  rfl

theorem dynamic_call {arity : W → List Nat} {h : Head W} (hidden : ¬ Direct arity h)
    (policy : Policy) (operands : Run A F E) (body : A → List (Run B F E)) :
    evaluate .exactFirst arity policy h operands body =
      operands.bind (fun x => Quiet.invoke policy (body x)) := by
  rw [evaluate, mode, (quiet_iff ..).mp hidden]
  rfl

theorem no_operand_recovery (priority : Priority) (arity : W → List Nat) (hidden : Policy)
    (h : Head W) (error : F) (body : A → List (Run B F E)) :
    evaluate priority arity hidden h (.fault (.raised error)) body = .fault (.raised error) := rfl

/-- An arithmetic or arity label does not determine the raising scope. -/
def excess : Effects.Fault → Bool
  | .overApplication .. => true
  | _ => false

theorem exact_rethrow_test (t : Run A Effects.Fault E) :
    Quiet.keepWhen excess t = Quiet.quiet t ↔
      ∀ head arities supplied,
        t.terminalFault ≠ some (.raised (.overApplication head arities supplied)) := by
  rw [Quiet.keepWhen_iff]
  constructor
  · intro test head widths n raised
    cases test _ raised
  · intro no e raised
    cases e with
    | overApplication head widths n => exact (no head widths n raised).elim
    | _ => rfl

/-- The identical domain error is observable at preflight but absent if
raised by a one-path dynamic body. Filtering by label alone changes that
body result. -/
theorem nested_excess (head : String) (arities : List Nat) (n : Nat) (x : A) (B E : Type) :
    let reason := Effects.Fault.overApplication head arities n
    let body : A → Run B Effects.Fault E := fun _ => .fault (.raised reason)
    Quiet.call .oneScope (.fault (.raised reason)) (fun a => [body a]) = .fault (.raised reason) ∧
    Quiet.call .oneScope (Quiet.yields x) (fun a => [body a]) = .done ∧
    Quiet.call .eachScope (Quiet.yields x) (fun a => [body a]) = .done ∧
    Quiet.keepWhen excess (body x) ≠ Quiet.quiet (body x) := by
  dsimp only
  exact ⟨rfl, rfl, rfl, by nofun⟩

/-! ## Source-level application and recovery -/

variable {registry : Program} {live : List Equation} {name : String} {arguments : List Atom}
  {env : Subst} {use charge : Nat} {control : Unifying.Control}

/-- Given a completed lookup, a dynamic body scope is entered precisely
for an exact arity. An exhausted unifier supplied no application at all. -/
theorem opens_iff
    (ready : Unifying.application registry live name arguments env use = some (control, charge))
    (caller : List Unifying.Frame) :
    Unifying.invocationFrames control caller = .dynamicCall :: caller ↔
      arguments.length ∈ Eval.arities registry name := by
  unfold Unifying.application at ready
  split at ready
  · rename_i hit
    obtain ⟨selected, _, eq⟩ := Option.map_eq_some_iff.mp ready
    cases eq
    exact iff_of_true rfl hit
  · rename_i miss
    split at ready <;> cases ready <;> simp [Unifying.invocationFrames, miss]

/-- Over-application is determined before installing a callee frame.
This includes the case of multiple arities for the same head. -/
theorem excess_preflight (hit : Arity.dispatch (Eval.arities registry name) arguments = [])
    (live : List Equation) (env : Subst) (use : Nat) :
    Unifying.application registry live name arguments env use =
      some (.fault (.overApplication name (Eval.knownArities registry name) arguments.length), 0) := by
  obtain ⟨nonempty, smaller⟩ := (Arity.excess_iff ..).mp hit
  have miss : arguments.length ∉ Eval.arities registry name :=
    fun mem => (Nat.lt_irrefl _) (smaller _ mem)
  have short : (Eval.arities registry name).all (· < arguments.length) = true :=
    List.all_eq_true.mpr (fun n mem => decide_eq_true (smaller _ mem))
  simp [Unifying.application, miss, short, nonempty]

theorem partial_preflight (hit : Arity.dispatch (Eval.arities registry name) arguments = [.wait])
    (live : List Equation) (env : Subst) (use : Nat) :
    Unifying.application registry live name arguments env use =
      some (.returned [⟨Eval.partialValue name arguments, env⟩], 0) := by
  obtain ⟨miss, n, mem, larger⟩ := (Arity.wait_iff ..).mp hit
  have no : (Eval.arities registry name).all (· < arguments.length) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    exact larger.not_gt (of_decide_eq_true (List.all_eq_true.mp all n mem))
  simp [Unifying.application, miss, no]

/-- The same over-application below a dynamic caller is recovered by that
caller. Earlier root answers, the reached store, I/O and allocations
survive. The list-based semantics cuts pending alternatives here. -/
theorem nested_recovery (p : Program) (s : Unifying.Configuration)
    (name : String) (arities : List Nat) (n : Nat)
    (earlier : List Unifying.Answer) (pending : List Unifying.Control)
    (caller : List Unifying.Frame) :
    Unifying.Transition p
      {s with control := .fault (.overApplication name arities n)
              frames := .sequence pending earlier :: .dynamicCall :: caller}
      {s with control := .returned earlier, frames := caller} := by
  apply (Unifying.fault_transition_iff_recovery p
    {s with frames := .sequence pending earlier :: .dynamicCall :: caller}
    (.overApplication name arities n) _).mpr
  refine ⟨earlier, caller, ?_, rfl⟩
  apply Unifying.Recovers.sequence
  rw [List.append_nil]
  exact .boundary _ _

/-! ## The two occurrence semantics -/

open DispatchErrorScope (Path)

def pathRun (E : Type) : Path A F → Run A F E
  | .answer x => Quiet.yields x
  | .raise f => .fault (.raised f)

theorem read_path_word (E : Type) (xs : List (Path A F)) :
    (Quiet.perBranch (xs.map (pathRun E))).answers = DispatchErrorScope.recoverList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | answer a => exact congrArg (List.cons a) ih
    | raise => exact ih

theorem read_path_bag (E : Type) (xs : List (Path A F)) :
    ((Quiet.perBranch (xs.map (pathRun E))).answers : Multiset A) =
      DispatchErrorScope.recover (xs : Multiset (Path A F)) := by
  rw [read_path_word, DispatchErrorScope.recover_coe]

theorem read_cutoff (E : Type) (xs : List (Path A F)) :
    (Quiet.cutoff (xs.map (pathRun E))).answers = DispatchErrorScope.cutoff xs := by
  rw [Quiet.cutoff, Quiet.quiet_answers]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | answer a => exact congrArg (List.cons a) ih
    | raise => rfl

theorem quiet_trace_exact (t : Run A F E) :
    Quiet.quiet t = DispatchErrorScope.caught (fun f => f matches .raised _) t := by
  induction t with
  | done => rfl
  | fault f => cases f <;> rfl
  | answer x _ ih => exact congrArg (Trace.answer x) ih
  | effect x _ ih => exact congrArg (Trace.effect x) ih

theorem policy_words_iff (E : Type) (xs : List (Path A F)) :
    DispatchErrorScope.recoverList xs = DispatchErrorScope.cutoff xs ↔
      (Quiet.remaining (xs.map (pathRun E))).answers = [] := by
  rw [← read_path_word E, ← read_cutoff E, Quiet.same_packets_iff]

end Mettapedia.Languages.MeTTa.PeTTa.QuietCalls
