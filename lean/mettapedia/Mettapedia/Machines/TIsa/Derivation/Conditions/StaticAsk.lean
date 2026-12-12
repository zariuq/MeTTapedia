module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.Enumeration
public import Mettapedia.Machines.Specialization.Driving

/-!
# Driving a known computed condition

A compiled ask scans the known answers at specialization time, using the same matcher as the
machine. Its residual holds the first successful extension and the entire untried suffix, or the
number of failed candidates when there is no extension. Entering the residual reconstructs the
ordinary continuation, not just its first answer. The debit counts source transitions; the
specializer performs no take or make.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition callRow)

variable {F T V B : Type}

/-- Stop at a found firing before choosing to pass or publish. All other transitions are the
original ones. In particular an ask never decides whether to publish. -/
def stepToFiring [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B)
    (P : List (RuleWithCondition F T)) : Config F T V B → Option (Config F T V B)
  | .succeed _ _ .fire _ _ => none
  | state => step M A P state

/-- The same conditions machine, optionally stopping at the publication decision. -/
def core [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B) (P : List (RuleWithCondition F T))
    (stopAtFiring : Bool := false) : MachineCore (Config F T V B) :=
  ⟨Config F T V B, id, if stopAtFiring then stepToFiring M A P else step M A P⟩

/-- The part of an ask that can be compiled, stopping at the first successful match. -/
inductive StaticAsk (V B : Type) where
  | miss (rejected : Nat)
  | hit (rejected : Nat) (point : V) (bindings : B) (remaining : List V)
  deriving DecidableEq, Repr

namespace StaticAsk

def skip : StaticAsk V B → StaticAsk V B
  | .miss n => .miss (n + 1)
  | .hit n point bindings remaining => .hit (n + 1) point bindings remaining

/-- Drive matching against a known list. In particular, do not inspect the candidates that a
later failure might ask for: those still belong to the original choice point. -/
def build (M : Matcher T V B) (row : T) (bindings : B) : List V → StaticAsk V B
  | [] => .miss 0
  | point :: rest =>
      match M.extend bindings row point with
      | none => (build M row bindings rest).skip
      | some next => .hit 0 point next rest

/-- Source transitions starting at `ask`, including entering the success or failure continuation. -/
def debit : StaticAsk V B → Nat
  | .miss n => n + 1
  | .hit n _ _ _ => n + 2

@[simp] theorem debit_skip (block : StaticAsk V B) : block.skip.debit = block.debit + 1 := by
  cases block <;> simp [skip, debit, Nat.add_right_comm]

theorem debit_pos (block : StaticAsk V B) : 0 < block.debit := by
  cases block <;> simp [debit]

/-- Resume with the exact binding, chosen point, untouched suffix and older choice point. -/
def resume (block : StaticAsk V B) (a : Nat) (s : Store V) (c : Condition F T)
    (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B) :
    Config F T V B :=
  match block with
  | .miss _ => .fail a s fk
  | .hit _ point bindings remaining =>
      .solve a s gs ⟨{ m.base with bindings }, m.points ++ [point]⟩ sk
        (.ask c (.goals gs sk) remaining m fk)

@[simp] theorem resume_skip (block : StaticAsk V B) (a : Nat) (s : Store V) (c : Condition F T)
    (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B) :
    block.skip.resume a s c gs m sk fk = block.resume a s c gs m sk fk := by
  cases block <;> rfl

variable [DecidableEq V] (M : Matcher T V B) (A : Answers F T V B) (P : List (RuleWithCondition F T))

/-- The question is evaluated only in the specializer, using the original condition service. -/
def compile (c : Condition F T) (bindings : B) : StaticAsk V B :=
  build M (callRow A.table c) bindings (A.list c bindings)

theorem slice_ask (a : Nat) (s : Store V) (c : Condition F T)
    (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B)
    (candidates : List V) (stopAtFiring : Bool := false) :
    let block := build M (callRow A.table c) m.base.bindings candidates
    (core M A P stopAtFiring).runSlice block.debit (.ask a s c (.goals gs sk) candidates m fk) =
      (block.resume a s c gs m sk fk, block.debit) := by
  cases stopAtFiring <;>
    induction candidates with
    | nil => rfl
    | cons point rest ih =>
      cases extended : M.extend m.base.bindings (callRow A.table c) point with
      | none =>
        simp only [build, extended, debit_skip, resume_skip, MachineCore.runSlice, core,
          Bool.false_eq_true, if_false, if_true, stepToFiring, step, answer, Option.map_none]
        exact congrArg (fun result : Config F T V B × Nat => (result.1, result.2 + 1)) ih
      | some _ =>
        simp [build, extended, debit, resume, MachineCore.runSlice, core, stepToFiring, step, answer]

/-- An executed compiled ask is a segment of the source machine including the initial question
dispatch. The theorem is about the retained configuration, so it also applies when the continuation
will later report more answers or when the allowance of firings is zero. -/
theorem slice_solve (a : Nat) (s : Store V) (c : Condition F T)
    (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B)
    (stopAtFiring : Bool := false) :
    let block := compile M A c m.base.bindings
    (core M A P stopAtFiring).runSlice (block.debit + 1) (.solve a s (.condition c :: gs) m sk fk) =
      (block.resume a s c gs m sk fk, block.debit + 1) := by
  let block := compile M A c m.base.bindings
  change (core M A P stopAtFiring).runSlice (block.debit + 1) _ = _
  have exactAsk : (core M A P stopAtFiring).runSlice block.debit
      (.ask a s c (.goals gs sk) (A.list c m.base.bindings) m fk) =
      (block.resume a s c gs m sk fk, block.debit) :=
    slice_ask M A P a s c gs m sk fk (A.list c m.base.bindings) stopAtFiring
  cases stopAtFiring <;>
    exact congrArg (fun result : Config F T V B × Nat => (result.1, result.2 + 1)) exactAsk

/-- Keeping the candidate suffix and its older continuation preserves the exact ordered list of
remaining firings, not just the first match or the set of possible answers. -/
theorem pending_ask (a : Nat) (s : Store V) (c : Condition F T)
    (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B)
    (candidates : List V) :
    ((build M (callRow A.table c) m.base.bindings candidates).resume a s c gs m sk fk).pending M A P =
      (Config.ask a s c (.goals gs sk) candidates m fk).pending M A P := by
  induction candidates with
  | nil => simp [build, resume, Config.pending]
  | cons point rest ih =>
    cases extended : M.extend m.base.bindings (callRow A.table c) point with
    | none => simpa [build, extended, Config.pending, answer] using ih
    | some _ => simp [build, extended, resume, Config.pending, Failure.all, Success.all, answer,
        List.append_assoc]

theorem pending_solve (a : Nat) (s : Store V) (c : Condition F T)
    (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B) :
    ((compile M A c m.base.bindings).resume a s c gs m sk fk).pending M A P =
      (Config.solve a s (.condition c :: gs) m sk fk).pending M A P :=
  (pending_ask M A P a s c gs m sk fk (A.list c m.base.bindings)).trans
    (pending_condition M A P a s c gs m sk fk).symm

omit [DecidableEq V] in
/-- The dispatch reduction can scale with the number of rejected candidates.
This counts primitive transitions, not machine time or compilation work. -/
theorem build_rejected_then_hit (row : T) (bindings next : B) (bad good : V) (tail : List V)
    (rejects : M.extend bindings row bad = none) (accepts : M.extend bindings row good = some next)
    (n : Nat) : build M row bindings (List.replicate n bad ++ good :: tail) = .hit n good next tail := by
  induction n with
  | zero => simp [build, accepts]
  | succ n ih => simp [List.replicate_succ, build, rejects, ih, skip]

/-- Turn a block obtained from static evaluation into existing certified driving data. -/
def advance (a : Nat) (s : Store V) (c : Condition F T)
    (gs : List (Goal F T)) (m : PointedMatch V B) (sk : Success F T) (fk : Failure F T V B)
    (block : StaticAsk V B) (compiled : block = compile M A c m.base.bindings)
    (stopAtFiring : Bool := false) :
    Specialization.Driving.Advance (core M A P stopAtFiring) (.solve a s (.condition c :: gs) m sk fk) where
  target := block.resume a s c gs m sk fk
  debit := block.debit + 1
  positive := Nat.succ_pos _
  follows := by subst block; exact slice_solve M A P a s c gs m sk fk stopAtFiring

end StaticAsk

end Mettapedia.Machines.TIsa.Derivation.Conditions
