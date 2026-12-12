module

public import Mettapedia.Data.List.NatSums
public import Mettapedia.Validation.GSLT.ScopedEvaluation.ClauseSchedule
public import Mettapedia.GSLT.Compilation.PrivateCalls.Schedule.MeteredActions
public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.OrderedReplies
public import Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.Clauses
import all Mettapedia.Validation.GSLT.ScopedEvaluation.Execution.Clauses

/-! # Work of a compiled private-call activation

The work clock charges deterministic entries, attempts on a saved reply
prefix, and the work of an isolated host probe. In particular a table
lookup itself does not run the callee to completion. The reply-prefix
bound multiplies the continuation's cost, since that continuation
can run once for each reply. A poll pays for entering this body separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseWork

open Mettapedia.Data.List (sum_map_le_of_mem)
open PrivateCalls.Schedule (Clock)
open PrivateCalls.Execution.Operands (Environment Operand)
open PrivateCalls.Execution.ClauseSchedule (Clause Premise Verified)
open PrivateCalls.Execution.Clauses (BodyOperations modeName operandNodes runBodies single)
open Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling (forEachPaid)
open PrivateCalls.Schedule (Event)
open PrivateCalls.Execution.Clauses (scanBody scanClause arguments test directPremises directClause)

def directPremiseWork (call : String → Nat) (p : Premise) : Nat :=
  if p.kind = .call then call p.predicate else 0

def directClauseWork (call : String → Nat) (mode : String) (clause : Clause) : Nat :=
  if clause.mode = mode then (clause.scheduled.map (directPremiseWork call)).sum else 0

/-- Every deterministic entry costs one tick. In the worst case the
judgment visits each of its clauses and executes each direct premise.
A memo hit also costs one tick and can skip the descendant calls. -/
def directWork (clauses : List Clause) : Nat → String → Nat
  | 0,_ => 0
  | depth+1,mode => 1 + (clauses.map (directClauseWork (directWork clauses depth) mode)).sum

private theorem directWork_succ (clauses : List Clause) (mode : String) (depth : Nat) :
    directWork clauses depth mode ≤ directWork clauses (depth+1) mode := by
  induction depth generalizing mode with
  | zero => exact Nat.zero_le _
  | succ depth ih =>
    simp only [directWork]
    apply Nat.add_le_add_left
    apply sum_map_le_of_mem
    intro clause _
    unfold directClauseWork
    split
    · apply sum_map_le_of_mem
      intro p _
      unfold directPremiseWork
      split
      · exact ih p.predicate
      · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem directWork_mono (clauses : List Clause) (mode : String) {a b : Nat} (le : a ≤ b) :
    directWork clauses a mode ≤ directWork clauses b mode := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step b _ ih => exact ih.trans (directWork_succ clauses mode b)

private theorem directPremises_within {S : Type} {meter : Meter S}
    {invoke : String → List Operand → StateT S (Except String) (Option (List Operand))}
    (cost : String → Nat) (mode : String) (premises : List Premise) (env : Environment)
    (child : ∀ p ∈ premises, p.kind = .call → ∀ args, Within meter (cost p.predicate) (invoke p.predicate args)) :
    Within meter (premises.map (directPremiseWork cost)).sum (directPremises invoke mode premises env) := by
  induction premises generalizing env with
  | nil => exact Within.pure (some env) trivial
  | cons p rest ih =>
    rw [directPremises,List.map_cons,List.sum_cons]
    have tail := fun env => ih env (fun q h => child q (List.mem_cons_of_mem _ h))
    apply Within.liftBind
    intro args _
    cases kind : p.kind with
    | check =>
      simp only [directPremiseWork,kind,reduceCtorEq,ite_false,Nat.zero_add]
      apply Within.liftBind
      intro passed _
      cases passed
      · exact Within.pure none trivial
      · exact tail env
    | close =>
      simp only [directPremiseWork,kind,reduceCtorEq,ite_false,Nat.zero_add,pure_bind]
      apply Within.liftBind
      intro values _
      apply Within.liftBind
      intro next _
      cases next with
      | none => exact Within.pure none trivial
      | some bound => exact tail bound
    | call =>
      simp only [directPremiseWork,kind,ite_true]
      apply Within.bind (child p (by simp) kind args)
      intro returned
      cases returned with
      | none => exact Within.pure none trivial
      | some values =>
        apply Within.liftBind
        intro next _
        cases next with
        | none => exact Within.pure none trivial
        | some bound => exact tail bound
    | search | host =>
      exact Within.error _

private theorem directClause_within {S : Type} {meter : Meter S}
    {invoke : String → List Operand → StateT S (Except String) (Option (List Operand))}
    (cost : String → Nat) (mode : String) (values : List Operand) (clause : Clause)
    (child : clause.mode = mode → ∀ p ∈ clause.scheduled, p.kind = .call →
      ∀ args, Within meter (cost p.predicate) (invoke p.predicate args)) :
    Within meter (directClauseWork cost mode clause) (directClause invoke mode values clause) := by
  by_cases same : clause.mode = mode
  · simp only [directClause, directClauseWork, same, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    apply Within.liftBind
    intro matched _
    cases matched with
    | none => exact Within.pure none trivial
    | some env =>
      rw [← Nat.add_zero (clause.scheduled.map (directPremiseWork cost)).sum]
      apply Within.bind (directPremises_within cost _ _ _ (child same))
      intro result
      cases result with
      | none => exact Within.pure none trivial
      | some _ => exact Within.liftBind fun output _ => Within.pure (some output) trivial
  · simp [directClause,directClauseWork,same,Within.pure]

private theorem single_succ_within {S : Type} {meter : Meter S}
    {pay : StateT S (Except String) Bool} (charge : Within meter 1 pay)
    (clauses : List Clause) (depth : Nat) (cost : String → Nat) (mode : String) (values : List Operand)
    (child : ∀ clause ∈ clauses, clause.mode = mode → ∀ p ∈ clause.scheduled, p.kind = .call →
      ∀ args, Within meter (cost p.predicate) (single pay clauses depth p.predicate args)) :
    Within meter (1 + (clauses.map (directClauseWork cost mode)).sum)
      (single pay clauses (depth+1) mode values) := by
  rw [single]
  apply Within.bind charge
  intro allowed
  cases allowed
  · exact Within.pure none trivial
  · apply Within.findSome
    intro clause present
    exact directClause_within cost mode values clause (child clause present)

theorem single_within {S : Type} {meter : Meter S} {pay : StateT S (Except String) Bool}
    (charge : Within meter 1 pay) (clauses : List Clause) (depth : Nat) (mode : String)
    (values : List Operand) :
    Within meter (directWork clauses depth mode) (single pay clauses depth mode values) := by
  induction depth generalizing mode values with
  | zero => exact Within.error _
  | succ depth ih =>
    exact single_succ_within charge clauses depth (directWork clauses depth) mode values
      fun _ _ _ _ _ _ args => ih _ args

/-- A rank can provide a uniform bound when direct calls are acyclic,
without bounding the size of their input operands. Recursive helpers
can use `single_within` with their operand-size bound instead. -/
def DirectRanked (clauses : List Clause) (rank : String → Nat) : Prop :=
  ∀ c ∈ clauses, ∀ p ∈ c.scheduled, p.kind = .call → rank p.predicate < rank c.mode

@[no_expose] instance (clauses : List Clause) (rank : String → Nat) : Decidable (DirectRanked clauses rank) := by
  unfold DirectRanked
  infer_instance

/-- Infer ranks for a schedule's direct calls. Each pass extends the
longest known call path by one edge. The final check uses all emitted
premises, so a failed acyclic bound leaves recursive work to an
operand-size analysis. -/
def inferDirectRank (clauses : List Clause) : Except String {rank : String → Nat // DirectRanked clauses rank} := do
  let edges := clauses.flatMap fun clause => clause.scheduled.filterMap fun premise =>
    if premise.kind = .call then some (clause.mode,premise.predicate) else none
  let names := (edges.flatMap fun (caller,callee) => [caller,callee]).eraseDups
  let update := fun (prior : List (String × Nat)) => names.map fun caller =>
    let depths := edges.filterMap fun (source,target) =>
      if source = caller then some ((prior.lookup target).getD 0 + 1) else none
    (caller,depths.max?.getD 0)
  let ranks := (List.range names.length).foldl (fun prior _ => update prior) []
  let rank := fun name => (ranks.lookup name).getD 0
  if qualified : DirectRanked clauses rank then
    return ⟨rank,qualified⟩
  else throw "direct calls require a recursive work bound"

theorem DirectRanked.within {S : Type} {meter : Meter S} {pay : StateT S (Except String) Bool}
    {clauses : List Clause} {rank : String → Nat} (ranked : DirectRanked clauses rank)
    (charge : Within meter 1 pay) (depth : Nat) (mode : String) (values : List Operand) :
    Within meter (directWork clauses (rank mode + 1) mode) (single pay clauses depth mode values) := by
  induction depth generalizing mode values with
  | zero => exact Within.error _
  | succ depth ih =>
    apply single_succ_within charge clauses depth (directWork clauses (rank mode)) mode values
    intro clause present same premise used direct args
    apply (ih premise.predicate args).widen
    apply directWork_mono
    apply Nat.succ_le_of_lt
    simpa only [same] using ranked clause present premise used direct

structure Costs where
  replies : String → Nat
  direct : String → Nat
  probe : Nat

def Costs.body (costs : Costs) : List Premise → Nat
  | [] => 0
  | p :: rest =>
    let tail := costs.body rest
    match p.kind with
    | .check | .close => tail
    | .host => costs.probe + tail
    | .call => costs.direct p.predicate + tail
    | .search => costs.replies p.predicate * (1 + tail)

def Costs.clause (costs : Costs) (role : String) (clause : Clause) : Nat :=
  if modeName clause.mode == role then costs.body clause.scheduled else 0

def Costs.activation (costs : Costs) (clauses : List Clause) (role : String) : Nat :=
  1 + (clauses.map (costs.clause role)).sum

def Costs.verified (costs : Costs) {paper schedule : String}
    (artifact : Verified paper schedule) (role : String) : Nat :=
  costs.activation artifact.compiled role

structure Qualified {S : Type} (meter : Meter S) (costs : Costs)
    (ops : BodyOperations (StateT S (Except String))) (clauses : List Clause) : Prop where
  charge : Within meter 1 ops.charge
  denied : Within meter 0 ops.denied
  demand : ∀ p args, Within meter 0 (ops.demand p args) (fun result => result.2.length ≤ costs.replies p.predicate)
  reply : ∀ mode id, Within meter 0 (ops.reply mode id)
  miss : ∀ raw, Within meter costs.probe (ops.miss raw)
  publish : ∀ values, Within meter 0 (ops.publish values)
  direct : ∀ name args, Within meter (costs.direct name)
    (single ops.charge clauses ((args.map operandNodes).sum + 1) name args)

private theorem retries {S : Type} {meter : Meter S} {pay : StateT S (Except String) Bool}
    {attempt : Nat → StateT S (Except String) Unit} {cost : Nat}
    (charge : Within meter 1 pay) (each : ∀ id, Within meter cost (attempt id)) (ids : List Nat) :
    Within meter (ids.length * (1 + cost)) (forEachPaid pay attempt ids) := by
  induction ids with
  | nil => exact Within.pure () trivial
  | cons id rest ih =>
    rw [forEachPaid]
    have work : Within meter (1 + (cost + rest.length * (1 + cost))) (do
        unless ← pay do return ()
        attempt id
        forEachPaid pay attempt rest) := by
      apply Within.bind charge
      intro allowed
      cases allowed
      · exact Within.pure () trivial
      · exact Within.bind (each id) fun _ => ih
    convert work using 1
    simp only [List.length_cons, Nat.succ_mul]
    omega

private theorem scanBody_within {S : Type} {meter : Meter S} {costs : Costs}
    {ops : BodyOperations (StateT S (Except String))} {clauses : List Clause}
    (qualified : Qualified meter costs ops clauses) (premises : List Premise) (env : Environment)
    (looped : Bool) (out : List Algorithms.MeTTa.Simple.Parser.SExpr) :
    Within meter (costs.body premises) (scanBody ops clauses out premises env looped) := by
  induction premises generalizing env looped with
  | nil =>
    rw [scanBody, Costs.body]
    have publish : Within meter 0 (do
        ops.publish (← out.mapM (m := Except String) (PrivateCalls.Execution.Operands.resolve env))) :=
      Within.liftBind fun values _ => qualified.publish values
    apply Within.bind (c := 0) (d := 0) qualified.denied
    intro stopped
    cases looped <;> cases stopped <;> first | exact publish | exact Within.pure () trivial
  | cons p rest ih =>
    rw [scanBody, Costs.body]
    apply Within.liftBind
    intro args _
    cases kind : p.kind with
    | check =>
      apply Within.liftBind
      intro passed _
      cases passed
      · exact Within.pure () trivial
      · exact ih _ _
    | host =>
      change Within meter (costs.probe + costs.body rest) (match args with
        | [.term raw] => do
          if ← ops.miss raw then scanBody ops clauses out rest env looped
        | _ => throw "compiled miss probe needs one subject")
      split
      · rename_i raw _
        apply Within.bind (qualified.miss raw)
        intro passed
        cases passed
        · exact Within.pure () trivial
        · exact ih _ _
      · apply Within.error
    | close =>
      simp only [pure_bind]
      apply Within.liftBind
      intro values _
      apply Within.liftBind
      intro matched _
      cases matched
      · exact Within.pure () trivial
      · exact ih _ _
    | call =>
      apply Within.bind (qualified.direct p.predicate args)
      intro returned
      cases returned with
      | none => exact Within.pure () trivial
      | some values =>
        apply Within.liftBind
        intro matched _
        cases matched
        · exact Within.pure () trivial
        · exact ih _ _
    | search =>
      rw [← Nat.zero_add (costs.replies p.predicate * (1 + costs.body rest))]
      apply Within.bindCost (cost := fun result => result.2.length * (1 + costs.body rest))
        (qualified.demand p args)
      · rintro ⟨mode,ids⟩
        refine retries qualified.charge (cost := costs.body rest) ?_ ids
        intro id
        have zero := qualified.reply mode id
        rw [← Nat.zero_add (costs.body rest)]
        apply Within.bind zero
        intro values
        apply Within.liftBind
        intro matched _
        cases matched
        · exact Within.pure () trivial
        · exact ih _ _
      · intro result width
        exact Nat.mul_le_mul_right _ width

theorem runBodies_within {S : Type} {meter : Meter S} {costs : Costs}
    {ops : BodyOperations (StateT S (Except String))} {clauses : List Clause}
    (qualified : Qualified meter costs ops clauses) (role : String) (values : List Operand) :
    Within meter (clauses.map (costs.clause role)).sum (runBodies ops clauses role values) := by
  apply Within.forM
  intro clause _
  simp only [scanClause, Costs.clause]
  by_cases same : modeName clause.mode = role
  · simp only [same, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    apply Within.liftBind
    intro matched _
    cases matched
    · exact Within.pure () trivial
    · exact scanBody_within qualified _ _ _ _
  · simp [same, Within.pure]

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseWork
