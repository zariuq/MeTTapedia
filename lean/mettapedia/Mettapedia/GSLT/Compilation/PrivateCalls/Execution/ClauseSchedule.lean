module

public import Mettapedia.OSLF.MeTTaIL.MeTTaSyntaxQuotation
import Mathlib.Data.List.Nodup
public import Std.Data.TreeMap.Raw.Basic

/-! # Scoped operands and dependency order of premises

A scheduled clause carries input and result patterns and ordered premises.
Each guard, host query and call has an ordinal local to its class.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule

open Algorithms.MeTTa.Simple.Parser (SExpr)

def isRegister (name : String) : Bool := name.startsWith "$" && name != "$"
def isWildcard (name : String) : Bool := name.startsWith "$_"

def registers : SExpr → List String
  | .atom name => if isRegister name then [name] else []
  | .list children => children.flatMap registers

def bindings (terms : List SExpr) : List String :=
  (terms.flatMap registers).filter (!isWildcard ·)

def Covers (bound : List String) (terms : List SExpr) : Prop :=
  ∀ name ∈ terms.flatMap registers, name ∈ bound

instance (bound : List String) (terms : List SExpr) : Decidable (Covers bound terms) := by
  unfold Covers
  infer_instance

inductive Kind where
  | check | host | call | search | close
  deriving DecidableEq, Repr

inductive ScopeChange where
  | assume (family : Nat) (judgment : String) (inputs outputs : List SExpr)
  | reset (families : List Nat)
  deriving DecidableEq, Repr

def ScopeChange.operands : ScopeChange → List SExpr
  | .assume _ _ inputs outputs => inputs ++ outputs
  | .reset _ => []

def ScopeChange.mapTerms (f : SExpr → SExpr) : ScopeChange → ScopeChange
  | .assume family judgment inputs outputs => .assume family judgment (inputs.map f) (outputs.map f)
  | .reset families => .reset families

/-- Symbolic instructions for executing a scoped clause body. -/
inductive Operation where
  | test (equal : Bool) (left right : SExpr)
  | tag (subject : SExpr) (name : String) (arity : Nat)
  | positive (subject : SExpr)
  | present (subject : SExpr)
  | host (subject : SExpr)
  | call (search : Bool) (name : String) (args : List SExpr)
  | scopedCall (search : Bool) (name : String) (args : List SExpr) (edits : List ScopeChange)
  | scopeFrame (names : Nat)
  | returned (values : List SExpr)
  | scopedReturn (values : List SExpr)
  deriving DecidableEq, Repr

def mapEdit {m : Type → Type} [Monad m] (read : SExpr → m SExpr) : ScopeChange → m ScopeChange
  | .assume family target inputs outputs => return .assume family target (← inputs.mapM read) (← outputs.mapM read)
  | .reset families => pure (.reset families)

def Operation.invoke (search : Bool) (name : String) (args : List SExpr) (edits : List ScopeChange) : Operation :=
  if edits.isEmpty then .call search name args else .scopedCall search name args edits

def Operation.mapOperands {m : Type → Type} [Monad m] (read : SExpr → m SExpr) : Operation → m Operation
  | .test equal left right => return .test equal (← read left) (← read right)
  | .tag subject name arity => return .tag (← read subject) name arity
  | .positive subject => return .positive (← read subject)
  | .present subject => return .present (← read subject)
  | .host subject => return .host (← read subject)
  | .call search name args => return .call search name (← args.mapM read)
  | .scopedCall search name args edits => return .scopedCall search name (← args.mapM read) (← edits.mapM (mapEdit read))
  | .scopeFrame names => pure (.scopeFrame names)
  | .returned values => return .returned (← values.mapM read)
  | .scopedReturn values => return .scopedReturn (← values.mapM read)

structure Premise where
  kind : Kind
  ordinal : Nat
  predicate : String
  inputs : List SExpr
  outputs : List SExpr
  scope : List ScopeChange := []
  deriving DecidableEq, Repr

/-- Assumed outputs are read operands of a context change. The call's
own reply patterns are the only outputs that introduce bindings. -/
def Premise.requiredInputs (premise : Premise) : List SExpr :=
  premise.inputs ++ premise.scope.flatMap ScopeChange.operands

theorem Premise.ready_iff {premise : Premise} {bound : List String} :
    Covers bound premise.requiredInputs ↔
      Covers bound premise.inputs ∧ ∀ change ∈ premise.scope, Covers bound change.operands := by
  simp only [Covers,Premise.requiredInputs,List.flatMap_append,List.forall_mem_append]
  constructor
  · rintro ⟨inputs,changes⟩
    refine ⟨inputs,?_⟩
    intro change inScope name found
    obtain ⟨operand,inside,used⟩ := List.mem_flatMap.mp found
    exact changes name (List.mem_flatMap_of_mem (List.mem_flatMap_of_mem inScope inside) used)
  · rintro ⟨inputs,changes⟩
    refine ⟨inputs,?_⟩
    intro name found
    obtain ⟨operand,inside,used⟩ := List.mem_flatMap.mp found
    obtain ⟨change,inScope,read⟩ := List.mem_flatMap.mp inside
    exact changes change inScope name (List.mem_flatMap_of_mem read used)

def Kind.group : Kind → Nat
  | .check => 0
  | .host => 1
  | .call | .search | .close => 2

def Premise.slot (premise : Premise) : Nat × Nat := (premise.kind.group,premise.ordinal)

def Premise.priority (p : Premise) : Nat :=
  match p.kind with
  | .check => 0
  | .host => 3
  | .call | .search | .close => if p.outputs.isEmpty then 4 else 5

def Premise.precedes (left right : Premise) : Prop :=
  left.priority < right.priority ∨ (left.priority = right.priority ∧ left.ordinal ≤ right.ordinal)

instance (left right : Premise) : Decidable (left.precedes right) := by
  unfold Premise.precedes
  infer_instance

def Premise.best (bound : List String) (chosen : Premise) (remaining : List Premise) : Prop :=
  ∀ other ∈ remaining, Covers bound other.requiredInputs → chosen.precedes other

instance (bound : List String) (chosen : Premise) (remaining : List Premise) :
    Decidable (chosen.best bound remaining) := by
  unfold Premise.best
  infer_instance

inductive Scheduled : List String → List Premise → List String → Prop where
  | done (bound : List String) : Scheduled bound [] bound
  | step {bound : List String} {chosen : Premise} {remaining : List Premise} {after : List String} :
      Covers bound chosen.requiredInputs → chosen.best bound remaining →
      Scheduled (bindings chosen.outputs ++ bound) remaining after → Scheduled bound (chosen :: remaining) after

private theorem same_group {a b : Premise} (priority : a.priority = b.priority) : a.kind.group = b.kind.group := by
  cases a with
  | mk left x p inputs outputs scope =>
    cases b with
    | mk right y q terms results changes =>
      cases left <;> cases right <;> simp [Premise.priority,Kind.group] at priority ⊢ <;>
        split at priority <;> omega

private theorem same_slot {a b : Premise} (first : a.precedes b) (second : b.precedes a) : a.slot = b.slot := by
  unfold Premise.precedes at first second
  have priority : a.priority = b.priority := by omega
  have ordinal : a.ordinal = b.ordinal := by omega
  exact Prod.ext (same_group priority) ordinal

/-- Declaration slots break priority ties. Two complete schedules for
the same premises and initial bindings must use the same order. -/
theorem Scheduled.unique {bound after final : List String} {first second : List Premise}
    (selected : Scheduled bound first after) (alternative : Scheduled bound second final)
    (permutation : first.Perm second) (distinct : (first.map Premise.slot).Nodup) : first = second := by
  induction selected generalizing second final with
  | done bound => exact permutation.nil_eq
  | @step start chosen remaining after inputs best _ ih =>
    cases alternative with
    | done => cases permutation.eq_nil
    | @step _ other tail final otherInputs otherBest otherSchedule =>
      have chooseSame : chosen = other := by
        by_contra different
        have later : other ∈ remaining := by
          have member : other ∈ chosen :: remaining := permutation.mem_iff.mpr List.mem_cons_self
          exact (List.mem_cons.mp member).resolve_left (Ne.symm different)
        have otherLater : chosen ∈ tail := by
          have member : chosen ∈ other :: tail := permutation.mem_iff.mp List.mem_cons_self
          exact (List.mem_cons.mp member).resolve_left different
        have slot := same_slot (best other later otherInputs) (otherBest chosen otherLater inputs)
        have reused : chosen.slot ∈ remaining.map Premise.slot := List.mem_map.mpr ⟨other,later,slot.symm⟩
        exact (List.nodup_cons.mp distinct).1 reused
      subst other
      exact congrArg (List.cons chosen) (ih otherSchedule permutation.cons_inv (List.nodup_cons.mp distinct).2)

def checkOrder (bound : List String) : (premises : List Premise) →
    Except String {after : List String // Scheduled bound premises after}
  | [] => pure ⟨bound,.done bound⟩
  | chosen :: remaining => do
    if available : Covers bound chosen.requiredInputs then
      if priority : chosen.best bound remaining then
        let next ← checkOrder (bindings chosen.outputs ++ bound) remaining
        pure ⟨next.val,.step available priority next.property⟩
      else throw s!"an earlier ready premise precedes {chosen.predicate}"
    else throw s!"unbound input in {chosen.predicate}"

structure Clause where
  label : String
  mode : String
  inputs : List SExpr
  checks : Nat
  reads : Nat
  calls : Nat
  scheduled : List Premise
  outputs : List SExpr
  freshNames : Nat := 0
  deriving Repr

def Clause.initialRegisters (clause : Clause) : List String := bindings clause.inputs

def ordinals (group : Nat) (premises : List Premise) : List Nat :=
  (premises.filter (fun premise => premise.kind.group == group)).map (·.ordinal)

structure Qualified (clause : Clause) : Prop where
  checks : (ordinals 0 clause.scheduled).Perm (List.range clause.checks)
  reads : (ordinals 1 clause.scheduled).Perm (List.range clause.reads)
  calls : (ordinals 2 clause.scheduled).Perm (List.range clause.calls)
  order : ∃ after, Scheduled clause.initialRegisters clause.scheduled after ∧ Covers after clause.outputs

private theorem group_range (kind : Kind) : kind.group < 3 := by cases kind <;> decide

private theorem distinct_slots (premises : List Premise)
    (noRepeats : ∀ group < 3, (ordinals group premises).Nodup) :
    (premises.map Premise.slot).Nodup := by
  induction premises with
  | nil => simp
  | cons first rest ih =>
    have here := noRepeats first.kind.group (group_range first.kind)
    simp only [ordinals,List.filter_cons,beq_self_eq_true,ite_true,List.map_cons,List.nodup_cons] at here
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro duplicate
      obtain ⟨other,inRest,same⟩ := List.mem_map.mp duplicate
      have group : other.kind.group = first.kind.group := congrArg Prod.fst same
      have ordinal : other.ordinal = first.ordinal := congrArg Prod.snd same
      exact here.1 (List.mem_map.mpr ⟨other,List.mem_filter.mpr ⟨inRest,by simp [group]⟩,ordinal⟩)
    · intro group bound
      have unique := noRepeats group bound
      by_cases same : (first.kind.group == group) = true
      · simp only [ordinals,List.filter_cons,same,ite_true,List.map_cons,List.nodup_cons] at unique
        exact unique.2
      · simpa only [ordinals,List.filter_cons,ite_eq_right same] using unique

theorem Qualified.unique_schedule {clause : Clause} (checked : Qualified clause)
    {candidate : List Premise} {after : List String}
    (schedule : Scheduled clause.initialRegisters candidate after)
    (same : clause.scheduled.Perm candidate) : clause.scheduled = candidate := by
  obtain ⟨_,chosen,_⟩ := checked.order
  refine chosen.unique schedule same (distinct_slots _ ?_)
  intro group bound
  have cases : group = 0 ∨ group = 1 ∨ group = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact checked.checks.symm.nodup List.nodup_range
  · exact checked.reads.symm.nodup List.nodup_range
  · exact checked.calls.symm.nodup List.nodup_range

def qualify (clause : Clause) : Except String (PLift (Qualified clause)) := do
  let verify : Except String (PLift (Qualified clause)) := do
    if checks : (ordinals 0 clause.scheduled).Perm (List.range clause.checks) then
      if reads : (ordinals 1 clause.scheduled).Perm (List.range clause.reads) then
        if calls : (ordinals 2 clause.scheduled).Perm (List.range clause.calls) then
          let after ← checkOrder clause.initialRegisters clause.scheduled
          if covered : Covers after.val clause.outputs then
            pure ⟨⟨checks,reads,calls,after.val,after.property,covered⟩⟩
          else throw "unbound output in conclusion"
        else throw "missing or repeated call premise"
      else throw "missing or repeated host premise"
    else throw "missing or repeated guard"
  verify.mapError (fun reason => s!"{clause.label}: {reason}")

/-- RuleC stores a quoted symbol as its decoded text between two quote
characters. This retains the distinction between symbols and literals. -/
def quotedSymbol (text : String) : SExpr := .atom ("\"" ++ text ++ "\"")

def scopedName (slot : Nat) : SExpr := .list [.atom "@native-scope-slot", .atom (toString slot)]

structure Mode where
  name : String
  inputs : Nat
  outputs : Nat
  nondet : Bool
  assumptionOffset : Option Nat := none

structure Family where
  name : String
  judgment : String

structure WrittenClause where
  label : String
  premises : List SExpr
  mode : String
  arguments : List SExpr

def renameTerms (rename : String → SExpr) : SExpr → SExpr
  | .atom symbol => rename symbol
  | .list parts => .list (parts.map (renameTerms rename))

def call (name : String) (args : List SExpr) : SExpr := .list (.atom name :: args)

def desugar (bound : List String) : SExpr → SExpr
  | .atom name =>
    match bound.idxOf? name with
    | some index => .atom s!"^{index}"
    | none => .atom name
  | .list [.atom name,body] =>
    if name.endsWith "." then call "lam" [desugar ((name.dropEnd 1).toString :: bound) body]
    else if isRegister name then call "@apply" [.atom name,desugar bound body]
    else call name [desugar bound body]
  | .list (.atom name :: parts) =>
    if isRegister name then call "@apply" (.atom name :: parts.map (desugar bound))
    else call name (parts.map (desugar bound))
  | .list parts => .list (parts.map (desugar bound))

def opensWith (declared known : List String) : SExpr → Bool
  | .list (.atom "fresh" :: _) => true
  | .list [.atom name,_,goal] =>
    if (name == "with" || name == "reset") && !declared.contains name then
      opensWith declared known goal
    else known.contains name
  | .list (.atom "each" :: _ :: _ :: goal :: _) =>
    if declared.contains "each" then known.contains "each" else opensWith declared known goal
  | .list (.atom name :: _) => known.contains name
  | _ => false
termination_by premise => sizeOf premise
decreasing_by all_goals simp_wf; omega

/-- Depth is passed only by judgments that can reach a fresh premise.
Each pass discovers all predecessors of the judgments seen so far. -/
def openingModes (modes : List Mode) (rules : List WrittenClause) : List String :=
  (List.range modes.length).foldl (fun known _ =>
    (known ++ (rules.filter (·.premises.any (opensWith (modes.map (·.name)) known))).map (·.mode)).eraseDups) []

structure TableMode where
  name : String
  inputs : Nat
  outputs : Nat
  assumptionOffset : Option Nat := none

def selectTableModes (modes : List Mode) : List TableMode :=
  (modes.filter (·.nondet)).map fun mode => ⟨mode.name, mode.inputs, mode.outputs, mode.assumptionOffset⟩

def depthTerm : Nat → SExpr
  | 0 => .atom "$d_"
  | d + 1 => call "s" [depthTerm d]

def withDepth (opening : List String) (mode : String) (depth : Nat) (args : List SExpr) : List SExpr :=
  if opening.contains mode then depthTerm depth :: args else args

def closeReferences (abstracted : List (String × String)) : SExpr → SExpr
  | .list [.atom "lam",.list [.atom "@apply",.atom capture,.atom "^0"]] =>
    match abstracted.lookup capture with
    | some register => call "lam" [call "@text" [.atom register]]
    | none => call "lam" [call "@apply" [.atom capture,.atom "^0"]]
  | .list children => .list (children.map (closeReferences abstracted))
  | atom => atom

structure Prepared where
  checks : Array Premise := #[]
  reads : Array Premise := #[]
  calls : Array Premise := #[]
  abstracted : List (String × String) := []
  freshNames : Nat := 0

def instantiate (env : List (String × SExpr)) (abstracted : List (String × String)) (term : SExpr) : SExpr :=
  closeReferences abstracted (renameTerms (fun name => (env.lookup name).getD (.atom name)) (desugar [] term))

def familyIndex (families : List Family) (name : String) : Except String Nat :=
  match families.findIdx? (·.name == name) with
  | some index => pure index
  | none => throw s!"unknown assumption family {name}"

def assumption (modes : List Mode) (families : List Family) (env : List (String × SExpr))
    (abstracted : List (String × String)) (fact : SExpr) : Except String ScopeChange := do
  let .list (.atom name :: args) := fact | throw "expected an assumption family application"
  let slot ← familyIndex families name
  let some family := families[slot]? | throw "missing assumption family declaration"
  let some mode := modes.find? (·.name == family.judgment) | throw s!"{name}: missing family judgment"
  unless mode.inputs + mode.outputs == args.length do throw s!"{name}: invalid assumption width"
  let operands := args.map (instantiate env abstracted)
  return .assume slot family.judgment (operands.take mode.inputs) (operands.drop mode.inputs)

def leaf (modes : List Mode) (opening : List String) (headNames : List String)
    (depth : Nat) (env : List (String × SExpr)) (scope : List ScopeChange)
    (premise : SExpr) (body : Prepared) : Except String Prepared := do
  let .list (.atom name :: args) := desugar [] premise | throw "expected premise application"
  let args := args.map (renameTerms (fun name => (env.lookup name).getD (.atom name)))
  if !scope.isEmpty && !(modes.any (·.name == name)) then throw "a scoped premise must call a judgment"
  if name == "check" then
    let [.list [.atom op,left,right]] := args | throw "expected two operand guard"
    unless op == "=" || op == "/=" do throw "unknown comparison in private evaluator"
    return {body with checks := body.checks.push ⟨.check,body.checks.size,op,[left,right],[],[]⟩}
  if name == "closed-miss" then
    unless args.length == 1 do throw "invalid root probe operands"
    return {body with reads := body.reads.push ⟨.host,body.reads.size,name,args,[],[]⟩}
  let some mode := modes.find? (·.name == name) | throw s!"unrecognized private judgment {name}"
  unless mode.inputs + mode.outputs == args.length do throw s!"{name}: invalid premise width"
  let arguments := args.take mode.inputs |>.map (closeReferences body.abstracted)
  let mut outputs := #[]
  let mut calls := body.calls
  let mut closings : Array Premise := #[]
  let mut extra : List (String × String) := []
  for result in args.drop mode.inputs do
    if let .list [.atom "@apply",.atom capture,target@(.list (.atom "fv" :: _))] := result then
      if depth > 0 && isRegister capture && !isWildcard capture && !headNames.contains capture then
        let opened := s!"$native-raw-{calls.size + closings.size}"
        let stored := (extra.lookup capture).getD s!"$native-closed-{calls.size + closings.size}"
        outputs := outputs.push (.atom opened)
        extra := (capture,stored) :: extra
        closings := closings.push ⟨.close,calls.size + closings.size + 1,"abs",[target,.atom opened],[.atom stored],[]⟩
        continue
    outputs := outputs.push result
  calls := calls.push ⟨if mode.nondet then .search else .call,calls.size,name,
    withDepth opening name depth arguments,outputs.toList,scope⟩
  return {body with calls := calls ++ closings,abstracted := extra ++ body.abstracted}

def prepare (modes : List Mode) (families : List Family) (opening : List String) (headNames : List String)
    (depth : Nat) (env : List (String × SExpr)) (scope : List ScopeChange)
    (premise : SExpr) (body : Prepared) : Except String Prepared := do
  match premise with
  | .list (.atom "fresh" :: .atom capture :: goals) =>
    let (name,starting) := if families.isEmpty then (depthTerm depth,body)
      else (scopedName body.freshNames,{body with freshNames := body.freshNames + 1})
    let replacement := call "fv" [call "lv" [name]]
    goals.attach.foldlM (fun prepared goal => prepare modes families opening headNames (depth+1)
      ((capture,replacement) :: env) scope goal.val prepared) starting
  | .list [.atom "with",fact,goal] =>
    if modes.any (·.name == "with") then leaf modes opening headNames depth env scope premise body
    else
      let change ← assumption modes families env body.abstracted fact
      prepare modes families opening headNames depth env (scope ++ [change]) goal body
  | .list [.atom "reset",.list names,goal] =>
    if modes.any (·.name == "reset") then leaf modes opening headNames depth env scope premise body
    else
      let slots ← names.mapM fun term => do
        let .atom name := term | throw "reset expects assumption family names"
        familyIndex families name
      prepare modes families opening headNames depth env (if slots.isEmpty then scope else scope ++ [.reset slots]) goal body
  | _ => leaf modes opening headNames depth env scope premise body
termination_by sizeOf premise
decreasing_by
  all_goals first
    | have smaller := List.sizeOf_lt_of_mem goal.property; simp_wf; omega
    | simp_wf; omega

def clausePlan (modes : List Mode) (families : List Family) (opening : List String) (rule : WrittenClause) : Except String Clause := do
  let some mode := modes.find? (·.name == rule.mode) | throw s!"{rule.label}: unknown conclusion judgment"
  unless rule.arguments.length == mode.inputs + mode.outputs do throw s!"{rule.label}: invalid conclusion arity"
  let inputs := withDepth opening mode.name 0 (rule.arguments.take mode.inputs |>.map (desugar []))
  let source := rule.arguments ++ rule.premises
  if (source.flatMap registers).any (·.startsWith "$native-") then throw s!"{rule.label}: reserved local name"
  let body ← rule.premises.foldlM (fun current premise =>
    prepare modes families opening (bindings inputs) 0 [] [] premise current) {}
  let outputs := (rule.arguments.drop mode.inputs).map (fun expr => closeReferences body.abstracted (desugar [] expr))
  return ⟨rule.label,mode.name,inputs,body.checks.size,body.reads.size,body.calls.size,
    body.checks.toList ++ body.reads.toList ++ body.calls.toList,outputs,body.freshNames⟩

structure ClauseShape where
  mode : String
  inputs : List SExpr
  premises : List Premise
  outputs : List SExpr
  freshNames : Nat
  deriving DecidableEq

/-- Put premises in their original slots and assign a canonical local
register on first occurrence. A wildcard carries no binding. -/
def Clause.shape (clause : Clause) : ClauseShape :=
  let premises := clause.scheduled.mergeSort (fun a b =>
    a.kind.group < b.kind.group || (a.kind.group == b.kind.group && a.ordinal ≤ b.ordinal))
  let vars := bindings (clause.inputs ++ premises.flatMap (fun p => p.requiredInputs ++ p.outputs) ++ clause.outputs)
    |>.eraseDups
  let canonical := renameTerms (fun symbol =>
    if isWildcard symbol then .atom "$_"
    else match vars.idxOf? symbol with | some i => .atom s!"${i}" | none => .atom symbol)
  ⟨clause.mode,clause.inputs.map canonical,
    premises.map (fun p => {p with
      inputs := p.inputs.map canonical
      outputs := p.outputs.map canonical
      scope := p.scope.map (·.mapTerms canonical)}),
    clause.outputs.map canonical,clause.freshNames⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule
