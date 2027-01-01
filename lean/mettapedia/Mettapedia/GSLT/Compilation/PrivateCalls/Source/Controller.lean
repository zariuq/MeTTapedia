module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredPrivateCalls
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCompletion
import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage

@[expose] public section

/-! # A private call controller for named local evaluation

The evaluator calls each operand at its declared sort. A root request
supplies individual rewrite occurrences when its ordered menu closes.
A completed empty menu has a private miss reply. An unfinished menu has
no reply and leaves the caller waiting.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises.CallReturn
open EvaluationStructuralValues.Physical (Port)
open EvaluationAuthoredPrivateCalls (Operands VisitsWith bodyWith)
open PrivateCalls.Source.RootCalls (Answer completedAt)
open ClosedPremises.Reference.Frames (Plan LocalVisits readPlan readPorts)
open ConstructorEquality (Object)
open ConstructorEquality.Wire (signature)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)
open ClosedPremises.Reference.Frames (declared_row signature_decl)

inductive Request where
  | evaluate (mode sort : String) (term : Pattern)
  | root (term : Pattern)

inductive Reply where
  | value (term : Pattern)
  | reduct (receipt : Answer)
  | closedMiss

inductive RuleId where
  | start
  | hit (ordinal : Nat)
  | miss

abbrev Code := Body Request Reply Empty
abbrev ControllerProgram := Program Request Reply Empty RuleId
abbrev Events := List (Event Request Reply Empty RuleId)

def readValue : Reply → Option Pattern
  | .value term => some term
  | _ => none

def fieldRequest {g : GrammarRule} (mode : String) (port : Port g) (args : Operands g) : Request :=
  .evaluate mode port.sort (args port.index)

def accept (p : EvaluationLocalWords.Program) (mode : String) (t : Pattern) : Code :=
  if p.interface.accepts mode t then .yield (.value t) else .refuse

def continueAt (mode sort : String) (t : Pattern) : Code :=
  .invoke (.evaluate mode sort t) fun
    | .value v => .yield (.value v)
    | _ => .refuse

def afterRoot (p : EvaluationLocalWords.Program) (mode sort : String) (t : Pattern) : Reply → Code
  | .reduct (_,changed) => continueAt mode sort changed
  | .closedMiss => accept p mode t
  | .value _ => .refuse

/-- Continue evaluation only after receiving a selected source contraction.
The value rule is consulted after a closed miss or at the end of a word
that calls for no root attempt. -/
def terminalCode (p : EvaluationLocalWords.Program) (mode sort : String) (tryRoot : Bool)
    (t : Pattern) : Code :=
  if tryRoot then .invoke (.root t) (afterRoot p mode sort t) else accept p mode t

def termOf {g : GrammarRule} (args : Operands g) : Pattern := .apply g.label (List.ofFn args)

def constructorBody {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule}
    (plan : Plan p mode g.label) (ports : List (Port g)) (args : Operands g) : Code :=
  bodyWith (fieldRequest mode) readValue
    (fun after => terminalCode p mode g.category (!plan.ending.isEmpty) (termOf after)) ports args

protected def toOperands {g : GrammarRule} (xs : List Pattern) (arity : xs.length = g.params.length) :
    Operands g :=
  fun i => xs[i.cast arity.symm]

open Controller (toOperands)

private theorem toOperands_ofFn {g : GrammarRule} (args : Operands g)
    (arity : (List.ofFn args).length = g.params.length) :
    toOperands (g := g) (List.ofFn args) arity = args := by
  funext i
  simp [toOperands]

protected theorem termOf_toOperands {g : GrammarRule} (xs : List Pattern) (arity : xs.length = g.params.length) :
    termOf (toOperands (g := g) xs arity) = .apply g.label xs := by
  unfold termOf
  congr 1
  apply List.ext_getElem
  · simp [←arity]
  · intro i left right
    simp [toOperands]

open Controller (termOf_toOperands)

structure Subject (p : EvaluationLocalWords.Program) (sort : String) (t : Pattern) where
  constructor : GrammarRule
  member : constructor ∈ p.presentation.terms
  category : constructor.category = sort
  args : Operands constructor
  subject : termOf args = t

protected def readConstructor (p : EvaluationLocalWords.Program) (sort head : String) (xs : List Pattern) :
    Except String (Subject p sort (.apply head xs)) := do
  match declared : p.presentation.terms.filter (fun row => row.label == head) with
  | [g] =>
    have chosen : g ∈ p.presentation.terms.filter (fun row => row.label == head) := by simp [declared]
    have member := (List.mem_filter.mp chosen).1
    have label := (List.mem_filter.mp chosen).2
    if category : g.category = sort then
      if arity : xs.length = g.params.length then
        have subject := (termOf_toOperands xs arity).trans
          (congrArg (fun name => Pattern.apply name xs) (beq_iff_eq.mp label))
        return ⟨g,member,category,toOperands xs arity,subject⟩
      else throw s!"{head}: expected {g.params.length} operands"
    else throw s!"{head}: constructor declaration is not at sort {sort}"
  | _ => throw s!"{head}: expected one constructor declaration"

open Controller (readConstructor)

def readSubject (p : EvaluationLocalWords.Program) (sort : String) (t : Pattern) : Except String (Subject p sort t) :=
  match t with
  | .apply head xs => readConstructor p sort head xs
  | _ => .error "evaluation requires a constructor subject"

structure Input (p : EvaluationLocalWords.Program) (mode sort : String) (t : Pattern) extends Subject p sort t where
  plan : Plan p mode constructor.label
  ports : List (Port constructor)
  visits : readPorts p mode constructor = some ports

def Input.body {p mode sort t} (input : Input p mode sort t) : Code :=
  constructorBody input.plan input.ports input.args

protected def readInput (p : EvaluationLocalWords.Program) (mode sort : String) (t : Pattern) :
    Except String (Input p mode sort t) :=
  if (p.catalogue.lookup mode).isSome then do
    let subject ← readSubject p sort t
    let plan ← readPlan p mode subject.constructor.label
    match selected : readPorts p mode subject.constructor with
    | some ports => return ⟨subject,plan,ports,selected⟩
    | none => throw s!"{subject.constructor.label}: could not read the field visits"
  else .error s!"unknown strategy {mode}"

open Controller (readInput)

def compile (p : EvaluationLocalWords.Program) (mode sort : String) (t : Pattern) : Except String Code :=
  (readInput p mode sort t).map Input.body

theorem compile_spec {p mode sort t b} (compiled : compile p mode sort t = .ok b) :
    ∃ input : Input p mode sort t, input.body = b := by
  cases read : readInput p mode sort t with
  | error msg => simp [compile,read,Except.map] at compiled
  | ok input => exact ⟨input, by simpa [compile,read,Except.map] using compiled⟩

def rootReplies {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) (depth : Nat) (t : Pattern) :
    List (RuleId × Reply) :=
  match completedAt qualified depth t with
  | none => []
  | some [] => [(.miss,.closedMiss)]
  | some answers => answers.zipIdx.map fun (answer,ordinal) => (.hit ordinal,.reduct answer)

/-- A completed service always sends a reply, including a certified miss.
A depth cut cannot create that reply. -/
theorem rootReplies_empty_iff {l : LanguageDef.Source} (qualified : ClosedPremises.Program l) (depth : Nat)
    (t : Pattern) : rootReplies qualified depth t = [] ↔ depth < sourceHeight t := by
  by_cases enough : sourceHeight t ≤ depth
  · have closed : completedAt qualified depth t = some (EvaluationPremiseMachine.run (EvaluationPremiseMachine.table l) t) :=
      (PrivateCalls.Source.RootCalls.completedAt_iff qualified).mpr ⟨enough,rfl⟩
    rw [rootReplies,closed]
    cases EvaluationPremiseMachine.run (EvaluationPremiseMachine.table l) t <;> simp [Nat.not_lt.mpr enough]
  · simp [rootReplies,completedAt,enough,Nat.lt_of_not_ge enough]

def entries (p : EvaluationLocalWords.Program) (qualified : ClosedPremises.Program p.presentation)
    (depth : Pattern → Nat) : Request → List (RuleId × Code)
  | .evaluate mode sort t => ((compile p mode sort t).toOption.map (fun b => (RuleId.start,b))).toList
  | .root t => (rootReplies qualified (depth t) t).map fun (id,reply) => (id,.yield reply)

def controller (p : EvaluationLocalWords.Program) (qualified : ClosedPremises.Program p.presentation)
    (depth : Pattern → Nat) : ControllerProgram where
  entry q id b := (id,b) ∈ entries p qualified depth q
  holds := Empty.elim

theorem readSubject_constructor {p : EvaluationLocalWords.Program} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) (args : Operands g) :
    readSubject p g.category (termOf args) = .ok ⟨g,member,rfl,args,rfl⟩ := by
  simp only [readSubject,termOf,readConstructor]
  split
  · rename_i selected eq
    have same : selected = g := List.cons.inj (eq.symm.trans (declared_row member)) |>.1
    subst selected
    simp [toOperands_ofFn,pure,Except.pure]
  · rename_i h
    exact False.elim (h g (declared_row member))

theorem compile_constructor {p : EvaluationLocalWords.Program} {mode : String} (source : LocalVisits p mode)
    {g : GrammarRule} (member : g ∈ p.presentation.terms) (plan : Plan p mode g.label)
    {ports : List (Port g)} (read : readPorts p mode g = some ports) (args : Operands g) :
    compile p mode g.category (termOf args) = .ok (constructorBody plan ports args) := by
  let shape : Subject p g.category (termOf args) := ⟨g,member,rfl,args,rfl⟩
  let expected : Input p mode g.category (termOf args) := ⟨shape,plan,ports,read⟩
  have known : readInput p mode g.category (termOf args) = .ok expected := by
    simp only [readInput,source.1,ite_true,readSubject_constructor member args,plan.read,bind,Except.bind]
    split
    · rename_i chosen eq
      obtain rfl : chosen = ports := Option.some.inj (eq.symm.trans read)
      rfl
    · rename_i absent
      have impossible : (none : Option (List (Port g))) = some ports := absent.symm.trans read
      cases impossible
  simp only [compile,known]
  rfl

/-- The controller emits an evaluation entry for every constructor in
the independently admitted named visit class. -/
theorem constructor_coverage {p : EvaluationLocalWords.Program} {mode : String} (source : LocalVisits p mode)
    {g : GrammarRule} (member : g ∈ p.presentation.terms) (args : Operands g) :
    ∃ b, compile p mode g.category (termOf args) = .ok b := by
  obtain ⟨plan,_⟩ := source.2 g member
  obtain ⟨ports,_,read⟩ := source.ports member plan
  exact ⟨constructorBody plan ports args,compile_constructor source member plan read args⟩

theorem subject_coverage {p : EvaluationLocalWords.Program}
    {sort : String} {t : Pattern} (typed : Object (signature p.presentation) sort t) :
    ∃ subject, readSubject p sort t = .ok subject := by
  cases typed with
  | @app head _ fields args decl children =>
    obtain ⟨g,member,label,category,sorts⟩ := signature_decl decl
    have length : args.length = g.params.length := children.length.trans
      (Mettapedia.Data.List.option_mapM_forall₂ _ _ _ sorts).length_eq.symm
    have decoded := (termOf_toOperands args length).trans (congrArg (fun name => Pattern.apply name args) label)
    rw [←category,←decoded]
    exact ⟨_,readSubject_constructor member _⟩

theorem typed_coverage {p : EvaluationLocalWords.Program} {mode : String} (source : LocalVisits p mode)
    {sort : String} {t : Pattern} (typed : Object (signature p.presentation) sort t) :
    ∃ b, compile p mode sort t = .ok b := by
  obtain ⟨subject,_⟩ := subject_coverage typed
  obtain ⟨code,built⟩ := constructor_coverage source subject.member subject.args
  exact ⟨code,(congrArg₂ (compile p mode) subject.category.symm subject.subject.symm).trans built⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.Controller
