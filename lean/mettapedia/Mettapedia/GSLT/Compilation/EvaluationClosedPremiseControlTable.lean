module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremisePrefixEmission
public import Mettapedia.GSLT.Compilation.EvaluationGuardedAuthoredFrames

/-! # The control table of an authored closed-step strategy

Each constructor has a visit sequence and one terminal instruction.
Ordinary roots retain every hit. A value either returns, or attempts its
root with a closed miss wired to the source constructor. The raw prefix,
frame rows and publication rows are generated from these same declarations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Installation
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationMachineLowering
open EvaluationStructuralValues
open Control.LocalStrategy (Item candidateAt)
open ConstructorEquality.Wire (signature ordinarySort)

namespace ControlTable
open EvaluationStructuralValues.Physical (Port portIndices emitTransfer emitFrameRows)
open EvaluationMachineLowering.Administration (whole haltTransfer)
open Reference.Frames (Plan readPlan readVisit readPorts)

inductive Terminal where
  | ordinary
  | returns
  | guarded
  deriving DecidableEq

structure ConstructorPlan (g : GrammarRule) where
  ports : List (Port g)
  fieldSorts : List String
  terminal : Terminal

protected def terminalFor (p : EvaluationLocalWords.Program) (mode : String) (values : EvaluationStructuralValues.Code)
    (g : GrammarRule) (plan : Plan p mode g.label) (ps : List (Port g)) : Except String Terminal := do
  match values.fields g.label with
  | none =>
    if plan.ending = [.root] then return .ordinary
    else throw s!"{g.label}: a nonvalue needs a terminal root attempt"
  | some required =>
    unless (portIndices ps).Perm required do throw s!"{g.label}: the visits differ from the required value fields"
    let candidates := p.presentation.rewrites.filter (candidateAt g.label)
    if plan.ending.isEmpty || candidates.isEmpty then return .returns
    else if candidates.any (fun r => !r.premises.isEmpty) then return .guarded
    else throw s!"{g.label}: this value root needs the equation-free pattern complement or comparison lowering"
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (terminalFor)

def readConstructor (p : EvaluationLocalWords.Program) (mode : String) (values : EvaluationStructuralValues.Code)
    (g : GrammarRule) : Except String (ConstructorPlan g) := do
  let plan ← readPlan p mode g.label
  let some ps := plan.visits.mapM (readVisit g) | throw s!"{g.label}: the named visits must select ordinary fields"
  let some fields := g.params.mapM ordinarySort | throw s!"{g.label}: the closed-step constructor signature requires base-sorted fields"
  let action ← terminalFor p mode values g plan ps
  return ⟨ps,fields,action⟩

def terminalStage (n : Layout) (g : GrammarRule) (ps : List (Port g)) : String :=
  if ps.isEmpty then n.eval g.category else n.reduce g.category

def emitValueRow (n : Layout) (g : GrammarRule) (ps : List (Port g)) : RewriteRule :=
  emitTransfer n g (g.label ++ "/cekVal") (whole (terminalStage n g ps) g n.forbidden)
    (whole (n.ret g.category) g n.forbidden)

def emitHaltRow (n : Layout) (sort : String) : RewriteRule :=
  haltTransfer n sort (sort ++ "/cekHalt") "cekV" [("cekV",.base sort)]

def terminalRows {l : LanguageDef.Source} (source : ClosedPremises.Program l) (g : GrammarRule) (plan : ConstructorPlan g) : List RewriteRule :=
  let stage := terminalStage NativeTable.layout g plan.ports
  match plan.terminal with
  | .ordinary => emitRootHits source stage g.category g.label
  | .returns => [emitValueRow NativeTable.layout g plan.ports]
  | .guarded => emitGuardedBlock source stage g.category g.label plan.fieldSorts

protected def activeSorts (l : LanguageDef.Source) (plans : List (Σ g : GrammarRule, ConstructorPlan g)) : List String :=
  (plans.flatMap (fun ⟨g,plan⟩ =>
    let active := !plan.ports.isEmpty || plan.terminal != .ordinary || l.rewrites.any (candidateAt g.label)
    (if active then [g.category] else []) ++ plan.ports.map Port.sort)).eraseDups
open Mettapedia.GSLT.Compilation.ClosedPremises.Installation.ControlTable (activeSorts)

def frameRows (plans : List (Σ g : GrammarRule, ConstructorPlan g)) : List RewriteRule :=
  plans.flatMap (fun ⟨g,plan⟩ => emitFrameRows NativeTable.layout g plan.ports)

def enclosingRows {l : LanguageDef.Source} (source : ClosedPremises.Program l)
    (plans : List (Σ g : GrammarRule, ConstructorPlan g)) : List RewriteRule :=
  frameRows plans ++ (activeSorts l plans).map (emitHaltRow NativeTable.layout) ++
    plans.flatMap (fun ⟨g,plan⟩ => terminalRows source g plan)

def readPlans (p : EvaluationLocalWords.Program) (mode : String) : Except String (List (Σ g : GrammarRule, ConstructorPlan g)) := do
  let some strategy := p.catalogue.lookup mode | throw s!"unknown strategy {mode}"
  let some values := strategy.values | throw s!"{mode} uses normal-form completion"
  p.presentation.terms.mapM fun g => do
    unless (strategy.rows.lookup g.label).isSome do throw s!"{g.label}: missing resolved strategy word"
    return ⟨g,←readConstructor p mode values g⟩

/-- Produce the entire CEK rule table from the authored constructor plans.
The table requires no rows from a native engine export. -/
def emitTable (p : EvaluationLocalWords.Program) (mode theory : String)
    (source : ClosedPremises.Program p.presentation) : Except String NativeTable.Table := do
  let plans ← readPlans p mode
  return ⟨theory,emitRawRows p.presentation ++ enclosingRows source plans⟩

def emitPacket (p : EvaluationLocalWords.Program) (mode theory : String) : Except String Wire.Packet := do
  let source ← SourceTyping.check p.presentation
  let table ← emitTable p mode theory source.program
  let some packet := Wire.withClosedService p mode source.program table
    | throw s!"{mode} has no closed-step service for its selected roots"
  return packet

def TerminalMeaning (l : LanguageDef.Source) (values : EvaluationStructuralValues.Code) (g : GrammarRule)
    (ending : Control.LocalStrategy.Word) (ps : List (Port g)) (action : Terminal) : Prop :=
  let candidates := l.rewrites.filter (candidateAt g.label)
  match values.fields g.label with
  | none => action = .ordinary ∧ ending = [.root]
  | some required => (portIndices ps).Perm required ∧
      match action with
      | .returns => ending = [] ∨ candidates = []
      | .guarded => ending = [.root] ∧ candidates.any (fun r => !r.premises.isEmpty) = true
      | .ordinary => False

theorem terminalFor_iff {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule}
    {values : EvaluationStructuralValues.Code} {plan : Plan p mode g.label} {ps : List (Port g)} {action : Terminal} :
    terminalFor p mode values g plan ps = .ok action ↔
      TerminalMeaning p.presentation values g plan.ending ps action := by
  cases read : values.fields g.label with
  | none =>
    by_cases atRoot : plan.ending = [.root]
    · cases action <;> simp [terminalFor,TerminalMeaning,read,atRoot,pure,Except.pure]
    · simp [terminalFor,TerminalMeaning,read,atRoot]
  | some required =>
    by_cases same : (portIndices ps).Perm required
    · rcases plan.terminal with empty | root
      · cases action <;> simp [terminalFor,TerminalMeaning,read,same,empty,pure,Except.pure]
      · by_cases anyRule : p.presentation.rewrites.filter (candidateAt g.label) = []
        · cases action <;> simp [terminalFor,TerminalMeaning,read,same,root,anyRule,pure,Except.pure]
        · by_cases guard : (p.presentation.rewrites.filter (candidateAt g.label)).any (fun r => !r.premises.isEmpty) = true
          · cases action <;> simp [terminalFor,TerminalMeaning,read,same,root,anyRule,guard,pure,Except.pure]
          · cases action <;> simp [terminalFor,TerminalMeaning,read,same,root,anyRule,guard]
    · simp [terminalFor,TerminalMeaning,read,same,bind,Except.bind]

theorem readConstructor_iff {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule}
    {values : EvaluationStructuralValues.Code} {result : ConstructorPlan g} :
    readConstructor p mode values g = .ok result ↔
      ∃ plan : Plan p mode g.label, readPlan p mode g.label = .ok plan ∧
        readPorts p mode g = some result.ports ∧ g.params.mapM ordinarySort = some result.fieldSorts ∧
        TerminalMeaning p.presentation values g plan.ending result.ports result.terminal := by
  cases word : readPlan p mode g.label with
  | error msg => simp [readConstructor,word,bind,Except.bind]
  | ok plan =>
    cases visits : plan.visits.mapM (readVisit g) with
    | none => simp [readConstructor,word,visits,readPorts,Except.toOption,bind,Except.bind]
    | some ps =>
      cases fields : g.params.mapM ordinarySort with
      | none => simp [readConstructor,word,visits,fields,readPorts,Except.toOption,bind,Except.bind]
      | some sorts =>
        cases final : terminalFor p mode values g plan ps with
        | error msg =>
          constructor
          · simp [readConstructor,word,visits,fields,final,bind,Except.bind]
          · rintro ⟨q,read,ports,ctx,meaning⟩
            have same : q = plan := Except.ok.inj read.symm
            subst q
            have ports_eq : ps = result.ports := by simpa [readPorts,word,visits,Except.toOption] using ports
            have found : terminalFor p mode values g plan ps = .ok result.terminal :=
              terminalFor_iff.mpr (ports_eq.symm ▸ meaning)
            rw [final] at found
            contradiction
        | ok action =>
          constructor
          · intro installed_
            obtain rfl : (⟨ps,sorts,action⟩ : ConstructorPlan g) = result := by
              simpa [readConstructor,word,visits,fields,final,bind,Except.bind,pure,Except.pure] using installed_
            exact ⟨plan,rfl,by simp [readPorts,word,visits,Except.toOption],rfl,terminalFor_iff.mp final⟩
          · rintro ⟨q,read,ports,ctx,meaning⟩
            have same : q = plan := Except.ok.inj read.symm
            subst q
            have ports_eq : ps = result.ports := by simpa [readPorts,word,visits,Except.toOption] using ports
            have action_eq := Except.ok.inj (final.symm.trans (terminalFor_iff.mpr (ports_eq.symm ▸ meaning)))
            have same : (⟨ps,sorts,action⟩ : ConstructorPlan g) = result := by
              rw [ports_eq,Option.some.inj ctx,action_eq]
            simp only [readConstructor,word,visits,fields,bind,Except.bind,final,pure,Except.pure,same]

theorem readPlans_declarations {p : EvaluationLocalWords.Program} {mode : String}
    {plans : List (Σ g : GrammarRule, ConstructorPlan g)} (read : readPlans p mode = .ok plans) :
    plans.map Sigma.fst = p.presentation.terms ∧
      ∃ strategy values, p.catalogue.lookup mode = some strategy ∧ strategy.values = some values ∧
        ∀ entry ∈ plans, (strategy.rows.lookup entry.1.label).isSome = true ∧
          readConstructor p mode values entry.1 = .ok entry.2 := by
  cases selection : p.catalogue.lookup mode with
  | none => simp [readPlans,selection] at read
  | some strategy =>
    cases classes : strategy.values with
    | none => simp [readPlans,selection,classes] at read
    | some values =>
      let step (g : GrammarRule) : Except String (Σ g : GrammarRule, ConstructorPlan g) := do
        unless (strategy.rows.lookup g.label).isSome do throw s!"{g.label}: missing resolved strategy word"
        return ⟨g,←readConstructor p mode values g⟩
      have mapped : p.presentation.terms.mapM step = .ok plans := by
        simpa [readPlans,selection,classes,step] using read
      have head (g e) (read : step g = .ok e) : e.1 = g ∧ (strategy.rows.lookup e.1.label).isSome = true ∧
          readConstructor p mode values e.1 = .ok e.2 := by
        by_cases present : (strategy.rows.lookup g.label).isSome = true
        · cases one : readConstructor p mode values g with
          | error msg => simp [step,present,one,bind,Except.bind] at read
          | ok plan =>
            obtain rfl : (⟨g,plan⟩ : Σ c : GrammarRule, ConstructorPlan c) = e := by
              simpa [step,present,one,bind,Except.bind,pure,Except.pure] using read
            exact ⟨rfl,present,one⟩
        · simp [step,present,bind,Except.bind,throw] at read
      have each {gs : List GrammarRule} {out} (all : gs.mapM step = .ok out) :
          out.map Sigma.fst = gs ∧ ∀ e ∈ out, (strategy.rows.lookup e.1.label).isSome = true ∧
            readConstructor p mode values e.1 = .ok e.2 := by
        induction gs generalizing out with
        | nil => cases all; simp
        | cons g gs ih =>
          cases one : step g with
          | error msg => simp [List.mapM_cons,one,bind,Except.bind] at all
          | ok e =>
            cases tail : gs.mapM step with
            | error msg => simp [List.mapM_cons,one,tail,bind,Except.bind] at all
            | ok es =>
              obtain rfl : e::es = out := by simpa [List.mapM_cons,one,tail,bind,Except.bind,pure,Except.pure] using all
              obtain ⟨key,seen,typed⟩ := head g e one
              obtain ⟨keys,later⟩ := ih tail
              refine ⟨by simp [key,keys],fun item inside => ?_⟩
              rcases List.mem_cons.mp inside with rfl | mem
              · exact ⟨seen,typed⟩
              · exact later item mem
      obtain ⟨keys,covered⟩ := each mapped
      exact ⟨keys,strategy,values,rfl,classes,covered⟩

/-- A list of source plans characterized by their visits and terminal
meanings can always be read by the table emitter. -/
theorem readPlans_of_declarations {p : EvaluationLocalWords.Program} {mode : String}
    {strategy : EvaluationLocalWords.Resolved} {values : EvaluationStructuralValues.Code}
    (selected : p.catalogue.lookup mode = some strategy) (valueCode : strategy.values = some values)
    {plans : List (Σ g : GrammarRule, ConstructorPlan g)} (keys : plans.map Sigma.fst = p.presentation.terms)
    (words : ∀ e ∈ plans, (strategy.rows.lookup e.1.label).isSome = true ∧
      ∃ plan : Plan p mode e.1.label,
        readPlan p mode e.1.label = .ok plan ∧ readPorts p mode e.1 = some e.2.ports ∧
        e.1.params.mapM ordinarySort = some e.2.fieldSorts ∧
        TerminalMeaning p.presentation values e.1 plan.ending e.2.ports e.2.terminal) :
    readPlans p mode = .ok plans := by
  let step (g : GrammarRule) : Except String (Σ g : GrammarRule, ConstructorPlan g) := do
    unless (strategy.rows.lookup g.label).isSome do throw s!"{g.label}: missing resolved strategy word"
    return ⟨g,←readConstructor p mode values g⟩
  have localPlan (e) (mem : e ∈ plans) : step e.1 = .ok e := by
    obtain ⟨exists_,meaning⟩ := words e mem
    have reads := readConstructor_iff.mpr meaning
    simp [step,exists_,reads,bind,Except.bind,pure,Except.pure]
  have ordered {es : List (Σ g : GrammarRule, ConstructorPlan g)}
      (each : ∀ e ∈ es, step e.1 = .ok e) :
      (es.map Sigma.fst).mapM step = .ok es := by
    induction es with
    | nil => rfl
    | cons e rest ih =>
      simp [List.mapM_cons,each e List.mem_cons_self,ih (fun e mem => each e (List.mem_cons_of_mem _ mem)),
        bind,Except.bind,pure,Except.pure]
  simpa [readPlans,selected,valueCode,←keys,step] using ordered localPlan

end ControlTable
end Mettapedia.GSLT.Compilation.ClosedPremises.Installation
