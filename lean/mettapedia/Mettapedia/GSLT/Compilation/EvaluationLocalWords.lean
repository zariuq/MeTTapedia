module

public import Mettapedia.GSLT.Control.LocalStrategyWords
public import Mettapedia.GSLT.Control.LocalStrategyRootMenus
public import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
public import Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
public import Mettapedia.GSLT.Compilation.EvaluationScopedPremiseDescent

/-! # Named local strategies over an authored constructor presentation

A declaration may revisit a field, switch to a subsidiary strategy, and
try the root between fields. The canonical replacement map inspects
constructor patterns at every depth of each left side. A recursive value
declaration supplies the default demand for its own data fields.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Item Place Language)
open Control.AuthoredEvaluation.Named (parameters ValuePatterns)
open Control.LocalStrategy (Word Declaration namedSlot explain)

def place (l : LanguageDef.Source) (t : Pattern) (field : String) :
    Option {x : Place Pattern // x.put x.child = t} :=
  match t with
  | .apply head args => do
    let ps ← (parameters l head).toOption
    let i ← namedSlot ps field
    if inRange : i.val < args.length then
      let x := args[i.val]
      let put (v : Pattern) := Pattern.apply head (args.set i.val v)
      have restore : put x = .apply head args := by simp [put,x]
      match ps.get i with
      | .simple .. => return ⟨⟨x,put⟩,restore⟩
      | .abstractionNamed .. =>
        match eq : x with
        | .lambda display body => return ⟨⟨body,fun b => put (.lambda display b)⟩,(congrArg put eq.symm).trans restore⟩
        | _ => none
      | .multiAbstractionNamed .. =>
        match eq : x with
        | .multiLambda arity labels body => return ⟨⟨body,fun b => put (.multiLambda arity labels b)⟩,(congrArg put eq.symm).trans restore⟩
        | _ => none
    else none
  | _ => none

structure Resolved where
  rows : List (String × Word)
  values : Option EvaluationStructuralValues.Code

def checkedSlot (owner head : String) (ps : List TermParam) (field : String) :
    Except String (Fin ps.length) :=
  match namedSlot ps field with
  | some i => .ok i
  | none =>
    if ps.any (fun p => p.bodyName == field) then .error s!"{owner}: ambiguous field {head}.{field}"
    else .error s!"{owner}: unknown field {head}.{field}"

def resolve (l : LanguageDef.Source) (all : List String) (d : Declaration) : Except String Resolved := do
  if !(d.rows.map Prod.fst).Nodup then throw s!"{l.name}.{d.key}: a constructor has two local strategies"
  for (h,_) in d.rows do
    let _ ← (parameters l h).mapError (fun e => s!"{l.name}.{d.key}: {e}")
  let rows := explain l d
  for (h,word) in rows do
    let ps ← parameters l h
    for item in word do
      if let .guarded g _ _ := item then
        let testedSlot ← checkedSlot (l.name ++ "." ++ d.key) h ps g.field
        let _ ← (parameters l g.head).mapError (fun e => s!"{l.name}.{d.key}: guard on {h}.{g.field}: {e}")
        let some guardHead := l.terms.find? (fun row => row.label == g.head) | throw s!"{l.name}.{d.key}: unknown guard {g.head}"
        if let .base fieldSort := (ps.get testedSlot).typeExpr then
          unless guardHead.category == fieldSort do
            throw s!"{l.name}.{d.key}: {h}.{g.field} has sort {fieldSort}; {g.head} has sort {guardHead.category}"
      let child := match item with | .field key sub | .guarded _ key sub => some (key,sub) | .root => none
      if let some (key,sub) := child then
        let _ ← checkedSlot (l.name ++ "." ++ d.key) h ps key
        if let some k := sub then
          unless k ∈ all do throw s!"{l.name}.{d.key}: {h}.{key} calls unknown strategy {k}"
  let values ← match d.values with
    | none => pure none
    | some vs => do
      let data ← vs.mapM (EvaluationStructuralValues.readValue l)
      if !(data.map Control.AuthoredEvaluation.Order.head).Nodup then throw s!"{l.name}.{d.key}: duplicate value head"
      pure (some ⟨data,[]⟩)
  return ⟨rows,values⟩

/-! A root scan is exact for each admitted presentation. The fast
ordinary scan and the scoped reference enumeration both discharge the
same query to the constructor-word machine. -/
inductive RootScan (l : LanguageDef.Source) where
  | ordinary : EvaluationPremiseMachine.Admitted l → RootScan l
  | captured : EvaluationScopedPremiseDescent.Admitted l → RootScan l

def RootScan.run {l : LanguageDef.Source} (scan : RootScan l) (input : Pattern) : EvaluationPremiseMachine.Answers :=
  match scan with
  | .ordinary _ => EvaluationPremiseMachine.run (EvaluationPremiseMachine.table l) input
  | .captured _ => stepsAt .empty l (LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.sourceHeight input) input

/-- On presentations admitted by the ordinary scanner, both scanners
return the same ordered occurrences, including their witnesses. -/
theorem RootScan.run_eq_ordinary {l : LanguageDef.Source} (scan : RootScan l)
    (admitted : EvaluationPremiseMachine.Admitted l) (input : Pattern) :
    scan.run input = EvaluationPremiseMachine.run (EvaluationPremiseMachine.table l) input := by
  cases scan with
  | ordinary _ => rfl
  | captured _ => exact (EvaluationPremiseMachine.run_word l .empty admitted input _ (Nat.le_refl _)).symm

/-- The selected scanner agrees with ordinary scanning at an unconditional
root, including when scoped premises are used elsewhere in the theory. -/
theorem RootScan.run_eq_of_unconditional {l : LanguageDef.Source} (scan : RootScan l) (input : Pattern)
    (ready : ∀ r ∈ l.rewrites, ∀ b ∈ matchRule r input, r.premises = []) :
    scan.run input = EvaluationPremiseMachine.run (EvaluationPremiseMachine.table l) input := by
  cases scan with
  | ordinary _ => rfl
  | captured _ => exact (EvaluationPremiseMachine.runAt_eq_of_unconditional l .empty _ input ready).symm

structure Source (l : LanguageDef.Source) where
  valid : l.validate = []
  equations : l.isEquationFree = true
  roots : RootScan l

structure Program where
  presentation : LanguageDef.Source
  catalogue : List (String × Resolved)
  source : Source presentation

/-- Resolved evaluation contexts over one declared presentation. A root
attempt can consult a complete scanner or a table with unfinished work. -/
structure Strategies where
  presentation : LanguageDef.Source
  catalogue : List (String × Resolved)
  valid : presentation.validate = []

def Program.strategies (p : Program) : Strategies :=
  ⟨p.presentation, p.catalogue, p.source.valid⟩

def Strategies.word (p : Strategies) (mode : String) (term : Pattern) : Word :=
  match term with
  | .apply head _ => ((p.catalogue.lookup mode).bind (fun table => table.rows.lookup head)).getD [.root]
  | _ => [.root]

def resolveStrategies (l : LanguageDef.Source) (ds : List Declaration) : Except String Strategies := do
  let keys := ds.map Declaration.key
  unless keys.Nodup do throw s!"{l.name}: repeated strategy name"
  let rs ← ds.mapM fun d => do return (d.key,← resolve l keys d)
  if valid : l.validate = [] then
    return ⟨l,rs,valid⟩
  else throw s!"{l.name}: {reprStr l.validate}"

def Strategies.withRootScan (p : Strategies) : Except String Program := do
  let l := p.presentation
  if eqs : l.isEquationFree = true then
    if good : ∀ r ∈ l.rewrites, (EvaluationPremiseMachine.requests? r).isSome = true then
      return ⟨l,p.catalogue,⟨p.valid,eqs,.ordinary good⟩⟩
    else if captured : ∀ r ∈ l.rewrites, EvaluationScopedPremiseDescent.ruleAdmitted r = true then
      return ⟨l,p.catalogue,⟨p.valid,eqs,.captured captured⟩⟩
    else throw s!"{l.name}: local strategy machine requires a complete guest root scan for these premises"
  else throw s!"{l.name}: local strategy machine requires qualified equality for root attempts"

def compile (l : LanguageDef.Source) (ds : List Declaration) : Except String Program := do
  (← resolveStrategies l ds).withRootScan

def Strategies.interface (p : Strategies) (roots : Pattern → List (Witness × Pattern))
    (closed : Pattern → Bool) : Language Pattern String String Witness where
  word := p.word
  locate t f := (place p.presentation t f).map Subtype.val
  readback := by
    intro t f x found
    obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp found
    exact y.property
  hasHead t h := match t with | .apply c _ => c == h | _ => false
  roots := roots
  closed := closed
  accepts m t := (p.catalogue.lookup m).any fun r =>
    r.values.all (fun vs => Control.StructuralValues.recognizes (V := Control.TermView.ofPattern) vs.fields t)

def Program.interface (p : Program) : Language Pattern String String Witness :=
  p.strategies.interface p.source.roots.run (fun _ => true)

/-- Interpret a checked declaration using source witnesses. Each finite run
can consult finitely many witnesses. It can pass an empty root attempt
only when the source has no step at that term. -/
def Strategies.Evaluates (p : Strategies) (environment : Engine.RelationEnv)
    (boundary : InternalBoundaryPolicy) (mode : String) (term : Pattern)
    (history : List Witness) (value : Pattern) : Prop :=
  ∃ roots closed,
    (∀ t (answer : Witness × Pattern), answer ∈ roots t →
      Fixed.StepValid environment p.presentation t answer.1 answer.2 boundary) ∧
    (∀ t, roots t = [] → closed t = true →
      ∀ answer : Witness × Pattern, ¬ Fixed.StepValid environment p.presentation t answer.1 answer.2 boundary) ∧
    Control.LocalStrategy.Evaluates (p.interface roots closed) mode term (p.word mode term) history value

theorem Strategies.evaluates_at_stage_iff (p : Strategies) (environment : Engine.RelationEnv)
    (boundary : InternalBoundaryPolicy) (menus : Nat → Pattern → List (Witness × Pattern))
    (complete : Nat → Pattern → Bool)
    (sound : ∀ k t answer, answer ∈ menus k t →
      Fixed.StepValid environment p.presentation t answer.1 answer.2 boundary)
    (miss : ∀ k t, menus k t = [] → complete k t = true →
      ∀ answer : Witness × Pattern, ¬ Fixed.StepValid environment p.presentation t answer.1 answer.2 boundary)
    (cover : ∀ t (answer : Witness × Pattern),
      Fixed.StepValid environment p.presentation t answer.1 answer.2 boundary →
      ∃ n, ∀ k ≥ n, answer ∈ menus k t)
    (settle : ∀ t, (∀ answer : Witness × Pattern,
      ¬ Fixed.StepValid environment p.presentation t answer.1 answer.2 boundary) →
      ∃ n, ∀ k ≥ n, complete k t = true)
    {mode : String} {term value : Pattern} {history : List Witness} :
    (∃ n, Control.LocalStrategy.Evaluates (p.interface (menus n) (complete n))
      mode term (p.word mode term) history value) ↔ p.Evaluates environment boundary mode term history value :=
  Control.LocalStrategy.evaluates_at_stage_iff (language := p.interface (menus 0) (complete 0))
    (fun t answer => Fixed.StepValid environment p.presentation t answer.1 answer.2 boundary)
    menus complete sound miss cover settle

/-- Compile the terminal instruction of a structural value-return clause.
The scanner is complete on the admitted source fragment. -/
def structuralWord (code : EvaluationStructuralValues.Code) (head : String)
    (fields : List String) : Word :=
  let visits := fields.map (fun field => Item.field field none)
  if (code.fields head).isSome then visits else visits ++ [.root]

def declared (target : String) (l : LanguageDef.Source) (b : Control.AuthoredEvaluation.Named.StrategyBlock) :
    Except String Declaration := do
  match b.directives with
  | .words endOn rows fallback =>
    unless b.target = target do throw s!"strategy expects {b.target}, selected {target}"
    let written := Control.LocalStrategy.expandFallback l rows fallback
    return ⟨b.label,written,if endOn == .normalForm then none else some b.patterns⟩
  | _ =>
    let code ← EvaluationStructuralValues.readCode target l b
    code.checkScope l
    code.checkOrders l
    let mut rs := []
    for g in l.terms do
      let ps ← parameters l g.label
      let fields ← (code.demand.order g.label).mapM fun i =>
        match ps[i]? with
        | some q => pure q.bodyName
        | none => throw s!"{target}.{b.label}: demand outside {g.label}"
      rs := (g.label,structuralWord code g.label fields) :: rs
    return ⟨b.label,rs.reverse,some b.patterns⟩

structure StrategyReference where
  key : String
  caller : Option (String × String × String) := none

def calls (d : Declaration) : List StrategyReference := d.rows.flatMap fun (head,word) =>
  word.filterMap fun item => match item with
    | .field field (some key) | .guarded _ field (some key) => some ⟨key,some (d.key,head,field)⟩
    | _ => none

def StrategyReference.diagnostic (ref : StrategyReference) (error : LanguageDef.ModuleSource.StrategyError) :=
  let site := fun target => match ref.caller with
    | none => target
    | some (caller,head,field) => s!"{target}.{caller} at {head}.{field}"
  match error with
  | .missing target name => s!"{site target}: unknown strategy {name}"
  | .ambiguous target name count => s!"{site target}: ambiguous strategy {name} ({count} declarations)"

/-- Elaborate the chosen theory once for a catalogue of local strategies. -/
def readLocal (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (target : Option String := none) :
    Except String (String × LanguageDef.Source) := do
  let some src := d.atTheory target | throw "no selected theory"
  let l ← (LanguageDef.ModuleSource.elaborate lib src).mapError reprStr
  return ((src.entry.map (String.intercalate "." ·.1)).getD "",l)

/-- Resolve the transitive subsidiary declarations from the same document
and selected theory, including recursive references. Only reached keys
participate in scope checking. -/
def resolveBlocks (bs : List Control.AuthoredEvaluation.Named.StrategyBlock)
    (theoryName : String) (l : LanguageDef.Source) (key : String) : Except String Strategies := do
  let blocks := Control.StrategyRoles.forRole l .evaluation bs
  let rec gather : Nat → List StrategyReference → List Declaration → Except String (List Declaration)
    | fuel,work,seen => do
      let fresh := (work.eraseDupsBy (fun x y => x.key == y.key)).filter (fun ref => !(seen.map Declaration.key).contains ref.key)
      if fresh.isEmpty then return seen
      let selected ← fresh.mapM fun ref => do
        let b ← (LanguageDef.ModuleSource.selectStrategy blocks theoryName ref.key).mapError ref.diagnostic
        declared theoryName l b
      match fuel with
      | 0 => throw s!"{theoryName}.{key}: more distinct subsidiary strategies than local declarations"
      | n+1 => gather n (selected.flatMap calls) (seen ++ selected)
  resolveStrategies l (← gather blocks.length [⟨key,none⟩] [])

def resolveAt (d : LanguageDef.ModuleSource.Document) (theoryName : String) (l : LanguageDef.Source) (key : String) :
    Except String Strategies :=
  resolveBlocks d.strategies theoryName l key

/-- An omitted strategy selects the first authored declaration of this
theory, or attaches the supplied library declaration when the theory has none. -/
def resolveForInterpreter (d : LanguageDef.ModuleSource.Document) (theoryName : String) (l : LanguageDef.Source)
    (fallback : Control.AuthoredEvaluation.Named.StrategyBlock)
    (requested : Option String := none) : Except String (Strategies × String) := do
  let selected := requested.orElse fun _ =>
    ((Control.StrategyRoles.forRole l .evaluation d.strategies).find?
      (fun b => b.target == theoryName)).map (·.label)
  match selected with
  | some key => return (← resolveAt d theoryName l key, key)
  | none =>
    let policy ← declared theoryName l (fallback.renameTheory fun _ => theoryName)
    return (← resolveStrategies l [policy], policy.key)

def compileAt (d : LanguageDef.ModuleSource.Document) (theoryName : String) (l : LanguageDef.Source) (key : String) :
    Except String Program := do
  (← resolveAt d theoryName l key).withRootScan

def compileLocal (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (key : String)
    (target : Option String := none) : Except String Program := do
  let (theoryName,l) ← readLocal lib d target
  compileAt d theoryName l key


/-- Expand every default in the selected catalogue into ordinary authored
rows. The same printer handles explicit and inferred field visits. -/
def Program.explain (p : Program) (target key : String) : Except String Control.AuthoredEvaluation.Named.StrategyBlock := do
  let some r := p.catalogue.lookup key | throw s!"{target}.{key}: strategy is outside this selection"
  match r.values with
  | none => return .structural key target [] (.words .normalForm r.rows)
  | some vs =>
    let rows ← vs.dataRows.mapM fun row => do
      let ps ← parameters p.presentation row.head
      return (row.head,(List.range ps.length).map (fun i => row.positions.contains i))
    return .structural key target rows (.words .declaredValue r.rows)

theorem root_occurrences (p : Program) (env : Engine.RelationEnv) (t v : Pattern) (w : Witness) :
    (w,v) ∈ p.interface.roots t ↔ Fixed.StepValid env p.presentation t w v := by
  change (w,v) ∈ p.source.roots.run t ↔ _
  cases p.source.roots with
  | ordinary good =>
    simpa only [RootScan.run] using EvaluationPremiseMachine.run_iff _ env good t v w
  | captured good =>
    rw [RootScan.run]
    exact (EvaluationScopedPremiseDescent.roots_exact good t v w).trans
      (EvaluationScopedPremiseDescent.step_environment good t w v)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords
