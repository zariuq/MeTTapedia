import Mettapedia.GSLT.Control.LocalStrategyWords
import Mettapedia.GSLT.Compilation.EvaluationStructuralValues
import Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-! # Named local strategies over an authored constructor presentation

A declaration may revisit a field, switch to a subsidiary strategy, and
try the root between fields. The canonical replacement map inspects
constructor patterns at every depth of each left side. A recursive value
declaration supplies the default demand for its own data fields.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.LocalStrategy (Item Place Language)
open Control.AuthoredEvaluation.Named (parameters ValuePatterns)
open Control.LocalStrategy (Word Declaration namedSlot explain)

def place (l : LanguageDef) (t : Pattern) (field : String) :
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

private def checkedSlot (owner head : String) (ps : List TermParam) (field : String) :
    Except String (Fin ps.length) :=
  match namedSlot ps field with
  | some i => .ok i
  | none =>
    if ps.any (fun p => p.bodyName == field) then .error s!"{owner}: ambiguous field {head}.{field}"
    else .error s!"{owner}: unknown field {head}.{field}"

def resolve (l : LanguageDef) (all : List String) (d : Declaration) : Except String Resolved := do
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

structure Program where
  presentation : LanguageDef
  catalogue : List (String × Resolved)
  source : EvaluationStructuralValues.sourceClass presentation

def compile (l : LanguageDef) (ds : List Declaration) : Except String Program := do
  let keys := ds.map Declaration.key
  unless keys.Nodup do throw s!"{l.name}: repeated strategy name"
  let rs ← ds.mapM fun d => do return (d.key,← resolve l keys d)
  if valid : l.validate = [] then
    if eqs : l.isEquationFree = true then
      if good : ∀ r ∈ l.rewrites, (EvaluationPremiseMachine.requests? r).isSome = true then
        return ⟨l,rs,valid,eqs,good⟩
      else throw s!"{l.name}: local strategy machine requires a complete guest root scan for these premises"
    else throw s!"{l.name}: local strategy machine requires qualified equality for root attempts"
  else throw s!"{l.name}: {reprStr l.validate}"

def Program.interface (p : Program) : Language Pattern String String Witness where
  word m t := match t with
    | .apply c _ => ((p.catalogue.lookup m).bind (fun table => table.rows.lookup c)).getD [.root]
    | _ => [.root]
  locate t f := (place p.presentation t f).map Subtype.val
  readback := by
    intro t f x found
    obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp found
    exact y.property
  hasHead t h := match t with | .apply c _ => c == h | _ => false
  roots := EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation)
  closed _ := true
  accepts m t := (p.catalogue.lookup m).any fun r =>
    r.values.all (fun vs => Control.StructuralValues.recognizes (V := Control.TermView.ofPattern) vs.fields t)

/-- Compile the terminal instruction of a structural value-return clause.
The scanner is complete on the admitted source fragment. -/
def structuralWord (code : EvaluationStructuralValues.Code) (head : String)
    (fields : List String) : Word :=
  let visits := fields.map (fun field => Item.field field none)
  if (code.fields head).isSome then visits else visits ++ [.root]

private def declared (target : String) (l : LanguageDef) (b : Control.AuthoredEvaluation.Named.StrategyBlock) :
    Except String Declaration := do
  match b.directives with
  | .words endOn rows =>
    return ⟨b.label,rows,if endOn == .normalForm then none else some b.patterns⟩
  | _ =>
    let code ← EvaluationStructuralValues.readCode target l b
    code.checkScope l
    code.checkOrders
    let mut rs := []
    for g in l.terms do
      let ps ← parameters l g.label
      let fields ← (code.demand.order g.label).mapM fun i =>
        match ps[i]? with
        | some q => pure q.bodyName
        | none => throw s!"{target}.{b.label}: demand outside {g.label}"
      rs := (g.label,structuralWord code g.label fields) :: rs
    return ⟨b.label,rs.reverse,some b.patterns⟩

private structure StrategyReference where
  key : String
  caller : Option (String × String × String) := none

private def calls (d : Declaration) : List StrategyReference := d.rows.flatMap fun (head,word) =>
  word.filterMap fun item => match item with
    | .field field (some key) | .guarded _ field (some key) => some ⟨key,some (d.key,head,field)⟩
    | _ => none

private def StrategyReference.diagnostic (ref : StrategyReference) (error : LanguageDef.ModuleSource.StrategyError) :=
  let site := fun target => match ref.caller with
    | none => target
    | some (caller,head,field) => s!"{target}.{caller} at {head}.{field}"
  match error with
  | .missing target name => s!"{site target}: unknown strategy {name}"
  | .ambiguous target name count => s!"{site target}: ambiguous strategy {name} ({count} declarations)"

/-- Elaborate the chosen theory once for a catalogue of local strategies. -/
def readLocal (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (target : Option String := none) :
    Except String (String × LanguageDef) := do
  let some src := d.atTheory target | throw "no selected theory"
  let l ← (LanguageDef.ModuleSource.elaborate lib src).mapError reprStr
  return ((src.entry.map (String.intercalate "." ·.1)).getD "",l)

/-- Resolve the transitive subsidiary declarations from the same document
and selected theory, including recursive references. Only reached keys
participate in scope checking. -/
def compileAt (d : LanguageDef.ModuleSource.Document) (theoryName : String) (l : LanguageDef) (key : String) :
    Except String Program := do
  let rec gather : Nat → List StrategyReference → List Declaration → Except String (List Declaration)
    | fuel,work,seen => do
      let fresh := (work.eraseDupsBy (fun x y => x.key == y.key)).filter (fun ref => !(seen.map Declaration.key).contains ref.key)
      if fresh.isEmpty then return seen
      let selected ← fresh.mapM fun ref => do
        let b ← (LanguageDef.ModuleSource.selectStrategy d.strategies theoryName ref.key).mapError ref.diagnostic
        declared theoryName l b
      match fuel with
      | 0 => throw s!"{theoryName}.{key}: more distinct subsidiary strategies than local declarations"
      | n+1 => gather n (selected.flatMap calls) (seen ++ selected)
  compile l (← gather d.strategies.length [⟨key,none⟩] [])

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
    (w,v) ∈ p.interface.roots t ↔ StepValid env p.presentation t w v :=
  EvaluationPremiseMachine.run_iff _ env p.source.2.2 t v w

end Mettapedia.GSLT.Compilation.EvaluationLocalWords
