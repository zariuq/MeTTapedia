module

public import Mettapedia.GSLT.Control.LocalStrategyProjection
public import Mettapedia.GSLT.Control.StrategyRoles
public import Mettapedia.GSLT.Control.StructuralValueExecution
public import Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LocalStrategies
public import Mettapedia.GSLT.Compilation.ModuleProgram

/-! # Compiling a selected value grammar and demand strategy to a frame machine

The value grammar determines which arguments must be values. A separate
demand declaration orders their evaluation. Compilation checks that these
sets coincide for each value constructor. The guest scan uses source rule
occurrences, including the witnesses of structurally descending premises.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues
open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Control (TermView)
open Control.AuthoredEvaluation (Spec Order issues WellScoped issues_iff Declared)
open Control.AuthoredEvaluation.Named (StrategyBlock resolveOrders focusOrders resolveValue)
open Control.StructuralValues (Strategy Scanner Accurate Coherent Evaluates Runs Job State Value next publications)
open LanguageDef.ModuleSource (ApplicationPolicy Document elaborate)

structure Code where
  dataRows : List Order
  orders : List Order
  deriving Repr, DecidableEq

def Code.demand (c : Code) : Spec :=
  ⟨(c.dataRows.filter (fun row => row.positions.isEmpty)).map Order.head,c.orders⟩

def Code.Scoped (c : Code) (l : LanguageDef.Source) : Prop :=
  (c.dataRows.map Order.head).Nodup ∧ (∀ r ∈ c.dataRows, Declared l r.head) ∧ WellScoped l c.demand

def Code.checkScope (c : Code) (l : LanguageDef.Source) : Except String Unit :=
  if (c.dataRows.map Order.head).Nodup then
    match c.dataRows.find? (fun row => !decide (Declared l row.head)) with
    | some row => .error s!"unknown value constructor {row.head}"
    | none =>
      match issues l c.demand with
      | [] => .ok ()
      | problems => .error s!"invalid demand declaration: {reprStr problems}"
  else .error "a value constructor is declared twice"

theorem checkScope_iff (c : Code) (l : LanguageDef.Source) : c.checkScope l = .ok () ↔ c.Scoped l := by
  unfold Code.checkScope Code.Scoped
  split
  next distinct =>
    cases h : c.dataRows.find? (fun row => !decide (Declared l row.head)) with
    | none =>
      have known : ∀ row ∈ c.dataRows, Declared l row.head := by simpa [List.find?_eq_none] using h
      rw [← issues_iff]
      cases problems : issues l c.demand with
      | nil => exact ⟨fun _ => ⟨distinct,known,rfl⟩,fun _ => rfl⟩
      | cons => simp
    | some row =>
      have missing : ¬ Declared l row.head := by simpa using List.find?_some h
      constructor
      · intro no; cases no
      · intro ok; exact (missing (ok.2.1 row (List.mem_of_find?_eq_some h))).elim
  next dup => simp [dup]

def Code.fields (code : Code) (c : String) : Option (List Nat) :=
  ((code.dataRows.find? (fun row => row.head == c)).map Order.positions)

def Code.Agrees (code : Code) := ∀ row ∈ code.dataRows, row.positions.Perm (code.demand.order row.head)

def Code.checkOrders (code : Code) (l : LanguageDef.Source) : Except String Unit :=
  match code.dataRows.find? (fun row => !decide (row.positions.Perm (code.demand.order row.head))) with
  | none => .ok ()
  | some row =>
    let ps := (Control.AuthoredEvaluation.Named.parameters l row.head).toOption.getD []
    let render := fun slots : List Nat =>
      String.intercalate ", " (slots.map fun i => (ps[i]?.map TermParam.bodyName).getD "<unknown field>")
    let required := render row.positions
    let written := render (code.demand.order row.head)
    .error s!"{l.name}.{row.head}: recursive value fields [{required}], declared visits [{written}]"

theorem checkOrders_iff (code : Code) (l : LanguageDef.Source) : code.checkOrders l = .ok () ↔ code.Agrees := by
  unfold Code.checkOrders Code.Agrees
  cases h : code.dataRows.find? _ with
  | none => simpa [List.find?_eq_none] using h
  | some row =>
    have bad : ¬ row.positions.Perm (code.demand.order row.head) := by simpa using List.find?_some h
    simp only [reduceCtorEq,false_iff]
    exact fun agree => bad (agree row (List.mem_of_find?_eq_some h))

def Code.strategy (code : Code) (l : LanguageDef.Source) (env : Engine.RelationEnv) : Strategy TermView.ofPattern Witness :=
  ⟨code.fields,code.demand.order,fun t w u => Fixed.StepValid env l t w u⟩

theorem coherent {code : Code} (ok : code.Agrees) (l : LanguageDef.Source) (env : Engine.RelationEnv) :
    Coherent (code.strategy l env) := by
  intro c fs declared i
  change ((code.dataRows.find? (fun row => row.head == c)).map Order.positions) = some fs at declared
  cases found : code.dataRows.find? (fun row => row.head == c) with
  | none => simp [found] at declared
  | some row =>
    have same : row.head = c := by simpa using List.find?_some found
    have fields : row.positions = fs := by simpa [found] using declared
    simpa [Code.strategy,same,fields] using (ok row (List.mem_of_find?_eq_some found)).mem_iff (a := i)

def readValue (l : LanguageDef.Source) (v : String × List Bool) : Except String Order := do
  let c ← resolveValue l (v.1,v.2.length)
  return ⟨c,(List.range v.2.length).filter (fun i => v.2[i]? == some true)⟩

theorem readValue_positions_unique {l : LanguageDef.Source} {v : String × List Bool} {row : Order}
    (checked : readValue l v = .ok row) : row.positions.Nodup := by
  cases resolved : resolveValue l (v.1,v.2.length) with
  | error why => simp [readValue,resolved,bind,Except.bind] at checked
  | ok c =>
    simp [readValue,resolved,bind,Except.bind,pure,Except.pure] at checked
    subst row
    exact List.nodup_range.filter _

/-- Required value fields supply an omitted order in signature order.
An explicit order can permute those fields, subject to `Code.Agrees`. -/
def inheritValueOrders (values orders : List Order) : List Order :=
  orders ++ values.filter fun row =>
    !row.positions.isEmpty && !(orders.any fun written => written.head == row.head)

theorem inheritValueOrders_written (values orders : List Order) {head : String} {row : Order}
    (written : orders.find? (fun entry => entry.head == head) = some row) :
    (inheritValueOrders values orders).find? (fun entry => entry.head == head) = some row := by
  simp [inheritValueOrders, written]

def readCode (target : String) (l : LanguageDef.Source) (b : StrategyBlock) : Except String Code := do
  unless b.target = target do throw s!"strategy expects {b.target}, selected {target}"
  let dataRows ← b.patterns.mapM (readValue l)
  let orders ← match b.directives with
    | .questions _ => throw "a judgment strategy does not order constructor fields"
    | .seq rs => inheritValueOrders dataRows <$> resolveOrders l rs
    | .focus rs => inheritValueOrders dataRows <$> focusOrders l rs
    | .words finish rows fallback => do
      let written := Control.LocalStrategy.expandFallback l rows fallback
      let rs ← Control.LocalStrategy.projectRows l
        ⟨b.label,written,if finish == .declaredValue then some b.patterns else none⟩
      resolveOrders l (rs.filter fun row => !row.2.isEmpty)
  return ⟨dataRows,orders⟩

/-- The selected source rows must admit the independent guest scanner. -/
def sourceClass (l : LanguageDef.Source) : Prop :=
  l.validate = [] ∧ l.isEquationFree = true ∧ EvaluationPremiseMachine.Admitted l

structure Program where
  language : LanguageDef.Source
  code : Code
  source : sourceClass language
  wellScoped : code.Scoped language
  agreement : code.Agrees

def compile (l : LanguageDef.Source) (code : Code) : Except String Program :=
  if valid : l.validate = [] then
    if eqs : l.isEquationFree = true then
      if good : ∀ r ∈ l.rewrites, (EvaluationPremiseMachine.requests? r).isSome = true then
        match scopedOk : code.checkScope l with
        | .error msg => .error msg
        | .ok () =>
          match ok : code.checkOrders l with
          | .ok () => .ok ⟨l,code,⟨valid,eqs,good⟩,(checkScope_iff ..).mp scopedOk,(checkOrders_iff code l).mp ok⟩
          | .error msg => .error msg
      else .error "a guest premise is outside the structurally descending class"
    else .error "guest equations need a qualified scanner"
  else .error s!"invalid presentation: {reprStr l.validate}"

theorem coverage (l : LanguageDef.Source) (code : Code) :
    (∃ p, compile l code = .ok p) ↔ sourceClass l ∧ code.Scoped l ∧ code.Agrees := by
  unfold compile sourceClass EvaluationPremiseMachine.Admitted
  split <;> rename_i v
  · split <;> rename_i e
    · split <;> rename_i g
      · split
        next msg k =>
          have no : ¬ code.Scoped l := fun sc => by simpa [k] using (checkScope_iff ..).mpr sc
          simp [no]
        next k =>
          split
          next h => exact ⟨fun _ => ⟨⟨v,e,g⟩,(checkScope_iff ..).mp k,(checkOrders_iff code l).mp h⟩,fun _ => ⟨_,rfl⟩⟩
          next msg h =>
            have no : ¬ code.Agrees := fun agree => by simpa [h] using (checkOrders_iff code l).mpr agree
            simp [no]
      · simp [g]
    · simp [e]
  · simp [v]

def compileLocal (lib : ModuleProgram.Library) (d : Document) (key : String)
    (target : Option String := none) (policy : ApplicationPolicy := .nominal) : Except String Program := do
  let some src := d.atTheory target | throw "no selected theory"
  let lang ← (elaborate lib src policy).mapError reprStr
  let theoryName := (src.entry.map (String.intercalate "." ·.1)).getD ""
  let block ← (Control.StrategyRoles.select lang .evaluation d.strategies theoryName key).mapError reprStr
  compile lang (← readCode theoryName lang block)

def Program.scan (p : Program) : Scanner TermView.ofPattern Witness := EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.language)

theorem Program.accurate (p : Program) (env : Engine.RelationEnv) :
    Accurate (p.code.strategy p.language env) p.scan :=
  fun t w u => EvaluationPremiseMachine.run_iff _ env p.source.2.2 t u w

theorem Program.answers (p : Program) (env : Engine.RelationEnv) (t v : Pattern) (w : List Witness) :
    (∃ n, (w,v) ∈ publications (p.code.strategy p.language env) p.scan n (.run (.eval t) [])) ↔
      Evaluates (p.code.strategy p.language env) (.eval t) w v :=
  Control.StructuralValues.execution_iff (p.accurate env) t v w

theorem Program.returned (p : Program) (env : Engine.RelationEnv) {n : Nat} {t v : Pattern} {w : List Witness}
    (seen : (w,v) ∈ publications (p.code.strategy p.language env) p.scan n (.run (.eval t) [])) :
    Value (V := TermView.ofPattern) p.code.fields v :=
  Control.StructuralValues.returned_value (coherent p.agreement p.language env)
    ((Control.StructuralValues.finite_publication_iff (p.accurate env) ..).mp ⟨n,seen⟩)

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues
