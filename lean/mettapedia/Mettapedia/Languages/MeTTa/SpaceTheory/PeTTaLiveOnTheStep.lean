import Mettapedia.Languages.MeTTa.OSLFCore.MinimalOps
import Mettapedia.Languages.MeTTa.PeTTa.Bridges.ScopedClosedEquationSource
import Mettapedia.Languages.MeTTa.PeTTa.EagerDFS
import Mettapedia.Languages.MeTTa.PeTTa.UnifyingSpec
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSourceSpecialization
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaCompiledEquationEntry
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaExecution
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenHeadSlots
import Mettapedia.Languages.MeTTa.PeTTa.UnifyingGround
import Mettapedia.GSLT.Compilation.Uniform.ScopedQueriesOnTheStep
import Mettapedia.GSLT.LanguageDef.NativeControlCase
import Mettapedia.Machines.TIsa.PreparedSequenceViews
import Mettapedia.Machines.TIsa.PreparedPrefixRecords
import Mettapedia.Machines.TIsa.PreparedHeadViews

/-!
# The live PeTTa theory on a single Transform program

Callability, argument demand, and application read the core atom list
of the state being rewritten. These are the only program-dependent
queries in the authored configuration rules. The query's new argument
is the already matched store, not a separately chosen registry; the
query inspects only its core. Other queries and all rule results are
unchanged. In particular, entering an already selected alternative
does not refetch a definition.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaLiveOnTheStep

open Mettapedia.GSLT Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Compilation
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.ScopedQueriesOnTheStep (Side expressionAt termAt)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (labelCode labelCode_injective encode_injective)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.OSLFCore.Bridge
open Mettapedia.Languages.MeTTa.PeTTa
open ProgramReplay
open ConfigurationLanguageDef (language relationEnv relationRows)
open ConfigurationEncoding (stateData cellSupportAfter transition_support)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst atomFreeVars isGroundAtom)
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm SState inst)
open RuleSyntax.Machines (row_of_singleton exists_reads)
open RuleSyntax.ComputedConditions
open PeTTaExecution (programAt)

def programQuestions : List String :=
  ["petta-application", "petta-raw-demand", "petta-evaluated-demand", "petta-callable", "petta-not-callable"]

def needsProgram (port : Nat) : Bool := (programQuestions.map labelCode).contains port

abbrev encoded (a : Atom) : Expr := RootRewritesOnTheStep.encode (GroundData.encode a)

abbrev configurationCode (configuration : Eval.Configuration) (names : List String) : Expr :=
  RootRewritesOnTheStep.encode (ConfigurationEncoding.encode configuration names)

/-- The second field of a tagged native expression. Both the store
and the configuration are such expressions. -/
def payloadPath : List Side :=
  [.right, .right, .left, .right, .right, .left, .right, .left]

def storeVariable : Nat := labelCode "state"

private theorem tagged_payload (tag field : Atom) (other : List Atom) :
    expressionAt payloadPath (encoded (.expression (tag :: field :: other))) = some (encoded field) := by
  simp [encoded, payloadPath, expressionAt, GroundData.encode, GroundData.encodeList,
    RootRewritesOnTheStep.encode, RootRewritesOnTheStep.encodeList]

theorem view_of_configuration (configuration : Eval.Configuration) (names : List String) :
    expressionAt payloadPath (configurationCode configuration names) =
      some (encoded (stateData configuration.state names)) := tagged_payload _ _ _

theorem core_of_store (state : Effects.State) (names : List String) :
    expressionAt payloadPath (encoded (stateData state names)) = some (encoded (.expression state.core)) :=
  tagged_payload _ _ _

def exposesStore (rule : RuleWithCondition Nat Tm) : Bool :=
  match rule.rule.body.take with
  | [head] =>
    match termAt payloadPath head with
    | some (.var name) => name == storeVariable
    | _ => false
  | _ => false

theorem all_compiled_rules_expose_store : EvalOnTheStep.compiledRules.all exposesStore = true := by
  have checked : (match QueryRulesOnTheStep.compile EvalOnTheStep.inputs language with
    | .ok rules => rules.all exposesStore
    | .error _ => false) = true := by decide +kernel
  rw [EvalOnTheStep.compiledRules_compiled] at checked
  exact checked

private theorem exposes_store_exact {r : RuleWithCondition Nat Tm} (listed : r ∈ EvalOnTheStep.compiledRules) :
    ∃ lhs, r.rule.body.take = [lhs] ∧ termAt payloadPath lhs = some (.var storeVariable) := by
  have checked := List.all_eq_true.mp all_compiled_rules_expose_store r listed
  unfold exposesStore at checked
  split at checked
  · rename_i head taken
    split at checked
    · rename_i name exactPath
      have same : name = storeVariable := by simpa using checked
      exact ⟨head, taken, same ▸ exactPath⟩
    · cases checked
  · cases checked

private theorem store_from_take {r : RuleWithCondition Nat Tm} (listed : r ∈ EvalOnTheStep.compiledRules)
    (configuration : Eval.Configuration) (names : List String) (assign : Nat → Expr) (rest : Multiset Expr)
    (taken : (r.rule.body.take.map (inst assign) : Multiset Expr) + rest = {configurationCode configuration names}) :
    inst assign (.var storeVariable) = encoded (stateData configuration.state names) := by
  obtain ⟨lhs, shape, found⟩ := exposes_store_exact listed
  rw [shape] at taken
  have matched : inst assign lhs = configurationCode configuration names :=
    (row_of_singleton (by simpa only [List.map_cons, List.map_nil, Multiset.coe_singleton] using taken)).1
  have projection := ScopedQueriesOnTheStep.expression_at_inst payloadPath assign lhs _ found
  rw [matched, view_of_configuration] at projection
  exact (Option.some.inj projection).symm

theorem answers_without_program (first second : SpaceSemantics.Program)
    (name : String) (arguments : List Pattern) (unused : needsProgram (labelCode name) = false) :
    relationRows first name arguments = relationRows second name arguments := by
  unfold relationRows
  split <;> try rfl
  all_goals simp [needsProgram, programQuestions] at unused

def pinned (atoms : List Atom) : Relations :=
  QueryRulesOnTheStep.relations (relationEnv (programAt atoms)) language

private theorem pinned_without_program (atoms : List Atom) (name : Nat) (arguments : List Expr) (reply : Expr)
    (unused : needsProgram name = false) : pinned [] name arguments reply ↔ pinned atoms name arguments reply := by
  change (arguments = [] ∧ ∃ q values, name = labelCode q ∧ reply = RootRewritesOnTheStep.encodeList values ∧
      values ∈ QueryPremises.queryRows (relationEnv (programAt [])) language q values) ↔ _
  constructor
  · rintro ⟨empty, query, values, rfl, rfl, known⟩
    change values ∈ Mettapedia.OSLF.MeTTaIL.Engine.builtinRelationTuples language query values ++
      relationRows (programAt []) query values at known
    rw [answers_without_program (programAt []) (programAt atoms) query values unused] at known
    exact ⟨empty, query, values, rfl, rfl, known⟩
  · rintro ⟨empty, query, values, rfl, rfl, known⟩
    change values ∈ Mettapedia.OSLF.MeTTaIL.Engine.builtinRelationTuples language query values ++
      relationRows (programAt atoms) query values at known
    rw [answers_without_program (programAt atoms) (programAt []) query values unused] at known
    exact ⟨empty, query, values, rfl, rfl, known⟩

def operations : Relations :=
  fun name arguments reply =>
    if needsProgram name then
      ∃ store tail atoms, arguments = store :: tail ∧
        expressionAt payloadPath store = some (encoded (.expression atoms)) ∧ pinned atoms name tail reply
    else pinned [] name arguments reply

theorem operations_at (state : Effects.State) (names : List String) (name : Nat) (args : List Expr) (reply : Expr) :
    operations name (if needsProgram name then encoded (stateData state names) :: args else args) reply ↔
      pinned state.core name args reply := by
  by_cases uses : needsProgram name = true
  · simp only [operations, uses, ite_true]
    constructor
    · rintro ⟨store, tail, atoms, equal, captured, selected⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj equal
      rw [core_of_store] at captured
      have same := Atom.expression.inj (GroundData.encode_injective (encode_injective (Option.some.inj captured)))
      subst atoms
      exact selected
    · intro selected
      exact ⟨_, args, state.core, rfl, core_of_store state names, selected⟩
  · simp only [operations, uses]
    exact pinned_without_program state.core name args reply (Bool.eq_false_iff.mpr uses)

def scopeRule (rule : RuleWithCondition Nat Tm) : RuleWithCondition Nat Tm :=
  ScopedQueriesOnTheStep.rule needsProgram (.var storeVariable) rule

noncomputable def rules : List (RuleWithCondition Nat Tm) := EvalOnTheStep.compiledRules.map scopeRule

theorem rule_count : rules.length = 41 := by
  rw [rules, List.length_map]
  exact EvalOnTheStep.evaluator_compiles.choose_spec.2

private theorem scoped_correct (configuration : Eval.Configuration) (names : List String)
    (after : Multiset Expr) {r : RuleWithCondition Nat Tm} (listed : r ∈ EvalOnTheStep.compiledRules) :
    RelationStep operations (scopeRule r) {configurationCode configuration names} after ↔
      RelationStep (pinned configuration.state.core) r {configurationCode configuration names} after :=
  ScopedQueriesOnTheStep.exact_step needsProgram (.var storeVariable) r operations
    (pinned configuration.state.core) _ after (encoded (stateData configuration.state names))
    (store_from_take listed configuration names) (operations_at configuration.state names)

theorem relation_step_iff (configuration : Eval.Configuration) (names : List String)
    (vacant : NamedSpaces.Store.EmptyTail configuration.state [])
    (covers : ∀ name, name ∉ names → configuration.state.cells name = none) (after : Multiset Expr) :
    (∃ r ∈ rules, RelationStep operations r {configurationCode configuration names} after) ↔
      ∃ target, LiveRegistry.theory.Step configuration target ∧
        after = {configurationCode target (cellSupportAfter configuration names)} := by
  have pinnedStep := PeTTaExecution.snapshot_relation_step_iff configuration.state.core configuration names vacant covers after
  constructor
  · rintro ⟨r, member, fires⟩
    obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
    obtain ⟨target, step, produced⟩ := pinnedStep.mp ⟨original, listed, (scoped_correct configuration names after listed).mp fires⟩
    exact ⟨target, (PeTTaExecution.live_rewrite_iff _ _).mpr step, produced⟩
  · rintro ⟨target, step, produced⟩
    obtain ⟨original, listed, related⟩ := pinnedStep.mpr ⟨target, (PeTTaExecution.live_rewrite_iff _ _).mp step, produced⟩
    exact ⟨scopeRule original, List.mem_map_of_mem listed, (scoped_correct configuration names after listed).mpr related⟩

theorem reached_site_iff {source : Eval.Configuration} (site : PeTTaOccurrenceSlots.ReachedSite source)
    (next : Eval.Configuration) : LiveRegistry.theory.Step source next ↔
      site.advance (programAt source.state.core) = some next := by
  rw [PeTTaExecution.live_rewrite_iff]
  change (Eval.theory (programAt source.state.core)).Step source next ↔ _
  rw [Eval.theory_step_iff, site.advance_exact (programAt source.state.core)]

/-- Slot execution of a ready observation reads the live store in the
configuration. The complete handoff is one transition of the source theory. -/
theorem slot_metatype_iff (caller : Eval.Configuration) (layout : List String) (bindings : Subst)
    (operand : Atom) (code : PeTTaOccurrenceSlots.SlotTerm) (next : Eval.Configuration)
    (lowered : PeTTaOccurrenceSlots.lower layout operand = some code) :
    LiveRegistry.theory.Step (PeTTaOccurrenceSlots.metatypeSource caller bindings
      (applySubst bindings operand)) next ↔
      PeTTaOccurrenceSlots.resumeMetatype (PeTTaOccurrenceSlots.capture layout bindings.lookup)
        code caller = some next :=
  reached_site_iff (.metatype caller bindings layout operand code lowered) next

/-- An ordered constructor field continuation is reached in the current
theory with its lexical fields. Each field still makes its own live step. -/
theorem slot_constructor_iff (caller : Eval.Configuration) (bindings : Subst)
    (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm) (next : Eval.Configuration)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"]) :
    LiveRegistry.theory.Step (PeTTaOccurrenceSlots.constructorSource caller bindings head written) next ↔
      PeTTaOccurrenceSlots.enterConstructor (programAt caller.state.core)
        caller bindings head written layout fields = some next :=
  reached_site_iff (.constructorFields caller bindings head written layout fields lowered ordinary) next

/-- A named application reaches the ordered operand continuation in its
current theory. It keeps the caller's lexical bindings and frames. -/
theorem slot_named_arguments_iff (caller : Eval.Configuration) (bindings : Subst)
    (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm) (next : Eval.Configuration)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (ordinary : head ∉ ["let", "let*", "case", "if", "collapse", "superpose", "empty", "quote", "unique"])
    (notIntrinsic : StdLib.known head = false) :
    LiveRegistry.theory.Step (PeTTaOccurrenceSlots.constructorSource caller bindings head written) next ↔
      PeTTaOccurrenceSlots.enterNamedArguments (programAt caller.state.core)
        caller bindings head written layout fields = some next :=
  reached_site_iff (.namedArguments caller bindings head written layout fields lowered ordinary notIntrinsic) next

/-- The entered body uses the store reached by the operand visits. The
same reads select every alternative from that store before any body runs. -/
theorem ready_body_live_step (caller : Unifying.Configuration) (bindings : Subst)
    (head : String) (written : List Atom) (layout : List String)
    (fields : List PeTTaOccurrenceSlots.SlotTerm)
    (plan : (values : List Atom) → PeTTaOpenHeadSlots.HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Unifying.Idempotent bindings) (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (entered : written.length ∈ Eval.arities
      (Unifying.codeRegistry (programAt caller.state.core) caller.privateCode) head)
    (next : Unifying.Configuration) :
    Unifying.step (programAt caller.state.core)
        (PeTTaOpenHeadSlots.readyBodySource caller bindings head written) = some next ↔
      PeTTaOpenHeadSlots.enterReadyBody caller bindings head layout fields plan = some next := by
  rw [PeTTaOpenHeadSlots.enterReadyBody_step (programAt caller.state.core)
    caller bindings head written layout fields plan lowered valid named notRemove notMatch notNative entered]

theorem lexical_unary_live_run (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (head : PeTTaOccurrenceSlots.SlotTerm) (name : String)
    (operand : Atom) (fuel : Nat)
    (lowered : PeTTaOccurrenceSlots.lower layout (.var name) = some head)
    (pair : PeTTaOccurrenceSlots.lexicalPairHead (Unifying.resolve bindings (.var name)) = true) :
    let registry := programAt caller.state.core
    (PeTTaOccurrenceSlots.enterLexicalUnaryOperand caller bindings layout head operand).map
        (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + 6)
        (PeTTaOccurrenceSlots.lexicalUnarySource caller bindings name operand)) :=
  PeTTaOccurrenceSlots.enterLexicalUnaryOperand_run (programAt caller.state.core)
    caller bindings layout head name operand fuel lowered pair

/-- The selected continuation is dispatched with its captured substitution in
the reached store. The prior producer can have changed that store or output. -/
theorem selected_slot_branch (caller : Eval.Configuration) (bindings : Subst)
    (yes no : Atom) (answers : List Atom) :
    LiveRegistry.theory.Step (PeTTaOccurrenceSlots.branchSource caller bindings yes no answers)
      (PeTTaOccurrenceSlots.resumeBranch caller bindings yes no answers) := by
  exact (reached_site_iff (.branch caller bindings yes no answers) _).mpr rfl

/-- A reached authored empty branch contributes no answer. Resumption keeps
the ordered siblings, their accumulated answers, and the reached effects. -/
theorem reject_authored_empty (caller : Eval.Configuration) (bindings : Subst)
    (pending : List Eval.Control) (collected : List Atom) (fuel : Nat) :
    let visit := Eval.Control.evaluate bindings (.expression [.symbol "empty"])
    let before := { caller with control := .sequence (visit :: pending) collected }
    let after := { caller with control := .sequence pending collected }
    PeTTaOccurrenceSlots.drive LiveRegistry.step (fuel + 3) before =
      PeTTaOccurrenceSlots.drive LiveRegistry.step fuel after := by
  dsimp only
  let visit := Eval.Control.evaluate bindings (.expression [.symbol "empty"])
  let before := { caller with control := .sequence (visit :: pending) collected }
  let running := { caller with control := visit, frames := .sequence pending collected :: caller.frames }
  let returned := { running with control := .returned [] }
  let after := { caller with control := .sequence pending collected }
  have enter : LiveRegistry.step before = some running := by
    rw [LiveRegistry.step_eq_indexed]
    rfl
  have reject : LiveRegistry.step running = some returned := by
    rw [LiveRegistry.step_eq_indexed]
    rfl
  have resume : LiveRegistry.step returned = some after := by
    simp [LiveRegistry.step_eq_indexed, Eval.step, returned, running, after]
  change (match LiveRegistry.step before with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step (fuel + 2) next
    | none => .exhausted before) = _
  rw [enter]
  change (match LiveRegistry.step running with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step (fuel + 1) next
    | none => .exhausted running) = _
  rw [reject]
  change (match LiveRegistry.step returned with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step fuel next
    | none => .exhausted returned) = _
  rw [resume]

/-- A purse that ends at the rejected branch still observes that branch's
return frame before the following sibling is entered. -/
theorem authored_empty_interrupts_at_frame (caller : Eval.Configuration)
    (bindings : Subst) (pending : List Eval.Control) (collected : List Atom) :
    let visit := Eval.Control.evaluate bindings (.expression [.symbol "empty"])
    let before := { caller with control := .sequence (visit :: pending) collected }
    PeTTaOccurrenceSlots.drive LiveRegistry.step 2 before =
      .exhausted { caller with control := .returned [], frames := .sequence pending collected :: caller.frames } := by
  dsimp only
  let visit := Eval.Control.evaluate bindings (.expression [.symbol "empty"])
  let before := { caller with control := .sequence (visit :: pending) collected }
  let running := { caller with control := visit, frames := .sequence pending collected :: caller.frames }
  have enter : LiveRegistry.step before = some running := by
    rw [LiveRegistry.step_eq_indexed]
    rfl
  have reject : LiveRegistry.step running = some { running with control := .returned [] } := by
    rw [LiveRegistry.step_eq_indexed]
    rfl
  change (match LiveRegistry.step before with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step 1 next
    | none => .exhausted before) = _
  rw [enter]
  change (match LiveRegistry.step running with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step 0 next
    | none => .exhausted running) = _
  rw [reject]
  rfl

namespace ReachedOperands

private def isTrue : Atom → Bool
  | .grounded (.bool flag) => flag
  | _ => false

/-- Observe the Boolean discriminator. A linked variable is read in its
branch. A compound's fields cannot change its outer kind. -/
def condition (bindings : Subst) : Atom → Bool
  | .var name => ((bindings.lookup name).map isTrue).getD false
  | value => isTrue value

theorem condition_exact (bindings : Subst) (value : Atom) :
    condition bindings value = (Unifying.resolve bindings value == Effects.boolean true) := by
  have compare (term : Atom) : isTrue term = (term == Effects.boolean true) := by
    cases term with
    | grounded literal =>
        cases literal <;> try rfl
        case bool flag => cases flag <;> rfl
    | var | symbol | expression => rfl
  cases value with
  | var name =>
      cases found : bindings.lookup name with
      | none => simp [condition, applySubst, found, Effects.boolean]
      | some term => simpa [condition, applySubst, found] using compare term
  | symbol name => simpa only [condition, applySubst] using compare (.symbol name)
  | grounded literal => simpa only [condition, applySubst] using compare (.grounded literal)
  | expression => rfl

def conditionSource (caller : Unifying.Configuration) (answers : List Unifying.Answer)
    (yes no : Atom) : Unifying.Configuration :=
  { caller with
    control := .returned (answers.map fun answer =>
      { answer with value := Unifying.resolve answer.bindings answer.value })
    frames := .branch yes no :: caller.frames }

def resumeCondition (caller : Unifying.Configuration) (answers : List Unifying.Answer)
    (yes no : Atom) : Unifying.Configuration :=
  { caller with control := .sequence (answers.map fun answer =>
      .evaluate answer.bindings (if condition answer.bindings answer.value then yes else no)) [] }

theorem resumeCondition_step (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (answers : List Unifying.Answer) (yes no : Atom) :
    Unifying.step registry (conditionSource caller answers yes no) =
      some (resumeCondition caller answers yes no) := by
  simp [Unifying.step, conditionSource, resumeCondition, List.map_map, Function.comp_def, condition_exact]

private def readArm (bindings : Subst) (arm : Atom × Atom) : Atom × Atom :=
  (Unifying.resolve bindings arm.1, Unifying.resolve bindings arm.2)

/-- The result has the usual match result, including matcher exhaustion,
and the number of arm images requested from the incoming capture. -/
def select (bindings : Subst) (key : Atom) : SpaceSemantics.Cases → Option (Option (Subst × Atom)) × Nat
  | [] => (some none, 0)
  | candidate :: remaining =>
      let (pattern, body) := readArm bindings candidate
      match Unifying.unifyAsPattern bindings pattern key with
      | .ok bound => (some (some (bound, body)), 1)
      | .exhausted => (none, 1)
      | .clash =>
        let (decision, reads) := select bindings key remaining
        (decision, reads + 1)

theorem select_exact (bindings : Subst) (key : Atom) (arms : SpaceSemantics.Cases) :
    (select bindings key arms).1 = Unifying.selectCase bindings key (arms.map (readArm bindings)) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      cases image : readArm bindings arm with
      | mk pattern body =>
        simp only [select, List.map_cons, image, Unifying.selectCase]
        cases Unifying.unifyAsPattern bindings pattern key <;> simp [ih]

theorem select_first_cost (bindings : Subst) (key : Atom) (arm : Atom × Atom)
    (tail : SpaceSemantics.Cases) (bound : Subst)
    (accepted : Unifying.unifyAsPattern bindings (Unifying.resolve bindings arm.1) key = .ok bound) :
    select bindings key (arm :: tail) = (some (some (bound, Unifying.resolve bindings arm.2)), 1) := by
  simp [select, readArm, accepted]

theorem select_first_with_growing_tail (n : Nat) :
    let arms : SpaceSemantics.Cases :=
      (.symbol "key", .symbol "first") :: List.replicate n (.symbol "key", .symbol "later")
    (select [] (.symbol "key") arms).2 = 1 ∧ arms.length = n + 1 := by
  dsimp only
  exact ⟨rfl, by simp⟩

example : (select [] (.symbol "key") [(.symbol "miss", .symbol "first"),
    (.symbol "key", .symbol "second"), (.symbol "key", .symbol "third")]) =
    (some (some ([], .symbol "second")), 2) := rfl

example : condition [("x", Effects.boolean true)] (.var "x") = true ∧
    condition [("x", Effects.boolean true)] (.expression [.var "x"]) = false := by decide

private def groundOnly (value : Atom) : Option Atom :=
  if isGroundAtom value then some value else none

private def readyField (bindings : Subst) : Atom → Option Atom
  | .var name => bindings.lookup name >>= groundOnly
  | value => groundOnly value

private theorem groundOnly_exact {value image : Atom} (read : groundOnly value = some image) :
    value = image ∧ isGroundAtom image = true := by
  unfold groundOnly at read
  split at read
  · cases read
    exact ⟨rfl, by assumption⟩
  · contradiction

theorem readyField_exact (bindings : Subst) {value image : Atom}
    (read : readyField bindings value = some image) :
    Unifying.resolve bindings value = image ∧ isGroundAtom image = true := by
  cases value with
  | var name =>
      cases found : bindings.lookup name with
      | none => simp [readyField, found] at read
      | some actual =>
          have witness : groundOnly actual = some image := by simpa [readyField, found] using read
          simpa [applySubst, found] using groundOnly_exact witness
  | symbol name => exact groundOnly_exact read
  | grounded literal => exact groundOnly_exact read
  | expression fields =>
      obtain ⟨same, ground⟩ := groundOnly_exact read
      exact ⟨(congrArg (applySubst bindings) same).trans (Unifying.applySubst_ground _ _ ground), ground⟩

/-- Read a packet without traversing the interiors of its ready values.
An unresolved root or a genuinely open field asks the ordinary observer. -/
def readyFields (bindings : Subst) : List Atom → Option (List Atom)
  | [] => some []
  | first :: rest => do
      let first ← readyField bindings first
      let rest ← readyFields bindings rest
      some (first :: rest)

theorem readyFields_exact (bindings : Subst) (written image : List Atom)
    (read : readyFields bindings written = some image) :
    written.map (Unifying.resolve bindings) = image ∧ ∀ value ∈ image, isGroundAtom value = true := by
  induction written generalizing image with
  | nil =>
      simp [readyFields] at read
      subst image
      simp
  | cons field rest ih =>
      cases fieldRead : readyField bindings field with
      | none => simp [readyFields, fieldRead] at read
      | some value =>
          cases restRead : readyFields bindings rest with
          | none => simp [readyFields, fieldRead, restRead] at read
          | some values =>
              simp [readyFields, fieldRead, restRead] at read
              subst image
              have ⟨same, ground⟩ := readyField_exact bindings fieldRead
              have ⟨restSame, restGround⟩ := ih values restRead
              simpa [same, ground, restSame] using restGround

theorem readyExpressionApplication_step (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (bindings : Subst) (writtenHead : Atom) (writtenArgs head args : List Atom)
    (ready : readyFields bindings (writtenHead :: writtenArgs) = some (.expression head :: args))
    (passive : Unifying.partial? (.expression head) = none) :
    Unifying.step registry { caller with control := .dynamic bindings writtenHead writtenArgs } =
      some { caller with control := .returned [⟨.expression (.expression head :: args), bindings⟩] } := by
  have fields := (readyFields_exact bindings _ _ ready).1
  have ⟨headValue, argumentValues⟩ := List.cons.inj fields
  simp [Unifying.step, headValue, argumentValues, passive]

/-- Observing a packet before exact unification repeats the same resolution.
This compares the match at the same internal allowance, including refusal. -/
theorem readyApplication_unify (bindings : Subst) (valid : Unifying.Idempotent bindings)
    (steps : Nat) (head : Atom) (args : List Atom) (destination : Atom) :
    let packet := Atom.expression (head :: args)
    Unifying.unifyTerms steps bindings packet destination =
      Unifying.unifyTerms steps bindings (Unifying.resolve bindings packet)
        (Unifying.resolve bindings destination) := by
  dsimp only
  cases steps with
  | zero => rfl
  | succ steps => simp only [Unifying.unifyTerms, Unifying.resolve_idem valid]

example : readyFields [("x", .expression [.symbol "large", .symbol "value"])]
    [.symbol "f", .var "x"] = some [.symbol "f", .expression [.symbol "large", .symbol "value"]] := rfl

example : readyFields [("x", .symbol "resolved")]
    [.symbol "f", .expression [.symbol "open", .var "x"]] = none := rfl

/-- Borrow a root already reached by a slot read. An expression keeps its
original fields, including any residual variables. -/
def borrowedRoot (bindings : Subst) : Atom → Atom
  | .var name => (bindings.lookup name).getD (.var name)
  | value => value

private theorem resolve_borrowedRoot (bindings : Subst) (valid : Unifying.Idempotent bindings)
    (field : Atom) : Unifying.resolve bindings (borrowedRoot bindings field) = Unifying.resolve bindings field := by
  cases field with
  | var name =>
      cases found : bindings.lookup name with
      | none => simp [borrowedRoot, found]
      | some value =>
          simp only [borrowedRoot, found, Option.getD_some]
          rw [← Unifying.resolve_var_bound found, Unifying.resolve_idem valid]
  | symbol _ => rfl
  | grounded _ => rfl
  | expression _ => rfl

theorem resolve_borrowedRoots (bindings : Subst) (valid : Unifying.Idempotent bindings) (fields : List Atom) :
    (fields.map (borrowedRoot bindings)).map (Unifying.resolve bindings) = fields.map (Unifying.resolve bindings) := by
  induction fields with
  | nil => rfl
  | cons first rest ih => simp only [List.map_cons, resolve_borrowedRoot bindings valid, ih]

/-- A passive field can lend its earlier root to a later continuation of
the same branch. The later substitution still reads any refinements. -/
theorem resolve_borrowedRoot_after {before after : Subst} (refinement : Unifying.Refines before after)
    (field : Atom) : Unifying.resolve after (borrowedRoot before field) = Unifying.resolve after field := by
  cases field with
  | var name =>
      cases found : before.lookup name with
      | none => simp [borrowedRoot, found]
      | some value =>
          simpa only [borrowedRoot, found, Option.getD_some, Unifying.resolve_var_bound found] using
            refinement (Atom.var name)
  | symbol _ => rfl
  | grounded _ => rfl
  | expression _ => rfl

open PeTTaOccurrenceSlots (SlotTerm capture force) in
/-- Open the two written operands of an entered forward cons. The first
operand may compute or publish before the second is reached. -/
def enterConsOperands (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (fields : List SlotTerm) : Option Unifying.Configuration := do
  let [head, tail] ← force.forceArgs (capture layout (Subst.lookup [])) fields | none
  some { caller with control := .arguments bindings (.function "cons-atom") [head, tail] [] 0 }

open PeTTaOccurrenceSlots (SlotTerm lower) in
theorem enterConsOperands_step (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (bindings : Subst) (layout : List String) (fields : List SlotTerm) (head tail : Atom)
    (lowered : lower.lowerArgs layout [head, tail] = some fields) :
    enterConsOperands caller bindings layout fields =
      Unifying.step registry
        { caller with control := .evaluate bindings (.expression [.symbol "cons-atom", head, tail]) } := by
  have opened := PeTTaOccurrenceSlots.force_lower.force_lowerArgs layout [] [head, tail] fields lowered
  rw [Mettapedia.Languages.ProcessCalculi.MORK.applySubst_nil.applySubstList_nil] at opened
  have native : StdLib.known "cons-atom" = true := StdLib.sorting_and_native_cons_registered.2
  simp [enterConsOperands, opened, Unifying.step, native]

open PeTTaOccurrenceSlots (SlotTerm lower) in
theorem enterConsOperands_run (caller : Unifying.Configuration) (bindings : Subst)
    (layout : List String) (fields : List SlotTerm) (head tail : Atom) (fuel : Nat)
    (lowered : lower.lowerArgs layout [head, tail] = some fields) :
    let registry := programAt caller.state.core
    (enterConsOperands caller bindings layout fields).map (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + 1)
        { caller with control := .evaluate bindings (.expression [.symbol "cons-atom", head, tail]) }) := by
  dsimp only
  have native : StdLib.known "cons-atom" = true := StdLib.sorting_and_native_cons_registered.2
  have step := enterConsOperands_step (programAt caller.state.core) caller bindings layout fields head tail lowered
  rw [step]
  change (Unifying.step (programAt caller.state.core) _).map _ = _
  rw [Unifying.run]
  simp [Unifying.step, native]

example (caller : Unifying.Configuration) : enterConsOperands caller [] [] [] = none := rfl

private def consTailRow : Atom := .expression [.symbol "ConsTail", .symbol "published"]

private def observeConsTail (head : Atom) : Option (List Atom × List Atom) := do
  let tail := Atom.expression [.symbol "match", .symbol "&self",
    .expression [.symbol "ConsTail", .var "picked"], .expression [.symbol "quote", .expression [.var "picked"]]]
  let layout := ["ignored", "picked"]
  let caller := Unifying.start Effects.empty (.expression [.symbol "cons-atom", head, tail])
  let fields ← PeTTaOccurrenceSlots.lower.lowerArgs layout [head, tail]
  let reached ← enterConsOperands caller [] layout fields
  match Unifying.run (programAt []) 128 reached with
  | .complete state answers _ _ => some (state.core, answers)
  | _ => none

theorem entered_cons_observes_write :
    observeConsTail (.expression [.symbol "let", .var "ignored",
      .expression [.symbol "add-atom", .symbol "&self", consTailRow], .symbol "head"]) =
      some ([consTailRow], [.expression [.symbol "head", .symbol "published"]]) := by
  decide +kernel

example : observeConsTail (.symbol "head") = some ([], []) := by decide +kernel

/-- The ground packet needs no second traversal for substitution. -/
theorem ground_borrowedRoots (bindings : Subst) (valid : Unifying.Idempotent bindings) (fields : List Atom)
    (ground : ∀ value ∈ fields.map (borrowedRoot bindings), isGroundAtom value = true) :
    fields.map (borrowedRoot bindings) = fields.map (Unifying.resolve bindings) := by
  rw [← resolve_borrowedRoots bindings valid]
  conv_lhs => rw [← List.map_id (fields.map (borrowedRoot bindings))]
  apply List.map_congr_left
  intro value member
  exact (Unifying.applySubst_ground _ _ (ground value member)).symm

theorem borrowedRoots_ready_step (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (bindings : Subst) (valid : Unifying.Idempotent bindings) (target : Eval.Target) (fields : List Atom)
    (index : Nat) :
    Unifying.step registry
        { caller with control := .arguments bindings target [] (fields.map (borrowedRoot bindings)) index } =
      Unifying.step registry { caller with control := .arguments bindings target [] fields index } := by
  simp only [Unifying.step, resolve_borrowedRoots bindings valid]

/-- A read of ready roots is local to this dispatch. Exhaustion and a step
that cannot enter still retain the original fields and branch. -/
def runBorrowedRoots (registry : SpaceSemantics.Program) (caller : Unifying.Configuration) (bindings : Subst)
    (target : Eval.Target) (fields : List Atom) (index : Nat) : Nat → Unifying.Outcome
  | 0 => .exhausted { caller with control := .arguments bindings target [] fields index }
  | fuel + 1 =>
      match Unifying.step registry
          { caller with control := .arguments bindings target [] (fields.map (borrowedRoot bindings)) index } with
      | some next => Unifying.run registry fuel next
      | none => .exhausted { caller with control := .arguments bindings target [] fields index }

theorem runBorrowedRoots_exact (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (bindings : Subst) (valid : Unifying.Idempotent bindings) (target : Eval.Target) (fields : List Atom)
    (index fuel : Nat) :
    runBorrowedRoots registry caller bindings target fields index fuel =
      Unifying.run registry fuel { caller with control := .arguments bindings target [] fields index } := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      simp only [runBorrowedRoots, borrowedRoots_ready_step registry caller bindings valid, Unifying.run]
      cases Unifying.step registry { caller with control := .arguments bindings target [] fields index } <;> rfl

example : borrowedRoot [("x", .expression [.symbol "pair", .var "outer"])] (.var "x") =
    .expression [.symbol "pair", .var "outer"] := rfl

example : Unifying.resolve [("x", .symbol "new")]
      (borrowedRoot [("x", .symbol "old")] (.var "x")) ≠
    Unifying.resolve [("x", .symbol "new")] (.var "x") := by decide

def splitPairSlots (left right rest : String) : List Atom → Option Subst
  | [.expression [first, second], tail] => some [(left, first), (right, second), (rest, tail)]
  | _ => none

open PeTTaOccurrenceSlots.OpenOperands in
/-- The two projected fields of a ready sequence can bind three private
slots at once. The middle read retains the same caller variables after the
first slot is filled. The ordinary binder still spends its source debit. -/
theorem splitPairSlots_run (caller : Unifying.Configuration) (bindings : Subst) (left right rest : String)
    (first second body : Atom) (tail : List Atom) (fuel : Nat)
    (leftFresh : Unifying.FreshLocal left bindings) (leftAvoids : Unifying.Avoids left first)
    (rightFresh : Unifying.FreshLocal right ((left, first) :: bindings))
    (rightAvoids : Unifying.Avoids right second)
    (restFresh : Unifying.FreshLocal rest ((right, second) :: (left, first) :: bindings))
    (restAvoids : Unifying.Avoids rest (.expression tail))
    (firstReady : Unifying.resolve bindings first = first)
    (secondReady : Unifying.resolve ((left, first) :: bindings) second = second)
    (restReady : Unifying.resolve ((right, second) :: (left, first) :: bindings) (.expression tail) = .expression tail)
    (pairReady : Unifying.resolve bindings (.expression [first, second]) = .expression [first, second])
    (fieldsReady : Unifying.resolve bindings (.expression [.expression [first, second], .expression tail]) =
      .expression [.expression [first, second], .expression tail]) :
    let registry := programAt caller.state.core
    let input := Atom.expression (.expression [first, second] :: tail)
    let pattern := Atom.expression [.expression [.var left, .var right], .var rest]
    let value := Atom.expression [.expression [first, second], .expression tail]
    ((sequenceFields input).bind (splitPairSlots left right rest)).map
        (fun updates => Unifying.run registry fuel (resumeBorrowedLet caller body bindings updates)) =
      some (Unifying.run registry (fuel + 1)
        { caller with
          control := .returned [⟨value, bindings⟩], frames := .bind pattern body :: caller.frames }) := by
  have pair : ReadsPattern bindings (.expression [.var left, .var right]) (.expression [first, second])
      [(left, first), (right, second)] :=
    .tuple rfl pairReady (.cons (.slot left first leftFresh leftAvoids firstReady)
      (.cons (.slot right second rightFresh rightAvoids secondReady) (.nil _)))
  have fields : ReadsFields bindings [.expression [.var left, .var right], .var rest]
      [.expression [first, second], .expression tail] [(left, first), (right, second), (rest, .expression tail)] :=
    .cons pair (.cons (.slot rest _ restFresh restAvoids restReady) (.nil _))
  simpa only [sequenceFields, splitPairSlots, Option.bind_some, Option.map_some] using
    sequenceFields_bind_run (programAt caller.state.core) caller
      (input := .expression (.expression [first, second] :: tail)) rfl rfl fieldsReady fields body fuel

example : splitPairSlots "left" "right" "rest" [.expression [.var "caller", .var "caller"], .expression []] =
    some [("left", .var "caller"), ("right", .var "caller"), ("rest", .expression [])] := rfl

example : splitPairSlots "left" "right" "rest" [.var "unresolved", .expression []] = none := rfl

end ReachedOperands

theorem reached_drive_exact (plan : PeTTaOccurrenceSlots.Planner) :
    PeTTaOccurrenceSlots.drive (fun source => PeTTaOccurrenceSlots.advanceWith
      (programAt source.state.core) plan source) = PeTTaOccurrenceSlots.drive LiveRegistry.step := by
  congr 1
  funext source
  rw [PeTTaOccurrenceSlots.advanceWith_exact, LiveRegistry.step_eq_indexed, PeTTaExecution.programAt_exact]

/-- Select the next source occurrence from a completed register operation.
The branch sees the same lexical bindings, store, and saved continuation. -/
def integerBranch (operation : PeTTaOccurrenceSlots.ReadyInteger.Operation)
    (slots : Array Atom) (left right : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (yes no : Atom) : Option Unifying.Configuration :=
  (PeTTaOccurrenceSlots.ReadyInteger.execute operation slots left right caller bindings).bind fun result =>
    match result.control with
    | .returned [answer] =>
        some { result with
          control := .sequence
            [.evaluate answer.bindings (if answer.value == Effects.boolean true then yes else no)] [] }
    | _ => none

/-- A compiled comparison and its branch spend the two source debits. Any
effects of the selected occurrence start from the reached live configuration. -/
theorem integerBranch_run (operation : PeTTaOccurrenceSlots.ReadyInteger.Operation)
    (slots : Array Atom) (left right index fuel : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (writtenLeft writtenRight yes no : Atom) (lhs rhs : Int)
    (readLeft : slots[left]? = some (.grounded (.int lhs)))
    (readRight : slots[right]? = some (.grounded (.int rhs)))
    (valueLeft : Unifying.resolve bindings writtenLeft = .grounded (.int lhs))
    (valueRight : Unifying.resolve bindings writtenRight = .grounded (.int rhs)) :
    let registry := programAt caller.state.core
    (integerBranch operation slots left right caller bindings yes no).map (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + 2) { caller with
        control := .arguments bindings (.function operation.head) [] [writtenLeft, writtenRight] index
        frames := .branch yes no :: caller.frames }) := by
  dsimp only
  have ready := PeTTaOccurrenceSlots.ReadyInteger.execute_step
    (programAt caller.state.core) operation { caller with frames := .branch yes no :: caller.frames }
    bindings slots left right index writtenLeft writtenRight lhs rhs readLeft readRight valueLeft valueRight
  conv_rhs => arg 1; rw [Unifying.run]
  rw [← ready]
  simp [integerBranch, PeTTaOccurrenceSlots.ReadyInteger.execute, readLeft, readRight,
    Unifying.run, Unifying.step]

/-- Hand a prepared key to PeTTa's exact ordered selector. Each tried
pattern can refine caller bindings before its body takes the continuation. -/
def metatypeCase (slots : Array Atom) (input : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (cases : SpaceSemantics.Cases) : Option Unifying.Configuration :=
  (PeTTaOccurrenceSlots.readPreparedMetatype slots input caller bindings).bind fun key =>
    match key.control with
    | .returned answers =>
        (Unifying.selectAnswers cases answers).map fun selected =>
          { key with control := .sequence selected [] }
    | _ => none

theorem metatypeCase_steps (slots : Array Atom) (input index : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (cases : SpaceSemantics.Cases) (operand : Atom)
    (ready : slots[input]? = some (Unifying.resolve bindings operand)) :
    let registry := programAt caller.state.core
    metatypeCase slots input caller bindings cases =
      (Unifying.step registry { caller with
        control := .arguments bindings (.function "get-metatype") [] [operand] index
        frames := .select cases :: caller.frames }).bind (Unifying.step registry) := by
  dsimp only
  have read := PeTTaOccurrenceSlots.readPreparedMetatype_step (programAt caller.state.core)
    slots input index { caller with frames := .select cases :: caller.frames } bindings operand ready
  rw [← read]
  simp [metatypeCase, PeTTaOccurrenceSlots.readPreparedMetatype, ready, Unifying.step]
  cases Unifying.selectAnswers cases
    [⟨StdLib.metatype caller.state (Unifying.resolve bindings operand), bindings⟩] <;> rfl

/-- Read the metatype from the reached registry and choose a literal arm.
Only a completed operand can supply the comparison. -/
def metatypeBranch (slots : Array Atom) (input : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (tag : String) (metatypeFirst : Bool) (yes no : Atom) : Option Unifying.Configuration :=
  slots[input]?.map fun value =>
    let metatype := StdLib.metatype caller.state value
    let same := if metatypeFirst then metatype == .symbol tag else .symbol tag == metatype
    { caller with control := .sequence [.evaluate bindings (if same then yes else no)] [] }

def metatypeBranchSource (caller : Unifying.Configuration) (bindings : Subst) (operand : Atom)
    (index : Nat) (tag : String) (metatypeFirst : Bool) (yes no : Atom) : Unifying.Configuration :=
  let compare := if metatypeFirst then Unifying.Frame.argument (.function "==") [.symbol tag] [] 0
    else Unifying.Frame.argument (.function "==") [] [.symbol tag] 1
  { caller with
    control := .arguments bindings (.function "get-metatype") [] [operand] index
    frames := compare :: .branch yes no :: caller.frames }

private theorem metatype_unchanged_by_resolution (state : Effects.State) (bindings : Subst) (value : Atom) :
    Unifying.resolve bindings (StdLib.metatype state value) = StdLib.metatype state value := by
  cases value with
  | symbol name => simp only [StdLib.metatype]; split <;> rfl
  | var | expression | grounded => rfl

private theorem equality_reads_literal (registry : SpaceSemantics.Program) (index : Nat) :
    Eval.argumentIsRaw registry "==" index = false := by
  have known : StdLib.known "==" = true := by decide
  simp [Eval.argumentIsRaw, known, StdLib.rawArgument]

private theorem boolean_tests_true (result : Bool) :
    (Effects.boolean result == Effects.boolean true) = result := by
  cases result <;> decide

/-- Both authored orders retain the exact administrative source debits.
The source frames assembling the comparison are discharged before the
selected body resumes behind the caller's original frames. -/
theorem metatypeBranch_run (slots : Array Atom) (input index fuel : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (tag : String) (metatypeFirst : Bool) (operand yes no : Atom)
    (ready : slots[input]? = some (Unifying.resolve bindings operand)) :
    let registry := programAt caller.state.core
    (metatypeBranch slots input caller bindings tag metatypeFirst yes no).map (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + if metatypeFirst then 13 else 7)
        (metatypeBranchSource caller bindings operand index tag metatypeFirst yes no)) := by
  have noIO : Eval.ioHead "==" = false := by decide
  have known : StdLib.known "==" = true := by decide
  have noRemove : "==" ≠ "remove-atom" := by decide
  have noMatch : "==" ≠ "match" := by decide
  have compareInputs (left right : Atom) : Unifying.primitiveInputs "==" caller.uses [left, right] =
      [left, right] := rfl
  have compareOutputs (answers : List Atom) : Unifying.primitiveOutputs "==" caller.uses answers = answers := rfl
  have compareUses (answers : List Atom) : Unifying.primitiveUses "==" answers = 0 := rfl
  have observeIO : Eval.ioHead "get-metatype" = false := by decide
  have observeKnown : StdLib.known "get-metatype" = true := by decide
  have observeNoRemove : "get-metatype" ≠ "remove-atom" := by decide
  have observeNoMatch : "get-metatype" ≠ "match" := by decide
  have observeInputs (value : Atom) : Unifying.primitiveInputs "get-metatype" caller.uses [value] = [value] := rfl
  have observeOutputs (answers : List Atom) :
      Unifying.primitiveOutputs "get-metatype" caller.uses answers = answers := rfl
  have observeUses (answers : List Atom) : Unifying.primitiveUses "get-metatype" answers = 0 := rfl
  have observe (value : Atom) : StdLib.apply caller.state "get-metatype" [value] =
      .ok (caller.state, [StdLib.metatype caller.state value]) := rfl
  have literalResolution : Unifying.resolve bindings (.symbol tag) = .symbol tag := rfl
  dsimp only
  cases metatypeFirst <;>
    simp only [metatypeBranch, metatypeBranchSource, ready, Unifying.run, Unifying.step,
      StdLib.structural_equality, noIO, known, noRemove, noMatch, compareInputs, compareOutputs, compareUses,
      observeIO, observeKnown, observeNoRemove, observeNoMatch, observeInputs, observeOutputs, observeUses, observe,
      equality_reads_literal, literalResolution, metatype_unchanged_by_resolution, boolean_tests_true,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, Option.map_some, Nat.add_zero]

theorem metatypeBranch_reads_reached_registration :
    let value := Atom.symbol "branch-observation"
    let yes := Atom.symbol "symbolic"
    let no := Atom.symbol "other"
    let before := Unifying.start Effects.empty value
    let rows := [Atom.expression [.symbol "=", .expression [value], .symbol "body"]]
    let after := { before with state := NamedSpaces.Store.new rows [] }
    let choose := fun state => (metatypeBranch #[value] 0 state [] "Symbol" true yes no).map (·.control)
    [choose before, choose after] =
      [some (.sequence [.evaluate [] yes] []), some (.sequence [.evaluate [] no] [])] := rfl

theorem metatypeBranch_declines_missing (slots : Array Atom) (input : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (tag : String) (metatypeFirst : Bool) (yes no : Atom) (missing : slots[input]? = none) :
    metatypeBranch slots input caller bindings tag metatypeFirst yes no = none := by
  simp [metatypeBranch, missing]

namespace NativeMetatype

inductive Test where
  | expression | variable | symbol | grounded
  deriving DecidableEq

def Test.name : Test → String
  | .expression => "Expression"
  | .variable => "Variable"
  | .symbol => "Symbol"
  | .grounded => "Grounded"

/-- A reached nominal or ordinary expression has a structural metatype.
The live classifier supplies a symbol verdict only where it can matter. -/
def Test.run (test : Test) (world : Effects.State) : Atom → Bool
  | .expression _ => decide (test = .expression)
  | .var _ => decide (test = .variable)
  | .grounded _ => decide (test = .grounded)
  | .symbol name =>
      match test with
      | .expression | .variable => false
      | .symbol | .grounded => StdLib.metatype world (.symbol name) == .symbol test.name

theorem Test.run_exact (test : Test) (world : Effects.State) (ready : Atom) :
    test.run world ready = (StdLib.metatype world ready == .symbol test.name) := by
  cases ready with
  | expression | var | grounded => cases test <;> rfl
  | symbol name =>
      cases test <;> try rfl
      all_goals
        simp only [Test.run, StdLib.metatype, Test.name]
        split <;> rfl

def branch (test : Test) (slots : Array Atom) (input : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (yes no : Atom) : Option Unifying.Configuration :=
  slots[input]?.bind fun value => (PeTTaOccurrenceSlots.ReadySequence.ordinaryResult value).map fun admitted =>
    { caller with control := .sequence [.evaluate bindings (if test.run caller.state admitted then yes else no)] [] }

theorem branch_exact (test : Test) (slots : Array Atom) (input : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (value yes no : Atom) (ready : slots[input]? = some value)
    (ordinary : PeTTaOccurrenceSlots.ReadySequence.ordinaryResult value = some value) :
    branch test slots input caller bindings yes no =
      metatypeBranch slots input caller bindings test.name true yes no := by
  simp only [branch, ready, Option.bind_some, ordinary, Option.map_some, metatypeBranch,
    Test.run_exact, ↓reduceIte]

theorem branch_defers_error (test : Test) (caller : Unifying.Configuration) (yes no : Atom) :
    branch test #[.expression [.symbol "Error"]] 0 caller [] yes no = none := rfl

end NativeMetatype

namespace BinderHeadSpine

open Unifying (Configuration)
open PeTTaOccurrenceSlots (FreshPatternHead)

/-- The binder compiler follows expression heads only. The operand of
its proof is the reached ordinary source term after carrier admission. -/
def variableAt : Nat → Atom → Option String
  | _, .var name => some name
  | fuel + 1, .expression (head :: _) => variableAt fuel head
  | _, _ => none

def admit (bindings : Subst) (fuel : Nat) (head : Atom) : Option String := do
  let name ← variableAt fuel head
  if bindings.lookup name = none then some name else none

theorem variableAt_sound {bindings : Subst} (fuel : Nat) (head : Atom) (name : String)
    (found : variableAt fuel head = some name) (free : bindings.lookup name = none) :
    FreshPatternHead bindings head := by
  induction fuel generalizing head with
  | zero =>
      cases head <;> simp [variableAt] at found
      subst name
      exact .free _ free
  | succ fuel ih =>
      cases head with
      | var written =>
          simp [variableAt] at found
          subst name
          exact .free _ free
      | expression fields =>
          cases fields with
          | nil => simp [variableAt] at found
          | cons first rest => exact .nested rest (ih first (by simpa [variableAt] using found))
      | symbol _ | grounded _ => simp [variableAt] at found

theorem admit_sound {bindings : Subst} {fuel : Nat} {head : Atom} {name : String}
    (admitted : admit bindings fuel head = some name) : FreshPatternHead bindings head := by
  unfold admit at admitted
  cases found : variableAt fuel head with
  | none => simp [found] at admitted
  | some written =>
      by_cases free : bindings.lookup written = none
      · exact variableAt_sound fuel head written found free
      · simp [found, free] at admitted

/-- If the caller's result already supplied the head, retain the live
pattern path. The earlier discovery of a variable on the spine is insufficient. -/
theorem bound_head_declines (bindings : Subst) (fuel : Nat) (head : Atom) (name : String) (value : Atom)
    (found : variableAt fuel head = some name) (assigned : bindings.lookup name = some value) :
    admit bindings fuel head = none := by simp [admit, found, assigned]

theorem dispatch_on_the_step (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (fuel : Nat) (head : Atom) (arguments : List Atom) (name : String)
    (admitted : admit bindings fuel head = some name) :
    Unifying.step registry { caller with control := .dynamic bindings head arguments } =
      let value := Atom.expression (Unifying.resolve bindings head :: arguments.map (Unifying.resolve bindings))
      some { caller with control := .returned [⟨value, bindings⟩] } :=
  FreshPatternHead.dynamic_data registry caller bindings head arguments (admit_sound admitted)

private def inner : Atom := .expression [.var "function", .var "argument"]

example : admit [] 2 inner = some "function" := rfl
example : admit [("function", .symbol "named")] 2 inner = none := rfl

end BinderHeadSpine

/-- Two reached references to the same unbound cell agree without
publishing a binding. Only the resolved coordinate determines this
case, so it is unchanged when references use different headers. -/
theorem same_resolved_cell_unifies (bindings : Subst) (left right : Atom) (cell : String)
    (fromLeft : Unifying.resolve bindings left = .var cell)
    (fromRight : Unifying.resolve bindings right = .var cell) :
    Unifying.unify bindings left right = .ok bindings := by
  cases budget : Unifying.fuelFor bindings left right with
  | zero => simp [Unifying.fuelFor] at budget
  | succ fuel => simp [Unifying.unify, budget, Unifying.unifyTerms, fromLeft, fromRight]

example :
    Unifying.unify [("left", .var "shared"), ("right", .var "shared")]
      (.var "left") (.var "right") =
      .ok [("left", .var "shared"), ("right", .var "shared")] := rfl

example : Unifying.unify [] (.var "left") (.var "right") = .ok [("left", .var "right")] := rfl

namespace HostSlotReadback

open PeTTaOccurrenceSlots (SlotTerm force)

/-- Occurrences of outgoing cells in the order the host will name them. -/
def names (owned : String → Bool) : Atom → List String
  | .var name => if owned name then [name] else []
  | .expression fields => fieldsNames fields
  | _ => []
where
  fieldsNames : List Atom → List String
    | [] => []
    | first :: rest => names owned first ++ fieldsNames rest

structure Term where
  atom : Atom
  cells : List String
  deriving DecidableEq

def exportAtom (bindings : Subst) (owned : String → Bool) (atom : Atom) : Term :=
  let image := applySubst bindings atom
  { atom := image, cells := names owned image }

/-- Build ordinary host syntax from resolved leaves, carrying the ordered
occurrence inventory with the same traversal. -/
def read (slots : Array Atom) (bindings : Subst) (owned : String → Bool) : SlotTerm → Option Term
  | .literal atom => some (exportAtom bindings owned atom)
  | .read index => slots[index]?.map (exportAtom bindings owned)
  | .node children => do
      let (fields, cells) ← readFields children
      return ⟨.expression fields, cells⟩
where
  readFields : List SlotTerm → Option (List Atom × List String)
    | [] => some ([], [])
    | first :: rest => do
        let head ← read slots bindings owned first
        let (fields, cells) ← readFields rest
        return (head.atom :: fields, head.cells ++ cells)

/-- Readback agrees with materializing the authored syntax first and then
projecting its bindings and cell inventory. Both can decline absent slots. -/
theorem read_exact (slots : Array Atom) (bindings : Subst) (owned : String → Bool) :
    ∀ code, read slots bindings owned code = (force slots code).map (exportAtom bindings owned)
  | .literal _ => rfl
  | .read _ => rfl
  | .node children => by
      simp only [read, force]
      rw [fields_exact children]
      cases force.forceArgs slots children <;> rfl
where
  fields_exact : ∀ children,
      read.readFields slots bindings owned children = (force.forceArgs slots children).map
        (fun fields => (applySubst.applySubstList bindings fields,
          names.fieldsNames owned (applySubst.applySubstList bindings fields)))
    | [] => rfl
    | first :: rest => by
        simp only [read.readFields, force.forceArgs, read_exact slots bindings owned first,
          fields_exact rest]
        cases force slots first <;> cases force.forceArgs slots rest <;> rfl

structure Packet where
  goal : Atom
  receiver : Atom
  cells : List String
  deriving DecidableEq

def packet (goal receiver : Term) : Packet :=
  ⟨goal.atom, receiver.atom, (goal.cells ++ receiver.cells).eraseDups⟩

def emit (slots : Array Atom) (bindings : Subst) (owned : String → Bool)
    (goal receiver : SlotTerm) : Option Packet := do
  let first ← read slots bindings owned goal
  let second ← read slots bindings owned receiver
  return packet first second

def reference (slots : Array Atom) (bindings : Subst) (owned : String → Bool)
    (goal receiver : SlotTerm) : Option Packet := do
  let first ← force slots goal
  let second ← force slots receiver
  return packet (exportAtom bindings owned first) (exportAtom bindings owned second)

/-- The reference and direct routes name each shared cell once, with goal
occurrences before cells that appear only in the receiver. -/
theorem export_exact (slots : Array Atom) (bindings : Subst) (owned : String → Bool)
    (goal receiver : SlotTerm) : emit slots bindings owned goal receiver =
      reference slots bindings owned goal receiver := by
  simp only [emit, reference, read_exact]
  cases force slots goal <;> cases force slots receiver <;> rfl

example :
    (emit #[.var "shared", .var "caller", .var "output"] [("output", .var "alias")]
      (· != "caller") (.node [.read 0, .read 1, .read 0]) (.node [.read 2, .read 0])).map
        Packet.cells = some ["shared", "alias"] := by decide +kernel

example : emit #[] [] (fun _ => true) (.literal (.symbol "goal")) (.read 0) = none := rfl

/-! An emission reads all its roots under one captured binding and naming
scope. A node identifier names the same immutable input within that scope.
The cache of images expires before the host can act on the packet. -/

structure Images where
  lookup : Nat → Option Term
  work : Nat

def Images.empty : Images := ⟨fun _ => none, 0⟩

def Images.sound (render : Nat → Option Term) (images : Images) : Prop :=
  ∀ key value, images.lookup key = some value → render key = some value

def readImage (render : Nat → Option Term) (charge : Nat → Nat) (key : Nat)
    (images : Images) : Option Term × Images :=
  match images.lookup key with
  | some value => (some value, images)
  | none =>
      let value := render key
      (value, ⟨fun other => if other = key then value else images.lookup other,
        images.work + charge key⟩)

theorem readImage_exact (render : Nat → Option Term) (charge : Nat → Nat) (key : Nat)
    (images : Images) (sound : images.sound render) :
    (readImage render charge key images).1 = render key ∧
      (readImage render charge key images).2.sound render := by
  cases found : images.lookup key with
  | some value =>
      simpa only [readImage, found] using And.intro (sound key value found).symm sound
  | none =>
      simp only [readImage, found]
      refine ⟨trivial, ?_⟩
      intro other image stored
      by_cases same : other = key
      · subst other
        simpa using stored
      · exact sound other image (by simpa [same] using stored)

def readPorts (render : Nat → Option Term) (charge : Nat → Nat) :
    List Nat → Images → Option (List Term) × Images
  | [], images => (some [], images)
  | key :: keys, images =>
      match readImage render charge key images with
      | (none, next) => (none, next)
      | (some first, next) =>
          let rest := readPorts render charge keys next
          (rest.1.map (first :: ·), rest.2)

/-- Cached images preserve the order of the ports, and an unavailable
value ends the same packet preparation. The roots may include caller
refinements returned together with the original goal and receiver. -/
theorem readPorts_exact (render : Nat → Option Term) (charge : Nat → Nat) (keys : List Nat)
    (images : Images) (sound : images.sound render) :
    (readPorts render charge keys images).1 = keys.mapM render := by
  induction keys generalizing images with
  | nil => rfl
  | cons key keys ih =>
      have valid := readImage_exact render charge key images sound
      cases found : readImage render charge key images with
      | mk result next =>
          rw [found] at valid
          cases result with
          | none => simp [readPorts, found, ← valid.1]
          | some first =>
              simp [readPorts, found, ← valid.1, ih next valid.2]
              cases List.mapM render keys <;> rfl

def emitWithImages (slots : Array Atom) (bindings : Subst) (owned : String → Bool)
    (sources : Nat → SlotTerm) (goal receiver : Nat) : Option Packet :=
  let render key := read slots bindings owned (sources key)
  match (readPorts render (fun _ => 0) [goal, receiver] Images.empty).1 with
  | some [first, second] => some (packet first second)
  | _ => none

theorem emitWithImages_exact (slots : Array Atom) (bindings : Subst) (owned : String → Bool)
    (sources : Nat → SlotTerm) (goal receiver : Nat) :
    emitWithImages slots bindings owned sources goal receiver =
      emit slots bindings owned (sources goal) (sources receiver) := by
  have emptySound : Images.empty.sound (fun k => read slots bindings owned (sources k)) := by
    intro key value seen
    cases seen
  unfold emitWithImages emit
  dsimp only
  rw [readPorts_exact _ _ _ _ emptySound]
  simp only [List.mapM_cons, List.mapM_nil]
  cases read slots bindings owned (sources goal) <;>
    cases read slots bindings owned (sources receiver) <;> rfl

/-- A second port asking for the same materialized node pays that node's
construction cost once for the packet, even when its size is unbounded. -/
theorem repeatedImage_work (render : Nat → Option Term) (charge : Nat → Nat)
    (key : Nat) (value : Term) (complete : render key = some value) :
    (readPorts render charge [key, key] Images.empty).2.work = charge key := by
  simp [readPorts, readImage, Images.empty, complete]

example :
    let node (_ : Nat) : SlotTerm := .node [.read 0, .read 0]
    (emitWithImages #[.var "cell"] [] (fun _ => true) node 0 0).map Packet.cells =
      some ["cell"] := by decide +kernel

example :
    let render : Nat → Option Term := fun _ => none
    (readPorts render (fun _ => 1) [0, 0] Images.empty).2.work = 1 := rfl

end HostSlotReadback

namespace LiveBindingHandoff

open PeTTaOccurrenceSlots (SlotTerm lower force capture)
open EagerDFS.Destination (Cursor Goal Policy machine freshName letGoals prepare)

/-- Written binder operands are compiled as syntax over the equation's slots.
The handed-off goal sees the reached bindings and original receiver. -/
def enter {Context : Type} (layout : List String) (code : SlotTerm)
    (caller : Cursor Context) (bindings : Subst) (receiver : Atom)
    (registry : SpaceSemantics.Program) : Option (Cursor Context) := do
  let term ← force (capture layout bindings.lookup) code
  let .expression [.symbol "let", pattern, producer, body] := term | none
  let source := { caller.control with goals := .evaluate term receiver :: caller.control.goals }
  let joined := Atom.var (freshName source 0)
  return { caller with control := { source with
    goals := letGoals .relational registry pattern producer body receiver joined ++ caller.control.goals } }

def source {Context : Type} (caller : Cursor Context) (bindings : Subst)
    (pattern producer body receiver : Atom) : Cursor Context :=
  let term := Atom.expression [.symbol "let", applySubst bindings pattern,
    applySubst bindings producer, applySubst bindings body]
  let goals := Goal.evaluate term receiver :: caller.control.goals
  { caller with control := { caller.control with goals := goals } }

/-- Reifying the reached slot values and planning the host's two demands
gives the destination machine's actual transition. It can choose either
operand first. The same join cell is passed to both requests. -/
theorem enter_exact {Context : Type} (caller : Cursor Context) (bindings : Subst)
    (pattern producer body receiver : Atom) (registry : SpaceSemantics.Program)
    (layout : List String) (code : SlotTerm)
    (lowered : lower layout (.expression [.symbol "let", pattern, producer, body]) = some code) :
    (enter layout code caller bindings receiver registry).map (fun reached => .silent reached) =
      (machine .relational registry).step (source caller bindings pattern producer body receiver) := by
  rw [enter, PeTTaOccurrenceSlots.force_lower layout bindings _ code lowered]
  simp [source, machine, prepare, EagerDFS.Destination.replace, applySubst,
    applySubst.applySubstList]

private def fixedProducer : Atom := .expression [.symbol "Datum", .symbol "payload"]
private def callablePattern : Atom := .expression [.symbol "named", .var "capture"]
private def answer : Atom := .var "capture"
private def receiver : Atom := .var "outer"
private def join : Atom := .var "pair"

private def before : SpaceSemantics.Program := { equations := [], declarations := [] }
private def after : SpaceSemantics.Program :=
  { before with equations := [{ head := "named", arguments := [.var "x"], body := .var "x" }] }

/-- An installed equation changes the legal order at the same source
occurrence and destination. Taking the binder first from the old view would
give the wrong schedule after that write. -/
theorem live_registry_changes_binding_order :
    letGoals .relational before callablePattern fixedProducer answer receiver join =
      [.evaluate callablePattern join, .evaluate fixedProducer join, .evaluate answer receiver] ∧
    letGoals .relational after callablePattern fixedProducer answer receiver join =
      [.evaluate fixedProducer join, .evaluate callablePattern join, .evaluate answer receiver] := by
  decide +kernel

end LiveBindingHandoff

namespace FreshEquationResult

open Unifying (Configuration freshName)
open EagerDFS.Destination.ClauseChoice (names pattern)

/-- The selected body can issue a private result when the authored variable
is the entire body and the head never binds it. -/
structure Code (equation : SpaceSemantics.Equation) where
  name : String
  written : equation.body = .var name
  outsideHead : name ∉ names [pattern equation]

def compile (equation : SpaceSemantics.Equation) : Option (Code equation) :=
  match written : equation.body with
  | .var name =>
      if outside : name ∉ names [pattern equation] then some ⟨name, written, outside⟩ else none
  | _ => none

/-- The allocated result is outside both the caller's support and the
renamed head, so selecting the clause cannot bind its return coordinate. -/
theorem Code.private_in_activation {equation : SpaceSemantics.Equation} (code : Code equation)
    (caller : EagerDFS.Destination.Control) (occurrence : Nat) :
    let rename := EagerDFS.Destination.ClauseChoice.rename caller occurrence
      (EagerDFS.Destination.ClauseChoice.clauseAtoms equation)
    rename code.name ∉ caller.support ∧
      ∀ input ∈ names [pattern equation], rename input ≠ rename code.name := by
  dsimp only
  refine ⟨EagerDFS.Destination.ClauseChoice.rename_fresh _ _ _ _, ?_⟩
  intro input inHead same
  have inputIn : input ∈ names (EagerDFS.Destination.ClauseChoice.clauseAtoms equation) := by
    obtain ⟨atom, member, varMem⟩ := List.mem_flatMap.mp inHead
    have this : atom = pattern equation := by simpa using member
    subst atom
    exact List.mem_flatMap.mpr ⟨pattern equation, by simp [EagerDFS.Destination.ClauseChoice.clauseAtoms], varMem⟩
  have resultIn : code.name ∈ names (EagerDFS.Destination.ClauseChoice.clauseAtoms equation) :=
    List.mem_flatMap.mpr ⟨.var code.name, by simp [EagerDFS.Destination.ClauseChoice.clauseAtoms, code.written],
      by change code.name ∈ [code.name]; simp⟩
  have equal := EagerDFS.Destination.ClauseChoice.rename_injective_on caller occurrence _ inputIn resultIn same
  exact code.outsideHead (equal ▸ inHead)

def source (caller : Configuration) (bindings : Subst) (use : Nat)
    (equation : SpaceSemantics.Equation) : Configuration :=
  { caller with control := .evaluate bindings (Unifying.rename use equation.body) }

def Code.publish {equation : SpaceSemantics.Equation} (code : Code equation)
    (caller : Configuration) (bindings : Subst) (use : Nat) : Configuration :=
  { caller with control := .returned [⟨.var (freshName use code.name), bindings⟩] }

/-- The result instruction belongs to the selected occurrence's frame. Its
handoff preserves the receiver, the other pending branches, and the world. -/
theorem Code.handoff_exact {equation : SpaceSemantics.Equation} (code : Code equation)
    (registry : SpaceSemantics.Program) (caller : Configuration) (bindings : Subst) (use : Nat)
    (fresh : bindings.lookup (freshName use code.name) = none) :
    Unifying.step registry (source caller bindings use equation) =
      some (code.publish caller bindings use) := by
  simp [source, code.written, Unifying.step, Unifying.rename, Code.publish]
  exact Unifying.resolve_var_free fresh

theorem Code.run_exact {equation : SpaceSemantics.Equation} (code : Code equation)
    (registry : SpaceSemantics.Program) (caller : Configuration) (bindings : Subst) (use fuel : Nat)
    (fresh : bindings.lookup (freshName use code.name) = none) :
    Unifying.run registry (fuel + 1) (source caller bindings use equation) =
      Unifying.run registry fuel (code.publish caller bindings use) := by
  simp only [Unifying.run, source]
  rw [← source, code.handoff_exact registry caller bindings use fresh]

example : (compile ⟨"f", [.var "a"], .var "private"⟩).isSome = true := by decide
example : (compile ⟨"f", [.expression [.symbol "box", .var "a"]], .var "a"⟩).isSome = false := by decide

end FreshEquationResult

namespace ConstructorDestination

open EagerDFS.Destination (Cursor Control Goal machine freshSlots replace refine)
open EagerDFS.Destination (callable)

def shape (control : Control) (head : String) (fields : List Atom) : Atom :=
  .expression (.symbol head :: freshSlots control fields.length)

def fieldGoals (control : Control) (fields : List Atom) : List Goal :=
  (fields.zip (freshSlots control fields.length)).map (fun (field, slot) => .evaluate field slot)

/-- The queued fields retain their source expressions. The shape goal owns
only the fresh output coordinates and is due before any field runs. -/
def enter {Context : Type} (caller : Cursor Context) (head : String) (fields : List Atom)
    (destination : Atom) (older : List Goal) : Cursor Context :=
  let scheduled := .equate (shape caller.control head fields) destination :: fieldGoals caller.control fields ++ older
  { caller with control := replace caller.control scheduled }

theorem enter_step {Context : Type} (registry : SpaceSemantics.Program) (caller : Cursor Context)
    (head : String) (fields : List Atom) (destination : Atom) (older : List Goal)
    (atGoal : caller.control.goals = .evaluate (.expression (.symbol head :: fields)) destination :: older)
    (ordinary : EagerDFS.Destination.Source.lexicalForm (.expression (.symbol head :: fields)) = false)
    (unscoped : EagerDFS.Destination.Source.scopedForm (.expression (.symbol head :: fields)) = false)
    (data : callable registry head = false) :
    (machine .relational registry).step caller = some (.silent (enter caller head fields destination older)) := by
  exact EagerDFS.Destination.Source.Step.execution (.expanded _ _ _ _ atGoal unscoped
    (.construction head fields ordinary data))

/-- The exact matcher may refuse before opening a field. In the success
case the original body frame carries the resulting equations and work. -/
def meetShape {Context : Type} (caller : Cursor Context) (head : String) (fields : List Atom)
    (destination : Atom) (older : List Goal) : EagerDFS.Destination.Source.Action Context :=
  let entered := enter caller head fields destination older
  match refine caller.control.bindings (shape caller.control head fields) destination with
  | none => .finish (.noValue caller.control.bindings, entered)
  | some bindings =>
      let matched := { entered.control with bindings, goals := fieldGoals caller.control fields ++ older }
      .silent { entered with control := matched }

theorem meetShape_step {Context : Type} (registry : SpaceSemantics.Program) (caller : Cursor Context)
    (head : String) (fields : List Atom) (destination : Atom) (older : List Goal) :
    (machine .relational registry).step (enter caller head fields destination older) =
      some (meetShape caller head fields destination older) := by
  simp [machine, enter, replace, meetShape]
  rfl

theorem refused_keeps_reached_world {Context : Type} (caller : Cursor Context)
    (head : String) (fields : List Atom) (destination : Atom) (older : List Goal)
    (refused : refine caller.control.bindings (shape caller.control head fields) destination = none) :
    meetShape caller head fields destination older =
      .finish (.noValue caller.control.bindings, enter caller head fields destination older) := by
  simp [meetShape, refused]

/-- A rigid head mismatch fails at the initial shape goal, even if a field
would later perform an effect. The field code and world stay pending. -/
theorem different_head_refuses {Context : Type} (caller : Cursor Context)
    (head target : String) (fields expected : List Atom) (older : List Goal) (different : head ≠ target) :
    meetShape caller head fields (.expression (.symbol target :: expected)) older =
      .finish (.noValue caller.control.bindings,
        enter caller head fields (.expression (.symbol target :: expected)) older) := by
  apply refused_keeps_reached_world
  apply (EagerDFS.Destination.refinement_iff _ _ _ none).mp
  apply EagerDFS.Destination.Refinement.refused
  rintro ⟨environment, _, equal⟩
  rw [shape, Bridges.ScopedClosedEquationSource.read_expression,
    Bridges.ScopedClosedEquationSource.read_expression] at equal
  simp only [List.map_cons] at equal
  have same := (List.cons.inj (Atom.expression.inj equal)).1
  simp only [EagerDFS.Destination.read_eq_applyTypeValuation,
    Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement.applyTypeValuation] at same
  exact different (Atom.symbol.inj same)

end ConstructorDestination

namespace ComputedHeadDestination

/-- A reached computed data head publishes the already-demanded values.
The original continuation still owns what the resulting value must meet. -/
def publish (caller : Unifying.Configuration) (bindings : Subst) (head : Atom)
    (operands : List Atom) : Option Unifying.Configuration :=
  let reached := Unifying.resolve bindings head
  if (Unifying.partial? reached).isNone &&
      !Unifying.runtimeCallable caller.state reached caller.privateCode then
    let answer := Unifying.Answer.mk (.expression (reached :: operands.map (Unifying.resolve bindings))) bindings
    some { caller with control := .returned [answer] }
  else none

theorem publish_step (registry : SpaceSemantics.Program) (caller : Unifying.Configuration)
    (bindings : Subst) (head : Atom) (operands : List Atom)
    (notPartial : Unifying.partial? (Unifying.resolve bindings head) = none)
    (inert : Unifying.runtimeCallable caller.state (Unifying.resolve bindings head) caller.privateCode = false) :
    publish caller bindings head operands =
      Unifying.step registry { caller with control := .dynamic bindings head operands } := by
  have step := Unifying.transition_step (registry := registry)
    (Unifying.Transition.dynamic_data (source := { caller with control := .dynamic bindings head operands })
      rfl notPartial inert)
  simpa [publish, notPartial, inert] using step.symm

/-- A callable acquired between occurrences leaves this data publication to
ordinary dispatch, with every supplied value and its continuation intact. -/
theorem callable_handoff (caller : Unifying.Configuration) (bindings : Subst)
    (head : Atom) (operands : List Atom)
    (callable : Unifying.runtimeCallable caller.state (Unifying.resolve bindings head) caller.privateCode = true) :
    publish caller bindings head operands = none := by
  simp [publish, callable]

end ComputedHeadDestination

namespace ReachedMetatype

open PeTTaOccurrenceSlots (readPreparedMetatype readPreparedMetatype_run)
open PeTTaOccurrenceSlots.ReadySequence (ordinaryResult)

def source (caller : Unifying.Configuration) (bindings : Subst) (operand : Atom)
    (index : Nat) : Unifying.Configuration :=
  { caller with control := .arguments bindings (.function "get-metatype") [] [operand] index }

/-- The permission is read at the reached instruction. The slot is an
already demanded operand, so the classifier consults the current caller's
state while the value retains its identity in the frame. -/
def enter (permitted : Bool) (slots : Array Atom) (input : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) : Option Unifying.Configuration := do
  if !permitted then none else
    let value ← slots[input]?
    let _ ← ordinaryResult value
    readPreparedMetatype slots input caller bindings

/-- Admission consumes the source observation debit. An open boundary or
an exhausted budget leaves the original source configuration in charge. -/
def run (permitted : Bool) (slots : Array Atom) (input index : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) (operand : Atom) (fuel : Nat) : Unifying.Outcome :=
  let registry := programAt caller.state.core
  let fallback := Unifying.run registry fuel (source caller bindings operand index)
  match fuel with
  | 0 => fallback
  | remaining + 1 =>
      ((enter permitted slots input caller bindings).map (Unifying.run registry remaining)).getD fallback

theorem run_exact (permitted : Bool) (slots : Array Atom) (input index : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) (operand : Atom) (fuel : Nat)
    (ready : slots[input]? = some (Unifying.resolve bindings operand)) :
    run permitted slots input index caller bindings operand fuel =
      Unifying.run (programAt caller.state.core) fuel (source caller bindings operand index) := by
  cases fuel with
  | zero => rfl
  | succ remaining =>
      have same := readPreparedMetatype_run (programAt caller.state.core) slots input index
        caller bindings operand remaining ready
      cases permitted with
      | false => simp [run, enter]
      | true =>
          cases ordinary : ordinaryResult (Unifying.resolve bindings operand) with
          | none => simp [run, enter, ready, ordinary]
          | some admitted =>
              have resumed : (enter true slots input caller bindings).map
                  (Unifying.run (programAt caller.state.core) remaining) =
                  some (Unifying.run (programAt caller.state.core) (remaining + 1)
                    (source caller bindings operand index)) := by
                simpa [enter, ready, ordinary, source] using same
              simp only [run, resumed, Option.getD_some]

theorem run_closed (permitted : Bool) (slots : Array Atom) (input index : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) (value : Atom) (fuel : Nat)
    (closed : isGroundAtom value = true) (ready : slots[input]? = some value) :
    run permitted slots input index caller bindings value fuel =
      Unifying.run (programAt caller.state.core) fuel (source caller bindings value index) :=
  run_exact permitted slots input index caller bindings value fuel
    (by simpa only [Unifying.resolve, Unifying.applySubst_ground _ _ closed] using ready)

theorem withdrawn_permission (slots : Array Atom) (input : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) :
    enter false slots input caller bindings = none := rfl

theorem closed_symbol_reads_reached_registration :
    let value := Atom.symbol "already-demanded-name"
    let before := Unifying.start Effects.empty value
    let rows := [Atom.expression [.symbol "=", .expression [value], .symbol "body"]]
    let after := { before with state := NamedSpaces.Store.new rows [] }
    let bindings : Subst := [("unrelated", .grounded (.int 3))]
    let observed := fun state => (enter true #[value] 0 state bindings).map (·.control)
    [observed before, observed after] =
      [some (.returned [⟨.symbol "Symbol", bindings⟩]), some (.returned [⟨.symbol "Grounded", bindings⟩])] := rfl

end ReachedMetatype

namespace MaterializedSupport

abbrev Coordinate := Nat × Nat

/-- Relative order is inherited from the immutable value's enumeration.
An unframed name contributes no frame registration. -/
def coordinates (decode : String → Option Coordinate) (value : Atom) : List Coordinate :=
  ((atomFreeVars value).filterMap decode).eraseDups

def stage (decode : String → Option Coordinate) (frame : Nat)
    (value : Atom) : Option (List Coordinate) :=
  let support := coordinates decode value
  if support.all (fun coordinate => coordinate.1 != frame) then some support else none

/-- The inventory decides the fresh-frame test and supplies the same
ordered coordinates that publication would otherwise discover again. -/
theorem stage_exact (decode : String → Option Coordinate) (frame : Nat)
    (value : Atom) (support : List Coordinate) :
    stage decode frame value = some support ↔
      (∀ name ∈ atomFreeVars value, ∀ coordinate, decode name = some coordinate → coordinate.1 ≠ frame) ∧
      support = coordinates decode value := by
  have criterion :
      ((coordinates decode value).all (fun coordinate => coordinate.1 != frame)) = true ↔
        ∀ name ∈ atomFreeVars value, ∀ coordinate, decode name = some coordinate → coordinate.1 ≠ frame := by
    rw [List.all_eq_true]
    constructor
    · intro excludes name member coordinate decoded
      have present : coordinate ∈ coordinates decode value := by
        rw [coordinates, List.mem_eraseDups]
        exact List.mem_filterMap.mpr ⟨name, member, decoded⟩
      simpa using excludes coordinate present
    · intro excludes coordinate member
      rw [coordinates, List.mem_eraseDups] at member
      obtain ⟨name, present, decoded⟩ := List.mem_filterMap.mp member
      simpa using excludes name present coordinate decoded
  by_cases admitted : ((coordinates decode value).all (fun coordinate => coordinate.1 != frame)) = true
  · constructor
    · intro staged
      have order : coordinates decode value = support := by
        simpa [stage, admitted] using staged
      exact ⟨criterion.mp admitted, order.symm⟩
    · rintro ⟨_, rfl⟩
      simp [stage, admitted]
  · constructor
    · intro staged
      simp [stage, admitted] at staged
    · rintro ⟨outside, _⟩
      exact (admitted (criterion.mpr outside)).elim

theorem stage_avoids_destination (decode : String → Option Coordinate) (frame : Nat)
    (value : Atom) (support : List Coordinate) (key : String) (slot : Nat)
    (destination : decode key = some (frame, slot)) (staged : stage decode frame value = some support) :
    Unifying.Avoids key value := by
  intro occurs
  exact ((stage_exact decode frame value support).mp staged).1 key occurs (frame, slot) destination rfl

/-- An unresolved source coordinate leaves staging to the ordinary
publication route. A name with no frame has a resolved empty reading. -/
def stageExisting (decode : String → Option (Option Coordinate)) (frame : Nat)
    (value : Atom) : Option (List Coordinate) :=
  if (atomFreeVars value).all (fun name => (decode name).isSome) then
    stage (fun name => (decode name).join) frame value
  else none

theorem stageExisting_declines_missing (decode : String → Option (Option Coordinate)) (frame : Nat)
    (value : Atom) (name : String) (present : name ∈ atomFreeVars value) (missing : decode name = none) :
    stageExisting decode frame value = none := by
  have denied : ¬ ((atomFreeVars value).all (fun name => (decode name).isSome)) = true := by
    intro admitted
    have known := List.all_eq_true.mp admitted name present
    simp [missing] at known
  simp [stageExisting, denied]

end MaterializedSupport

/-- Assign a completed value in the one-shot frame. Publishing a branch
requires escaping this frame to the ordinary immutable binding version. -/
def writePrivateSlot (region : BindingVersions.ExclusiveRegion) (slots : Array Atom)
    (input : Nat) (key : String) : Option BindingVersions.ExclusiveRegion :=
  slots[input]?.map fun value => region.write ⟨key, value⟩

theorem writePrivateSlot_handoff (caller : Unifying.Configuration) (bindings : Subst)
    (region : BindingVersions.ExclusiveRegion) (slots : Array Atom) (input : Nat)
    (key : String) (value body : Atom) (fuel : Nat)
    (aligned : region.denote = bindings.lookup)
    (ready : slots[input]? = some (Unifying.resolve bindings value))
    (fresh : Unifying.FreshLocal key bindings) (acyclic : Unifying.Avoids key value) :
    let registry := programAt caller.state.core
    let extended := (key, Unifying.resolve bindings value) :: bindings
    ∃ entered, writePrivateSlot region slots input key = some entered ∧
      (BindingVersions.Image.exclusive entered).escape.denote = Subst.lookup extended ∧
      Unifying.run registry (fuel + 1)
        { caller with control := .returned [⟨value, bindings⟩], frames := .bind (.var key) body :: caller.frames } =
      Unifying.run registry fuel { caller with control := .sequence [.evaluate extended body] [] } := by
  dsimp only
  refine ⟨region.write ⟨key, Unifying.resolve bindings value⟩, ?_, ?_, ?_⟩
  · simp [writePrivateSlot, ready]
  · rw [BindingVersions.escape_exact]
    change (region.write _).denote = _
    rw [BindingVersions.ExclusiveRegion.denote_write, aligned]
    funext lookup
    by_cases same : lookup = key
    · subst lookup
      simp [BindingVersions.logicalWrite, Subst.lookup]
    · rw [BindingVersions.logicalWrite_other _ _ _ same, Unifying.lookup_cons_ne (Ne.symm same)]
  · apply Unifying.run_succ_of_step
    simp [Unifying.step, Unifying.bindAnswers, Unifying.unifyBinding_fresh_local fresh value acyclic]

theorem writePrivateSlot_declines_missing (region : BindingVersions.ExclusiveRegion)
    (slots : Array Atom) (input : Nat) (key : String) (missing : slots[input]? = none) :
    writePrivateSlot region slots input key = none := by
  simp [writePrivateSlot, missing]

open PeTTaOccurrenceSlots.ReadySequence in
theorem readySequenceProjection_handoff (direction : SequenceProjection.Direction)
    (slots : Array Atom) (input : Nat) (caller : Unifying.Configuration)
    (bindings : Subst) (written : Atom)
    (ready : slots[input]? = some (Unifying.resolve bindings written)) :
    enter (.ofProjection direction) slots input caller bindings =
      ((SequenceProjection.project direction (Unifying.resolve bindings written)).bind ordinaryResult).map
        (fun observed => { caller with control := .returned [⟨observed, bindings⟩] }) := by
  unfold enter
  rw [ready]
  change ((Operation.ofProjection direction).read (Unifying.resolve bindings written)).bind
    (fun result => some { caller with control := .returned [⟨result, bindings⟩] }) = _
  rw [projection_exact]
  cases (SequenceProjection.project direction (Unifying.resolve bindings written)).bind ordinaryResult <;> rfl

open PeTTaOccurrenceSlots.ReadySequence in
theorem readySequenceSize_run (slots : Array Atom) (input index fuel : Nat)
    (caller : Unifying.Configuration) (bindings : Subst) (written : Atom) (items : List Atom)
    (ready : slots[input]? = some (.expression items))
    (resolved : Unifying.resolve bindings written = .expression items) :
    let registry := programAt caller.state.core
    (enter .size slots input caller bindings).map (Unifying.run registry fuel) =
      some (Unifying.run registry (fuel + 1) { caller with
        control := .arguments bindings (.function "size-atom") [] [written] index }) := by
  dsimp only
  have readValue : enter .size slots input caller bindings =
      some { caller with control := .returned [⟨.grounded (.int items.length), bindings⟩] } := by
    simp [enter, Operation.read, ready]
  conv_rhs => arg 1; rw [Unifying.run]
  rw [← size_step (programAt caller.state.core) slots input index caller bindings written items ready resolved,
    readValue]
  rfl

namespace PackedSequence

open Mettapedia.Machines.TIsa.PreparedSequenceViews
open PeTTaOccurrenceSlots.ReadySequence (Operation ordinaryResult)

abbrev fields := @Mettapedia.Machines.TIsa.PreparedSequenceViews.read Atom

/-- Execute a projection of a packed word referring to an ordinary
expression. The head reads one child and the tail advances the view. -/
def result (operation : Operation) (heap : Nat → List Atom) (view : View) : Option Atom :=
  let word := encode view
  match operation with
  | .head => (head? heap word).bind ordinaryResult
  | .tail =>
      let raw := heap (recordIndex word)
      ((next? word raw.length).map (fields heap)).bind
        (fun items => ordinaryResult (.expression items))
  | .size => some (.grounded (.int (length heap word)))

private theorem ready_head (items : List Atom) :
    items.head?.bind ordinaryResult = Operation.head.read (.expression items) := by
  cases items <;> rfl

private theorem ready_tail (items : List Atom) :
    items.tail?.bind (fun tail => ordinaryResult (.expression tail)) = Operation.tail.read (.expression items) := by
  cases items <;> rfl

theorem result_exact (operation : Operation) (heap : Nat → List Atom) (view : View)
    (fits : operation = .tail → view.start.val + 1 < 2^29) :
    result operation heap view = operation.read (.expression (fields heap (encode view))) := by
  cases operation with
  | head =>
      rw [result, head_exact]
      exact ready_head (fields heap (encode view))
  | size =>
      rw [result, length_exact]
      rfl
  | tail =>
      rw [result, recordIndex_encode, tail_option_exact heap view (fits rfl)]
      exact ready_tail (fields heap (encode view))

def enter (operation : Operation) (heap : Nat → List Atom) (view : View)
    (caller : Unifying.Configuration) (bindings : Subst) : Option Unifying.Configuration :=
  (result operation heap view).map fun value => { caller with control := .returned [⟨value, bindings⟩] }

theorem handoff (operation : Operation) (heap : Nat → List Atom) (view : View)
    (caller : Unifying.Configuration) (bindings : Subst)
    (fits : operation = .tail → view.start.val + 1 < 2^29) :
    enter operation heap view caller bindings =
      PeTTaOccurrenceSlots.ReadySequence.enter operation
        #[.expression (fields heap (encode view))] 0 caller bindings := by
  rw [enter, result_exact operation heap view fits]
  have ready : (#[.expression (fields heap (encode view))] : Array Atom)[0]? =
      some (.expression (fields heap (encode view))) := rfl
  let deliver := fun value => { caller with control := .returned [⟨value, bindings⟩] }
  change (operation.read (.expression (fields heap (encode view)))).map deliver =
    (#[.expression (fields heap (encode view))] : Array Atom)[0]?.bind
      (fun source => (operation.read source).bind (some ∘ deliver))
  rw [ready, Option.bind_some, Option.map_eq_bind]

end PackedSequence

namespace BorrowedHead

open Mettapedia.Machines.TIsa.PreparedHeadViews (Packet borrow header_length)
open Mettapedia.Machines.TIsa.PreparedPrefixRecords (headerLength)
open PeTTaOccurrenceSlots.ReadySequence (Operation ordinaryResult)

def read (operation : Operation) (packet : Packet Atom) : Option Atom :=
  match operation with
  | .head => ordinaryResult packet.first
  | .size => some (.grounded (.int (headerLength packet.sizeWord)))
  | .tail => none

theorem read_exact (operation : Operation) (admitted : operation ≠ .tail)
    (owner : Fin (2^32)) (first second : Atom) (rest : List Atom) (fits : rest.length + 2 < 2^32) :
    read operation (borrow owner first second rest fits) = operation.read (.expression (first :: second :: rest)) := by
  cases operation <;> simp_all [read, borrow, header_length, Operation.read]

def enter (operation : Operation) (packet : Packet Atom) (caller : Unifying.Configuration)
    (bindings : Subst) : Option Unifying.Configuration :=
  (read operation packet).map fun value => { caller with control := .returned [⟨value, bindings⟩] }

/-- Admission keeps the lexical capture and the ordinary continuation.
The answer uses the same sentinel check when the first field escapes. -/
theorem handoff (operation : Operation) (admitted : operation ≠ .tail)
    (owner : Fin (2^32)) (first second : Atom) (rest : List Atom) (fits : rest.length + 2 < 2^32)
    (caller : Unifying.Configuration) (bindings : Subst) :
    enter operation (borrow owner first second rest fits) caller bindings =
      PeTTaOccurrenceSlots.ReadySequence.enter operation #[.expression (first :: second :: rest)] 0 caller bindings := by
  rw [enter, read_exact operation admitted owner first second rest fits]
  simp [PeTTaOccurrenceSlots.ReadySequence.enter, Option.map_eq_bind]

theorem tail_reopens (packet : Packet Atom) (caller : Unifying.Configuration) (bindings : Subst) :
    enter .tail packet caller bindings = none := rfl

example (owner : Fin (2^32)) :
    read .head (borrow owner (.symbol "Empty") (.symbol "ignored") [] (by decide)) = none := rfl

end BorrowedHead

namespace NativePrepend

open Mettapedia.Machines.TIsa.PreparedPrefixRecords
open Mettapedia.Machines.TIsa.PreparedSequenceViews (View)

def deliver (caller : Unifying.Configuration) (bindings : Subst) (first : Atom)
    (tail : List Atom) : Option Unifying.Configuration :=
  (PeTTaOccurrenceSlots.ReadySequence.ordinaryResult (.expression (first :: tail))).map fun result =>
    { caller with control := .returned [⟨result, bindings⟩] }

/-- Publishing the new expression follows the ordinary constructor call.
The source step does not demand any of the retained tail's fields. -/
theorem handoff (caller : Unifying.Configuration) (bindings : Subst)
    (heap : Heap Atom) (view : View) (fields : List Atom) (first left right : Atom) (index : Nat)
    (tail : Reads heap view fields)
    (leftReady : Unifying.resolve bindings left = first)
    (rightReady : Unifying.resolve bindings right = .expression fields)
    (ordinary : PeTTaOccurrenceSlots.ReadySequence.ordinaryResult (.expression (first :: fields)) =
      some (.expression (first :: fields)))
    (place : Fin (2^32)) (vacant : heap place.val = none) (fits : fields.length + 1 < 2^32) :
    let newHeap := install heap place.val (.before (header ⟨fields.length + 1, fits⟩) first view)
    Reads newHeap ⟨place, 0⟩ (first :: fields) ∧ Reads newHeap view fields ∧
    Unifying.step (programAt caller.state.core)
      { caller with control := .arguments bindings (.function "cons-atom") [] [left, right] index } =
        deliver caller bindings first fields := by
  dsimp only
  obtain ⟨published, retained, _⟩ := prepend_exact tail place vacant first fits
  refine ⟨published, retained, ?_⟩
  have localOp : Eval.ioHead "cons-atom" = false := by decide
  have known : StdLib.known "cons-atom" = true := by decide
  simp [Unifying.step, localOp, known, leftReady, rightReady, StdLib.native_cons, deliver, ordinary,
    Unifying.primitiveInputs, Unifying.primitiveOutputs, Unifying.primitiveUses, Unifying.primitiveCopies]

theorem deliver_defers_error (caller : Unifying.Configuration) (bindings : Subst) (tail : List Atom) :
    deliver caller bindings (.symbol "Error") tail = none := rfl

end NativePrepend

theorem select_duplicate_keys (cases : SpaceSemantics.Cases) (key : Unifying.Answer) :
    Unifying.selectAnswers cases [key, key] =
      (Unifying.selectAnswers cases [key]).map (fun selected => selected ++ selected) := by
  cases selected : Unifying.selectCase key.bindings key.value cases with
  | none => simp [Unifying.selectAnswers, selected]
  | some branch =>
      cases branch with
      | none => simp [Unifying.selectAnswers, selected]
      | some entry => rcases entry with ⟨bound, body⟩; simp [Unifying.selectAnswers, selected]

/-- The write, the binding selection, and entry of the selected body spend
their own debits. At the hole, the original source and the selected
substitution run in the reached store, behind the original continuation. -/
theorem write_then_reopen_binding (caller : Eval.Configuration) (bindings selected : Subst)
    (handle : NamedSpaces.Handle) (row pattern body : Atom) (after : Effects.State)
    (concrete : row.isVariable = false) (inserted : Effects.insert caller.state handle row = some after)
    (matched : SpaceSemantics.matchBinding bindings pattern (Effects.boolean true) = some selected)
    (layout : List String) (code : PeTTaOccurrenceSlots.SlotTerm)
    (lowered : PeTTaOccurrenceSlots.lower layout body = some code) (fuel : Nat) :
    let before := PeTTaOccurrenceSlots.writeSource
      { caller with frames := .bind bindings pattern body :: caller.frames }
      bindings (Effects.handleValue handle) row
    let reached := { caller with state := after, frames := .sequence [] [] :: caller.frames }
    let handoff := { reached with control := .evaluate selected body }
    PeTTaOccurrenceSlots.reopen layout code reached selected = some handoff ∧
      PeTTaOccurrenceSlots.drive LiveRegistry.step (fuel + 3) before =
        PeTTaOccurrenceSlots.drive LiveRegistry.step fuel handoff := by
  dsimp only
  refine ⟨PeTTaOccurrenceSlots.reopen_lower layout body code _ selected lowered, ?_⟩
  let start := PeTTaOccurrenceSlots.writeSource
    { caller with frames := .bind bindings pattern body :: caller.frames }
    bindings (Effects.handleValue handle) row
  let written := PeTTaOccurrenceSlots.bindingSource
    { caller with state := after } (.bind bindings pattern body) [Effects.boolean true]
  let resume := { caller with state := after, control := .sequence [.evaluate selected body] [] }
  have writeStep : LiveRegistry.step start = some written := by
    rw [LiveRegistry.step_eq_indexed]
    exact PeTTaOccurrenceSlots.ready_write _ _ bindings handle row after concrete inserted
  have bindStep : LiveRegistry.step written = some resume := by
    rw [LiveRegistry.step_eq_indexed, PeTTaOccurrenceSlots.resumeLet_step]
    simp [resume, PeTTaOccurrenceSlots.resumeLet, PeTTaOccurrenceSlots.enterBodies, matched]
  change (match LiveRegistry.step start with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step (fuel + 2) next
    | none => .exhausted start) = _
  rw [writeStep]
  change (match LiveRegistry.step written with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step (fuel + 1) next
    | none => .exhausted written) = _
  rw [bindStep]
  change (match LiveRegistry.step resume with
    | some next => PeTTaOccurrenceSlots.drive LiveRegistry.step fuel next
    | none => .exhausted resume) = _
  rw [LiveRegistry.step_eq_indexed resume]
  rfl

private def answersAtReopenedCall (state : Effects.State) : Option (List Atom) := do
  let caller := Eval.start state (.symbol "caller")
  let code := PeTTaOccurrenceSlots.SlotTerm.node [.literal (.symbol "late"), .read 0]
  let reached ← PeTTaOccurrenceSlots.reopen ["x"] code caller [("x", .symbol "payload")]
  match PeTTaOccurrenceSlots.drive LiveRegistry.step 32 reached with
  | .complete _ values _ _ => some values
  | _ => none

/-- Replaying the same authored hole with the same lexical capture can
observe a newly callable head. Its two authored clauses both contribute. -/
theorem reopened_call_reads_live_program :
    let rule := Atom.expression [.symbol "=", .expression [.symbol "late", .var "input"], .symbol "answer"]
    let updated := NamedSpaces.Store.new [rule, rule] []
    [answersAtReopenedCall Effects.empty, answersAtReopenedCall updated] =
      [some [.expression [.symbol "late", .symbol "payload"]],
       some [.symbol "answer", .symbol "answer"]] := by
  decide +kernel

/-- Insertion of a fact changes the reached data. The equation and
declaration projections used for subsequent call admission stay fixed. -/
theorem self_fact_preserves_program_projection (before after : Effects.State) (fact : Atom)
    (notEquation : ∀ head arguments body,
      fact ≠ .expression [.symbol "=", .expression (.symbol head :: arguments), body])
    (notDeclaration : ∀ subject type, fact ≠ .expression [.symbol ":", subject, type])
    (inserted : Effects.insert before .self fact = some after) :
    (programAt after.core).equations = (programAt before.core).equations ∧
      (programAt after.core).declarations = (programAt before.core).declarations := by
  have core : after.core = before.core ++ [fact] := by
    change some { before with core := before.core ++ [fact] } = some after at inserted
    cases Option.some.inj inserted
    rfl
  let facts : SpaceSemantics.Program := { equations := [], declarations := [], facts := [fact], layout := [.fact] }
  have classified : SpaceSemantics.Indexes [fact] facts := .fact fact notEquation notDeclaration .nil
  have singleton : programAt [fact] = facts := by
    rw [PeTTaExecution.programAt_exact]
    exact (SpaceSemantics.index_exact _).unique classified
  rw [core, PeTTaExecution.declaration_contributions_compose, singleton]
  simp [SpaceSemantics.Program.append, facts]

/-- Insertion into a live data space can leave a call's rigid head plan
current. This claim concerns selection of the entered alternatives, before
their bodies get to observe the new store. -/
theorem reuse_rigid_head_after_fact (before after : Effects.State) (fact : Atom)
    (notEquation : ∀ head arguments body,
      fact ≠ .expression [.symbol "=", .expression (.symbol head :: arguments), body])
    (notDeclaration : ∀ subject type, fact ≠ .expression [.symbol ":", subject, type])
    (inserted : Effects.insert before .self fact = some after) (head : String) (values : List Atom) :
    PeTTaRigidHead.run (PeTTaRigidHead.compileHead (programAt before.core) head) head values =
      Eval.clauses (programAt after.core) head values := by
  apply PeTTaRigidHead.reuse_compiled_head
  rw [(self_fact_preserves_program_projection before after fact notEquation notDeclaration inserted).1]

/-- Installing an equation for a different head leaves the exact clause
decision reusable, even when the whole program's revision changes. -/
theorem reuse_rigid_head_after_other_equation (before after : Effects.State)
    (installed watched : String) (different : installed ≠ watched)
    (arguments : List Atom) (body : Atom) (values : List Atom)
    (inserted : Effects.insert before .self
      (.expression [.symbol "=", .expression (.symbol installed :: arguments), body]) = some after) :
    PeTTaRigidHead.run (PeTTaRigidHead.compileHead (programAt before.core) watched) watched values =
      Eval.clauses (programAt after.core) watched values := by
  let row := Atom.expression [.symbol "=", .expression (.symbol installed :: arguments), body]
  have core : after.core = before.core ++ [row] := by
    change some { before with core := before.core ++ [row] } = some after at inserted
    cases Option.some.inj inserted
    rfl
  let singleton : SpaceSemantics.Program :=
    { equations := [⟨installed, arguments, body⟩], declarations := [], layout := [.equation] }
  have added : programAt [row] = singleton := by
    rw [PeTTaExecution.programAt_exact]
    exact (SpaceSemantics.index_exact _).unique (.equation installed arguments body .nil)
  apply PeTTaRigidHead.reuse_compiled_head
  rw [core, PeTTaExecution.declaration_contributions_compose, added]
  simp [SpaceSemantics.Program.append, singleton, different]

theorem rule_shape {r : RuleWithCondition Nat Tm} (member : r ∈ rules) :
    r.rule.collect = [] ∧ r.rule.body.checks.all RuleSyntax.Presentation.Schematic.isGuard = true ∧ r.RangeRestrictedWith := by
  obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
  have ok := PeTTaExecution.compiled_rule_shape listed
  exact ⟨ok.1, ok.2.1, ScopedQueriesOnTheStep.still_restricted _ _ _ ok.2.2⟩

private noncomputable abbrev program :=
  specialized rows (relationGraph operations) {r | r ∈ rules}

noncomputable def theory (O : Type) [DecidableEq O] : GSLT := programSystem O program

private theorem positive : ∀ r ∈ program, DeterminedPositive r :=
  relations_fragment (fun _ member => (rule_shape member).1) (fun _ member => (rule_shape member).2.1)
    (fun _ member => (rule_shape member).2.2)

theorem realize_step {O : Type} [DecidableEq O] [Infinite O] {before after : Eval.Configuration} {start : SState O}
    (shown : EvalOnTheStep.Shows before start) (stepped : LiveRegistry.theory.Step before after) :
    ∃ final, (theory O).Step start final ∧ EvalOnTheStep.Shows after final := by
  obtain ⟨names, vacant, covers, reads⟩ := shown
  obtain ⟨rule, listed, fires⟩ := (relation_step_iff before names vacant covers _).mpr ⟨after, stepped, rfl⟩
  obtain ⟨compiled, member, matched⟩ := (rewritesBy_relations_iff (P := {r | r ∈ rules})).mpr ⟨rule, listed, fires⟩
  obtain ⟨firing, admitted, _, result⟩ := readsBag_forward_determined member (positive compiled member) reads matched
  exact ⟨_, ⟨firing, admitted, rfl⟩, cellSupportAfter before names,
    DeclarativeSpec.transition_empty_tail vacant ((PeTTaExecution.live_rewrite_iff _ _).mp stepped),
    transition_support names covers ((PeTTaExecution.live_rewrite_iff _ _).mp stepped), result⟩

theorem reflect_step {O : Type} [DecidableEq O] {before : Eval.Configuration} {start final : SState O}
    (shown : EvalOnTheStep.Shows before start) (fired : (theory O).Step start final) :
    ∃ after, LiveRegistry.theory.Step before after ∧ EvalOnTheStep.Shows after final := by
  obtain ⟨names, vacant, covers, reads⟩ := shown
  obtain ⟨firing, admitted, rfl⟩ := fired
  obtain ⟨bag, matched, result⟩ := readsBag_backward_determined reads firing admitted
    (makesDetermined_of_writes (positive firing.rule firing.member).2.2)
  obtain ⟨after, stepped, rfl⟩ := (relation_step_iff before names vacant covers bag).mp
    (rewritesBy_relations_iff.mp ⟨firing.rule, firing.member, matched⟩)
  exact ⟨after, stepped, cellSupportAfter before names,
    DeclarativeSpec.transition_empty_tail vacant ((PeTTaExecution.live_rewrite_iff _ _).mp stepped),
    transition_support names covers ((PeTTaExecution.live_rewrite_iff _ _).mp stepped), result⟩

theorem realize_path {O : Type} [DecidableEq O] [Infinite O] {before after : Eval.Configuration} {start : SState O}
    (shown : EvalOnTheStep.Shows before start) (path : ExecutionPath LiveRegistry.theory before after) :
    ∃ final, ∃ fired : ExecutionPath (theory O) start final,
      EvalOnTheStep.Shows after final ∧ fired.length = path.length := by
  induction path generalizing start with
  | refl _ => exact ⟨start, .refl start, shown, rfl⟩
  | cons step rest ih =>
    obtain ⟨_, fired, readNext⟩ := realize_step shown step.down
    obtain ⟨final, tail, readEnd, length⟩ := ih readNext
    exact ⟨final, .cons ⟨fired⟩ tail, readEnd, congrArg (· + 1) length⟩

theorem reflect_path {O : Type} [DecidableEq O] {before : Eval.Configuration} {start final : SState O}
    (shown : EvalOnTheStep.Shows before start) (fired : ExecutionPath (theory O) start final) :
    ∃ after, ∃ path : ExecutionPath LiveRegistry.theory before after,
      EvalOnTheStep.Shows after final ∧ path.length = fired.length := by
  induction fired generalizing before with
  | refl _ => exact ⟨before, .refl before, shown, rfl⟩
  | cons first rest ih =>
    obtain ⟨_, step, readNext⟩ := reflect_step shown first.down
    obtain ⟨after, tail, readEnd, length⟩ := ih readNext
    exact ⟨after, .cons ⟨step⟩ tail, readEnd, congrArg (· + 1) length⟩

theorem shows_snapshot (initial : Snapshot) :
    ∃ state : SState Nat, EvalOnTheStep.Shows initial.decode state := by
  obtain ⟨state, shown⟩ := exists_reads {configurationCode initial.decode initial.cellNames}
  exact ⟨state, initial.cellNames, initial.decode_empty_tail, initial.decode_cell_support, shown⟩

/-- The executable source traversal derives a path with the original
step count; a budget does not charge the unused part after completion. -/
theorem snapshot_budget_path (fuel : Nat) (initial : Snapshot) :
    ∃ path : ExecutionPath LiveRegistry.theory initial.decode (LiveRegistry.nativeAdvance fuel initial).decode,
      path.length = (LiveRegistry.emitTrace fuel initial).length := by
  induction fuel generalizing initial with
  | zero => exact ⟨.refl _, rfl⟩
  | succ fuel ih =>
    cases advanced : LiveRegistry.nativeStep initial with
    | none =>
      rw [LiveRegistry.nativeAdvance, LiveRegistry.emitTrace, advanced]
      exact ⟨.refl _, rfl⟩
    | some next =>
      rw [LiveRegistry.nativeAdvance, LiveRegistry.emitTrace, advanced]
      obtain ⟨path, length⟩ := ih next
      exact ⟨.cons ⟨LiveRegistry.nativeStep_source _ _ advanced⟩ path, congrArg (· + 1) length⟩

theorem realizes_snapshot_budget {O : Type} [DecidableEq O] [Infinite O] (fuel : Nat) (initial : Snapshot)
    {start : SState O} (shown : EvalOnTheStep.Shows initial.decode start) :
    ∃ final, ∃ fired : ExecutionPath (theory O) start final,
      EvalOnTheStep.Shows (LiveRegistry.nativeAdvance fuel initial).decode final ∧
      fired.length = (LiveRegistry.emitTrace fuel initial).length := by
  obtain ⟨sourcePath, count⟩ := snapshot_budget_path fuel initial
  obtain ⟨final, fired, done, length⟩ := realize_path shown sourcePath
  exact ⟨final, fired, done, length.trans count⟩

/-- Specializing a source expression reaches the next live configuration with
the same residual credit as the evaluator. Both halves concern the complete
configuration, including captured bindings, input, and prior output. -/
theorem specialized_prefix_exact {layout : List String} {written : Atom}
    (code : PeTTaSourceSpecialization.Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (fuel : Nat) :
    let driven := code.enter caller bindings fuel
    let before := { caller with control := .evaluate bindings written }
    let later := PeTTaSourceSpecialization.sourceCore.runSlice
      (fuel - driven.used) driven.target
    LiveRegistry.theory.MultiStep before driven.target ∧
      (later.1, driven.used + later.2) = PeTTaSourceSpecialization.sourceCore.runSlice fuel before :=
  ⟨PeTTaSourceSpecialization.prefix_reaches _, code.continue_exact caller bindings fuel⟩

/-- Consecutive branch observations may run before equation alternatives are
published. The successor is still an evaluation at the reached source with
the original capture, world and emitted output. -/
theorem specialized_branches_exact {layout : List String} {written : Atom}
    (code : PeTTaSourceSpecialization.Code layout written)
    (caller : Eval.Configuration) (bindings : Subst) (rounds fuel : Nat) :
    let driven := code.enterBranches caller bindings rounds fuel
    let before := { caller with control := .evaluate bindings written }
    let later := PeTTaSourceSpecialization.sourceCore.runSlice (fuel - driven.used) driven.target
    LiveRegistry.theory.MultiStep before driven.target ∧
      (later.1, driven.used + later.2) = PeTTaSourceSpecialization.sourceCore.runSlice fuel before ∧
      driven.target.state = caller.state ∧ driven.target.output = caller.output ∧
      ∃ occurrence, driven.target.control = .evaluate bindings occurrence :=
  ⟨PeTTaSourceSpecialization.prefix_reaches _,
    (code.enterBranches caller bindings rounds fuel).continue_exact,
    code.enterBranches_keeps_capture caller bindings rounds fuel⟩

/-- A lexical producer and its admitted body share the source debit. When
the return cannot be resumed, the boundary retains the live producer state. -/
theorem specialized_producer_sequence_exact {written : Atom}
    (focus : PeTTaSourceSpecialization.ProducerFocus written)
    (caller : Eval.Configuration) (bindings : Subst) (producerFuel bodyFuel : Nat) :
    let driven := focus.runSequence caller bindings producerFuel bodyFuel
    let before := { caller with control := .evaluate bindings written }
    let fuel := focus.debit + producerFuel + bodyFuel
    let later := PeTTaSourceSpecialization.sourceCore.runSlice (fuel - driven.used) driven.target
    LiveRegistry.theory.MultiStep before driven.target ∧
      (later.1, driven.used + later.2) = PeTTaSourceSpecialization.sourceCore.runSlice fuel before :=
  ⟨PeTTaSourceSpecialization.prefix_reaches _, focus.runSequence_exact caller bindings producerFuel bodyFuel⟩

theorem specialized_producer_return_exact {written : Atom}
    (focus : PeTTaSourceSpecialization.ProducerFocus written) (caller : Eval.Configuration)
    (bindings : Subst) (fuel : Nat) :
    let driven := focus.runToReturn caller bindings fuel
    let before := { caller with control := .evaluate bindings written }
    let later := PeTTaSourceSpecialization.sourceCore.runSlice (fuel - driven.used) driven.target
    LiveRegistry.theory.MultiStep before driven.target ∧
      (later.1, driven.used + later.2) = PeTTaSourceSpecialization.sourceCore.runSlice fuel before :=
  ⟨PeTTaSourceSpecialization.prefix_reaches _, focus.runToReturn_exact caller bindings fuel⟩

open PeTTaCompiledEquationEntry in
/-- Dispatch prepared open operands at the ready call and carry the selected
configuration forward with the ordinary dispatch debit. -/
def runCapturedOpen {layout : List String} {written : List Atom} {head : String} (plan : CompiledHead head)
    (operands : Option (OpenArguments layout written)) (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (image : BindingVersions.Image)
    (index fuel : Nat) : Unifying.Outcome :=
  match stepCapturedOpen plan operands registry caller bindings image index with
  | none => Unifying.run registry (fuel + 1) (readyOpenSource caller bindings head written index)
  | some reached => Unifying.run registry fuel reached

open PeTTaCompiledEquationEntry in
theorem runCapturedOpen_exact {layout : List String} {written : List Atom} {head : String} (plan : CompiledHead head)
    (operands : Option (OpenArguments layout written)) (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (bindings : Subst) (image : BindingVersions.Image)
    (index fuel : Nat) (kept : image.denote = bindings.lookup) (valid : Unifying.Idempotent bindings) :
    runCapturedOpen plan operands registry caller bindings image index fuel =
      Unifying.run registry (fuel + 1) (readyOpenSource caller bindings head written index) := by
  rw [runCapturedOpen, stepCapturedOpen_exact _ _ _ _ _ _ _ kept valid]
  split
  · rfl
  · rename_i successor reached
    exact (Unifying.run_succ_of_step _ _ _ successor reached).symm

open PeTTaCompiledEquationEntry in
/-- Enter each producer answer with its own reached branch image. The list
keeps repeated answers and its authored consumer order. -/
def runCapturedOpenAnswers {layout : List String} {written : List Atom} {head : String}
    (plan : CompiledHead head) (operands : OpenArguments layout written) (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) (index fuel : Nat) : List Unifying.Outcome :=
  answers.map fun answer => runCapturedOpen plan (some operands) registry caller answer.bindings
    (.shared (.root answer.bindings.lookup)) index fuel

open PeTTaCompiledEquationEntry in
theorem runCapturedOpenAnswers_exact {layout : List String} {written : List Atom} {head : String}
    (plan : CompiledHead head) (operands : OpenArguments layout written) (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) (index fuel : Nat)
    (valid : ∀ answer ∈ answers, Unifying.Idempotent answer.bindings) :
    runCapturedOpenAnswers plan operands registry caller answers index fuel =
      answers.map (fun answer => Unifying.run registry (fuel + 1)
        (readyOpenSource caller answer.bindings head written index)) := by
  unfold runCapturedOpenAnswers
  apply List.map_congr_left
  intro answer member
  exact runCapturedOpen_exact _ _ _ _ _ _ _ _ rfl (valid answer member)

open PeTTaSourceSpecialization in
/-- A guard's answers choose prepared arms in the reached world. Bindings
belong to each answer occurrence, including repeated visits to the same arm. -/
def resumeLiveConditional {layout : List String} {yes no : Atom}
    (positive : Code layout yes) (negative : Code layout no) (caller : Unifying.Configuration)
    (answers : List Unifying.Answer) : Unifying.Configuration :=
  { caller with control := .sequence (answers.map fun answer =>
      let next := captureBranch positive negative answer.bindings answer.value
      .evaluate next.bindings next.source) [] }

open PeTTaSourceSpecialization in
theorem resumeLiveConditional_step {layout : List String} {yes no : Atom}
    (positive : Code layout yes) (negative : Code layout no) (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) :
    Unifying.step registry { caller with
      control := .returned answers, frames := .branch yes no :: caller.frames } =
      some (resumeLiveConditional positive negative caller answers) := by
  simp only [Unifying.step, resumeLiveConditional]
  congr 3
  apply List.map_congr_left
  intro answer _
  unfold captureBranch
  split <;> rfl

open PeTTaSourceSpecialization in
/-- Charge the guard's source continuation exactly once. The result
includes any interruption during the selected arm or a later answer. -/
theorem resumeLiveConditional_run {layout : List String} {yes no : Atom}
    (positive : Code layout yes) (negative : Code layout no) (registry : SpaceSemantics.Program)
    (caller : Unifying.Configuration) (answers : List Unifying.Answer) (fuel : Nat) :
    Unifying.run registry (fuel + 1) { caller with
      control := .returned answers, frames := .branch yes no :: caller.frames } =
      Unifying.run registry fuel (resumeLiveConditional positive negative caller answers) :=
  Unifying.run_succ_of_step _ _ _ _ (resumeLiveConditional_step positive negative registry caller answers)

open PeTTaSourceSpecialization in
example (caller : Unifying.Configuration) :
    let value := Atom.var "captured"
    let alternative := Atom.symbol "other"
    let first : Subst := [("captured", .symbol "first")]
    let second : Subst := [("captured", .symbol "second")]
    let answers : List Unifying.Answer :=
      [⟨Effects.boolean true, first⟩, ⟨Effects.boolean false, second⟩, ⟨Effects.boolean true, first⟩]
    (resumeLiveConditional (compile ["captured"] value) (compile ["captured"] alternative) caller answers).control =
      .sequence [.evaluate first value, .evaluate second alternative, .evaluate first value] [] := rfl

open PeTTaCompiledEquationEntry in
def runDemandedArgument (code : PeTTaOccurrenceSlots.SlotTerm) (authoredValue : Bool)
    (registry : SpaceSemantics.Program) (caller : Unifying.Configuration) (bindings : Subst)
    (target : Eval.Target) (written : Atom) (pending values : List Atom) (index fuel : Nat) : Unifying.Outcome :=
  match ArgumentDemand.enter code authoredValue registry caller bindings target written pending values index with
  | none => Unifying.run registry (fuel + 1) (ArgumentDemand.source caller bindings target written pending values index)
  | some reached => Unifying.run registry fuel reached

open PeTTaCompiledEquationEntry in
/-- The demand-only preparation consumes the same argument-entry step,
leaving the child evaluator and all later argument frames in place. -/
theorem runDemandedArgument_exact (code : PeTTaOccurrenceSlots.SlotTerm) (authoredValue : Bool)
    (registry : SpaceSemantics.Program) (caller : Unifying.Configuration) (bindings : Subst)
    (target : Eval.Target) (written : Atom) (pending values : List Atom) (index fuel : Nat) :
    runDemandedArgument code authoredValue registry caller bindings target written pending values index fuel =
      Unifying.run registry (fuel + 1) (ArgumentDemand.source caller bindings target written pending values index) := by
  rw [runDemandedArgument, ArgumentDemand.enter_exact]
  split
  · rfl
  · rename_i successor reached
    exact (Unifying.run_succ_of_step _ _ _ successor reached).symm

namespace ReachedDeconstruction

open Mettapedia.Languages.MeTTa.OSLFCore (Atom deconsAtom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)

/-- Observation of an ordinary reached operand. The outer option distinguishes a
bare cell that needs live evaluation from an entered operation with no answer. -/
def observe (value : Atom) : Option (Option (Atom × Atom)) :=
  match value with
  | .var _ => none
  | .expression (first :: rest) => some (some (first, .expression rest))
  | _ => some none

theorem entered_exact {value : Atom} {parts : Option (Atom × Atom)}
    (entered : observe value = some parts) : deconsAtom value = parts := by
  cases value with
  | var _ => cases entered
  | expression fields => cases fields <;> simpa [observe, deconsAtom] using entered
  | symbol _ => simpa [observe, deconsAtom] using entered
  | grounded _ => simpa [observe, deconsAtom] using entered

/-- Reading the same lexical bindings before the split gives the same two
children as reading through the borrowed head and tail after the split. -/
theorem read_after_split (bindings : Subst) (first : Atom) (rest : List Atom) :
    observe (applySubst bindings (.expression (first :: rest))) =
      some (some (applySubst bindings first, applySubst bindings (.expression rest))) := rfl

example :
    observe (.expression [.var "shared", .var "shared", .var "separate"]) =
      some (some (.var "shared", .expression [.var "shared", .var "separate"])) := rfl

example : observe (.expression []) = some none := rfl
example : observe (.var "whole") = none := rfl

example : observe (applySubst [("whole", .expression [.symbol "ready"])] (.var "whole")) =
    some (some (.symbol "ready", .expression [])) := by decide +kernel

end ReachedDeconstruction

namespace ReachedCaseDefault

open Mettapedia.GSLT.LanguageDef.NativeControlCase (Match selectArm)

structure Arm (Pattern Body : Type) where
  pattern : Pattern
  body : Body
  writtenDefault : Bool

variable {Store Key Pattern Body : Type}

/-- One reached key answer tries ordinary patterns in source order. The
default's flag belongs to the arm occurrence, regardless of its current pattern. -/
def sourceFind (unify : Match Store Key Pattern) (entry : Store) (key : Key) :
    List (Arm Pattern Body) → Option (Store × Body)
  | [] => none
  | arm :: rest =>
      if arm.writtenDefault then sourceFind unify entry key rest
      else match unify entry key arm.pattern with
        | none => sourceFind unify entry key rest
        | some refined => some (refined, arm.body)

def ordinaryArms (arms : List (Arm Pattern Body)) : List (Pattern × Body) :=
  arms.filterMap fun arm => if arm.writtenDefault then none else some (arm.pattern, arm.body)

theorem ordinary_selection (unify : Match Store Key Pattern) (entry : Store)
    (key : Key) (arms : List (Arm Pattern Body)) :
    sourceFind unify entry key arms = selectArm unify entry key (ordinaryArms arms) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      cases default : arm.writtenDefault with
      | true =>
          have split : ordinaryArms (arm :: rest) = ordinaryArms rest := by
            simp [ordinaryArms, default]
          rw [sourceFind, split]
          simpa [default] using ih
      | false =>
          have next : sourceFind unify entry key rest =
              selectArm unify entry key (ordinaryArms rest) := ih
          rw [sourceFind]
          simp only [default, Bool.false_eq_true, ↓reduceIte]
          change (match unify entry key arm.pattern with
            | none => sourceFind unify entry key rest
            | some refined => some (refined, arm.body)) = _
          have split : ordinaryArms (arm :: rest) = (arm.pattern, arm.body) :: ordinaryArms rest := by
            simp [ordinaryArms, default]
          rw [split, selectArm]
          cases unify entry key arm.pattern <;> simp [next]

/-- The selected body inherits the refined store. A default is selected
only after completed zero, even when a delivered key matched no arm. -/
def source (unify : Match Store Key Pattern) (entry : Store)
    (arms : List (Arm Pattern Body)) (keys : List Key) (complete : Bool) :
    List (Store × Body) × Bool :=
  if complete && keys.isEmpty then
    (((arms.find? Arm.writtenDefault).map fun arm => (entry, arm.body)).toList, complete)
  else (keys.filterMap fun key => sourceFind unify entry key arms, complete)

inductive KeyCode (Value : Type) where
  | literal (value : Value)
  | slot (index : Nat)
  | observe (operand : KeyCode Value)

/-- Outer None requests the source route. Some None is a known zero. -/
def read (slots : Array Key) (observe : Key → Option (Option Key)) :
    KeyCode Key → Option (Option Key)
  | .literal value => some (some value)
  | .slot index => slots[index]?.map some
  | .observe operand => do
      match ← read slots observe operand with
      | none => some none
      | some value => observe value

def selectPrepared (unify : Match Store Key Pattern) (entry : Store)
    (arms : List (Arm Pattern Body)) (slots : Array Key) (observe : Key → Option (Option Key))
    (key : KeyCode Key) : Option (List (Store × Body) × Bool) :=
  match read slots observe key with
  | some (some value) => some ((selectArm unify entry value (ordinaryArms arms)).toList, true)
  | _ => none

/-- Only one reached value enters. Every other observation resumes the
source, which owns both exhausted and interrupted completion. -/
theorem entered_exact (unify : Match Store Key Pattern) (entry : Store)
    (arms : List (Arm Pattern Body)) (slots : Array Key) (observe : Key → Option (Option Key))
    (key : KeyCode Key) (value : Key)
    (delivered : read slots observe key = some (some value)) :
    selectPrepared unify entry arms slots observe key = some (source unify entry arms [value] true) := by
  simp [selectPrepared, source, delivered, ordinary_selection, Option.toList]
  cases h : selectArm unify entry value (ordinaryArms arms) <;> simp [List.filterMap, h]

theorem completed_zero_handoff (unify : Match Store Key Pattern) (entry : Store)
    (arms : List (Arm Pattern Body)) (slots : Array Key) (observe : Key → Option (Option Key))
    (key : KeyCode Key) (empty : read slots observe key = some none) :
    selectPrepared unify entry arms slots observe key = none := by simp [selectPrepared, empty]

private def arms : List (Arm String String) :=
  [⟨"Empty", "default", true⟩, ⟨"Empty", "bound pattern", false⟩, ⟨"b", "next", false⟩]

private def unifyStrings : Match Nat String String :=
  fun entry key pattern => if key == pattern then some (entry + 1) else none

example : source unifyStrings 2 arms ["Empty", "b", "Empty"] true =
    ([(3, "bound pattern"), (3, "next"), (3, "bound pattern")], true) := by decide +kernel
example : source unifyStrings 2 arms [] true = ([(2, "default")], true) := by decide +kernel
example : source unifyStrings 2 arms [] false = ([], false) := by decide +kernel
example : source unifyStrings 2 arms ["unmatched"] true = ([], true) := by decide +kernel
example : selectPrepared unifyStrings 2 arms #["opaque"] (fun _ => some none)
    (.observe (.slot 0)) = none := rfl
example : selectPrepared unifyStrings 2 arms #[] (fun _ => some (some "b"))
    (.observe (.slot 0)) = none := rfl

end ReachedCaseDefault

namespace PreparedCondition

open Mettapedia.Languages.MeTTa.PeTTa.Unifying

/-- The caller at the return port, after the condition has already run. -/
def source (caller : Configuration) (answers : List Answer) (yes no : Atom) : Configuration :=
  { caller with control := .returned answers, frames := .branch yes no :: caller.frames }

def selectedBody (answer : Answer) (yes no : Atom) : Control :=
  .evaluate answer.bindings (if answer.value == Effects.boolean true then yes else no)

/-- A single completed Boolean can select the authored body immediately. The
condition's live store and its answer-local bindings both remain in use. -/
def resume (caller : Configuration) (answer : Answer) (yes no : Atom) : Configuration :=
  { caller with control := selectedBody answer yes no, frames := .sequence [] [] :: caller.frames }

theorem entered_exact (registry : SpaceSemantics.Program) (caller : Configuration)
    (answer : Answer) (yes no : Atom) (fuel : Nat) :
    run registry (fuel + 2) (source caller [answer] yes no) =
      run registry fuel (resume caller answer yes no) := by
  let selected : Configuration := { caller with
    control := .sequence [selectedBody answer yes no] [] }
  have choose : step registry (source caller [answer] yes no) = some selected := rfl
  have enter : step registry selected = some (resume caller answer yes no) := rfl
  rw [show fuel + 2 = (fuel + 1) + 1 by rfl, run_succ_of_step _ _ _ _ choose,
    run_succ_of_step _ _ _ _ enter]

/-- A condition that produces no answer cannot pick either arm. -/
theorem empty_selection (registry : SpaceSemantics.Program) (caller : Configuration)
    (yes no : Atom) :
    step registry (source caller [] yes no) = some { caller with control := .sequence [] [] } := rfl

theorem ordered_selection (registry : SpaceSemantics.Program) (caller : Configuration)
    (answers : List Answer) (yes no : Atom) :
    step registry (source caller answers yes no) =
      some { caller with
        control := .sequence (answers.map fun answer => selectedBody answer yes no) [] } := rfl

example (caller : Configuration) (yes no : Atom) :
    (resume caller ⟨Effects.boolean true, [("x", .symbol "local")]⟩ yes no).control =
      .evaluate [("x", .symbol "local")] yes := rfl

example (caller : Configuration) (yes no : Atom) :
    (resume caller ⟨Effects.boolean false, []⟩ yes no).control = .evaluate [] no := rfl

end PreparedCondition

namespace ReadyCondition

open Unifying
open PeTTaOccurrenceSlots (SlotTerm)
open PeTTaOpenHeadSlots (HeadPlan enterReadyBody readyBodySource)

/-- The retained conditional is the consumer of the reached argument frame. -/
def source (caller : Configuration) (bindings : Subst) (head : String)
    (written : List Atom) (yes no : Atom) : Configuration :=
  readyBodySource { caller with frames := .branch yes no :: caller.frames } bindings head written

def enter (caller : Configuration) (bindings : Subst) (head : String)
    (layout : List String) (fields : List SlotTerm)
    (plan : (values : List Atom) → HeadPlan bindings values) (yes no : Atom) : Option Configuration :=
  enterReadyBody { caller with frames := .branch yes no :: caller.frames } bindings head layout fields plan

/-- Borrow the reached arguments once and give them to the live ordered
matcher. Every delivered answer carries its own refinements into selection. -/
theorem enter_exact (registry : SpaceSemantics.Program) (caller : Configuration)
    (bindings : Subst) (head : String) (written : List Atom) (layout : List String)
    (fields : List SlotTerm) (plan : (values : List Atom) → HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Idempotent bindings) (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (saturated : written.length ∈ Eval.arities (codeRegistry registry caller.privateCode) head)
    (yes no : Atom) (fuel : Nat) :
    run registry (fuel + 1) (source caller bindings head written yes no) =
      match enter caller bindings head layout fields plan yes no with
      | some reached => run registry fuel reached
      | none => .exhausted (source caller bindings head written yes no) :=
  PeTTaOpenHeadSlots.enterReadyBody_run registry
    { caller with frames := .branch yes no :: caller.frames }
    bindings head written layout fields plan lowered valid named notRemove notMatch notNative saturated fuel

private def clauses : List Atom :=
  ["before", "after", "after"].map fun name =>
    .expression [.symbol "=", .expression [.symbol "guard", .symbol name], Effects.boolean true]

private def outcome : Outcome :=
  let caller := start (NamedSpaces.Store.new clauses []) (.symbol "entered")
  let registry := PeTTaExecution.programAt caller.state.core
  match enter caller [] "guard" ["caller"] [.read 0] (fun _ _ _ => .unifier)
      (.var "caller") (.symbol "missed") with
  | none => .exhausted caller
  | some reached => run registry 100 reached

/-- The caller sees the exact unifier's refinement, including duplicate
arrivals at the same value. -/
example : (match outcome with
    | .complete _ answers _ _ => answers
    | _ => []) = [.symbol "before", .symbol "after", .symbol "after"] := by decide +kernel

end ReadyCondition

namespace ReadyBinding

open Unifying
open PeTTaOccurrenceSlots (SlotTerm)
open PeTTaOpenHeadSlots (HeadPlan enterReadyBody readyBodySource)

def receiver (caller : Configuration) (pattern body : Atom) : Configuration :=
  { caller with frames := .bind pattern body :: caller.frames }

/-- A reached binding producer reads the current registry and retains the
same binder continuation, with the original debit for selecting equations. -/
theorem entered_exact (caller : Configuration) (bindings : Subst)
    (head : String) (written : List Atom) (layout : List String) (fields : List SlotTerm)
    (plan : (values : List Atom) → HeadPlan bindings values)
    (lowered : PeTTaOccurrenceSlots.lower.lowerArgs layout written = some fields)
    (valid : Idempotent bindings) (named : Eval.ioHead head = false)
    (notRemove : head ≠ "remove-atom") (notMatch : head ≠ "match")
    (notNative : StdLib.known head = false)
    (saturated : written.length ∈ Eval.arities
      (codeRegistry (programAt caller.state.core) caller.privateCode) head)
    (pattern body : Atom) (fuel : Nat) :
    let registry := programAt caller.state.core
    let bind := receiver caller pattern body
    run registry (fuel + 1) (readyBodySource bind bindings head written) =
      match enterReadyBody bind bindings head layout fields plan with
      | some reached => run registry fuel reached
      | none => .exhausted (readyBodySource bind bindings head written) :=
  PeTTaOpenHeadSlots.enterReadyBody_run (programAt caller.state.core)
    (receiver caller pattern body) bindings head written layout fields plan
    lowered valid named notRemove notMatch notNative saturated fuel

/-- Returning a whole producer answer sequence reaches the ordinary binder
with each answer's bindings, including empty and interrupted matches. -/
theorem step_returns (caller : Configuration) (pattern body : Atom) (answers : List Answer) :
    step (programAt caller.state.core) {receiver caller pattern body with control := .returned answers} =
      (bindAnswers pattern body answers).map fun bodies => {caller with control := .sequence bodies []} := by
  cases h : bindAnswers pattern body answers <;> simp [receiver, step, h]

private def equation (name result : String) : Atom :=
  .expression [.symbol "=", .expression [.symbol "pick", .symbol name], .symbol result]

/-- The binder receives the alternatives of the call reached after a real
write, along with the captured tag and exact refinement of the caller cell. -/
private def afterWrite (actual : Option Atom) : Option (List Atom × Nat) := do
  let caller := start (NamedSpaces.Store.new [equation "old" "v", equation "old" "v"] [])
    (.symbol "entered")
  let after ← step (programAt caller.state.core) { caller with
    control := .arguments [] (.function "add-atom") []
      [Effects.handleValue .self, equation "new" "v"] 2 }
  let bind := receiver after (.var "result")
    (.expression [.symbol "Seen", .var "tag", .var "outside", .var "result"])
  let bindings := ("tag", .symbol "captured") :: actual.toList.map ("outside", ·)
  let reached ← enterReadyBody bind bindings "pick" ["outside"] [.read 0] (fun _ _ _ => .unifier)
  match run (programAt after.state.core) 150 reached with
  | .complete state values _ _ => some (values, state.core.length)
  | _ => none

example : afterWrite none = some (
    ["old", "old", "new"].map (fun n =>
      .expression [.symbol "Seen", .symbol "captured", .symbol n, .symbol "v"]), 3) := by
  decide +kernel

example : afterWrite (some (.symbol "miss")) = some ([], 3) := by decide +kernel

end ReadyBinding

namespace DeferredCaseBody

open Unifying
open PeTTaOccurrenceSlots (SlotTerm capture force lower openSpine sourceVisits)

/-- The caller has reached the default choice. A body can be held over the
key search only while its capture stays at the choice's entry bindings.
The configuration passed to either route includes the key's committed state. -/
def eager (caller : Configuration) (entry : Subst) (body : Atom)
    (keys : List Atom) (complete : Bool) : Option Configuration :=
  if complete && keys.isEmpty then
    some {caller with control := .evaluate [] (applySubst entry body)}
  else none

def forceSelected (caller : Configuration) (layout : List String) (image : BindingVersions.Image)
    (code : SlotTerm) (keys : List Atom) (complete : Bool) : Option Configuration :=
  if complete && keys.isEmpty then
    (force (capture layout image.escape.denote) code).map
      fun materialized => {caller with control := .evaluate [] materialized}
  else none

/-- Reading slots only on the selected default gives the same source
continuation as forcing at the choice point. Both resume behind the same
control frames with the reached world and its pending observations. -/
theorem entered_exact (caller : Configuration) (entry : Subst) (body : Atom)
    (layout : List String) (image : BindingVersions.Image) (code : SlotTerm)
    (lowered : lower layout body = some code) (saved : image.denote = entry.lookup)
    (keys : List Atom) (complete : Bool) :
    forceSelected caller layout image code keys complete = eager caller entry body keys complete := by
  simp [forceSelected, eager, BindingVersions.escape_exact, saved,
    PeTTaOccurrenceSlots.force_lower layout entry body code lowered]

theorem interrupted (caller : Configuration) (layout : List String) (image : BindingVersions.Image)
    (code : SlotTerm) (keys : List Atom) :
    forceSelected caller layout image code keys false = none := rfl

theorem delivered (caller : Configuration) (layout : List String) (image : BindingVersions.Image)
    (code : SlotTerm) (key : Atom) (other : List Atom) (complete : Bool) :
    forceSelected caller layout image code (key :: other) complete = none := by
  simp [forceSelected]

/-- An authored default occurrence can grow while a delivered key keeps its
body entirely off the selected path. Charge visits to the open source. -/
def eagerVisits (body : Atom) : Nat := sourceVisits body

def selectedVisits (body : Atom) (keys : List Atom) (complete : Bool) : Nat :=
  if complete && keys.isEmpty then sourceVisits body else 0

theorem untaken_default_cost (n common : Nat) (key : Atom) (other : List Atom) :
    common + selectedVisits (openSpine n) (key :: other) true < common + eagerVisits (openSpine n) := by
  simp [eagerVisits, selectedVisits, PeTTaOccurrenceSlots.openSpine_visits]

private def afterWrite : Option Configuration :=
  let caller := start (NamedSpaces.Store.new [] []) (.symbol "case-entry")
  let equation := .expression [.symbol "=", .expression [.symbol "current", .symbol "outer"], .symbol "updated"]
  step (programAt caller.state.core) {caller with
    control := .arguments [] (.function "add-atom") [] [Effects.handleValue .self, equation] 2}

private def defaultResult (complete : Bool) : Option (List Atom × Nat) := do
  let caller ← afterWrite
  let saved : Subst := [("x", .symbol "outer")]
  let held := BindingVersions.Image.exclusive (BindingVersions.ExclusiveRegion.thaw (.root saved.lookup))
  let body := .node [.literal (.symbol "current"), .read 0]
  let selected ← forceSelected caller ["x"] held body [] complete
  match run (programAt caller.state.core) 50 selected with
  | .complete state values _ _ => some (values, state.core.length)
  | _ => none

example : defaultResult true = some ([.symbol "updated"], 1) := by decide +kernel
example : defaultResult false = none := by decide +kernel

end DeferredCaseBody

namespace CasePatternAuthority

open ReachedCaseDefault (Arm ordinaryArms source)
open Mettapedia.GSLT.LanguageDef.NativeControlCase (Match selectArm)

/-- The compiler records the readings made while proving a pattern is data.
The name here includes any arity or capability read used by that decision. -/
def footprint {Name : Type} (calls : Name → Bool) (consulted : List Name) : List Bool :=
  consulted.map calls

/-- Only inert patterns can leave a selector behind. Stale authority
returns before the key computation, with the original occurrence and frame. -/
def admit (captured reached : List Bool) : Bool :=
  captured.all (! ·) && decide (captured = reached)

theorem admitted_patterns_inert {Name : Type} (calls : Name → Bool) (consulted : List Name)
    (captured : List Bool) (current : admit captured (footprint calls consulted) = true)
    (name : Name) (readHere : name ∈ consulted) : calls name = false := by
  obtain ⟨inert, unchanged⟩ := Bool.and_eq_true_iff.mp current
  rw [of_decide_eq_true unchanged] at inert
  have found : calls name ∈ footprint calls consulted := List.mem_map.mpr ⟨name, readHere, rfl⟩
  have tested := List.all_eq_true.mp inert _ found
  cases state : calls name <;> simp_all

inductive Entry (State Occurrence : Type) where
  | select (reached : State)
  | evaluate (reached : State) (written : Occurrence)
  deriving DecidableEq

def enter {State Occurrence : Type} (captured reached : List Bool)
    (state : State) (written : Occurrence) : Entry State Occurrence :=
  if admit captured reached then .select state else .evaluate state written

/-- A new callable pattern can only be prepared on the source route. Its
key is still unevaluated and its reached state includes preceding writes. -/
theorem new_callable_reopens {Name State Occurrence : Type} (calls : Name → Bool)
    (consulted : List Name) (captured : List Bool) (name : Name)
    (readHere : name ∈ consulted) (callable : calls name = true) (state : State) (written : Occurrence) :
    enter captured (footprint calls consulted) state written = .evaluate state written := by
  have refused : admit captured (footprint calls consulted) ≠ true := by
    intro accepted
    have inert := admitted_patterns_inert calls consulted captured accepted name readHere
    simp [callable] at inert
  simp [enter, refused]

/-- Compiled dispatch uses an ordered list of ordinary arms after the key.
The fallback enters the authoritative source at the earlier key boundary. -/
def dispatch {Head Store Key Pattern Body : Type} (calls : Head → Bool) (consulted : List Head)
    (captured : List Bool) (unify : Match Store Key Pattern) (store : Store) (arms : List (Arm Pattern Body))
    (key : Key) (ordinary : Unit → List (Store × Body) × Bool) : List (Store × Body) × Bool :=
  if admit captured (footprint calls consulted) then
    ((selectArm unify store key (ordinaryArms arms)).toList, true)
  else ordinary ()

theorem dispatch_inert_exact {Head Store Key Pattern Body : Type} (calls : Head → Bool)
    (consulted : List Head) (captured : List Bool) (unify : Match Store Key Pattern) (store : Store)
    (arms : List (Arm Pattern Body)) (key : Key) (ordinary : Unit → List (Store × Body) × Bool)
    (admitted : admit captured (footprint calls consulted) = true) :
    dispatch calls consulted captured unify store arms key ordinary = source unify store arms [key] true := by
  simp [dispatch, admitted, source, ReachedCaseDefault.ordinary_selection, Option.toList]
  cases selected : selectArm unify store key (ordinaryArms arms) <;>
    simp [List.filterMap, selected]

example : enter [false] (footprint (fun (_ : Nat) => true) [2]) 3 "case" = .evaluate 3 "case" := by decide
example : enter [false] (footprint (fun (_ : Nat) => false) [2]) 3 "case" = .select 3 := by decide

end CasePatternAuthority

namespace ReachedControlAuthority

inductive Mode
  | intrinsic
  | appendAuthored
  | authored
  deriving DecidableEq

structure Theory where
  ordinary : List Nat
  directional : List Nat
  aliasRead : Bool
  typed : Bool

structure Profile where
  seeDirectional : Bool
  seeAliases : Bool
  appendAllowed : Bool
  authoredOwns : Bool

def referenceMode (theory : Theory) (profile : Profile) (arity : Nat) : Mode :=
  let exact := theory.ordinary.contains arity ||
    (profile.seeDirectional && theory.directional.contains arity) ||
    (profile.seeAliases && theory.aliasRead)
  if exact && profile.authoredOwns then .authored
  else if exact && profile.appendAllowed then .appendAuthored
  else .intrinsic

def mayLower (theory : Theory) (arity : Nat) : Bool :=
  !(theory.typed || theory.ordinary.contains arity ||
    theory.directional.contains arity || theory.aliasRead)

/-- The compiler reads the complete authored arity footprint. Every
profile's active rule forms are included in those reads. -/
theorem admitted_intrinsic (theory : Theory) (profile : Profile) (arity : Nat)
    (admitted : mayLower theory arity = true) : referenceMode theory profile arity = .intrinsic := by
  have absent : ¬arity ∈ theory.ordinary ∧ ¬arity ∈ theory.directional ∧ theory.aliasRead = false := by
    simp [mayLower] at admitted
    exact ⟨admitted.1.1.2, admitted.1.2, admitted.2⟩
  simp [referenceMode, absent.1, absent.2.1, absent.2.2]

structure Packet (State Binding Answer Event : Type) where
  state : State
  answers : List (Binding × Answer)
  effects : List Event
  debit : Nat
  complete : Bool
  deriving DecidableEq

variable {State Binding Answer Event : Type}
abbrev Action (State Binding Answer Event : Type) := State → Packet State Binding Answer Event

def source (mode : Mode) (intrinsic authored : Action State Binding Answer Event)
    (state : State) : Packet State Binding Answer Event :=
  match mode with
  | .intrinsic => intrinsic state
  | .authored => authored state
  | .appendAuthored =>
    let builtinPacket := intrinsic state
    if builtinPacket.complete then
      let authoredPacket := authored builtinPacket.state
      { state := authoredPacket.state
        answers := builtinPacket.answers ++ authoredPacket.answers
        effects := builtinPacket.effects ++ authoredPacket.effects
        debit := builtinPacket.debit + authoredPacket.debit
        complete := authoredPacket.complete }
    else builtinPacket

/-- At the reached entry an unproved lowering asks the ordinary evaluator
before either packet has begun. Earlier effects already belong to `state`. -/
def enter (theory : Theory) (arity : Nat) (intrinsic : Action State Binding Answer Event)
    (state : State) : Option (Packet State Binding Answer Event) :=
  if mayLower theory arity then some (intrinsic state) else none

theorem handoff_exact (theory : Theory) (profile : Profile) (arity : Nat)
    (intrinsic authored : Action State Binding Answer Event) (state : State) :
    (match enter theory arity intrinsic state with
     | none => source (referenceMode theory profile arity) intrinsic authored state
     | some compiled => compiled) = source (referenceMode theory profile arity) intrinsic authored state := by
  cases admitted : mayLower theory arity
  · simp [enter, admitted]
  · simp [enter, admitted, admitted_intrinsic theory profile arity admitted, source]

private def native : Action Nat Nat Nat Nat := fun s => ⟨s + 1, [(s, 1)], [10], 2, true⟩
private def authored : Action Nat Nat Nat Nat := fun s => ⟨s + 1, [(s, 2), (s, 2)], [11], 3, true⟩
private def extended : Profile := ⟨true, true, true, false⟩

example : enter ⟨[2], [], false, false⟩ 3 native 9 = some (native 9) := by decide
example : enter ⟨[], [3], false, false⟩ 3 native 9 = none := by decide
example : source (referenceMode ⟨[3], [], false, false⟩ extended 3) native authored 9 =
    ⟨11, [(9, 1), (10, 2), (10, 2)], [10, 11], 5, true⟩ := by decide
example : source .appendAuthored (fun s => {(native s) with complete := false}) authored 9 =
    ⟨10, [(9, 1)], [10], 2, false⟩ := by decide


end ReachedControlAuthority

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaLiveOnTheStep
