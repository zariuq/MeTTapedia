module

public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReportsEnumerations
public import Mettapedia.GSLT.Compilation.Uniform.ExecutableQueryRules

/-!
# The rows of PeTTa's query catalogue, enumerated

PeTTa's relations on the step (`PeTTaLiveOnTheStep.operations`) are the query catalogue of its
evaluator. A question about the live program reads the program off the store it is asked with; every
other question reads no program. The rows of a question at a program are the rows of its table
(`QueryPremises.queryRows`) that are their own answers. The tables are list-valued functions of the
asked row, and their answers depend on the input positions alone (`EvalOnTheStep.relations_moded`).

* `enumeration`: **the enumeration**. At a condition and the bindings reached, it instantiates the
  condition's arguments and the input positions of its asked row, reads the program off the store
  argument, computes the question's table at the asked row, keeps the rows that are their own
  answers, and offers each as the ground row of the call. It is built from the same data as the
  relation: the program, the table and the rows.
* `enumeration_sound`: every offered value is a row of the relations' graph, at every condition and
  bindings.
* `enumeration_completeAt`: **at every store**, every row of the graph that a condition's call row
  matches, at the bindings a rule reaches there, is offered. This rests on one fact about the rules,
  decided by evaluation on the rule list PeTTa's presentation lowers to (`rules_askedBound`): each
  condition is asked with its arguments and the input positions of its asked row bound by the
  premises and the earlier conditions.
* `petta_machine_reports_unconditional`: **the machine, running PeTTa's rules with this
  enumeration, reports exactly what PeTTa's evaluation reports, at every demand**, from the store
  holding a configuration's encoding for cell names that cover its cells.

Control: the empty enumeration is sound but not complete. At a store where a question is asked and
its table has a row, it loses that row (`PeTTaLookup.lookup_needs_answers`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations.PeTTaRows

open Mettapedia.GSLT
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed readCompleted reports ofTerm)
open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.ScopedQueriesOnTheStep (expressionAt)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (labelCode encode encodeList)
open Mettapedia.GSLT.Compilation.Uniform.RowReadback (label label_code readPattern readArguments
  readPattern_encode readArguments_encode)
open Mettapedia.GSLT.Compilation.Uniform.ExecutableQueryRules (fillOutputs tupleFields length_fillOutputs
  get_input map_fillOutputs)
open Mettapedia.GSLT.Compilation.Uniform.QueryPremises (queryRows)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.OSLFCore.Bridge
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
open ConfigurationLanguageDef (language relationEnv)
open PeTTaExecution (programAt)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Machines.TIsa.Derivation (Store)
open Mettapedia.Machines.TIsa.Derivation.Conditions (Sound CompleteAt)
open Mettapedia.Machines.TIsa.Derivation.Conditions.Rows (Bindings matcher semantics answers machineSystem
  attemptAll_binds answerAll_binds)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Presentation.Schematic (Tm inst toTerm toTerm_injective inst_toTerm)
open RuleSyntax.Machines (unknowns vars_of_mem_unknowns)
open RuleSyntax.ComputedConditions (Condition RuleWithCondition relationGraph rows callRow groundRow
  groundSpine inst_spine groundSpine_inj)
open EvaluationObservations (pettaView pettaEmit)

/-! ## The program a call reads -/

/-- **The live program a store argument carries**: the atoms of the expression encoded at its
payload, when the payload is such an encoding. -/
def programOf (store : Expr) : Option (List Atom) :=
  match expressionAt PeTTaLiveOnTheStep.payloadPath store with
  | none => none
  | some core =>
      match (readPattern core).bind GroundData.decode with
      | some (.expression atoms) =>
          if PeTTaLiveOnTheStep.encoded (.expression atoms) = core then some atoms else none
      | _ => none

theorem programOf_some {store : Expr} {atoms : List Atom} (found : programOf store = some atoms) :
    expressionAt PeTTaLiveOnTheStep.payloadPath store = some (PeTTaLiveOnTheStep.encoded (.expression atoms)) := by
  unfold programOf at found
  split at found
  · cases found
  · rename_i core carried
    split at found
    · rename_i other decoded
      split at found
      · rename_i same
        cases found
        rw [carried, same]
      · cases found
    · cases found

theorem programOf_encoded {store : Expr} {atoms : List Atom}
    (carried : expressionAt PeTTaLiveOnTheStep.payloadPath store =
      some (PeTTaLiveOnTheStep.encoded (.expression atoms))) :
    programOf store = some atoms := by
  have decoded : (readPattern (PeTTaLiveOnTheStep.encoded (.expression atoms))).bind GroundData.decode =
      some (.expression atoms) := by
    simp [PeTTaLiveOnTheStep.encoded, readPattern_encode, GroundData.decode_encode]
  simp only [programOf, carried, decoded, if_true]

/-- **The program a call reads**: the live program its one store argument carries, for a question
about the program; no program, and no argument, otherwise. -/
def callProgram (name : ℕ) (arguments : List Expr) : Option (List Atom) :=
  if PeTTaLiveOnTheStep.needsProgram name then
    match arguments with
    | [store] => programOf store
    | _ => none
  else
    match arguments with
    | [] => some []
    | _ => none

/-- What a call reads a program from: one store argument for a question about the program, no
argument otherwise. -/
theorem callProgram_some {name : ℕ} {arguments : List Expr} {atoms : List Atom}
    (read : callProgram name arguments = some atoms) :
    (PeTTaLiveOnTheStep.needsProgram name = true ∧ ∃ store, arguments = [store] ∧ programOf store = some atoms) ∨
      (PeTTaLiveOnTheStep.needsProgram name = false ∧ arguments = [] ∧ atoms = []) := by
  unfold callProgram at read
  by_cases asks : PeTTaLiveOnTheStep.needsProgram name = true
  · rw [if_pos asks] at read
    refine Or.inl ⟨asks, ?_⟩
    cases arguments with
    | nil => simp at read
    | cons store rest =>
        cases rest with
        | nil => exact ⟨store, rfl, read⟩
        | cons _ _ => simp at read
  · rw [if_neg asks] at read
    refine Or.inr ⟨by simpa using asks, ?_⟩
    cases arguments with
    | nil => exact ⟨rfl, (Option.some.inj read).symm⟩
    | cons _ _ => simp at read

/-- **A row of PeTTa's relations is a row of the question's table at the program the call reads**,
and conversely. -/
theorem operations_iff (name : ℕ) (arguments : List Expr) (value : Expr) :
    PeTTaLiveOnTheStep.operations name arguments value ↔
      ∃ atoms relation row, callProgram name arguments = some atoms ∧ name = labelCode relation ∧
        value = encodeList row ∧ row ∈ queryRows (relationEnv (programAt atoms)) language relation row := by
  by_cases asks : PeTTaLiveOnTheStep.needsProgram name = true
  · have unfolded : PeTTaLiveOnTheStep.operations name arguments value ↔
        ∃ store tail atoms, arguments = store :: tail ∧
          expressionAt PeTTaLiveOnTheStep.payloadPath store = some (PeTTaLiveOnTheStep.encoded (.expression atoms)) ∧
          PeTTaLiveOnTheStep.pinned atoms name tail value := by
      simp only [PeTTaLiveOnTheStep.operations, asks, if_true]
    rw [unfolded]
    constructor
    · rintro ⟨store, tail, atoms, rfl, carried, empty, relation, row, named, valued, own⟩
      subst empty
      refine ⟨atoms, relation, row, ?_, named, valued, own⟩
      simp only [callProgram, asks, if_true]
      exact programOf_encoded carried
    · rintro ⟨atoms, relation, row, read, named, valued, own⟩
      rcases callProgram_some read with ⟨_, store, rfl, found⟩ | ⟨plain, _⟩
      · exact ⟨store, [], atoms, rfl, programOf_some found, rfl, relation, row, named, valued, own⟩
      · rw [asks] at plain
        cases plain
  · have unfolded : PeTTaLiveOnTheStep.operations name arguments value ↔
        PeTTaLiveOnTheStep.pinned [] name arguments value := by
      simp only [PeTTaLiveOnTheStep.operations, asks]
      simp
    rw [unfolded]
    constructor
    · rintro ⟨empty, relation, row, named, valued, own⟩
      subst empty
      refine ⟨[], relation, row, ?_, named, valued, own⟩
      simp [callProgram, asks]
    · rintro ⟨atoms, relation, row, read, named, valued, own⟩
      rcases callProgram_some read with ⟨program, _⟩ | ⟨_, rfl, rfl⟩
      · exact absurd program asks
      · exact ⟨rfl, relation, row, named, valued, own⟩

/-! ## The enumeration -/

/-- The pattern standing at the output positions of an asked row; an output is never read. -/
def blank : Pattern := .apply "" []

/-- The row of `blank`. -/
def blankRow : Tm := toTerm (encode blank)

/-- **The asked row of a condition**: the fields of its value, with the output positions of its
question blank. -/
def askedFields (c : Condition ℕ Tm) (fields : List Tm) : List Tm :=
  fillOutputs (EvalOnTheStep.inputs (label c.name)) blankRow fields

/-- **The rows of a call**: the rows of the question's table at the asked row and the program the call
reads that are their own answers, as ground rows of the call. -/
def callRows (name : ℕ) (arguments : List Expr) (asked : List Pattern) : List Expr :=
  match callProgram name arguments with
  | none => []
  | some atoms =>
      ((queryRows (relationEnv (programAt atoms)) language (label name) asked).filter fun row =>
          labelCode (label name) == name &&
            decide (row ∈ queryRows (relationEnv (programAt atoms)) language (label name) row)).map
        fun row => groundRow name arguments (encodeList row)

/-- **The enumeration of PeTTa's relations** at a condition and the bindings reached: the rows of the
call whose arguments and asked row the bindings instantiate. -/
def enumeration (c : Condition ℕ Tm) (θ : Bindings) : List Expr :=
  match tupleFields c.value, c.arguments.mapM (matcher.instantiate θ) with
  | some fields, some arguments =>
      match (askedFields c fields).mapM (matcher.instantiate θ) with
      | some askedRows =>
          match readArguments askedRows with
          | some asked => callRows c.name arguments asked
          | none => []
      | none => []
  | _, _ => []

/-! ## Soundness -/

theorem mem_callRows {name : ℕ} {arguments : List Expr} {asked : List Pattern} {point : Expr}
    (inside : point ∈ callRows name arguments asked) :
    ∃ atoms row, callProgram name arguments = some atoms ∧ labelCode (label name) = name ∧
      row ∈ queryRows (relationEnv (programAt atoms)) language (label name) row ∧
      point = groundRow name arguments (encodeList row) := by
  unfold callRows at inside
  split at inside
  · cases inside
  · rename_i atoms read
    obtain ⟨row, kept, rfl⟩ := List.mem_map.mp inside
    have passes := (List.mem_filter.mp kept).2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at passes
    exact ⟨atoms, row, read, passes.1, passes.2, rfl⟩

/-- **Every offered value is a row of PeTTa's relations.** -/
theorem enumeration_sound :
    Sound semantics (answers enumeration) (relationGraph PeTTaLiveOnTheStep.operations) := by
  intro c θ point inside
  change point ∈ enumeration c θ at inside
  unfold enumeration at inside
  split at inside
  · rename_i fields arguments _ _
    split at inside
    · split at inside
      · rename_i asked _
        obtain ⟨atoms, row, read, named, own, rfl⟩ := mem_callRows inside
        refine ⟨c.name, arguments, encodeList row, ?_, rfl⟩
        exact (operations_iff _ _ _).mpr ⟨atoms, label c.name, row, read, named.symm, rfl, own⟩
      · cases inside
    · cases inside
  · cases inside

/-! ## Conditions asked bound -/

/-- Whether every unknown of a term is among the bound ones. -/
def boundIn (bound : List ℕ) (t : Tm) : Bool := (unknowns t).all fun x => bound.contains x

/-- **Whether conditions are asked bound**, after the given bound unknowns: each condition's value is a
tuple, and its arguments and the input positions of its asked row mention only bound unknowns; an
answered condition binds the unknowns of its call row. -/
def askedBound : List ℕ → List (Condition ℕ Tm) → Bool
  | _, [] => true
  | bound, c :: cs =>
      (match tupleFields c.value with
        | some fields => (c.arguments ++ askedFields c fields).all (boundIn bound)
        | none => false) &&
        askedBound (bound ++ unknowns (callRow rows c)) cs

/-- **A rule asks its conditions bound** after its premises. -/
def ruleAskedBound (ρ : RuleWithCondition ℕ Tm) : Bool :=
  askedBound ((ρ.rule.body.take ++ ρ.rule.body.read).flatMap unknowns) ρ.conditions

/-- **PeTTa's lowered rules ask their conditions bound**, decided by evaluation on the rule list the
presentation lowers to. -/
theorem compiled_askedBound :
    (match QueryRulesOnTheStep.compile EvalOnTheStep.inputs language with
      | .ok rules => (rules.map PeTTaLiveOnTheStep.scopeRule).all ruleAskedBound
      | .error _ => false) = true := by
  decide +kernel

theorem rules_askedBound : PeTTaLiveOnTheStep.rules.all ruleAskedBound = true := by
  have checked := compiled_askedBound
  rw [EvalOnTheStep.compiledRules_compiled] at checked
  exact checked

theorem askedBound_split :
    ∀ (before : List (Condition ℕ Tm)) (bound : List ℕ) (c : Condition ℕ Tm) (after : List (Condition ℕ Tm)),
      askedBound bound (before ++ c :: after) = true →
      ∃ fields, tupleFields c.value = some fields ∧
        ∀ t ∈ c.arguments ++ askedFields c fields,
          boundIn (bound ++ before.flatMap fun c' => unknowns (callRow rows c')) t = true
  | [], bound, c, after, checked => by
      simp only [List.nil_append, askedBound, Bool.and_eq_true] at checked
      obtain ⟨here, _⟩ := checked
      split at here
      · rename_i fields tupled
        refine ⟨fields, tupled, fun t inside => ?_⟩
        simpa using List.all_eq_true.mp here t inside
      · cases here
  | c' :: before, bound, c, after, checked => by
      simp only [List.cons_append, askedBound, Bool.and_eq_true] at checked
      obtain ⟨fields, tupled, bounded⟩ := askedBound_split before _ c after checked.2
      refine ⟨fields, tupled, fun t inside => ?_⟩
      simpa [List.append_assoc] using bounded t inside

/-! ## Completeness -/

/-- The number of arguments a ground row applies its leftmost part to. -/
def arity : Expr → ℕ
  | .app f _ => arity f + 1
  | _ => 0

theorem arity_groundSpine : ∀ (h : Expr) (xs : List Expr), arity (groundSpine h xs) = arity h + xs.length
  | _, [] => rfl
  | h, x :: xs => by
      rw [groundSpine, arity_groundSpine (.app h x) xs]
      simp only [arity, List.length_cons]
      omega

/-- **A call row instantiated to a ground row of the call**: the names agree, and so do the arguments
and the value. -/
theorem callRow_inst {g : ℕ → Expr} {c : Condition ℕ Tm} {f : ℕ} {arguments : List Expr} {value : Expr}
    (same : inst g (callRow rows c) = groundRow f arguments value) :
    f = c.name ∧ c.arguments.map (inst g) = arguments ∧ inst g c.value = value := by
  change inst g (RuleSyntax.ComputedConditions.spine (.const (.sym c.name)) (c.arguments ++ [c.value])) =
    groundSpine (.sym f) (arguments ++ [value]) at same
  rw [inst_spine] at same
  change groundSpine (.sym c.name) ((c.arguments ++ [c.value]).map (inst g)) = _ at same
  have lengths : ((c.arguments ++ [c.value]).map (inst g)).length = (arguments ++ [value]).length := by
    have counted := congrArg arity same
    rw [arity_groundSpine, arity_groundSpine] at counted
    simpa [arity] using counted
  obtain ⟨heads, rest⟩ := groundSpine_inj lengths same
  rw [List.map_append] at rest
  have split := List.append_inj rest (by simpa using lengths)
  refine ⟨(Expr.sym.inj heads).symm, split.1, ?_⟩
  simpa using split.2

/-- A right-nested tuple of ground rows. -/
def tupleRow : List Expr → Expr
  | [] => .sym 0
  | first :: rest => .app first (tupleRow rest)

theorem tupleRow_injective : Function.Injective tupleRow := by
  intro left
  induction left with
  | nil =>
      intro right same
      cases right with
      | nil => rfl
      | cons _ _ => cases same
  | cons first rest ih =>
      intro right same
      cases right with
      | nil => cases same
      | cons other others =>
          obtain ⟨heads, tails⟩ := Expr.app.inj same
          rw [heads, ih tails]

theorem tupleRow_encode (row : List Pattern) : tupleRow (row.map encode) = encodeList row := by
  induction row with
  | nil => rfl
  | cons first rest ih =>
      change Expr.app (encode first) (tupleRow (rest.map encode)) = encodeList (first :: rest)
      rw [ih]
      rfl

theorem tupleRow_fields (g : ℕ → Expr) : ∀ {t : Tm} {fields : List Tm},
    tupleFields t = some fields → tupleRow (fields.map (inst g)) = inst g t
  | .const (.sym 0), fields, found => by
      change some [] = some fields at found
      cases found
      rfl
  | .app .app ts, _, found => by
      simp only [tupleFields, Option.map_eq_some_iff] at found
      obtain ⟨rest, lowered, rfl⟩ := found
      change Expr.app (inst g (ts _)) (tupleRow (rest.map (inst g))) = Expr.app (inst g (ts _)) (inst g (ts _))
      rw [tupleRow_fields g lowered]
  | .const (.sym (_ + 1)), _, found => by simp [tupleFields] at found
  | .const (.name _), _, found => by simp [tupleFields] at found
  | .var _, _, found => by simp [tupleFields] at found
  | .app .code _, _, found => by simp [tupleFields] at found

theorem mapM_instantiate {θ : Bindings} {g : ℕ → Expr}
    (agree : ∀ t : Tm, (∀ x ∈ t.freeVars, ∃ v, (x, v) ∈ θ) → matcher.instantiate θ t = some (inst g t)) :
    ∀ ts : List Tm, (∀ t ∈ ts, ∀ x ∈ t.freeVars, ∃ v, (x, v) ∈ θ) →
      ts.mapM (matcher.instantiate θ) = some (ts.map (inst g))
  | [], _ => rfl
  | t :: ts, bound => by
      rw [List.mapM_cons, agree t (bound t List.mem_cons_self),
        mapM_instantiate agree ts fun u inside => bound u (List.mem_cons_of_mem _ inside)]
      rfl

/-- **At every store, the enumeration loses no row**: every row of PeTTa's relations that a
condition's call row matches, at the bindings a rule reaches by occurrences of the store for its
premises and rows of the relations for its earlier conditions, is offered. -/
theorem enumeration_completeAt (s : Store Expr) :
    CompleteAt semantics (answers enumeration) (relationGraph PeTTaLiveOnTheStep.operations)
      PeTTaLiveOnTheStep.rules s := by
  intro ρ member xs ys m₁ m₂ _ _ takes reads before after c split points m₃ answered _ point onGraph matched
  -- the condition is asked bound
  have checked : askedBound ((ρ.rule.body.take ++ ρ.rule.body.read).flatMap unknowns) (before ++ c :: after) = true := by
    have rule := List.all_eq_true.mp rules_askedBound ρ member
    unfold ruleAskedBound at rule
    rwa [split] at rule
  obtain ⟨fields, tupled, bounded⟩ := askedBound_split before _ c after checked
  -- the bindings reached bind what it is asked with
  obtain ⟨keepTake, takeBinds⟩ := attemptAll_binds .take _ _ m₁ xs takes
  obtain ⟨keepRead, readBinds⟩ := attemptAll_binds .read _ _ m₂ ys reads
  obtain ⟨keepAnswered, callBinds⟩ := answerAll_binds enumeration before ⟨m₂, []⟩ m₃ points answered
  have reached : ∀ t ∈ c.arguments ++ askedFields c fields, ∀ x ∈ t.freeVars, ∃ v, (x, v) ∈ m₃.base.bindings := by
    intro t inside x mentions
    have known := List.all_eq_true.mp (bounded t inside) x (RuleSyntax.Machines.mem_unknowns t mentions)
    rcases List.mem_append.mp (List.contains_iff_mem.mp known) with premise | earlier
    · obtain ⟨p, pIn, inP⟩ := List.mem_flatMap.mp premise
      have pVars := vars_of_mem_unknowns p inP
      rcases List.mem_append.mp pIn with taken | read
      · obtain ⟨v, boundHere⟩ := takeBinds p taken x pVars
        exact ⟨v, keepAnswered x v (keepRead x v boundHere)⟩
      · obtain ⟨v, boundHere⟩ := readBinds p read x pVars
        exact ⟨v, keepAnswered x v boundHere⟩
    · obtain ⟨c', c'In, inCall⟩ := List.mem_flatMap.mp earlier
      exact callBinds c' c'In x (vars_of_mem_unknowns _ inCall)
  -- the point the call row matches
  obtain ⟨θ', extended⟩ := Option.isSome_iff_exists.mp matched
  obtain ⟨g, instantiated, agree⟩ := ground_of_extend extended
  obtain ⟨f, arguments, value, related, pointIs⟩ := onGraph
  have pointEq : point = groundRow f arguments value := toTerm_injective pointIs
  subst pointEq
  obtain ⟨rfl, argumentsEq, valueEq⟩ := callRow_inst instantiated
  obtain ⟨atoms, relation, row, read, named, rfl, own⟩ := (operations_iff _ _ _).mp related
  have fieldsEq : fields.map (inst g) = row.map encode :=
    tupleRow_injective ((tupleRow_fields g tupled).trans (valueEq.trans (tupleRow_encode row).symm))
  have labelled : label c.name = relation := by rw [named, label_code]
  -- the asked row
  have askedRowsEq : (askedFields c fields).mapM (matcher.instantiate m₃.base.bindings) =
      some ((fillOutputs (EvalOnTheStep.inputs relation) blank row).map encode) := by
    rw [mapM_instantiate agree _ fun t inside => reached t (List.mem_append_right _ inside)]
    unfold askedFields
    rw [map_fillOutputs, fieldsEq, labelled, map_fillOutputs]
    simp [blankRow, inst_toTerm]
  have argumentsMapped : c.arguments.mapM (matcher.instantiate m₃.base.bindings) = some arguments := by
    rw [mapM_instantiate agree _ fun t inside => reached t (List.mem_append_left _ inside), argumentsEq]
  -- the row is in the table at the asked row
  have asked : row ∈ queryRows (relationEnv (programAt atoms)) language relation
      (fillOutputs (EvalOnTheStep.inputs relation) blank row) :=
    (EvalOnTheStep.relations_moded (programAt atoms) relation _ row (length_fillOutputs _ _ _)
      fun i input => get_input _ _ _ i input).mpr own
  change groundRow c.name arguments (encodeList row) ∈ enumeration c m₃.base.bindings
  unfold enumeration
  rw [tupled, argumentsMapped]
  simp only
  rw [askedRowsEq]
  simp only
  rw [readArguments_encode]
  simp only
  unfold callRows
  rw [read]
  simp only
  refine List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · rw [labelled]
    exact asked
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, labelled]
    exact ⟨named.symm, own⟩

/-! ## The unconditional report -/

/-- **The machine, running PeTTa's rules with the enumeration of PeTTa's relations, reports exactly
what PeTTa's evaluation reports**, at every demand: started from the store holding a configuration's
encoding for cell names that cover its cells. -/
theorem petta_machine_reports_unconditional (source : Eval.Configuration) (cells : List String)
    (vacant : NamedSpaces.Store.EmptyTail source.state [])
    (covers : ∀ name, name ∉ cells → source.state.cells name = none)
    (demand : Demand) (answer : Contracts.OccurrenceObservers.Result Atom demand) :
    reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit source)
      demand answer ↔
    reports (readCompleted (sys := machineSystem enumeration PeTTaLiveOnTheStep.rules)
      (ofTerm pettaStoreShows pettaView) (·.isSome = true) pettaEmit
      (single (PeTTaLiveOnTheStep.configurationCode source cells))) demand answer :=
  petta_machine_reports_iff enumeration enumeration_sound source cells vacant covers
    (fun s _ => enumeration_completeAt s) demand answer

end Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports.Enumerations.PeTTaRows
