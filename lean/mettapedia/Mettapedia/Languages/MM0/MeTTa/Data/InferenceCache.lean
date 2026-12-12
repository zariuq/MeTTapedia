module

public import Mettapedia.Languages.MM0.MeTTa.Data.SpaceClearing
public import Mettapedia.Languages.MM0.MeTTa.Data.Data
public import Mettapedia.GSLT.Dynamics.MemoizationObserver

/-!
# The retained inference cache

These paths execute the pinned `mm0:infer` body. A hit returns the one
captured answer; repeated occurrences are malformed. A miss runs the actual
uncached call and publishes its answer, including `None`.

The miss lemma composes a child execution; it does not establish the child's
typing contract. Logical cache authorization additionally needs the service's
declaration-scope invariant. Neither follows from handle identity.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.MeTTa.InferenceCache

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst matchAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open Eval
open Effects (State boolean handleValue)
open NamedSpaces (Handle)

def cell : String := "mm0-inference-cache"

def row (terms context expression value : Atom) : Atom :=
  .expression [terms, context, expression, value]

/-- The cached answers for a key: the value of every stored row whose first three
fields are the key, in row order. This is what the pinned `match` on
`($terms $ctx $expression $value)` answers with the three key variables bound: a
bound variable tests its field for equality (`cache_rows_query`). -/
def query (entries : List Atom) (terms context expression : Atom) : List Atom :=
  entries.filterMap fun stored =>
    match stored with
    | .expression [t, c, e, value] =>
        if t = terms ∧ c = context ∧ e = expression then some value else none
    | _ => none

/-! ## The concrete representation of a coherent cache -/

abbrev Key := Kernel.Context × Kernel.Preterm

def keyQuery (entries : List Atom) (terms : Atom) (key : Key) : List Atom :=
  query entries terms (Data.context key.1) (Data.preterm key.2)

/-- The proof-level partial map read from the concrete ordered queries.
Uniqueness remains a separate obligation; taking the head does not erase it. -/
def table (entries : List Atom) (terms : Atom) :
    Mettapedia.GSLT.Dynamics.MemoizationObserver.Table Key Atom :=
  fun key => (keyQuery entries terms key).head?

def observation (signature : Kernel.TermSignature) (key : Key) : Atom :=
  Data.inferred (Kernel.Preterm.infer signature key.1 key.2)

/-- Cache validity in one frozen term signature. The term-table value is
still part of every concrete key. Declaration transitions must establish the
scope separately; this property is not inferred from handle equality. -/
structure Valid (signature : Kernel.TermSignature) (terms : Atom) (entries : List Atom) : Prop where
  rows : Effects.RowsHaveArity 4 entries
  unambiguous : ∀ key, (keyQuery entries terms key).length ≤ 1
  coherent : Mettapedia.GSLT.Dynamics.MemoizationObserver.Coherent id
    (observation signature) (table entries terms)

theorem key_query_one_row (terms : Atom) (_literal : SpaceSemantics.Literal terms)
    (wanted recorded : Key) (value : Atom) :
    keyQuery [row terms (Data.context recorded.1) (Data.preterm recorded.2) value] terms wanted =
      if wanted = recorded then [value] else [] := by
  by_cases same : wanted = recorded
  · subst wanted
    simp [keyQuery, query, row]
  · have different : ¬ (Data.context recorded.1 = Data.context wanted.1 ∧
        Data.preterm recorded.2 = Data.preterm wanted.2) := by
      rintro ⟨contexts, preterms⟩
      exact same (Prod.ext (Data.context_injective contexts).symm
        (Data.preterm_injective preterms).symm)
    simp [keyQuery, query, row, same, different]

theorem key_query_append (entries : List Atom) (terms : Atom)
    (literal : SpaceSemantics.Literal terms) (wanted recorded : Key) (value : Atom) :
    keyQuery (entries ++ [row terms (Data.context recorded.1) (Data.preterm recorded.2) value])
        terms wanted =
      keyQuery entries terms wanted ++ (if wanted = recorded then [value] else []) := by
  change query (entries ++ _) terms _ _ = _
  unfold query
  rw [List.filterMap_append]
  exact congrArg (keyQuery entries terms wanted ++ ·) (key_query_one_row terms literal wanted recorded value)

theorem empty_valid (signature : Kernel.TermSignature) (terms : Atom) : Valid signature terms [] := by
  constructor
  · exact Effects.rowsHaveArity_nil 4
  · intro key; simp [keyQuery, query]
  · intro key value stored point same
    simp [table, keyQuery, query] at stored

theorem Valid.query_cases {signature : Kernel.TermSignature} {terms : Atom} {entries : List Atom}
    (valid : Valid signature terms entries) (key : Key) :
    keyQuery entries terms key = [] ∨
      keyQuery entries terms key = [observation signature key] := by
  have bounded := valid.unambiguous key
  cases answers : keyQuery entries terms key with
  | nil => exact .inl rfl
  | cons first rest =>
      cases rest with
      | nil =>
          have authorized : observation signature key = first :=
            valid.coherent key first (by simp [table, answers]) key rfl
          exact .inr (congrArg List.singleton authorized.symm)
      | cons second rest => simp [answers] at bounded

/-- Recording the computed answer after a miss is the shared coherent-table
operation, realized by appending a concrete row. -/
theorem valid_append {signature : Kernel.TermSignature} {terms : Atom} {entries : List Atom}
    (valid : Valid signature terms entries) (literal : SpaceSemantics.Literal terms) (recorded : Key)
    (missing : keyQuery entries terms recorded = []) :
    Valid signature terms
      (entries ++ [row terms (Data.context recorded.1) (Data.preterm recorded.2)
        (observation signature recorded)]) := by
  have projected : table
      (entries ++ [row terms (Data.context recorded.1) (Data.preterm recorded.2)
        (observation signature recorded)]) terms =
      Mettapedia.GSLT.Dynamics.MemoizationObserver.store id (observation signature)
        (table entries terms) recorded := by
    funext wanted
    unfold table
    rw [key_query_append entries terms literal wanted recorded]
    by_cases same : wanted = recorded
    · subst wanted
      simp [missing, Mettapedia.GSLT.Dynamics.MemoizationObserver.store]
    · simp [same, Mettapedia.GSLT.Dynamics.MemoizationObserver.store]
  constructor
  · apply Effects.rowsHaveArity_append valid.rows
    intro stored member
    have same : stored = row terms (Data.context recorded.1) (Data.preterm recorded.2)
        (observation signature recorded) := by simpa using member
    subst stored
    exact ⟨_, rfl, rfl⟩
  · intro wanted
    rw [key_query_append entries terms literal wanted recorded]
    by_cases same : wanted = recorded
    · subst wanted; simp [missing]
    · simpa [same] using valid.unambiguous wanted
  · rw [projected]
    exact Mettapedia.GSLT.Dynamics.MemoizationObserver.coherent_store_of_soundKey
      (fun first second same => congrArg (observation signature) same) valid.coherent recorded

/-- The concrete cache is allocated and belongs to the current checking
scope. Linking the supplied signature to the term table is a separate read
invariant. -/
def Ready (signature : Kernel.TermSignature) (terms : Atom) (cache : Handle) (state : State) : Prop :=
  state.cells cell = some (handleValue cache) ∧
    ∃ entries, state.read cache = some entries ∧ Valid signature terms entries

/-- The actual four-field reset establishes a fresh coherent scope for any
subsequent term signature. Old cache coherence is not assumed: the physical
row shape, owned handle and uncaptured reset variables suffice. The session
driver must establish those premises before crossing a declaration boundary. -/
theorem reset_scope_returns (signature : Kernel.TermSignature) (terms : Atom)
    (bindings : Subst) (before : State) (cache : Handle) (stored : List Atom)
    (spaceName : String) (owned : before.cells cell = some (handleValue cache))
    (allocated : before.read cache = some stored) (shaped : Effects.RowsHaveArity 4 stored)
    (spaceCaptured : applySubst bindings (.var spaceName) = handleValue cache)
    (patternCaptured : applySubst bindings SpaceClearing.cachePattern =
      SpaceClearing.cachePattern) :
    ∃ after, PureReturns program bindings before
        (.expression [.symbol "mm0:clear-space", .var spaceName, SpaceClearing.cachePattern])
        after (boolean true) ∧
      Ready signature terms cache after ∧
      after.read cache = some [] ∧
      (∀ other, other ≠ cache → after.read other = before.read other) ∧
      after.cells = before.cells := by
  obtain ⟨after, returned, emptied, others, cells⟩ := SpaceClearing.clear_returns
    bindings before cache stored spaceName SpaceClearing.cachePattern allocated
    spaceCaptured patternCaptured rfl
    (SpaceClearing.cache_pattern_selects shaped)
  refine ⟨after, returned, ?_, emptied, others, cells⟩
  refine ⟨?_, [], emptied, empty_valid signature terms⟩
  rw [cells]
  exact owned

/-- Scope validity is not needed to reset old rows. Their physical shape is
inherited from the empty allocation and the actual four-field cache writes. -/
theorem Ready.rows_have_arity {signature : Kernel.TermSignature} {terms : Atom}
    {cache : Handle} {state : State} {stored : List Atom}
    (ready : Ready signature terms cache state) (allocated : state.read cache = some stored) :
    Effects.RowsHaveArity 4 stored := by
  obtain ⟨_, entries, readEntries, valid⟩ := ready
  have same : stored = entries := Option.some.inj (allocated.symm.trans readEntries)
  rw [same]
  exact valid.rows

def storedQuery (state : State) (cache : Handle) (terms : Atom) (key : Key) : Option (List Atom) :=
  (state.read cache).map fun entries => keyQuery entries terms key

/-- Only the cache changes, and no expression larger than `bound` acquires
or loses an entry. The latter is needed when a child computes beneath an
uncached parent. -/
structure Frame (cache : Handle) (terms : Atom) (bound : Nat) (before after : State) : Prop where
  cells : after.cells = before.cells
  other : ∀ handle, handle ≠ cache → after.read handle = before.read handle
  larger : ∀ key, bound < sizeOf key.2 → storedQuery after cache terms key = storedQuery before cache terms key

theorem Frame.refl (cache : Handle) (terms : Atom) (bound : Nat) (state : State) :
    Frame cache terms bound state state := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.weaken {cache : Handle} {terms : Atom} {first second : Nat} {before after : State}
    (frame : Frame cache terms first before after) (bounded : first ≤ second) :
    Frame cache terms second before after :=
  ⟨frame.cells, frame.other, fun key larger => frame.larger key (by omega)⟩

theorem Frame.trans {cache : Handle} {terms : Atom} {bound : Nat} {before middle after : State}
    (first : Frame cache terms bound before middle) (second : Frame cache terms bound middle after) :
    Frame cache terms bound before after := by
  constructor
  · exact second.cells.trans first.cells
  · intro handle different; rw [second.other handle different, first.other handle different]
  · intro key larger; rw [second.larger key larger, first.larger key larger]

theorem record_frame {signature : Kernel.TermSignature} {cache : Handle} {terms : Atom}
    {before after : State} (key : Key)
    (literal : SpaceSemantics.Literal terms)
    (inserted : Effects.insert before cache
      (row terms (Data.context key.1) (Data.preterm key.2) (observation signature key)) = some after) :
    Frame cache terms (sizeOf key.2) before after := by
  constructor
  · exact Effects.insert_preserves_cells inserted
  · intro handle different; exact Effects.insert_read_other inserted different
  · intro wanted larger
    obtain ⟨entries, readBefore, readAfter⟩ := Effects.insert_reads_back inserted
    have different : wanted ≠ key := by intro same; subst wanted; omega
    simp only [storedQuery, readBefore, readAfter, Option.map_some]
    rw [key_query_append entries terms literal wanted key, ite_eq_right different, List.append_nil]

theorem ready_record {signature : Kernel.TermSignature} {terms : Atom} {cache : Handle}
    {before after : State} (ready : Ready signature terms cache before)
    (literal : SpaceSemantics.Literal terms) (key : Key)
    (missing : storedQuery before cache terms key = some [])
    (inserted : Effects.insert before cache
      (row terms (Data.context key.1) (Data.preterm key.2) (observation signature key)) = some after) :
    Ready signature terms cache after := by
  obtain ⟨current, entries, allocated, valid⟩ := ready
  obtain ⟨old, readBefore, readAfter⟩ := Effects.insert_reads_back inserted
  have same : old = entries := Option.some.inj (readBefore.symm.trans allocated)
  subst old
  have absent : keyQuery entries terms key = [] := by simpa [storedQuery, allocated] using missing
  refine ⟨?_, _, readAfter, valid_append valid literal key absent⟩
  rw [Effects.insert_preserves_cells inserted]
  exact current

def environment (terms context expression : Atom) : Subst :=
  [("expression", expression), ("ctx", context), ("terms", terms)]

def cacheEnvironment (handle : Handle) (terms context expression : Atom) : Subst :=
  ("cache", handleValue handle) :: environment terms context expression

def queryEnvironment (handle : Handle) (terms context expression : Atom)
    (answers : List Atom) : Subst :=
  ("found", .expression answers) :: cacheEnvironment handle terms context expression

private def queriedBody : Atom :=
  match cachedInferEquation.body with
  | .expression [_, _, _, body] => body
  | _ => .expression []

private def foundBody : Atom :=
  match queriedBody with
  | .expression [_, _, _, body] => body
  | _ => .expression []

private def cases : SpaceSemantics.Cases :=
  match foundBody with
  | .expression [_, _, .expression rows] => (readCases rows).getD []
  | _ => []

private def missBody : Atom := (cases[0]'(by decide)).2

private def publishBody : Atom :=
  match missBody with
  | .expression [_, _, _, body] => body
  | _ => .expression []

theorem cache_clause (terms context expression : Atom) :
    clauses program "mm0:infer" [terms, context, expression] =
      [.evaluate (environment terms context expression) cachedInferEquation.body] := by
  rw [clauses_use_only_the_named_equations, cached_infer_equation_is_unique]
  simp [cached_infer_formals, SpaceSemantics.matchValue, SpaceSemantics.matchValue.matchValues,
    matchAtom, Subst.lookup, environment]

private theorem body_shape :
    cachedInferEquation.body = .expression [.symbol "let", .var "cache",
      .expression [.symbol "get-state", .symbol "mm0-inference-cache"], queriedBody] := by decide

private theorem queried_body_shape :
    queriedBody = .expression [.symbol "let", .var "found",
      .expression [.symbol "collapse", .expression [.symbol "match", .var "cache",
        .expression [.var "terms", .var "ctx", .var "expression", .var "value"],
        .var "value"]], foundBody] := by decide

private theorem found_body_shape :
    foundBody = .expression [.symbol "case", .var "found",
      .expression (cases.map fun entry => .expression [entry.1, entry.2])] := by decide

private theorem cases_shape :
    cases = [(.expression [], missBody), (.expression [.var "value"], .var "value"),
      (.var "bad", .symbol "MM0:Malformed")] := by decide

private theorem miss_body_shape :
    missBody = .expression [.symbol "let", .var "value",
      .expression [.symbol "mm0:infer-uncached", .var "terms", .var "ctx", .var "expression"],
      publishBody] := by decide

private theorem publish_body_shape :
    publishBody = .expression [.symbol "let", .var "done",
      .expression [.symbol "add-atom", .var "cache",
        .expression [.var "terms", .var "ctx", .var "expression", .var "value"]],
      .var "value"] := by decide

private theorem cache_cell_returns (state : State) (handle : Handle)
    (terms context expression : Atom)
    (current : state.cells cell = some (handleValue handle)) :
    PureReturns program (environment terms context expression) state
      (.expression [.symbol "get-state", .symbol "mm0-inference-cache"])
      state (handleValue handle) := by
  apply native_unary_call_returns program (environment terms context expression)
    state state state "get-state" (.symbol "mm0-inference-cache") _ _
    (by decide) (by decide) (by decide)
    (symbol_returns program _ state "mm0-inference-cache") _ (by decide)
  simpa only [cell, current] using
    (show StdLib.apply state "get-state" [.symbol cell] =
      .ok (state, [handleValue handle]) by simp [current])

/-- The pinned query, read row by row, is the cache lookup `query`. -/
private theorem cache_rows_query (handle : Handle) (terms context expression : Atom)
    (entries : List Atom) :
    (entries.filterMap fun stored =>
      (SpaceSemantics.matchValue (cacheEnvironment handle terms context expression)
        (.expression [.var "terms", .var "ctx", .var "expression", .var "value"]) stored).map
        fun bound => applySubst bound (.var "value")) = query entries terms context expression := by
  unfold query
  apply List.filterMap_congr
  intro stored _
  let env := cacheEnvironment handle terms context expression
  have test (name : String) (expected field : Atom)
      (bound : Subst.lookup env name = some expected) :
      SpaceSemantics.matchValue env (.var name) field =
        if field = expected then some env else none := by
    simp [SpaceSemantics.matchValue, matchAtom, bound]
  have termsBound : Subst.lookup env "terms" = some terms := by
    simp [env, cacheEnvironment, environment, Subst.lookup]
  have contextBound : Subst.lookup env "ctx" = some context := by
    simp [env, cacheEnvironment, environment, Subst.lookup]
  have expressionBound : Subst.lookup env "expression" = some expression := by
    simp [env, cacheEnvironment, environment, Subst.lookup]
  have valueFree : Subst.lookup env "value" = none := by
    simp [env, cacheEnvironment, environment, Subst.lookup]
  cases stored with
  | var name => simp [SpaceSemantics.matchValue]
  | symbol name => simp [SpaceSemantics.matchValue]
  | grounded value => simp [SpaceSemantics.matchValue]
  | expression items =>
      rw [SpaceSemantics.matchValue_expression_of_not_cons _ _ _
        (by intro first rest same; simp at same)]
      rcases items with _ | ⟨t, _ | ⟨c, _ | ⟨e, _ | ⟨value, _ | ⟨extra, rest⟩⟩⟩⟩⟩
      · simp [SpaceSemantics.matchValue.matchValues]
      · simp [SpaceSemantics.matchValue.matchValues]
      · simp [SpaceSemantics.matchValue.matchValues]
      · simp [SpaceSemantics.matchValue.matchValues]
      · change ((SpaceSemantics.matchValue.matchValues env
            [.var "terms", .var "ctx", .var "expression", .var "value"] [t, c, e, value]).map
            fun bound => applySubst bound (.var "value")) = _
        simp only [SpaceSemantics.matchValue.matchValues, test "terms" terms t termsBound]
        by_cases one : t = terms
        · simp only [one, ite_true, Option.bind_eq_bind, Option.bind_some,
            test "ctx" context c contextBound]
          by_cases two : c = context
          · simp only [two, ite_true, Option.bind_some, test "expression" expression e expressionBound]
            by_cases three : e = expression
            · have valueBind : SpaceSemantics.matchValue env (.var "value") value =
                  some (("value", value) :: env) := by
                simp [SpaceSemantics.matchValue, matchAtom, valueFree]
              simp [three, valueBind, applySubst, Subst.lookup]
            · simp [three]
          · simp [two]
        · simp [one]
      · simp [SpaceSemantics.matchValue.matchValues]

private theorem found_returns (state : State) (handle : Handle) (entries : List Atom)
    (terms context expression : Atom) (allocated : state.read handle = some entries) :
    PureReturns program (cacheEnvironment handle terms context expression) state
      (.expression [.symbol "collapse", .expression [.symbol "match", .var "cache",
        .expression [.var "terms", .var "ctx", .var "expression", .var "value"],
        .var "value"]]) state (.expression (query entries terms context expression)) := by
  have collected := match_collapse_returns program (cacheEnvironment handle terms context expression)
    state "cache" (.expression [.var "terms", .var "ctx", .var "expression", .var "value"])
    (.var "value") entries
    (by simp [cacheEnvironment, environment, applySubst, Subst.lookup, allocated])
    (fun bound => applySubst bound (.var "value"))
    (fun _ bound _ => variable_returns program bound state "value")
  rwa [cache_rows_query handle terms context expression entries] at collected

private theorem body_returns_from_query (before after : State) (handle : Handle)
    (entries : List Atom) (terms context expression answer : Atom)
    (current : before.cells cell = some (handleValue handle))
    (allocated : before.read handle = some entries)
    (branch : PureReturns program
      (queryEnvironment handle terms context expression (query entries terms context expression))
      before foundBody after answer) :
    PureReturns program (environment terms context expression) before
      cachedInferEquation.body after answer := by
  rw [body_shape]
  apply let_returns program (environment terms context expression)
    (cacheEnvironment handle terms context expression)
    before before after (.var "cache") _ _ (handleValue handle) answer
    (cache_cell_returns before handle terms context expression current) _ _
  · simp [SpaceSemantics.matchValue, matchAtom, environment, Subst.lookup, cacheEnvironment]
  · rw [queried_body_shape]
    apply let_returns program (cacheEnvironment handle terms context expression)
      (queryEnvironment handle terms context expression (query entries terms context expression))
      before before after (.var "found") _ _ _ answer
      (found_returns before handle entries terms context expression allocated) _ branch
    simp [SpaceSemantics.matchValue, matchAtom, cacheEnvironment, environment,
      Subst.lookup, queryEnvironment]

theorem hit_body_returns (state : State) (handle : Handle) (entries : List Atom)
    (terms context expression value : Atom)
    (current : state.cells cell = some (handleValue handle))
    (allocated : state.read handle = some entries)
    (one : query entries terms context expression = [value]) :
    PureReturns program (environment terms context expression) state
      cachedInferEquation.body state value := by
  apply body_returns_from_query state state handle entries terms context expression value current allocated
  rw [one, found_body_shape]
  let bindings := queryEnvironment handle terms context expression [value]
  let bound := ("value", value) :: bindings
  apply case_returns program bindings bound state state state (.var "found")
    (.expression [value]) (.var "value") value _ cases (read_cases_encoded cases)
  · simpa [bindings, queryEnvironment, applySubst, Subst.lookup] using
      variable_returns program bindings state "found"
  · simp [cases_shape, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
      SpaceSemantics.matchValue.matchValues, matchAtom, bindings, bound,
      queryEnvironment, cacheEnvironment, environment, Subst.lookup]
  · simpa [bound, applySubst, Subst.lookup] using variable_returns program bound state "value"

theorem duplicate_body_returns (state : State) (handle : Handle) (entries : List Atom)
    (terms context expression first second : Atom) (rest : List Atom)
    (current : state.cells cell = some (handleValue handle))
    (allocated : state.read handle = some entries)
    (many : query entries terms context expression = first :: second :: rest) :
    PureReturns program (environment terms context expression) state
      cachedInferEquation.body state (.symbol "MM0:Malformed") := by
  apply body_returns_from_query state state handle entries terms context expression _ current allocated
  rw [many, found_body_shape]
  let bindings := queryEnvironment handle terms context expression (first :: second :: rest)
  let bound := ("bad", .expression (first :: second :: rest)) :: bindings
  apply case_returns program bindings bound state state state (.var "found")
    (.expression (first :: second :: rest)) (.symbol "MM0:Malformed") _ _ cases
    (read_cases_encoded cases)
  · simpa [bindings, queryEnvironment, applySubst, Subst.lookup] using
      variable_returns program bindings state "found"
  · simp [cases_shape, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
      SpaceSemantics.matchValue.matchValues, matchAtom, bindings, bound,
      queryEnvironment, cacheEnvironment, environment, Subst.lookup]
  · exact symbol_returns program bound state "MM0:Malformed"

private theorem publish_returns (before after : State) (handle : Handle)
    (terms context expression value : Atom)
    (inserted : Effects.insert before handle (row terms context expression value) = some after) :
    PureReturns program
      (("value", value) :: queryEnvironment handle terms context expression [])
      before publishBody after value := by
  let bindings := ("value", value) :: queryEnvironment handle terms context expression []
  rw [publish_body_shape]
  apply let_returns program bindings (("done", boolean true) :: bindings)
    before after after (.var "done") _ _ (boolean true) value _ _ _
  · apply call_returns program bindings before after "add-atom" _ _ (by decide) _ (by decide)
    have insertedPath := native_function_arguments_return program bindings before after "add-atom"
      [handleValue handle, row terms context expression value] 2 (boolean true)
      (by decide) (by decide) (StdLib.add_atom_applies_of_inserted rfl inserted)
    have last := raw_argument_answers program bindings before after "add-atom"
      (.expression [.var "terms", .var "ctx", .var "expression", .var "value"])
      [] [handleValue handle] 1 [boolean true] (by decide)
      (by simpa [bindings, queryEnvironment, cacheEnvironment, environment, row,
        applySubst, applySubst.applySubstList, Subst.lookup] using insertedPath)
    exact evaluated_argument_returns program bindings before before after (.function "add-atom")
      (.var "cache") (handleValue handle) _ _ [] 0 (by decide)
      (by simpa [bindings, queryEnvironment, cacheEnvironment, applySubst, Subst.lookup] using
        variable_returns program bindings before "cache") last
  · simp [SpaceSemantics.matchValue, matchAtom, bindings, queryEnvironment, cacheEnvironment,
      environment, Subst.lookup]
  · simpa [bindings, applySubst, Subst.lookup] using
      variable_returns program (("done", boolean true) :: bindings) after "value"

/-- This is the actual miss branch with its child execution left explicit.
The inference-family proof must discharge that child contract. -/
theorem miss_body_returns (before middle after : State) (handle : Handle) (entries : List Atom)
    (terms context expression value : Atom)
    (current : before.cells cell = some (handleValue handle))
    (allocated : before.read handle = some entries)
    (empty : query entries terms context expression = [])
    (computed : PureReturns program (queryEnvironment handle terms context expression []) before
      (.expression [.symbol "mm0:infer-uncached", .var "terms", .var "ctx", .var "expression"])
      middle value)
    (inserted : Effects.insert middle handle (row terms context expression value) = some after) :
    PureReturns program (environment terms context expression) before
      cachedInferEquation.body after value := by
  apply body_returns_from_query before after handle entries terms context expression value current allocated
  rw [empty, found_body_shape]
  let bindings := queryEnvironment handle terms context expression []
  apply case_returns program bindings bindings before before after (.var "found")
    (.expression []) missBody value _ cases (read_cases_encoded cases)
  · simpa [bindings, queryEnvironment, applySubst, Subst.lookup] using
      variable_returns program bindings before "found"
  · simp [cases_shape, SpaceSemantics.selectCase, SpaceSemantics.matchValue,
      SpaceSemantics.matchValue.matchValues, bindings]
  · rw [miss_body_shape]
    apply let_returns program bindings (("value", value) :: bindings)
      before middle after (.var "value") _ _ value value computed _ _
    · simp [SpaceSemantics.matchValue, matchAtom, bindings, queryEnvironment,
        cacheEnvironment, environment, Subst.lookup]
    · exact publish_returns middle after handle terms context expression value inserted

theorem hit_returns (bindings : Subst) (state : State) (handle : Handle) (entries : List Atom)
    (terms context expression value : Atom) (termsName contextName expressionName : String)
    (current : state.cells cell = some (handleValue handle))
    (allocated : state.read handle = some entries)
    (one : query entries terms context expression = [value])
    (termsCaptured : applySubst bindings (.var termsName) = terms)
    (contextCaptured : applySubst bindings (.var contextName) = context)
    (expressionCaptured : applySubst bindings (.var expressionName) = expression) :
    PureReturns program bindings state
      (.expression [.symbol "mm0:infer", .var termsName, .var contextName, .var expressionName])
      state value := by
  apply authored_variable_call_returns program bindings (environment terms context expression)
    state state "mm0:infer" [termsName, contextName, expressionName] cachedInferEquation.body value
    (by decide) (by decide) (by decide) _
    (hit_body_returns state handle entries terms context expression value current allocated one) (by decide)
  simpa [termsCaptured, contextCaptured, expressionCaptured] using cache_clause terms context expression

/-- Compose one uncached computation with the actual cache lookup and
publication. The supplied child path is a local composition premise; the
recursive inference proof must construct it. -/
theorem settle (signature : Kernel.TermSignature) (terms : Atom) (cache : Handle)
    (literal : SpaceSemantics.Literal terms) (key : Key) (before : State)
    (ready : Ready signature terms cache before)
    (computed : ∃ middle bound,
      (∀ bindings termsName contextName expressionName,
        applySubst bindings (.var termsName) = terms →
        applySubst bindings (.var contextName) = Data.context key.1 →
        applySubst bindings (.var expressionName) = Data.preterm key.2 →
        PureReturns program bindings before
          (.expression [.symbol "mm0:infer-uncached", .var termsName, .var contextName,
            .var expressionName]) middle (observation signature key)) ∧
      Ready signature terms cache middle ∧ Frame cache terms bound before middle ∧ bound < sizeOf key.2) :
    ∃ after,
      (∀ bindings termsName contextName expressionName,
        applySubst bindings (.var termsName) = terms →
        applySubst bindings (.var contextName) = Data.context key.1 →
        applySubst bindings (.var expressionName) = Data.preterm key.2 →
        PureReturns program bindings before
          (.expression [.symbol "mm0:infer", .var termsName, .var contextName, .var expressionName])
          after (observation signature key)) ∧
      Ready signature terms cache after ∧ Frame cache terms (sizeOf key.2) before after := by
  obtain ⟨current, entries, allocated, valid⟩ := ready
  rcases valid.query_cases key with missing | found
  · obtain ⟨middle, bound, child, readyMiddle, frame, smaller⟩ := computed
    have stillMissing : storedQuery middle cache terms key = some [] := by
      rw [frame.larger key smaller]
      simp [storedQuery, allocated, missing]
    obtain ⟨middleEntries, middleAllocated, _⟩ := readyMiddle.2
    obtain ⟨after, inserted⟩ := Effects.insert_exists_of_read_some middleAllocated
      (row terms (Data.context key.1) (Data.preterm key.2) (observation signature key))
    refine ⟨after, ?_, ready_record readyMiddle literal key stillMissing inserted,
      (frame.weaken (Nat.le_of_lt smaller)).trans (record_frame key literal inserted)⟩
    intro bindings termsName contextName expressionName capturedTerms capturedContext capturedExpression
    apply authored_variable_call_returns program bindings
      (environment terms (Data.context key.1) (Data.preterm key.2)) before after
      "mm0:infer" [termsName, contextName, expressionName] cachedInferEquation.body _
      (by decide) (by decide) (by decide) _ _ (by decide)
    · simpa [capturedTerms, capturedContext, capturedExpression] using
        cache_clause terms (Data.context key.1) (Data.preterm key.2)
    · exact miss_body_returns before middle after cache entries terms
        (Data.context key.1) (Data.preterm key.2) (observation signature key) current allocated missing
        (child (queryEnvironment cache terms (Data.context key.1) (Data.preterm key.2) [])
          "terms" "ctx" "expression"
          (by simp [queryEnvironment, cacheEnvironment, environment, applySubst, Subst.lookup])
          (by simp [queryEnvironment, cacheEnvironment, environment, applySubst, Subst.lookup])
          (by simp [queryEnvironment, cacheEnvironment, environment, applySubst, Subst.lookup])) inserted
  · refine ⟨before, ?_, ⟨current, entries, allocated, valid⟩, Frame.refl cache terms _ before⟩
    intro bindings termsName contextName expressionName capturedTerms capturedContext capturedExpression
    exact hit_returns bindings before cache entries terms (Data.context key.1) (Data.preterm key.2)
      (observation signature key) termsName contextName expressionName current allocated found
      capturedTerms capturedContext capturedExpression

/-- Cached refusal values are returned as data, with no logical acceptance. -/
theorem negative_hit_returns (bindings : Subst) (state : State) (handle : Handle)
    (entries : List Atom) (terms context expression : Atom)
    (termsName contextName expressionName : String)
    (current : state.cells cell = some (handleValue handle))
    (allocated : state.read handle = some entries)
    (one : query entries terms context expression = [.symbol "None"])
    (termsCaptured : applySubst bindings (.var termsName) = terms)
    (contextCaptured : applySubst bindings (.var contextName) = context)
    (expressionCaptured : applySubst bindings (.var expressionName) = expression) :
    PureReturns program bindings state
      (.expression [.symbol "mm0:infer", .var termsName, .var contextName, .var expressionName])
      state (.symbol "None") :=
  hit_returns bindings state handle entries terms context expression (.symbol "None")
    termsName contextName expressionName current allocated one termsCaptured contextCaptured expressionCaptured

end Mettapedia.Languages.MM0.MeTTa.InferenceCache
