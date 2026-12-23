module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Exactness
public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Dependencies

/-!
# Which declarations of terms have an accepted proof stream

A term without a body has the empty stream. The stream of a definition builds its body from the arguments; it introduces the
dummies of the body where they are used first. `term_accepted_iff_justified`: over the tables of an admitted theory the
machine accepts some stream for the entry of a term exactly if the entry is `TermJustified`. For a definition this means
that the kernel admits the body: it has the sort of the term, its dummies have sorts that are neither strict nor free, and
the result of the term is declared to depend on every free variable of it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (boundPositions)
open MeTTa.StreamReading (typeAt terms termDeclaration)
open MeTTa.DeclarationSoundness (Allowed sorts)

variable {tables : Tables} {mode : Mode} {args : List ExprType} {dummies : List Nat} {stage : Stage}

/-- The variables of the context are the arguments followed by the dummies. -/
theorem range_variables (n d : Nat) : (List.range (n + d)).map Preterm.var =
    (List.range n).map Preterm.var ++ (List.range d).map fun k => Preterm.var (n + k) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- **The dummies of a context are fresh for the machine**: a variable before a dummy does not depend on it. -/
theorem introduces_own (shared : Shared tables mode args dummies stage) {known : List SortInfo} {loaded : State}
    (initialized : loadArgs known args = some loaded) :
    Introduces stage args.length ((List.range (args.length + dummies.length)).map Preterm.var) dummies := by
  have lengths : (Statements.context args).length = args.length := by simp [Statements.context]
  have formed := MeTTa.DeclarationSoundness.context_wellFormed initialized
  intro k sort p e listed value held
  have inside := (List.getElem?_eq_some_iff.mp listed).1
  obtain rfl : e = .var (args.length + k) := by simpa [inside] using value.symm
  have declared : (scope args dummies)[args.length + k]? = some (.bound sort) := by
    rw [List.getElem?_append_right (by rw [lengths]; exact Nat.le_add_right _ _), lengths, Nat.add_sub_cancel_left]
    simp [listed]
  obtain ⟨v, type, found, described⟩ := shared.variable held
  refine ⟨v, type, found, described.bound.mpr ⟨sort, declared⟩, ?_, fun i q e' early there held' => ?_⟩
  · obtain ⟨binder, known, sorted⟩ := described.known
    rw [declared] at known
    cases known
    exact sorted.symm
  · obtain rfl : e' = .var i := by
      simpa [Nat.lt_trans early (Nat.add_lt_add_left inside _)] using there.symm
    obtain ⟨v', type', found', described'⟩ := shared.variable held'
    refine ⟨_, found', Finset.disjoint_left.mpr fun r member member' => ?_⟩
    obtain ⟨y, named, occurs⟩ := described'.deps.1 r member
    obtain ⟨y', named', same⟩ := described.deps.1 r member'
    obtain rfl := Option.some.inj (named.symm.trans named')
    obtain rfl : y = args.length + k := by simpa [Preterm.hasVar_var_iff, declared] using same
    rcases Nat.lt_or_ge i args.length with argument | dummy
    · rw [Preterm.hasVar_var_iff, List.getElem?_append_left (by rw [lengths]; exact argument),
        List.getElem?_eq_getElem (by rw [lengths]; exact argument)] at occurs
      cases binder : (Statements.context args)[i]'(by rw [lengths]; exact argument) with
      | bound sort =>
        simp only [binder] at occurs
        simp at occurs
        omega
      | regular sort dependencies =>
        simp only [binder] at occurs
        obtain ⟨_, there⟩ := formed.regular_dependency_declared (binder ▸ List.getElem_mem _) (by simpa using occurs)
        have := (List.getElem?_eq_some_iff.mp there).1
        omega
    · rw [Preterm.hasVar_var_iff, List.getElem?_append_right (by rw [lengths]; exact dummy), List.getElem?_map] at occurs
      cases sorted : dummies[i - (Statements.context args).length]? with
      | none => simp [sorted] at occurs
      | some sort =>
        simp [sorted] at occurs
        omega

/-! ## The entry of a term -/

/-- **What the entry of a term needs to have an accepted stream.** -/
structure TermJustified (tables : Tables) (entry : TermEntry) : Prop where
  /-- The sort of the term is declared, and it is not pure. -/
  sort : ∃ info, tables.sorts[entry.sort]? = some info ∧ info.pure = false
  /-- The descriptor of the result has this sort and is not that of a bound variable. -/
  result : entry.ret.sort = entry.sort ∧ entry.ret.bound = false
  /-- The machine loads the arguments and the result. -/
  loads : (loadArgs tables.sorts (entry.args ++ [entry.ret])).isSome
  /-- The kernel admits the body of a definition. -/
  body : ∀ value, entry.value = some value → ∃ body,
    Statements.termDecl tables.terms entry = some (termDeclaration entry, some body) ∧
      Definition.AdmissibleBody (sorts tables) (terms tables) (termDeclaration entry) body

/-- **Every admissible body has a stream that the machine accepts.** -/
theorem exists_term_stream (loaded : ∀ entry ∈ tables.terms, (loadArgs tables.sorts entry.args).isSome)
    {entry : TermEntry} (justified : TermJustified tables entry) :
    ∃ commands, checkTermDecl tables entry commands = true := by
  obtain ⟨info, known, notPure⟩ := justified.sort
  obtain ⟨sameSort, regular⟩ := justified.result
  obtain ⟨whole, initialized⟩ := Option.isSome_iff_exists.mp justified.loads
  cases defined : entry.value with
  | none => exact ⟨[], by simp [checkTermDecl, known, notPure, sameSort, regular, initialized, defined]⟩
  | some value =>
    obtain ⟨body, read, admissible⟩ := justified.body value defined
    obtain ⟨value', state, defined', decoded, introduced⟩ := body_read read
    obtain rfl := Option.some.inj (defined.symm.trans defined')
    have started :=
      MeTTa.MMBExecution.validated_return_initializes_arguments tables.sorts entry.args entry.ret whole initialized regular
    obtain ⟨_, _, empty, none, _, _⟩ := MeTTa.MMBExecution.loadArgs_variable_shape _ _ _ started
    have typed : Preterm.HasType (terms tables) (scope entry.args body.dummies) body.expression [] entry.sort :=
      admissible.typed
    obtain ⟨commands, p, after, leads, shared, held, _⟩ := buildable (fun sort member => admissible.dummies sort member) _
      rfl typed _ (loaded_shared (tables := tables) (mode := .definition) (dummies := body.dummies) started)
    obtain ⟨node, type, found, _⟩ := shared.node held
    have there : typeAt after.state.store p = some type := by simp [typeAt, found]
    have sorted : type.sort = entry.sort := ((shared.typed p held there).1.1.deterministic typed).2
    -- the result may depend on every variable on which the body depends
    have dependencies : type.deps ⊆ entry.ret.deps := by
      obtain ⟨free, spine, within⟩ := admissible.free
      intro r member
      obtain ⟨x, inFree, named⟩ := (shared.reached loaded p held there).1 free spine r member
      obtain ⟨j, chosen, same⟩ := Finset.mem_image.mp (within inFree)
      have checked := MeTTa.MMBInitializationSoundness.loadArgs_descriptor_checked _ _ _ initialized entry.args.length
        entry.ret (by simp)
      rw [ite_eq_right (by simp [regular]), List.take_left' rfl] at checked
      have inside := Finset.mem_range.mp (checked chosen)
      have named' : (boundVariables entry.args after.seen)[j]? = some x := by
        rw [boundVariables, List.getElem?_append_left inside, List.getElem?_eq_getElem inside, ← same]
        simp [List.getD, inside]
      obtain rfl : r = j :=
        (shared.ranks.getElem?_inj (List.getElem?_eq_some_iff.mp named).1).mp (named.trans named'.symm)
      exact chosen
    -- the stream of the body matches what was built
    have own := substitutes_self typed
    have lengths : (scope entry.args body.dummies).length = entry.args.length + body.dummies.length := by
      simp [Statements.context]
    have introduces := introduces_own shared started
    rw [lengths, range_variables] at own
    rw [range_variables, ← introduced] at introduces
    have count : ((List.range entry.args.length).map Preterm.var).length = entry.args.length := by simp
    have positions : List.Forall₂ (fun p e => after.held[p]? = some e) (List.range entry.args.length)
        ((List.range entry.args.length).map Preterm.var) := by
      refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x member => getElem?_of_prefix leads.held ?_)
      simp [List.mem_range.mp member]
    obtain ⟨heap, matched⟩ := match_body (arity := Statements.arityOf tables.terms) shared
      (first := (List.range entry.args.length).map Preterm.var) (by rw [count]; exact decoded)
      (by rw [count]; exact introduces) positions (introduced ▸ own) held [] []
    have stack : after.state.stack = [.expr p] := by rw [leads.stack, empty]; rfl
    refine ⟨commands, ?_⟩
    have ran := leads.run
    dsimp only at ran
    obtain ⟨⟨store, stack', heap', hyps, nextBound, varCount⟩, seen, held'⟩ := after
    simp only at stack
    subst stack
    simp [checkTermDecl, known, notPure, sameSort, regular, initialized, defined, ran, found, sorted, dependencies,
      matched, ExprType.fits]

/-- What the machine checks of a term before it runs the stream. -/
theorem checkTermDecl_head {entry : TermEntry} {commands : List ProofCmd}
    (checked : checkTermDecl tables entry commands = true) :
    (∃ info, tables.sorts[entry.sort]? = some info ∧ info.pure = false) ∧
      (entry.ret.sort = entry.sort ∧ entry.ret.bound = false) ∧
      (loadArgs tables.sorts (entry.args ++ [entry.ret])).isSome := by
  unfold checkTermDecl at checked
  split at checked
  · cases checked
  · next info declared =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨notPure, sameSort⟩, regular⟩, checked⟩ := checked
    split at checked
    · cases checked
    · next whole initialized =>
      exact ⟨⟨info, declared, notPure⟩, ⟨sameSort, regular⟩, by rw [initialized]; rfl⟩

/-- **The machine accepts some stream for the declaration of a term exactly if the declaration is justified.** -/
theorem term_accepted_iff_justified (admitted : Admitted tables) {entry : TermEntry} :
    (∃ commands, checkTermDecl tables entry commands = true) ↔ TermJustified tables entry := by
  refine ⟨fun ⟨commands, checked⟩ => ?_, exists_term_stream admitted.terms⟩
  have entries : ∀ (t : Nat) (entry : TermEntry), tables.terms[t]? = some entry →
      MeTTa.DeclarationSoundness.Accepted (sorts tables) entry := by
    intro t other there
    obtain ⟨_, theory, runs, represents⟩ := admitted.theory
    have admissible := (runs.wellFormed Theory.empty_wellFormed).terms t (termDeclaration other)
      (by rw [represents.terms]; simp [terms, there])
    rw [represents.sorts] at admissible
    exact ⟨admissible, admitted.readable.returns t other there⟩
  obtain ⟨sort, result, loads⟩ := checkTermDecl_head checked
  exact ⟨sort, result, loads, fun value defined =>
    MeTTa.DeclarationSoundness.definition_admissible entries checked defined⟩

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
