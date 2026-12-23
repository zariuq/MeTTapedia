module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Converting

/-!
# Every derivation has a proof stream

`proves` follows a derivation of the kernel. From every shared state in which the hypotheses are proved, a stream leaves a
proof of the derived expression on the stack, and the state is shared again:

* a hypothesis is taken from the heap;
* for the application of a theorem the proofs of the premises are made from the first to the last, then the arguments and
  the conclusion are built;
* a conversion is a chain of single unfoldings, and for each of them the new expression is built, the old one is proved,
  and `conv` exchanges them.

`record_hypotheses` builds the hypotheses of a statement and records them from the first to the last. `exists_proof` and
`exists_axiom_proof` put this together: they are about the tables alone, and take the conditions on them that the proof
needs (`Coherent`). The conditions hold for the tables of an admitted theory; this is shown where they are used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open MeTTa.StreamReading (typeAt terms termDeclaration)
open MeTTa.DeclarationSoundness (Allowed sorts)
open MeTTa.FileSoundness (definitions theorems)

variable {tables : Tables} {args : List ExprType} {dummies : List Nat} {stage : Stage} {hypotheses : List Preterm}

/-- The conditions on the tables under which every derivation has a proof stream. -/
structure Coherent (tables : Tables) : Prop where
  /-- Variables that convert into each other are equal. -/
  equal : ∀ (context : Context) (x y sort : Nat),
    Converts (terms tables) (definitions tables) context (.var x) (.var y) sort → x = y
  /-- The conclusion of every theorem is typed. -/
  typed : ∀ T declaration, theorems tables T = some declaration →
    ∃ sort, Preterm.HasType (terms tables) declaration.arguments declaration.conclusion [] sort
  /-- The machine accepts the arguments of every theorem. -/
  cited : ∀ entry ∈ tables.thms, (loadArgs tables.sorts entry.args).isSome

/-! ## Proofs on the heap -/

/-- The hypotheses are proved: each has a position, and a proof of it is on the heap. -/
def Assumed (hypotheses : List Preterm) (stage : Stage) : Prop :=
  ∀ h ∈ hypotheses, ∃ p, stage.held[p]? = some h ∧ Elem.proof p ∈ stage.state.heap

theorem Assumed.mono {before after : Stage} (assumed : Assumed hypotheses before)
    (held : before.held <+: after.held) (heap : before.state.heap <+: after.state.heap) : Assumed hypotheses after :=
  fun h member => (assumed h member).imp fun _ found => ⟨getElem?_of_prefix held found.1, heap.subset found.2⟩

/-- From every shared state in which the hypotheses are proved, a stream leaves a proof of the expression. -/
def Proves (tables : Tables) (args : List ExprType) (dummies : List Nat) (hypotheses : List Preterm) (e : Preterm) : Prop :=
  ∀ stage, Shared tables .assertion args dummies stage → Assumed hypotheses stage → ∃ commands p after,
    Leads tables .assertion stage commands [.proof p] after ∧ Shared tables .assertion args dummies after ∧
    after.held[p]? = some e

/-- Expressions that can be proved are proved one after the other. -/
theorem prove_each {es : List Preterm} (each : ∀ e ∈ es, Proves tables args dummies hypotheses e) :
    ∀ stage, Shared tables .assertion args dummies stage → Assumed hypotheses stage → ∃ commands ps after,
      Leads tables .assertion stage commands (ps.map Elem.proof).reverse after ∧
      Shared tables .assertion args dummies after ∧ List.Forall₂ (fun p e => after.held[p]? = some e) ps es := by
  induction es with
  | nil => exact fun stage shared _ => ⟨[], [], stage, .refl stage, shared, .nil⟩
  | cons e es ih =>
    intro stage shared assumed
    obtain ⟨first, p, middle, leads, shared, held⟩ := each e List.mem_cons_self stage shared assumed
    obtain ⟨others, ps, after, leads', shared, held'⟩ :=
      ih (fun e member => each e (List.mem_cons_of_mem _ member)) middle shared (assumed.mono leads.held leads.heap)
    exact ⟨first ++ others, p :: ps, after, by simpa using leads.trans leads', shared,
      .cons (getElem?_of_prefix leads'.held held) held'⟩

/-! ## The three inferences -/

theorem proves_hypothesis {e : Preterm} (member : e ∈ hypotheses) : Proves tables args dummies hypotheses e := by
  intro stage shared assumed
  obtain ⟨p, held, proved⟩ := assumed e member
  obtain ⟨i, found⟩ := List.getElem?_of_mem proved
  exact ⟨[.ref i], p, stage.push (.proof p), ⟨by simp [run, step, found, Stage.push], rfl, rfl, List.prefix_rfl,
    List.prefix_rfl⟩, shared.push _, held⟩

/-- **One unfolding**: the new expression is built, the old one is proved, and the goal that they are equal is closed. -/
theorem proves_step (allowed : ∀ sort ∈ dummies, Allowed (sorts tables) sort) {old new : Preterm} {sort : Nat}
    (proves : Proves tables args dummies hypotheses old)
    (converts : ConversionStep (terms tables) (definitions tables) (scope args dummies) sort old new) :
    Proves tables args dummies hypotheses new := by
  intro stage shared assumed
  obtain ⟨build, q, built, leads, shared, held, _⟩ := buildable allowed _ rfl converts.typed.2 stage shared
  obtain ⟨prove, p, proved, leads', shared, held'⟩ := proves built shared (assumed.mono leads.held leads.heap)
  have held := getElem?_of_prefix leads'.held held
  obtain ⟨close, closes⟩ := close_step shared converts.symm held held'
  have whole := leads.trans leads'
  refine ⟨(build ++ prove) ++ .conv :: close, q, ⟨proved.on (.proof q :: stage.state.stack), proved.seen, proved.held⟩,
    ⟨?_, rfl, whole.hyps, whole.heap, whole.held⟩, shared.continue rfl List.prefix_rfl rfl rfl, held⟩
  have closed := closes (.proof q :: stage.state.stack)
  rw [run_append, whole.run]
  rw [← closed]
  simp [run, step, whole.stack, Stage.on]

/-- **The application of a theorem.** -/
theorem proves_application (allowed : ∀ sort ∈ dummies, Allowed (sorts tables) sort) (coherent : Coherent tables)
    {T : Nat} {declaration : TheoremDecl} (known : theorems tables T = some declaration) {arguments : List Preterm}
    {instantiation : TheoremInstance}
    (instantiates : declaration.Instantiates (terms tables) (scope args dummies) arguments instantiation)
    (premises : ∀ e ∈ instantiation.hypotheses, Proves tables args dummies hypotheses e) :
    Proves tables args dummies hypotheses instantiation.conclusion := by
  intro stage shared assumed
  obtain ⟨entry, found, declared⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨sort, typed⟩ := coherent.typed T declaration known
  obtain ⟨prove, ps, proved, leads, shared, assumed'⟩ := prove_each premises stage shared assumed
  obtain ⟨build, as, built, leads', shared, argued, _⟩ := build_each (es := arguments) (fun e member => by
    obtain ⟨_, _, fit⟩ := forall₂_mem_left instantiates.admissible.typed e member
    exact buildable allowed _ rfl fit.hasType) proved shared
  obtain ⟨conclude, p, concluded, leads'', shared, held, _⟩ := buildable allowed _ rfl
    (typed.substitute instantiates.admissible.typed instantiates.conclusion) built shared
  have whole := (leads.trans leads').trans leads''
  have applied := apply_theorem shared found declared (coherent.cited entry (List.mem_of_getElem? found)) instantiates
    (argued.imp fun _ _ there => getElem?_of_prefix leads''.held there) held
    (assumed'.imp fun _ _ there => getElem?_of_prefix (leads'.held.trans leads''.held) there) (rest := stage.state.stack)
    (by rw [whole.stack]; simp)
  exact ⟨((prove ++ build) ++ conclude) ++ [.thm T], p,
    ⟨concluded.on (.proof p :: stage.state.stack), concluded.seen, concluded.held⟩,
    ⟨by rw [run_append, whole.run]; exact applied, rfl, whole.hyps, whole.heap, whole.held⟩,
    shared.continue rfl List.prefix_rfl rfl rfl, held⟩

/-- **Every derivation has a proof stream**, from every shared state in which the hypotheses are proved. -/
theorem proves (allowed : ∀ sort ∈ dummies, Allowed (sorts tables) sort) (coherent : Coherent tables) {e : Preterm}
    (derived : Derives (terms tables) (definitions tables) (theorems tables) (scope args dummies) hypotheses e) :
    Proves tables args dummies hypotheses e := by
  induction derived using Derives.rec
      (motive_2 := fun es _ => ∀ e ∈ es, Proves tables args dummies hypotheses e) with
  | hypothesis member => exact proves_hypothesis member
  | theoremApp known instantiates _ ih => exact proves_application allowed coherent known instantiates ih
  | conversion converts _ ih =>
    have steps := converts.steps fun x y sort => coherent.equal _ x y sort
    clear converts
    induction steps with
    | refl => exact ih
    | tail _ step ih => exact proves_step allowed ih step
  | nil => rename_i _ member; cases member
  | cons _ _ first others =>
    rename_i _ member
    rcases List.mem_cons.mp member with rfl | later
    · exact first
    · exact others _ later

/-! ## The hypotheses of a statement -/

/-- **The hypotheses are built and recorded**, from the first to the last. -/
theorem record_hypotheses (allowed : ∀ sort ∈ dummies, Allowed (sorts tables) sort) :
    ∀ {hs : List Preterm}, (∀ h ∈ hs, Preterm.IsStatement (sorts tables) (terms tables) (scope args dummies) h) →
    ∀ stage, Shared tables .assertion args dummies stage → ∃ commands ps after,
      run tables .assertion stage.state commands = some after.state ∧ after.state.stack = stage.state.stack ∧
      after.state.hyps = ps.reverse ++ stage.state.hyps ∧ stage.held <+: after.held ∧
      stage.state.heap <+: after.state.heap ∧ Shared tables .assertion args dummies after ∧
      List.Forall₂ (fun p e => after.held[p]? = some e) ps hs ∧ ∀ p ∈ ps, Elem.proof p ∈ after.state.heap
  | [], _, stage, shared =>
    ⟨[], [], stage, rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl, shared, .nil, fun _ member => nomatch member⟩
  | h :: hs, statements, stage, shared => by
    obtain ⟨sort, info, typed, known, provable⟩ := statements h List.mem_cons_self
    obtain ⟨build, p, built, leads, shared, held, _⟩ := buildable allowed _ rfl typed stage shared
    obtain ⟨node, type, found, _⟩ := shared.node held
    have sorted : type.sort = sort :=
      ((shared.typed p held (by simp [typeAt, found])).1.1.deterministic typed).2
    let state : State := { built.state with
      stack := stage.state.stack, hyps := p :: built.state.hyps, heap := built.state.heap ++ [.proof p] }
    have recorded : run tables .assertion built.state [.hyp] = some state := by
      have known : tables.sorts[type.sort]? = some info := sorted ▸ known
      simp [run, step, State.popExpr, State.pop, leads.stack, State.typeOf, found, known, provable, state]
    obtain ⟨others, ps, after, ran, stack, hyps, grown, heap, shared, held', proved⟩ :=
      record_hypotheses allowed (fun h member => statements h (List.mem_cons_of_mem _ member))
        ⟨state, built.seen, built.held⟩ (shared.continue rfl (List.prefix_append _ _) rfl rfl)
    refine ⟨build ++ (.hyp :: others), p :: ps, after, ?_, stack, ?_, leads.held.trans grown,
      (leads.heap.trans (List.prefix_append _ _)).trans heap, shared, .cons (getElem?_of_prefix grown held) held',
      fun q member => ?_⟩
    · rw [run_append, leads.run]
      exact (run_append built.state [.hyp] others).trans (by rw [recorded]; exact ran)
    · rw [hyps]
      simp [state, leads.hyps]
    · rcases List.mem_cons.mp member with rfl | later
      · exact heap.subset (List.mem_append_right _ (List.mem_singleton_self _))
      · exact proved q later

/-! ## A finished proof -/

/-- A typed expression is an instance of itself. -/
theorem substitutes_self {signature : TermSignature} {context remaining : Context} {e : Preterm} {sort : Nat}
    (typed : Preterm.HasType signature context e remaining sort) :
    Preterm.Substitutes (Substitution.ofList ((List.range context.length).map .var)) e e := by
  have named : ∀ {x : Nat} {binder : Binder}, context[x]? = some binder →
      Substitution.ofList ((List.range context.length).map .var) x = some (.var x) := by
    intro x binder known
    have inside := (List.getElem?_eq_some_iff.mp known).1
    simp [Substitution.ofList, inside]
  induction typed with
  | var known => exact .var (named known)
  | term _ => exact .term _
  | bound _ known ih => exact .app ih (.var (named known))
  | regular _ _ first second => exact .app first second

/-- What is left on the stack is an expression for an axiom, and a proof for a theorem. -/
def conclusionElem (isAxiom : Bool) (p : Nat) : Elem := if isAxiom then .expr p else .proof p

/-- **A run that leaves the conclusion and has recorded the hypotheses is accepted.** -/
theorem finish (shared : Shared tables .assertion args dummies stage) {entry : ThmEntry} (same : entry.args = args)
    {declaration : TheoremDecl} (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (admissible : declaration.Admissible (sorts tables) (terms tables))
    (arguments : (List.range args.length).map Preterm.var <+: stage.held) {isAxiom : Bool} {p : Nat} {ps : List Nat}
    (stack : stage.state.stack = [conclusionElem isAxiom p]) (hyps : stage.state.hyps = ps.reverse)
    (concluded : stage.held[p]? = some declaration.conclusion)
    (recorded : List.Forall₂ (fun p e => stage.held[p]? = some e) ps declaration.hypotheses) :
    finishAssertion tables entry stage.state isAxiom = true := by
  subst same
  have formal := declared_arguments declared
  have count : declaration.arguments.length = entry.args.length := by rw [formal]; simp [Statements.context]
  obtain ⟨sort, info, typed, known, provable⟩ := admissible.conclusion
  have own := substitutes_self typed
  rw [count] at own
  have each : List.Forall₂ (Preterm.Substitutes (Substitution.ofList ((List.range entry.args.length).map .var)))
      declaration.hypotheses declaration.hypotheses := by
    refine List.forall₂_same.mpr fun h member => ?_
    obtain ⟨_, _, typed, _⟩ := admissible.hypotheses h member
    exact count ▸ substitutes_self typed
  have positions : List.Forall₂ (fun p e => stage.held[p]? = some e) (List.range entry.args.length)
      ((List.range entry.args.length).map .var) := by
    refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun x member => getElem?_of_prefix arguments ?_)
    simp [List.mem_range.mp member]
  obtain ⟨heap, matched⟩ := (match_statement shared declared (by simp) positions own concluded each recorded).2 []
  obtain ⟨node, type, found, _⟩ := shared.node concluded
  have sorted : type.sort = sort := by
    have whole := typed.weakenContext (dummies.map Binder.bound)
    rw [formal] at whole
    exact ((shared.typed p concluded (by simp [typeAt, found])).1.1.deterministic whole).2
  have known : tables.sorts[type.sort]? = some info := sorted ▸ known
  cases isAxiom <;>
    simp [finishAssertion, stack, conclusionElem, State.typeOf, found, known, provable, hyps, matched]

/-- The statement of an entry in the context of its proof. -/
theorem statements_scope {entry : ThmEntry} {declaration : TheoremDecl}
    (declared : Statements.theoremDecl tables.terms entry = some declaration) (dummies : List Nat) {e : Preterm}
    (statement : Preterm.IsStatement (sorts tables) (terms tables) declaration.arguments e) :
    Preterm.IsStatement (sorts tables) (terms tables) (scope entry.args dummies) e := by
  obtain ⟨sort, info, typed, known, provable⟩ := statement
  have whole := typed.weakenContext (dummies.map Binder.bound)
  rw [declared_arguments declared] at whole
  exact ⟨sort, info, whole, known, provable⟩

/-- **Every derivable statement has a proof stream that the machine accepts.** -/
theorem exists_proof (coherent : Coherent tables) {entry : ThmEntry} {declaration : TheoremDecl}
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (loads : (loadArgs tables.sorts entry.args).isSome)
    (admissible : declaration.Admissible (sorts tables) (terms tables))
    (allowed : ∀ sort ∈ dummies, Allowed (sorts tables) sort)
    (derived : Derives (terms tables) (definitions tables) (theorems tables)
      (declaration.arguments ++ dummies.map Binder.bound) declaration.hypotheses declaration.conclusion) :
    ∃ commands, checkAssertion tables entry commands false = true := by
  obtain ⟨loaded, initialized⟩ := Option.isSome_iff_exists.mp loads
  obtain ⟨_, _, empty, none, _, _⟩ :=
    MeTTa.MMBExecution.loadArgs_variable_shape tables.sorts entry.args loaded initialized
  obtain ⟨record, ps, recorded, ran, stack, hyps, grown, heap, shared, held, proved⟩ :=
    record_hypotheses allowed (fun h member => statements_scope declared dummies (admissible.hypotheses h member)) _
      (loaded_shared (tables := tables) (mode := .assertion) (dummies := dummies) initialized)
  rw [declared_arguments declared] at derived
  obtain ⟨prove, p, after, leads, shared, concluded⟩ := proves allowed coherent derived recorded shared
    fun h member => by
      obtain ⟨p, among, there⟩ := forall₂_mem_right held h member
      exact ⟨p, there, proved p among⟩
  refine ⟨record ++ prove, ?_⟩
  rw [checkAssertion_of_run tables entry _ false loaded after.state initialized
    (by rw [run_append, ran]; exact leads.run)]
  exact finish shared rfl declared admissible (grown.trans leads.held) (by rw [leads.stack, stack, empty]; rfl)
    (by rw [leads.hyps, hyps, none, List.append_nil]) concluded
    (held.imp fun _ _ there => getElem?_of_prefix leads.held there)

/-- **Every admissible axiom has a stream that the machine accepts**: it builds the hypotheses and the conclusion. -/
theorem exists_axiom_proof {entry : ThmEntry} {declaration : TheoremDecl}
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (loads : (loadArgs tables.sorts entry.args).isSome)
    (admissible : declaration.Admissible (sorts tables) (terms tables)) :
    ∃ commands, checkAssertion tables entry commands true = true := by
  obtain ⟨loaded, initialized⟩ := Option.isSome_iff_exists.mp loads
  obtain ⟨_, _, empty, none, _, _⟩ :=
    MeTTa.MMBExecution.loadArgs_variable_shape tables.sorts entry.args loaded initialized
  have allowed : ∀ sort ∈ ([] : List Nat), Allowed (sorts tables) sort := fun _ member => nomatch member
  obtain ⟨record, ps, recorded, ran, stack, hyps, grown, heap, shared, held, proved⟩ :=
    record_hypotheses allowed (fun h member => statements_scope declared [] (admissible.hypotheses h member)) _
      (loaded_shared (tables := tables) (mode := .assertion) (dummies := []) initialized)
  obtain ⟨sort, info, typed, _⟩ := statements_scope declared [] admissible.conclusion
  obtain ⟨build, p, after, leads, shared, concluded, _⟩ := buildable allowed _ rfl typed recorded shared
  refine ⟨record ++ build, ?_⟩
  rw [checkAssertion_of_run tables entry _ true loaded after.state initialized
    (by rw [run_append, ran]; exact leads.run)]
  exact finish shared rfl declared admissible (grown.trans leads.held) (by rw [leads.stack, stack, empty]; rfl)
    (by rw [leads.hyps, hyps, none, List.append_nil]) concluded
    (held.imp fun _ _ there => getElem?_of_prefix leads.held there)

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
