module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Shared

/-!
# Every typed expression can be built from a shared state

* `Leads`: a stream of proof commands takes the machine from one stage to another, puts some elements on the stack and
  leaves the rest of it as it was; the heap and the store only grow.
* `buildable`: from every shared state a stream puts a given typed expression on the stack, and the state is shared
  again. What the store holds already is taken from the heap, a dummy is introduced where it is used first, and an
  application is allocated and saved. This holds in both modes of the machine, for the proof of a theorem and for the
  body of a definition.
* `build_each`: so are the arguments of an application, one after the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (boundPositions)
open MeTTa.StreamReading (Applications typeAt terms termDeclaration)
open MeTTa.DeclarationSoundness (Allowed sorts)

variable {tables : Tables} {mode : Mode} {args : List ExprType} {dummies : List Nat} {stage : Stage}

/-! ## Runs of the machine -/

theorem run_append (state : State) (first second : List ProofCmd) :
    run tables mode state (first ++ second) =
      (run tables mode state first).bind fun state => run tables mode state second := by
  induction first generalizing state with
  | nil => rfl
  | cons command first ih =>
    change (step tables mode state command).bind (fun state => run tables mode state (first ++ second)) =
      ((step tables mode state command).bind fun state => run tables mode state first).bind _
    rw [Option.bind_assoc]
    simp only [ih]

/-- Expressions that were put on the stack one after the other are popped in this order. -/
theorem popExprs_pushed (ps : List Nat) (rest : List Elem) : ∀ (state : State),
    state.stack = (ps.map Elem.expr).reverse ++ rest →
      state.popExprs ps.length = some (ps, { state with stack := rest }) := by
  induction ps using List.reverseRecOn with
  | nil =>
    intro state stack
    have same : state.stack = rest := by simpa using stack
    simp [State.popExprs, ← same]
  | append_singleton ps p ih =>
    intro state stack
    have top : state.stack = .expr p :: ((ps.map Elem.expr).reverse ++ rest) := by simpa using stack
    have popped : state.popExpr = some (p, { state with stack := (ps.map Elem.expr).reverse ++ rest }) := by
      simp [State.popExpr, State.pop, top]
    rw [List.length_append, List.length_singleton]
    simp [State.popExprs, popped, ih { state with stack := (ps.map Elem.expr).reverse ++ rest } rfl]

/-- **A stream takes the machine from one stage to another.** It puts `pushed` on the stack and leaves what was there; the
heap and the store only grow. -/
structure Leads (tables : Tables) (mode : Mode) (before : Stage) (commands : List ProofCmd) (pushed : List Elem)
    (after : Stage) : Prop where
  run : run tables mode before.state commands = some after.state
  stack : after.state.stack = pushed ++ before.state.stack
  hyps : after.state.hyps = before.state.hyps
  heap : before.state.heap <+: after.state.heap
  held : before.held <+: after.held

theorem Leads.refl (stage : Stage) : Leads tables mode stage [] [] stage :=
  ⟨rfl, rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩

theorem Leads.trans {before middle after : Stage} {first second : List ProofCmd} {pushed pushed' : List Elem}
    (leads : Leads tables mode before first pushed middle) (leads' : Leads tables mode middle second pushed' after) :
    Leads tables mode before (first ++ second) (pushed' ++ pushed) after :=
  ⟨by rw [run_append, leads.run]; exact leads'.run, by rw [leads'.stack, leads.stack, List.append_assoc],
    leads'.hyps.trans leads.hyps, leads.heap.trans leads'.heap, leads.held.trans leads'.held⟩

/-- An element is put on the stack. -/
def Stage.push (stage : Stage) (elem : Elem) : Stage := ⟨stage.state.push elem, stage.seen, stage.held⟩

theorem Shared.push (shared : Shared tables mode args dummies stage) (elem : Elem) :
    Shared tables mode args dummies (stage.push elem) := shared.continue rfl List.prefix_rfl rfl rfl

/-- What the store holds is taken from the heap. -/
theorem Shared.fetch (shared : Shared tables mode args dummies stage) {p : Nat} {e : Preterm}
    (held : stage.held[p]? = some e) :
    ∃ command, Leads tables mode stage [command] [.expr p] (stage.push (.expr p)) := by
  obtain ⟨i, found⟩ := shared.slot held
  exact ⟨.ref i, by simp [Formats.MMB.run, step, found, Stage.push], rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩

/-! ## One more expression in the store -/

/-- **A state stays shared when an expression that it does not hold is allocated** and put on the heap. The new entry may be
the variable for a dummy that has not been introduced. -/
theorem Shared.extend (shared : Shared tables mode args dummies stage) {allocation : Alloc} {e : Preterm}
    {more : List Nat} {state : State} (new : e ∉ stage.held)
    (reads : Reads (contextVariables args (stage.seen ++ more)) stage.held allocation.node e)
    (types : ∀ (v x : Nat) (type : ExprType), allocation = ⟨.var v, type⟩ →
      (contextVariables args (stage.seen ++ more))[v]? = some x →
      VariableType (scope args dummies) (boundVariables args (stage.seen ++ more)) x type)
    (applications : Applications tables mode (stage.state.store ++ [allocation]))
    (introduced : ∀ x ∈ more, Preterm.var x = e) (once : (contextVariables args (stage.seen ++ more)).Nodup)
    (store : state.store = stage.state.store ++ [allocation])
    (heap : state.heap = stage.state.heap ++ [.expr stage.state.store.length])
    (varCount : state.varCount = stage.state.varCount + more.length)
    (nextBound : state.nextBound = stage.state.nextBound + more.length) :
    Shared tables mode args dummies ⟨state, stage.seen ++ more, stage.held ++ [e]⟩ where
  reads := by
    rw [store]
    exact List.rel_append (shared.reads.imp fun _ _ old =>
      old.mono (contextVariables_mono (List.prefix_append _ _)) (List.prefix_append _ _))
        (.cons (reads.mono List.prefix_rfl (List.prefix_append _ _)) .nil)
  types := by
    intro p v x type found named
    simp only [store] at found
    rcases Nat.lt_trichotomy p stage.state.store.length with old | rfl | beyond
    · rw [List.getElem?_append_left old] at found
      obtain ⟨e', _, read⟩ := forall₂_getElem? shared.reads.flip found
      generalize same : Node.var v = node at read
      cases read with
      | @var v' x' named' =>
        cases same
        obtain rfl := Option.some.inj ((getElem?_of_prefix (contextVariables_mono (List.prefix_append _ _))
          named').symm.trans named)
        exact (shared.types p v _ type found named').mono (boundVariables_mono (List.prefix_append _ _))
      | app _ => cases same
    · exact types v x type (by simpa using found) named
    · rw [List.getElem?_eq_none (by simp; omega)] at found
      cases found
  applications := store ▸ applications
  distinct := List.nodup_append.mpr ⟨shared.distinct, List.nodup_singleton e,
    fun _ old _ added same => new (by rw [← List.mem_singleton.mp added, ← same]; exact old)⟩
  heap := by
    intro p inside
    rw [heap]
    rw [List.length_append, List.length_singleton] at inside
    rcases Nat.lt_succ_iff_lt_or_eq.mp inside with old | rfl
    · exact List.mem_append_left _ (shared.heap p old)
    · exact List.mem_append_right _ (by rw [shared.length]; exact List.mem_singleton_self _)
  allocated := by
    intro x member
    rw [contextVariables, ← List.append_assoc] at member
    rcases List.mem_append.mp member with old | added
    · exact List.mem_append_left _ (shared.allocated x old)
    · exact List.mem_append_right _ (by rw [introduced x added]; exact List.mem_singleton_self _)
  once := once
  varCount := by rw [varCount, shared.varCount]; simp [contextVariables, Nat.add_assoc]
  nextBound := by rw [nextBound, shared.nextBound]; simp [boundVariables, Nat.add_assoc]

/-! ## A dummy that has not been introduced -/

/-- A dummy of the context that has no position yet is introduced. -/
theorem introduce (shared : Shared tables mode args dummies stage) {x sort : Nat}
    (declared : (scope args dummies)[x]? = some (.bound sort)) (allowed : Allowed (sorts tables) sort)
    (new : Preterm.var x ∉ stage.held) :
    ∃ after, Leads tables mode stage [.dummy sort] [.expr stage.held.length] after ∧
      Shared tables mode args dummies after ∧ after.held = stage.held ++ [.var x] := by
  obtain ⟨info, known, strict, free⟩ := allowed
  have known : tables.sorts[sort]? = some info := known
  let type : ExprType := ⟨sort, true, {stage.state.nextBound}⟩
  let state : State := { stage.state with
    store := stage.state.store ++ [⟨.var stage.state.varCount, type⟩]
    stack := .expr stage.state.store.length :: stage.state.stack
    heap := stage.state.heap ++ [.expr stage.state.store.length]
    nextBound := stage.state.nextBound + 1
    varCount := stage.state.varCount + 1 }
  have names : contextVariables args (stage.seen ++ [x]) = contextVariables args stage.seen ++ [x] :=
    (List.append_assoc ..).symm
  have ranks : boundVariables args (stage.seen ++ [x]) = boundVariables args stage.seen ++ [x] :=
    (List.append_assoc ..).symm
  have last : ∀ {l : List Nat} {n : Nat}, n = l.length → (l ++ [x])[n]? = some x := by
    rintro l _ rfl
    simp
  have only : ∀ y, Preterm.HasVar (scope args dummies) y (.var x) ↔ y = x := by
    simp [Preterm.hasVar_var_iff, declared]
  have fresh : x ∉ contextVariables args stage.seen := fun member => new (shared.allocated x member)
  refine ⟨⟨state, stage.seen ++ [x], stage.held ++ [.var x]⟩, ⟨?_, ?_, rfl, List.prefix_append _ _, List.prefix_append _ _⟩,
    shared.extend (allocation := ⟨.var stage.state.varCount, type⟩) new ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl, rfl⟩
  · simp [Formats.MMB.run, step, known, strict, free, State.alloc, state, type]
  · simp [state, shared.length]
  · exact .var (by rw [names]; exact last shared.varCount)
  · intro v x' type' same named
    cases same
    rw [names, last shared.varCount] at named
    cases named
    refine ⟨⟨_, declared, rfl⟩, ⟨fun _ => ⟨sort, declared⟩, fun _ => rfl⟩, ?_⟩
    simp only [Ranked, only, ranks]
    exact ⟨fun r member => ⟨x, by rw [Finset.mem_singleton.mp member]; exact last shared.nextBound, rfl⟩,
      fun y same => ⟨_, Finset.mem_singleton_self _, by rw [same]; exact last shared.nextBound⟩⟩
  · exact shared.applications.append fun _ _ same => nomatch same
  · intro x' member
    rw [List.mem_singleton.mp member]
  · rw [names]
    exact List.nodup_append.mpr ⟨shared.once, List.nodup_singleton x,
      fun _ old _ added same => fresh (by rw [← List.mem_singleton.mp added, ← same]; exact old)⟩

/-! ## An application -/

/-- **The types of expressions that fit the binders of a declaration** are read from the store, and fit its descriptors. -/
theorem Shared.types_fit (shared : Shared tables mode args dummies stage) {positions : List Nat} {targets : List ExprType}
    {es : List Preterm} {ps : List Nat} (held : List.Forall₂ (fun p e => stage.held[p]? = some e) ps es)
    (fits : List.Forall₂ (Preterm.FitsBinder (terms tables) (scope args dummies)) es
      (targets.map (Statements.binder positions))) :
    ∃ types, List.Forall₂ (fun p type => typeAt stage.state.store p = some type) ps types ∧
      List.Forall₂ (fun source target => ExprType.fits source target = true) types targets := by
  induction held generalizing targets with
  | nil =>
    cases targets with
    | nil => exact ⟨[], .nil, .nil⟩
    | cons _ _ => cases fits
  | cons here _ ih =>
    cases targets with
    | nil => cases fits
    | cons target targets =>
      cases fits with
      | cons fit fits =>
        obtain ⟨node, type, found, _⟩ := shared.node here
        have read := congrArg (Option.map (·.type)) found
        obtain ⟨types, reads, fitted⟩ := ih fits
        exact ⟨type :: types, .cons read reads, .cons (shared.fits here read fit) fitted⟩

/-- What the machine compares is that the types fit one by one. -/
theorem all_fit {types targets : List ExprType}
    (fitted : List.Forall₂ (fun source target => ExprType.fits source target = true) types targets) :
    (types.zip targets).all (fun (source, target) => source.fits target) = true :=
  List.all_eq_true.mpr fun _ member => (List.forall₂_iff_zip.mp fitted).2 member

/-- **An application whose arguments lie on the stack is allocated**, if the state does not hold it yet. -/
theorem allocate (shared : Shared tables mode args dummies stage) {t : Nat} {entry : TermEntry}
    (known : tables.terms[t]? = some entry) {es : List Preterm} {ps : List Nat}
    (held : List.Forall₂ (fun p e => stage.held[p]? = some e) ps es)
    (fits : List.Forall₂ (Preterm.FitsBinder (terms tables) (scope args dummies)) es (termDeclaration entry).arguments)
    {rest : List Elem} (stack : stage.state.stack = (ps.map Elem.expr).reverse ++ rest)
    (new : Preterm.applyArgs (.term t) es ∉ stage.held) :
    ∃ after, run tables mode stage.state [.termSave t] = some after.state ∧
      after.state.stack = .expr stage.held.length :: rest ∧ after.state.hyps = stage.state.hyps ∧
      stage.state.heap <+: after.state.heap ∧ after.held = stage.held ++ [Preterm.applyArgs (.term t) es] ∧
      Shared tables mode args dummies after := by
  obtain ⟨types, read, fitted⟩ := shared.types_fit held fits
  let allocation : Alloc := ⟨.app t ps, ⟨entry.sort, false, appDeps mode entry.args entry.ret types⟩⟩
  let state : State := { stage.state with
    store := stage.state.store ++ [allocation]
    stack := .expr stage.state.store.length :: rest
    heap := stage.state.heap ++ [.expr stage.state.store.length] }
  have popped : stage.state.popExprs entry.args.length = some (ps, { stage.state with stack := rest }) := by
    rw [← fitted.length_eq, ← read.length_eq]
    exact popExprs_pushed ps rest stage.state stack
  have typed : ps.mapM (State.typeOf { stage.state with stack := rest }) = some types :=
    List.mapM_eq_some_iff_forall₂.mpr read
  refine ⟨⟨state, stage.seen ++ [], stage.held ++ [Preterm.applyArgs (.term t) es]⟩, ?_, ?_, rfl, List.prefix_append _ _, rfl,
    shared.extend (allocation := allocation) new ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl⟩
  · simp [Formats.MMB.run, step, stepTerm, known, popped, typed, all_fit fitted, State.alloc, State.push, state, allocation]
  · simp [state, shared.length]
  · exact .app held
  · intro _ _ _ same
    exact absurd (congrArg Alloc.node same) (fun same => nomatch same)
  · refine shared.applications.append fun t' ps' same => ?_
    cases same
    exact ⟨entry, types, known, rfl, read, fitted⟩
  · exact fun _ member => nomatch member
  · rw [List.append_nil]
    exact shared.once

/-! ## Every typed expression -/

/-- From every shared state a stream puts the expression on the stack. What it adds to the store is not larger than the
expression. -/
def Buildable (tables : Tables) (mode : Mode) (args : List ExprType) (dummies : List Nat) (e : Preterm) : Prop :=
  ∀ stage, Shared tables mode args dummies stage → ∃ commands p after,
    Leads tables mode stage commands [.expr p] after ∧ Shared tables mode args dummies after ∧
    after.held[p]? = some e ∧ ∀ new ∈ after.held, new ∈ stage.held ∨ sizeOf new ≤ sizeOf e

/-- Expressions that can be built are put on the stack one after the other. -/
theorem build_each {es : List Preterm} (each : ∀ e ∈ es, Buildable tables mode args dummies e) :
    ∀ stage, Shared tables mode args dummies stage → ∃ commands ps after,
      Leads tables mode stage commands (ps.map Elem.expr).reverse after ∧ Shared tables mode args dummies after ∧
      List.Forall₂ (fun p e => after.held[p]? = some e) ps es ∧
      ∀ new ∈ after.held, new ∈ stage.held ∨ ∃ e ∈ es, sizeOf new ≤ sizeOf e := by
  induction es with
  | nil => exact fun stage shared => ⟨[], [], stage, .refl stage, shared, .nil, fun _ member => .inl member⟩
  | cons e es ih =>
    intro stage shared
    obtain ⟨first, p, middle, leads, shared, held, small⟩ := each e List.mem_cons_self stage shared
    obtain ⟨others, ps, after, leads', shared, held', small'⟩ :=
      ih (fun e member => each e (List.mem_cons_of_mem _ member)) middle shared
    refine ⟨first ++ others, p :: ps, after, by simpa using leads.trans leads', shared,
      .cons (getElem?_of_prefix leads'.held held) held', fun new member => ?_⟩
    rcases small' new member with before | ⟨e', among, le⟩
    · exact (small new before).imp_right fun le => ⟨e, List.mem_cons_self, le⟩
    · exact .inr ⟨e', List.mem_cons_of_mem _ among, le⟩

/-- **Every typed expression can be built**, in the proof of a theorem and in the body of a definition, if the dummies of
the context have sorts that are neither strict nor free. -/
theorem buildable (allowed : ∀ sort ∈ dummies, Allowed (sorts tables) sort) (size : Nat) : ∀ {e : Preterm} {sort : Nat},
    sizeOf e = size → Preterm.HasType (terms tables) (scope args dummies) e [] sort →
    Buildable tables mode args dummies e := by
  induction size using Nat.strong_induction_on with
  | _ size ih =>
    intro e sort sized typed stage shared
    by_cases old : e ∈ stage.held
    · obtain ⟨p, held⟩ := List.getElem?_of_mem old
      obtain ⟨command, leads⟩ := shared.fetch held
      exact ⟨[command], p, _, leads, shared.push _, held, fun _ member => .inl member⟩
    rcases typed_cases typed with ⟨x, binder, rfl, declared, _⟩ | ⟨t, es, declaration, rfl, declared, _, fits⟩
    · have beyond : args.length ≤ x := by
        by_contra inside
        exact old (shared.allocated x (List.mem_append_left _ (List.mem_range.mpr (Nat.lt_of_not_le inside))))
      have known := declared
      rw [List.getElem?_append_right (by simpa [Statements.context] using beyond), List.getElem?_map] at known
      obtain ⟨sort', found, rfl⟩ := Option.map_eq_some_iff.mp known
      obtain ⟨after, leads, shared, held⟩ := introduce shared declared (allowed sort' (List.mem_of_getElem? found)) old
      refine ⟨_, _, after, leads, shared, by simp [held], fun new member => ?_⟩
      rw [held] at member
      exact (List.mem_append.mp member).imp_right fun same => by rw [List.mem_singleton.mp same]
    · obtain ⟨entry, known, rfl⟩ := Option.map_eq_some_iff.mp declared
      have each : ∀ e ∈ es, Buildable tables mode args dummies e := by
        intro e member
        obtain ⟨binder, _, fit⟩ := forall₂_mem_left fits e member
        exact ih (sizeOf e) (sized ▸ sizeOf_argument_lt member _) rfl fit.hasType
      obtain ⟨commands, ps, middle, leads, shared', held, small⟩ := build_each each stage shared
      have new : Preterm.applyArgs (.term t) es ∉ middle.held := by
        intro member
        rcases small _ member with before | ⟨e, among, le⟩
        · exact old before
        · exact absurd (sizeOf_argument_lt among (.term t)) (Nat.not_lt.mpr le)
      obtain ⟨after, ran, stack, hyps, heap, grown, shared''⟩ := allocate shared' known held fits leads.stack new
      refine ⟨commands ++ [.termSave t], middle.held.length, after,
        ⟨by rw [run_append, leads.run]; exact ran, stack, hyps.trans leads.hyps, leads.heap.trans heap,
          leads.held.trans (grown ▸ List.prefix_append _ _)⟩, shared'', by simp [grown], fun new member => ?_⟩
      rw [grown] at member
      rcases List.mem_append.mp member with before | same
      · exact (small new before).imp_right fun ⟨e, among, le⟩ =>
          Nat.le_trans le (Nat.le_of_lt (sizeOf_argument_lt among _))
      · exact .inr (by rw [List.mem_singleton.mp same])

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
