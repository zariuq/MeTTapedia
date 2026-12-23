module

public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.FileSoundness
public import Mettapedia.Languages.MM0.Kernel.ConversionSteps

/-!
# States of the proof machine in which every expression has one position

MM0's proof machine compares expressions by their position in the store. A state is *shared* here when no two positions of
its store hold the same expression and every position is on the heap. In such a state equality of positions is equality of
expressions, and every expression that the store holds can be put on the stack again.

* `Stage` is a state of the machine together with what it stands for: the expression at each position (`held`), and the
  dummies of the context that have been introduced, in the order of their introduction (`seen`). A dummy variable is
  allocated where it is used first, so this order need not be that of the context.
* `Shared` says that the state and these data belong together.
* `Shared.typed`: the type that the machine has stored for an expression is the kernel's; `Shared.fits`: so an expression
  that fits a binder has a type that fits the binder's descriptor.
* `Shared.ranked`: in the proof of a theorem, the ranks among the dependencies of an expression are those of the variables
  that occur in it.
* `loaded_shared`: the arguments of a statement, once loaded, are a shared state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (boundPositions)
open MeTTa.StreamReading (Applications typeAt terms termDeclaration Typed)
open MeTTa.DeclarationSoundness (Allowed)

/-! ## Applications of terms -/

/-- An application determines its term and its arguments. -/
theorem application_inj {t t' : Nat} {es : List Preterm} : ∀ {es' : List Preterm},
    Preterm.applyArgs (.term t) es = Preterm.applyArgs (.term t') es' → t = t' ∧ es = es' := by
  induction es using List.reverseRecOn with
  | nil =>
    intro es' same
    rcases List.eq_nil_or_concat es' with rfl | ⟨l, a, rfl⟩
    · exact ⟨Preterm.term.inj same, rfl⟩
    · rw [List.concat_eq_append, Preterm.applyArgs_append] at same
      cases same
  | append_singleton es e ih =>
    intro es' same
    rcases List.eq_nil_or_concat es' with rfl | ⟨l, a, rfl⟩
    · rw [Preterm.applyArgs_append] at same
      cases same
    · rw [List.concat_eq_append, Preterm.applyArgs_append, Preterm.applyArgs_append] at same
      obtain ⟨first, rfl⟩ := Preterm.app.inj same
      obtain ⟨rfl, rfl⟩ := ih first
      exact ⟨rfl, (List.concat_eq_append ..).symm⟩

/-- A variable is not an application. -/
theorem variable_ne_application {x t : Nat} {es : List Preterm} :
    Preterm.var x ≠ Preterm.applyArgs (.term t) es := by
  rcases List.eq_nil_or_concat es with rfl | ⟨l, a, rfl⟩
  · exact fun same => by cases same
  · rw [List.concat_eq_append, Preterm.applyArgs_append]
    exact fun same => by cases same

theorem sizeOf_head_le (f : Preterm) (es : List Preterm) : sizeOf f ≤ sizeOf (Preterm.applyArgs f es) := by
  induction es generalizing f with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    refine Nat.le_trans ?_ (ih (.app f e))
    simp only [Preterm.app.sizeOf_spec]
    omega

/-- An argument is smaller than the application. -/
theorem sizeOf_argument_lt {e : Preterm} {es : List Preterm} (member : e ∈ es) (f : Preterm) :
    sizeOf e < sizeOf (Preterm.applyArgs f es) := by
  induction es generalizing f with
  | nil => cases member
  | cons a es ih =>
    rcases List.mem_cons.mp member with rfl | later
    · refine Nat.lt_of_lt_of_le ?_ (sizeOf_head_le (.app f e) es)
      simp only [Preterm.app.sizeOf_spec]
      omega
    · exact ih later _

/-- A saturated typed expression is a variable of the context or an application of a declared term to fitting arguments. -/
theorem typed_cases {signature : TermSignature} {context : Context} {e : Preterm} {sort : Nat}
    (typed : Preterm.HasType signature context e [] sort) :
    (∃ x binder, e = .var x ∧ context[x]? = some binder ∧ binder.sort = sort) ∨
      ∃ t es declaration, e = Preterm.applyArgs (.term t) es ∧ signature t = some declaration ∧
        declaration.resultSort = sort ∧
        List.Forall₂ (Preterm.FitsBinder signature context) es declaration.arguments := by
  have shape : ∀ {e : Preterm} {remaining : Context} {sort : Nat},
      Preterm.HasType signature context e remaining sort →
      (∃ x binder, e = .var x ∧ context[x]? = some binder ∧ binder.sort = sort ∧ remaining = []) ∨
        ∃ t es declaration consumed, e = Preterm.applyArgs (.term t) es ∧ signature t = some declaration ∧
          declaration.resultSort = sort ∧ declaration.arguments = consumed ++ remaining ∧
          List.Forall₂ (Preterm.FitsBinder signature context) es consumed := by
    intro e remaining sort typed
    induction typed with
    | var known => exact .inl ⟨_, _, rfl, known, rfl, rfl⟩
    | term known => exact .inr ⟨_, [], _, [], rfl, known, rfl, rfl, .nil⟩
    | bound _ known ih =>
      rcases ih with ⟨_, _, _, _, _, impossible⟩ | ⟨t, es, declaration, consumed, rfl, found, same, split, fits⟩
      · cases impossible
      · refine .inr ⟨t, es ++ [.var _], declaration, consumed ++ [_], ?_, found, same, ?_,
          List.rel_append fits (.cons (.bound known) .nil)⟩
        · rw [Preterm.applyArgs_append]; rfl
        · rw [split, List.append_assoc]; rfl
    | @regular _ e' sort' _ dependencies _ _ argument ih _ =>
      rcases ih with ⟨_, _, _, _, _, impossible⟩ | ⟨t, es, declaration, consumed, rfl, found, same, split, fits⟩
      · cases impossible
      · refine .inr ⟨t, es ++ [e'], declaration, consumed ++ [.regular sort' dependencies], ?_, found, same, ?_,
          List.rel_append fits (.cons (.regular argument) .nil)⟩
        · rw [Preterm.applyArgs_append]; rfl
        · rw [split, List.append_assoc]; rfl
  rcases shape typed with ⟨x, binder, same, known, sorted, _⟩ | ⟨t, es, declaration, consumed, same, found, sorted, split, fits⟩
  · exact .inl ⟨x, binder, same, known, sorted⟩
  · exact .inr ⟨t, es, declaration, same, found, sorted, by rwa [split, List.append_nil]⟩

/-! ## Lists in step -/

section Lists

variable {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop}

theorem forall₂_join {as : List α} {bs : List β} (first : List.Forall₂ R as bs) :
    ∀ {cs : List γ}, List.Forall₂ S as cs → List.Forall₂ (fun b c => ∃ a ∈ as, R a b ∧ S a c) bs cs := by
  induction first with
  | nil => intro cs second; cases second; exact .nil
  | cons here _ ih =>
    intro cs second
    cases second with
    | cons there second =>
      exact .cons ⟨_, List.mem_cons_self, here, there⟩ ((ih second).imp fun _ _ ⟨a, member, both⟩ =>
        ⟨a, List.mem_cons_of_mem _ member, both⟩)

theorem forall₂_mem_left {as : List α} {bs : List β} (related : List.Forall₂ R as bs) :
    ∀ a ∈ as, ∃ b ∈ bs, R a b := by
  induction related with
  | nil => exact fun _ member => nomatch member
  | cons here _ ih =>
    intro a member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, List.mem_cons_self, here⟩
    · exact (ih a later).imp fun _ found => ⟨List.mem_cons_of_mem _ found.1, found.2⟩

theorem forall₂_mem_right {as : List α} {bs : List β} (related : List.Forall₂ R as bs) :
    ∀ b ∈ bs, ∃ a ∈ as, R a b := forall₂_mem_left related.flip

theorem forall₂_getElem? {as : List α} {bs : List β} (related : List.Forall₂ R as bs) {i : Nat} {b : β}
    (found : bs[i]? = some b) : ∃ a, as[i]? = some a ∧ R a b := by
  induction related generalizing i with
  | nil => cases found
  | cons here _ ih =>
    cases i with
    | zero => exact ⟨_, rfl, by cases found; exact here⟩
    | succ i => exact ih found

theorem getElem?_of_prefix {l more : List α} (grown : l <+: more) {i : Nat} {a : α} (found : l[i]? = some a) :
    more[i]? = some a := by
  obtain ⟨t, rfl⟩ := grown
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1, found]

end Lists

/-! ## What a state stands for -/

/-- The context of a proof: the arguments of the statement, followed by dummies of the given sorts. -/
abbrev scope (args : List ExprType) (dummies : List Nat) : Context :=
  Statements.context args ++ dummies.map Binder.bound

/-- The variable of the context for which each variable of the machine stands: the arguments, then the dummies that have
been introduced. -/
def contextVariables (args : List ExprType) (seen : List Nat) : List Nat := List.range args.length ++ seen

/-- The bound variables among them, in the order of their ranks. -/
def boundVariables (args : List ExprType) (seen : List Nat) : List Nat := boundPositions args ++ seen

/-- The ranks in `deps` are those of the variables with a property. -/
def Ranked (ranks : List Nat) (deps : Finset Nat) (property : Nat → Prop) : Prop :=
  (∀ r ∈ deps, ∃ x, ranks[r]? = some x ∧ property x) ∧ ∀ x, property x → ∃ r ∈ deps, ranks[r]? = some x

/-- The expression that a node stands for, when `held` lists the expressions of the positions. -/
inductive Reads (names : List Nat) (held : List Preterm) : Node → Preterm → Prop where
  | var {v x : Nat} : names[v]? = some x → Reads names held (.var v) (.var x)
  | app {t : Nat} {args : List Nat} {es : List Preterm} :
      List.Forall₂ (fun arg e => held[arg]? = some e) args es →
      Reads names held (.app t args) (Preterm.applyArgs (.term t) es)

/-- The type with which the machine allocates a variable of the context: its sort, whether it is bound, and the ranks of
the bound variables on which it depends. -/
structure VariableType (context : Context) (ranks : List Nat) (x : Nat) (type : ExprType) : Prop where
  known : ∃ binder, context[x]? = some binder ∧ binder.sort = type.sort
  bound : type.bound = true ↔ ∃ sort, context[x]? = some (.bound sort)
  deps : Ranked ranks type.deps fun y => Preterm.HasVar context y (.var x)

/-- A state of the machine with the expression at each position of its store, and the dummies of the context that have been
introduced. -/
structure Stage where
  state : State
  seen : List Nat
  held : List Preterm

/-- **A shared state**: every position holds an expression, no two positions hold the same one, and each is on the heap. -/
structure Shared (tables : Tables) (mode : Mode) (args : List ExprType) (dummies : List Nat) (stage : Stage) : Prop where
  reads : List.Forall₂ (fun allocation e => Reads (contextVariables args stage.seen) stage.held allocation.node e)
    stage.state.store stage.held
  types : ∀ (p v x : Nat) (type : ExprType), stage.state.store[p]? = some ⟨.var v, type⟩ →
    (contextVariables args stage.seen)[v]? = some x →
    VariableType (scope args dummies) (boundVariables args stage.seen) x type
  applications : Applications tables mode stage.state.store
  distinct : stage.held.Nodup
  heap : ∀ p < stage.held.length, Elem.expr p ∈ stage.state.heap
  allocated : ∀ x ∈ contextVariables args stage.seen, Preterm.var x ∈ stage.held
  once : (contextVariables args stage.seen).Nodup
  varCount : stage.state.varCount = (contextVariables args stage.seen).length
  nextBound : stage.state.nextBound = (boundVariables args stage.seen).length

variable {tables : Tables} {mode : Mode} {args : List ExprType} {dummies : List Nat} {stage : Stage}

/-! ## Lists of variables that grow -/

theorem Ranked.mono {ranks more : List Nat} {deps : Finset Nat} {property : Nat → Prop}
    (ranked : Ranked ranks deps property) (grown : ranks <+: more) : Ranked more deps property :=
  ⟨fun r member => (ranked.1 r member).imp fun _ found => ⟨getElem?_of_prefix grown found.1, found.2⟩,
    fun x holds => (ranked.2 x holds).imp fun _ found => ⟨found.1, getElem?_of_prefix grown found.2⟩⟩

theorem VariableType.mono {context : Context} {ranks more : List Nat} {x : Nat} {type : ExprType}
    (described : VariableType context ranks x type) (grown : ranks <+: more) : VariableType context more x type :=
  ⟨described.known, described.bound, described.deps.mono grown⟩

theorem Reads.mono {names names' : List Nat} {held held' : List Preterm} {node : Node} {e : Preterm}
    (reads : Reads names held node e) (more : names <+: names') (further : held <+: held') :
    Reads names' held' node e := by
  cases reads with
  | var found => exact .var (getElem?_of_prefix more found)
  | app children => exact .app (children.imp fun _ _ found => getElem?_of_prefix further found)

theorem contextVariables_mono {seen more : List Nat} (grown : seen <+: more) :
    contextVariables args seen <+: contextVariables args more := (List.prefix_append_right_inj _).mpr grown

theorem boundVariables_mono {seen more : List Nat} (grown : seen <+: more) :
    boundVariables args seen <+: boundVariables args more := (List.prefix_append_right_inj _).mpr grown

theorem boundPositions_lt (args : List ExprType) : ∀ x ∈ boundPositions args, x < args.length := by
  intro x member
  obtain ⟨r, found⟩ := List.getElem?_of_mem member
  obtain ⟨_, read, _⟩ := MeTTa.DeclarationSoundness.argument_of_boundPositions found
  exact (List.getElem?_eq_some_iff.mp read).1

/-! ## Reading a shared state -/

theorem Shared.length (shared : Shared tables mode args dummies stage) :
    stage.state.store.length = stage.held.length := shared.reads.length_eq

/-- The node at a position stands for the expression that the position holds. -/
theorem Shared.node (shared : Shared tables mode args dummies stage) {p : Nat} {e : Preterm}
    (held : stage.held[p]? = some e) : ∃ node type, stage.state.store[p]? = some ⟨node, type⟩ ∧
      Reads (contextVariables args stage.seen) stage.held node e := by
  obtain ⟨⟨node, type⟩, found, reads⟩ := forall₂_getElem? shared.reads held
  exact ⟨node, type, found, reads⟩

/-- An application is allocated as an application of the same term to the positions of its arguments. -/
theorem Shared.application (shared : Shared tables mode args dummies stage) {p t : Nat} {es : List Preterm}
    (held : stage.held[p]? = some (Preterm.applyArgs (.term t) es)) :
    ∃ children type, stage.state.store[p]? = some ⟨.app t children, type⟩ ∧
      List.Forall₂ (fun child e => stage.held[child]? = some e) children es := by
  obtain ⟨node, type, found, reads⟩ := shared.node held
  generalize same : Preterm.applyArgs (.term t) es = e at reads
  cases reads with
  | var _ => exact absurd same.symm variable_ne_application
  | app children =>
    obtain ⟨rfl, rfl⟩ := application_inj same
    exact ⟨_, type, found, children⟩

/-- A variable is allocated as a variable. -/
theorem Shared.variable (shared : Shared tables mode args dummies stage) {p x : Nat}
    (held : stage.held[p]? = some (.var x)) : ∃ v type, stage.state.store[p]? = some ⟨.var v, type⟩ ∧
      VariableType (scope args dummies) (boundVariables args stage.seen) x type := by
  obtain ⟨node, type, found, reads⟩ := shared.node held
  generalize same : Preterm.var x = e at reads
  cases reads with
  | var named => cases same; exact ⟨_, type, found, shared.types p _ x type found named⟩
  | app _ => exact absurd same variable_ne_application

/-- Equal expressions have one position. -/
theorem Shared.same (shared : Shared tables mode args dummies stage) {p q : Nat} {e : Preterm}
    (first : stage.held[p]? = some e) (second : stage.held[q]? = some e) : p = q :=
  (shared.distinct.getElem?_inj (List.getElem?_eq_some_iff.mp first).1).mp (first.trans second.symm)

theorem Shared.same_each (shared : Shared tables mode args dummies stage) {ps qs : List Nat} {es : List Preterm}
    (first : List.Forall₂ (fun p e => stage.held[p]? = some e) ps es)
    (second : List.Forall₂ (fun p e => stage.held[p]? = some e) qs es) : ps = qs := by
  induction first generalizing qs with
  | nil => cases second; rfl
  | cons here _ ih =>
    cases second with
    | cons there second => rw [shared.same here there, ih second]

/-- What the store holds is on the heap. -/
theorem Shared.slot (shared : Shared tables mode args dummies stage) {p : Nat} {e : Preterm}
    (held : stage.held[p]? = some e) : ∃ i : Nat, stage.state.heap[i]? = some (Elem.expr p) :=
  List.getElem?_of_mem (shared.heap p (List.getElem?_eq_some_iff.mp held).1)

/-- The stack, the hypotheses and further entries of the heap do not matter. -/
theorem Shared.continue (shared : Shared tables mode args dummies stage) {state : State}
    (store : state.store = stage.state.store) (heap : stage.state.heap <+: state.heap)
    (varCount : state.varCount = stage.state.varCount) (nextBound : state.nextBound = stage.state.nextBound) :
    Shared tables mode args dummies ⟨state, stage.seen, stage.held⟩ where
  reads := store ▸ shared.reads
  types := store ▸ shared.types
  applications := store ▸ shared.applications
  distinct := shared.distinct
  heap p inside := heap.subset (shared.heap p inside)
  allocated := shared.allocated
  once := shared.once
  varCount := varCount.trans shared.varCount
  nextBound := nextBound.trans shared.nextBound

/-! ## Types -/

/-- **The type that is stored for an expression is the kernel's**: it has this sort, and it is a bound variable exactly if
the type says so. -/
theorem Shared.typed (shared : Shared tables mode args dummies stage) (p : Nat) : ∀ {e : Preterm} {type : ExprType},
    stage.held[p]? = some e → typeAt stage.state.store p = some type →
    Typed (terms tables) (scope args dummies) e type ∧
      ∀ x sort, e = .var x → (scope args dummies)[x]? = some (.bound sort) → type.bound = true := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro e type held read
    obtain ⟨node, stored, found, reads⟩ := shared.node held
    obtain rfl : stored = type := by simpa [typeAt, found] using read
    cases reads with
    | @var v x named =>
      have described := shared.types p v x stored found named
      obtain ⟨binder, known, sorted⟩ := described.known
      refine ⟨⟨sorted ▸ .var known, fun bound => ⟨x, rfl, ?_⟩⟩, fun x' sort same declared => ?_⟩
      · obtain ⟨sort, declared⟩ := described.bound.mp bound
        obtain rfl := Option.some.inj (known.symm.trans declared)
        rw [declared, ← sorted]
        rfl
      · cases same
        exact described.bound.mpr ⟨sort, declared⟩
    | @app t children es each =>
      obtain ⟨entry, types, known, rfl, earlier, fitted⟩ := shared.applications p t children stored found
      have declared : terms tables t = some (termDeclaration entry) := by simp [terms, known]
      have typed : List.Forall₂ (Typed (terms tables) (scope args dummies)) es types :=
        (forall₂_join each earlier).imp fun _ _ ⟨child, _, here, before, there⟩ => (ih child before here there).1
      exact ⟨⟨application_typed declared (Typed.arguments _ typed fitted), fun bound => nomatch bound⟩,
        fun _ _ same => absurd same.symm variable_ne_application⟩

/-- **An expression that fits a binder has a type that fits its descriptor.** -/
theorem Shared.fits (shared : Shared tables mode args dummies stage) {p : Nat} {e : Preterm} {type target : ExprType}
    {positions : List Nat} (held : stage.held[p]? = some e) (read : typeAt stage.state.store p = some type)
    (fits : Preterm.FitsBinder (terms tables) (scope args dummies) e (Statements.binder positions target)) :
    type.fits target = true := by
  obtain ⟨⟨typed, _⟩, bound⟩ := shared.typed p held read
  unfold Statements.binder at fits
  simp only [ExprType.fits, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
  split at fits
  · cases fits with
    | bound known => exact ⟨(typed.deterministic (.var known)).2, .inr (bound _ _ rfl known)⟩
  · next regular =>
    cases fits with
    | regular other => exact ⟨(typed.deterministic other).2, .inl (by simpa using regular)⟩

/-- **The dependencies stored in the proof of a theorem** are the ranks of the variables that occur in the expression. -/
theorem Shared.ranked (shared : Shared tables .assertion args dummies stage) (p : Nat) :
    ∀ {e : Preterm} {type : ExprType}, stage.held[p]? = some e → typeAt stage.state.store p = some type →
    Ranked (boundVariables args stage.seen) type.deps fun y => Preterm.HasVar (scope args dummies) y e := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro e type held read
    obtain ⟨node, stored, found, reads⟩ := shared.node held
    obtain rfl : stored = type := by simpa [typeAt, found] using read
    cases reads with
    | @var v x named => exact (shared.types p v x stored found named).deps
    | @app t children es each =>
      obtain ⟨entry, types, known, rfl, earlier, fitted⟩ := shared.applications p t children stored found
      have ranked : List.Forall₂ (fun e (type : ExprType) => Ranked (boundVariables args stage.seen) type.deps
          fun y => Preterm.HasVar (scope args dummies) y e) es types :=
        (forall₂_join each earlier).imp fun _ _ ⟨child, _, here, before, there⟩ => ih child before here there
      constructor
      · intro r member
        obtain ⟨source, inside, dependency⟩ := (mem_appDeps_assertion entry.args entry.ret types r).mp member
        obtain ⟨e, among, described⟩ := forall₂_mem_right ranked source inside
        obtain ⟨x, named, occurs⟩ := described.1 r dependency
        exact ⟨x, named, (Preterm.hasVar_applyArgs_iff _ _ _ _).mpr (.inr ⟨e, among, occurs⟩)⟩
      · intro x occurs
        obtain ⟨e, among, occurs⟩ :=
          ((Preterm.hasVar_applyArgs_iff _ _ _ _).mp occurs).resolve_left (Preterm.hasVar_term_iff _ _ _)
        obtain ⟨source, inside, described⟩ := forall₂_mem_left ranked e among
        obtain ⟨r, dependency, named⟩ := described.2 x occurs
        exact ⟨r, (mem_appDeps_assertion entry.args entry.ret types r).mpr ⟨source, inside, dependency⟩, named⟩

/-! ## The arguments of a statement -/

theorem binder_sort (positions : List Nat) (type : ExprType) : (Statements.binder positions type).sort = type.sort := by
  unfold Statements.binder
  split <;> rfl

/-- The type of a loaded argument. -/
theorem argument_type {known : List SortInfo} {loaded : State} (initialized : loadArgs known args = some loaded)
    {x : Nat} {type : ExprType} (read : args[x]? = some type) :
    VariableType (scope args dummies) (boundVariables args []) x type := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  have declared : (scope args dummies)[x]? = some (Statements.binder (boundPositions args) type) := by
    rw [List.getElem?_append_left (by simpa [Statements.context] using inside),
      MeTTa.DeclarationSoundness.context_getElem? read]
  refine ⟨⟨_, declared, binder_sort _ _⟩, ?_, ?_⟩
  · rw [declared]
    unfold Statements.binder
    split
    · next bound => simp [bound]
    · next regular => simp [regular]
  · cases bound : type.bound with
    | true =>
      have here : (scope args dummies)[x]? = some (.bound type.sort) := by
        simpa [Statements.binder, bound] using declared
      obtain ⟨r, deps, named⟩ := MeTTa.DeclarationSoundness.rank_of_argument initialized read bound
      have only : ∀ y, Preterm.HasVar (scope args dummies) y (.var x) ↔ y = x := by
        simp [Preterm.hasVar_var_iff, here]
      simp only [Ranked, deps, only, boundVariables, List.append_nil]
      exact ⟨fun r' member => ⟨x, by rw [Finset.mem_singleton.mp member, named], rfl⟩,
        fun y same => ⟨r, Finset.mem_singleton_self r, by rw [same, named]⟩⟩
    | false =>
      have here : (scope args dummies)[x]? = some (.regular type.sort
          (type.deps.image fun rank => (boundPositions args).getD rank rank)) := by
        simpa [Statements.binder, bound] using declared
      have checked := MeTTa.MMBInitializationSoundness.loadArgs_descriptor_checked known args loaded initialized x type read
      rw [ite_eq_right (by simp [bound])] at checked
      obtain ⟨suffix, whole⟩ := MeTTa.MMBDependencySoundness.boundPositions_take_prefix args x
      have named : ∀ r ∈ type.deps, (boundPositions args)[r]? = some ((boundPositions args).getD r r) := by
        intro r member
        have early := Finset.mem_range.mp (checked member)
        have late : r < (boundPositions args).length := by
          rw [whole, List.length_append]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem late, Option.getD_some]
      have only : ∀ y, Preterm.HasVar (scope args dummies) y (.var x) ↔
          ∃ r ∈ type.deps, (boundPositions args).getD r r = y := by
        simp [Preterm.hasVar_var_iff, here]
      simp only [Ranked, only, boundVariables, List.append_nil]
      exact ⟨fun r member => ⟨_, named r member, r, member, rfl⟩,
        fun y ⟨r, member, same⟩ => ⟨r, member, by rw [named r member, same]⟩⟩

/-- **The arguments of a statement, once loaded, are a shared state.** -/
theorem loaded_shared {known : List SortInfo} {loaded : State} (initialized : loadArgs known args = some loaded) :
    Shared tables mode args dummies ⟨loaded, [], (List.range args.length).map .var⟩ := by
  obtain ⟨store, heap, _, _, varCount, nextBound⟩ :=
    MeTTa.MMBExecution.loadArgs_variable_shape known args loaded initialized
  have names : contextVariables args [] = List.range args.length := List.append_nil _
  refine ⟨?_, ?_, (MeTTa.DeclarationSoundness.built_loaded (tables := tables) (mode := mode) initialized).applications,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [names]
    refine List.forall₂_iff_get.mpr ⟨by simp [store], fun p first second => ?_⟩
    have inside : p < args.length := by simpa using second
    simp only [store, List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
    exact .var (by simp [inside])
  · intro p v x type found named
    simp only [names] at named ⊢
    obtain ⟨type', read, same⟩ :=
      MeTTa.MMBInitializationSoundness.loadArgs_allocation known args loaded initialized p _ found
    cases same
    have inside := (List.getElem?_eq_some_iff.mp read).1
    obtain rfl : p = x := by simpa [inside] using named
    exact argument_type initialized read
  · exact List.nodup_range.map fun _ _ same => Preterm.var.inj same
  · intro p inside
    rw [heap]
    exact List.mem_map.mpr ⟨p, by simpa using inside, rfl⟩
  · intro x member
    rw [names] at member
    exact List.mem_map.mpr ⟨x, member, rfl⟩
  · rw [names]
    exact List.nodup_range
  · rw [names, varCount, List.length_range]
  · rw [nextBound, boundVariables, List.append_nil]

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
