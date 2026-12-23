module

public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.StreamReading
public import Mettapedia.Languages.MM0.Kernel.ContextExtension
public import Mettapedia.Languages.MM0.Kernel.DeclarationAdmission

/-!
# Declarations that the MMB proof machine accepts are admissible

The proof machine checks an entry of a file's tables by running the entry's proof stream and then
its unification stream. This file proves that an accepted entry describes a declaration that MM0's
kernel admits:

* `context_wellFormed`: the arguments that the machine loads form a well-formed context;
* `definition_admissible`: the body of an accepted definition has the declared sort in the arguments
  followed by the dummies, the dummies have sorts that are neither strict nor free, and every free
  variable of the body is among those on which the result is declared to depend;
* `assertion_admissible`: the hypotheses and the conclusion of an accepted axiom or theorem are well
  typed, of provable sorts.

The machine does its work on addresses, ranks and dependency sets, and the kernel's conditions are
about expressions and positions in a context. `Built` is what a run guarantees about its store, and
`describes` translates: the arguments and the dummies of a matched stream are a context for its
variables, in which no two variables have the same rank.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.MeTTa.DeclarationSoundness

open Formats.MMB Kernel StreamReading
open Statements (boundPositions arityOf)
open MMBInitializationSoundness (loadArgs_descriptor_checked boundPositions_split_at_bound)
open Kernel.Contextual (forall₂_lookup_left)

/-- The sorts that the tables declare. -/
def sorts (tables : Tables) : SortSignature := fun s => tables.sorts[s]?

/-! ## Ranks -/

/-- A position in the list of bound arguments is one of a bound argument. -/
theorem argument_of_boundPositions {args : List ExprType} {r x : Nat}
    (found : (boundPositions args)[r]? = some x) :
    ∃ type, args[x]? = some type ∧ type.bound = true := by
  obtain ⟨⟨type, _⟩, member, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? found)
  obtain ⟨inside, bound⟩ := List.mem_filter.mp member
  exact ⟨type, List.mem_zipIdx_iff_getElem?.mp inside, bound⟩

theorem boundPositions_nodup (args : List ExprType) : (boundPositions args).Nodup :=
  MMBInitializationSoundness.rankPositions_context args ▸
    MMBDependencySoundness.rankPositions_nodup _

variable {known : List SortInfo} {args : List ExprType} {loaded : Formats.MMB.State}

/-- A bound argument is named by its rank, on which alone it depends. -/
theorem rank_of_argument (initialized : loadArgs known args = some loaded) {x : Nat}
    {type : ExprType} (read : args[x]? = some type) (bound : type.bound = true) :
    ∃ r, type.deps = {r} ∧ (boundPositions args)[r]? = some x := by
  have checked := loadArgs_descriptor_checked known args loaded initialized x type read
  rw [ite_eq_left bound] at checked
  obtain ⟨suffix, whole⟩ := boundPositions_split_at_bound args x type read bound
  exact ⟨_, checked, by rw [whole]; simp⟩

/-- A rank names a bound argument, which depends on that rank alone. -/
theorem argument_of_rank (initialized : loadArgs known args = some loaded) {r x : Nat}
    (found : (boundPositions args)[r]? = some x) :
    ∃ type, args[x]? = some type ∧ type.bound = true ∧ type.deps = {r} := by
  obtain ⟨type, read, bound⟩ := argument_of_boundPositions found
  obtain ⟨r', deps, found'⟩ := rank_of_argument initialized read bound
  obtain rfl : r = r' := ((boundPositions_nodup args).getElem?_inj
    (List.getElem?_eq_some_iff.mp found).1).mp (found.trans found'.symm)
  exact ⟨type, read, bound, deps⟩

/-! ## The context of a declaration -/

theorem foldlM_mem {σ α : Type} {f : σ → α → Option σ} : ∀ {l : List α} {first last : σ},
    l.foldlM f first = some last → ∀ a ∈ l, ∃ s s', f s a = some s'
  | [], _, _, _, _, member => nomatch member
  | b :: l, first, _, folded, a, member => by
    obtain ⟨next, stepped, folded⟩ := Option.bind_eq_some_iff.mp folded
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨first, next, stepped⟩
    · exact foldlM_mem folded a later

/-- The sort of an argument is declared, and it is not strict if the argument is bound. -/
theorem sort_of_argument (initialized : loadArgs known args = some loaded) {x : Nat}
    {type : ExprType} (read : args[x]? = some type) :
    ∃ info, known[type.sort]? = some info ∧ (type.bound = true → info.strict = false) := by
  obtain ⟨state, _, stepped⟩ :=
    foldlM_mem initialized (type, x) (List.mem_zipIdx_iff_getElem?.mpr read)
  obtain ⟨info, declared, stepped⟩ := Option.bind_eq_some_iff.mp stepped
  refine ⟨info, declared, fun bound => ?_⟩
  simp only [bound, ite_true] at stepped
  split at stepped
  · next passed => exact passed.1
  · cases stepped

theorem extension_of_lookups {signature : SortSignature} : ∀ {remaining initial : Context},
    (∀ x binder, remaining[x]? = some binder →
      Context.AdmitsBinder signature (initial ++ remaining.take x) binder) →
    Context.Extension signature initial remaining
  | [], initial, _ => .nil initial
  | binder :: remaining, initial, admitted => by
    refine .cons (by simpa using admitted 0 binder rfl)
      (extension_of_lookups fun x other found => ?_)
    simpa [List.append_assoc] using admitted (x + 1) other (by simpa using found)

theorem context_getElem? {x : Nat} {type : ExprType} (read : args[x]? = some type) :
    (Statements.context args)[x]? = some (Statements.binder (boundPositions args) type) := by
  simp [Statements.context, read]

theorem context_bound {x : Nat} {type : ExprType} (read : args[x]? = some type)
    (bound : type.bound = true) : (Statements.context args)[x]? = some (.bound type.sort) := by
  simp [context_getElem? read, Statements.binder, bound]

/-- **The arguments that the machine loads form a well-formed context.** -/
theorem context_wellFormed (initialized : loadArgs known args = some loaded) :
    Context.WellFormed (fun s => known[s]?) (Statements.context args) := by
  refine extension_of_lookups fun x binder found => ?_
  obtain ⟨type, read, rfl⟩ : ∃ type, args[x]? = some type ∧
      Statements.binder (boundPositions args) type = binder := by
    simpa [Statements.context] using found
  obtain ⟨info, declared, notStrict⟩ := sort_of_argument initialized read
  have checked := loadArgs_descriptor_checked known args loaded initialized x type read
  unfold Statements.binder
  split
  · next bound => exact .bound declared (notStrict bound)
  · next regular =>
    rw [ite_eq_right regular] at checked
    refine .regular declared fun index member => ?_
    obtain ⟨r, dependency, rfl⟩ := Finset.mem_image.mp member
    have inside := Finset.mem_range.mp (checked dependency)
    obtain ⟨suffix, whole⟩ := MMBDependencySoundness.boundPositions_take_prefix args x
    have early := List.getElem?_eq_getElem inside
    have named : (boundPositions args)[r]? = some (boundPositions (args.take x))[r] := by
      rw [whole, List.getElem?_append_left inside, early]
    obtain ⟨_, below, _⟩ := argument_of_boundPositions early
    have before : (boundPositions (args.take x))[r] < x := by
      have := (List.getElem?_eq_some_iff.mp below).1
      simp at this
      omega
    obtain ⟨other, there, bound⟩ := argument_of_boundPositions named
    refine ⟨other.sort, ?_⟩
    rw [List.getD_eq_getElem?_getD, named, Option.getD_some, List.nil_append, List.getElem?_take,
      ite_eq_left before]
    exact context_bound there bound

/-! ## The store of a run -/

variable {tables : Tables} {mode : Mode} {store : List Alloc}

/-- The sorts of dummy variables: declared, neither strict nor free. -/
def Allowed (signature : SortSignature) (sort : Nat) : Prop :=
  ∃ info, signature sort = some info ∧ info.strict = false ∧ info.free = false

/-- What a run has allocated: applications that fit their terms, the arguments at their positions,
and otherwise dummies, each a bound variable of an allowed sort that depends on its own rank
alone. -/
structure Built (tables : Tables) (mode : Mode) (args : List ExprType) (store : List Alloc) :
    Prop where
  applications : Applications tables mode store
  nodes : ∀ (p v : Nat) (type : ExprType), store[p]? = some ⟨.var v, type⟩ →
    (v = p ∧ args[p]? = some type) ∨
      (type.bound = true ∧ (∃ r, type.deps = {r}) ∧ Allowed (sorts tables) type.sort)
  arguments : ∀ (x : Nat) (type : ExprType), args[x]? = some type → store[x]? = some ⟨.var x, type⟩

theorem built_loaded (initialized : loadArgs known args = some loaded) :
    Built tables mode args loaded.store := by
  obtain ⟨shape, _⟩ := MMBExecution.loadArgs_variable_shape known args loaded initialized
  have found : ∀ (p : Nat) (allocation : Alloc), loaded.store[p]? = some allocation →
      ∃ type, args[p]? = some type ∧ allocation = ⟨.var p, type⟩ := fun p allocation read =>
    MMBInitializationSoundness.loadArgs_allocation known args loaded initialized p allocation read
  refine ⟨fun p t args type read => ?_, fun p v type read => ?_, fun x type read => ?_⟩
  · obtain ⟨_, _, same⟩ := found p _ read
    cases same
  · obtain ⟨_, argument, same⟩ := found p _ read
    cases same
    exact .inl ⟨rfl, argument⟩
  · simp [shape, read]

theorem Built.step {before after : Formats.MMB.State} {command : ProofCmd}
    (built : Built tables mode args before.store)
    (stepped : Formats.MMB.step tables mode before command = some after) :
    Built tables mode args after.store := by
  have kept : ∀ (x : Nat) (type : ExprType), args[x]? = some type →
      after.store[x]? = some ⟨.var x, type⟩ := fun x type read => by
    obtain ⟨more, _, grown, _⟩ :=
      MMBStateScopeSoundness.step_store_and_hyp_history tables mode before after command stepped
    have there := built.arguments x type read
    rw [grown, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there]
  refine ⟨built.applications.step stepped, fun p v type read => ?_, kept⟩
  have appended : ∀ new : Alloc, after.store = before.store ++ [new] →
      before.store[p]? = some ⟨.var v, type⟩ ∨ new = ⟨.var v, type⟩ := by
    intro new grown
    rw [grown] at read
    rcases Nat.lt_trichotomy p before.store.length with old | rfl | beyond
    · rw [List.getElem?_append_left old] at read
      exact .inl read
    · exact .inr (by simpa using read)
    · rw [List.getElem?_eq_none (by simp; omega)] at read
      cases read
  cases command with
  | term t | termSave t =>
    obtain ⟨entry, declared, _⟩ := Option.bind_eq_some_iff.mp stepped
    obtain ⟨_, _, _, _, _, grown⟩ :=
      stepTerm_operands tables mode before after t _ entry declared stepped
    rcases appended _ grown with old | new
    · exact built.nodes p v type old
    · cases new
  | dummy sort =>
    obtain ⟨info, declared, notStrict, notFree, rfl⟩ :=
      MMBStateScopeSoundness.step_dummy_shape tables mode before after sort stepped
    rcases appended _ rfl with old | new
    · exact built.nodes p v type old
    · cases new
      exact .inr ⟨rfl, ⟨_, rfl⟩, info, declared, notStrict, notFree⟩
  | _ =>
    rw [MMBStateScopeSoundness.step_nonallocating_keeps_store tables mode before after _
      (by simp) (by simp) (by simp) stepped] at read
    exact built.nodes p v type read

theorem Built.run {commands : List ProofCmd} {before after : Formats.MMB.State}
    (built : Built tables mode args before.store)
    (ran : Formats.MMB.run tables mode before commands = some after) :
    Built tables mode args after.store := by
  induction commands generalizing before with
  | nil => cases ran; exact built
  | cons command commands ih =>
    obtain ⟨middle, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    exact ih (built.step stepped) ran

/-- An argument is the variable at its own position. -/
theorem Built.argument (built : Built tables mode args store) {x : Nat} {type : ExprType}
    (read : args[x]? = some type) (fresh : List Nat) :
    (List.range args.length ++ fresh)[x]? = some x ∧ typeAt store x = some type := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  exact ⟨by rw [List.getElem?_append_left (by simpa using inside)]; simp [inside],
    by simp [typeAt, built.arguments x type read]⟩

/-! ## The variables of a matched stream -/

/-- Dummies that a matched stream introduces have allowed sorts and a rank each: an argument is no
dummy, since a dummy occurs in no argument. -/
theorem dummy_allowed (initialized : loadArgs known args = some loaded)
    (built : Built tables mode args store) {fresh dummies : List Nat}
    (introduced : List.Forall₂ (fun q sort => ∃ v type, store[q]? = some ⟨.var v, type⟩ ∧
      type.bound = true ∧ type.sort = sort) fresh dummies)
    (apart : ∀ (i j q q' : Nat) (type type' : ExprType), i < j → args.length ≤ j →
      (List.range args.length ++ fresh)[i]? = some q →
      (List.range args.length ++ fresh)[j]? = some q' →
      typeAt store q = some type → typeAt store q' = some type' → Disjoint type.deps type'.deps)
    {i q : Nat} (named : fresh[i]? = some q) :
    ∃ type, typeAt store q = some type ∧ type.bound = true ∧ dummies[i]? = some type.sort ∧
      (∃ r, type.deps = {r}) ∧ Allowed (sorts tables) type.sort := by
  obtain ⟨sort, stated, v, type, found, bound, rfl⟩ := forall₂_lookup_left introduced named
  have read : typeAt store q = some type := by simp [typeAt, found]
  rcases built.nodes q v type found with ⟨rfl, argument⟩ | ⟨_, rank, allowed⟩
  · obtain ⟨r, deps, _⟩ := rank_of_argument initialized argument bound
    have inside := (List.getElem?_eq_some_iff.mp argument).1
    have disjoint := apart v (args.length + i) v v type type (by omega) (by omega)
      (by rw [List.getElem?_append_left (by simpa using inside)]; simp [inside])
      (by rw [List.getElem?_append_right (by simp)]; simpa using named) read read
    simp [deps] at disjoint
  · exact ⟨type, read, bound, stated, rank, allowed⟩

/-- **The context of a matched stream**, its arguments followed by its dummies, describes its
variables, and no two of them have the same rank. -/
theorem describes (initialized : loadArgs known args = some loaded)
    (built : Built tables mode args store) {fresh dummies : List Nat}
    (introduced : List.Forall₂ (fun q sort => ∃ v type, store[q]? = some ⟨.var v, type⟩ ∧
      type.bound = true ∧ type.sort = sort) fresh dummies)
    (apart : ∀ (i j q q' : Nat) (type type' : ExprType), i < j → args.length ≤ j →
      (List.range args.length ++ fresh)[i]? = some q →
      (List.range args.length ++ fresh)[j]? = some q' →
      typeAt store q = some type → typeAt store q' = some type' → Disjoint type.deps type'.deps) :
    Describes (Statements.context args ++ dummies.map Binder.bound) store
        (List.range args.length ++ fresh) ∧
      ∀ x y r, Rank store (List.range args.length ++ fresh) x r →
        Rank store (List.range args.length ++ fresh) y r → x = y := by
  have early : ∀ {x q : Nat} {type : ExprType}, x < args.length →
      (List.range args.length ++ fresh)[x]? = some q → typeAt store q = some type →
      q = x ∧ args[x]? = some type := by
    intro x q type inside named read
    obtain ⟨named', read'⟩ := built.argument (List.getElem?_eq_getElem inside) fresh
    obtain rfl : q = x := Option.some.inj (named.symm.trans named')
    exact ⟨rfl, by rw [List.getElem?_eq_getElem inside, ← read', read]⟩
  have late : ∀ {x q : Nat}, args.length ≤ x → (List.range args.length ++ fresh)[x]? = some q →
      fresh[x - args.length]? = some q := by
    intro x q beyond named
    rwa [List.getElem?_append_right (by simpa using beyond), List.length_range] at named
  have lengths : (Statements.context args).length = args.length := by simp [Statements.context]
  refine ⟨fun x q type named read => ?_, ?_⟩
  · rcases Nat.lt_or_ge x args.length with inside | beyond
    · obtain ⟨rfl, there⟩ := early inside named read
      rw [List.getElem?_append_left (by rw [lengths]; exact inside)]
      cases bound : type.bound with
      | true =>
        obtain ⟨r, deps, _⟩ := rank_of_argument initialized there bound
        exact .inl ⟨rfl, context_bound there bound, r, deps⟩
      | false =>
        refine .inr ⟨rfl, _, by rw [context_getElem? there]; simp [Statements.binder, bound]; rfl,
          fun y member => ?_⟩
        obtain ⟨r, dependency, rfl⟩ := Finset.mem_image.mp member
        have checked := loadArgs_descriptor_checked known args loaded initialized q type there
        rw [ite_eq_right (by simp [bound])] at checked
        have inside' := Finset.mem_range.mp (checked dependency)
        obtain ⟨suffix, whole⟩ := MMBDependencySoundness.boundPositions_take_prefix args q
        have some' : (boundPositions args)[r]? = some (boundPositions (args.take q))[r] := by
          rw [whole, List.getElem?_append_left inside', List.getElem?_eq_getElem inside']
        obtain ⟨other, there', bound', deps⟩ := argument_of_rank initialized some'
        obtain ⟨named', read'⟩ := built.argument there' fresh
        rw [some', Option.getD_some]
        exact ⟨r, dependency, _, other, named', read', bound', deps⟩
    · obtain ⟨type', read', bound, stated, rank, _⟩ :=
        dummy_allowed initialized built introduced apart (late beyond named)
      obtain rfl : type = type' := Option.some.inj (read.symm.trans read')
      refine .inl ⟨bound, ?_, rank⟩
      rw [List.getElem?_append_right (by rw [lengths]; exact beyond), lengths]
      simp [stated]
  · have later : ∀ x y r, x < y → Rank store (List.range args.length ++ fresh) x r →
        ¬ Rank store (List.range args.length ++ fresh) y r := by
      rintro x y r before ⟨q, type, named, read, bound, deps⟩
        ⟨q', type', named', read', bound', deps'⟩
      rcases Nat.lt_or_ge y args.length with inside | beyond
      · obtain ⟨rfl, there⟩ := early (Nat.lt_trans before inside) named read
        obtain ⟨rfl, there'⟩ := early inside named' read'
        obtain ⟨s, same, found⟩ := rank_of_argument initialized there bound
        obtain ⟨s', same', found'⟩ := rank_of_argument initialized there' bound'
        obtain rfl : r = s := by simpa [deps] using same
        obtain rfl : r = s' := by simpa [deps'] using same'
        have := Option.some.inj (found.symm.trans found')
        omega
      · have := apart x y q q' type type' before beyond named named' read read'
        simp [deps, deps'] at this
    intro x y r first second
    rcases Nat.lt_trichotomy x y with before | same | after
    · exact absurd second (later x y r before first)
    · exact same
    · exact absurd first (later y x r after second)

/-! ## Accepted entries of the term table -/

/-- What acceptance says about the head of an entry of the term table: the declaration is
admissible, and its result depends on arguments. -/
structure Accepted (signature : SortSignature) (entry : TermEntry) : Prop where
  admissible : TermDecl.Admissible signature (termDeclaration entry)
  returns : entry.ret.deps ⊆ Finset.range (boundPositions entry.args).length

theorem dependenciesBound {signature : SortSignature} {declaration : TermDecl}
    (admitted : declaration.Admissible signature) : declaration.DependenciesBound :=
  ⟨admitted.dependencies, fun _ _ member _ depends =>
    admitted.context.regular_dependency_declared member depends⟩

/-- What the machine checks of an entry of the term table: its head is accepted, and the proof of a
definition builds an expression that has the type of the result, depends on no more variables than
the result does, and matches the definition's stream. -/
theorem checkTermDecl_accepted {entry : TermEntry} {proof : List ProofCmd}
    (checked : checkTermDecl tables entry proof = true) :
    Accepted (sorts tables) entry ∧ ∃ loaded, loadArgs tables.sorts entry.args = some loaded ∧
      ∀ value, entry.value = some value → ∃ store p type final,
        Built tables .definition entry.args store ∧ typeAt store p = some type ∧
        type.sort = entry.sort ∧ type.deps ⊆ entry.ret.deps ∧
        unifyRun store .definition
          ⟨[p], (List.range entry.args.length).map (·, false), [], []⟩ value = some final := by
  unfold checkTermDecl at checked
  split at checked
  · cases checked
  · next info declared =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨notPure, sameSort⟩, regular⟩, checked⟩ := checked
    split at checked
    · cases checked
    · next whole initialized =>
      have started := MMBExecution.validated_return_initializes_arguments tables.sorts entry.args
        entry.ret whole initialized regular
      have returns := loadArgs_descriptor_checked tables.sorts (entry.args ++ [entry.ret]) whole
        initialized entry.args.length entry.ret (by simp)
      rw [ite_eq_right (by simp [regular]), List.take_left] at returns
      refine ⟨⟨⟨context_wellFormed started, ⟨info, declared, notPure⟩, fun index member => ?_⟩,
        returns⟩, _, started, fun value defined => ?_⟩
      · obtain ⟨r, dependency, rfl⟩ := Finset.mem_image.mp member
        have inside := List.getElem?_eq_getElem (Finset.mem_range.mp (returns dependency))
        obtain ⟨type, there, bound⟩ := argument_of_boundPositions inside
        rw [List.getD_eq_getElem?_getD, inside, Option.getD_some]
        exact ⟨_, context_bound there bound⟩
      · simp only [defined] at checked
        split at checked
        · next store p heap hyps nextBound varCount ran =>
          split at checked
          · next type read =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
            obtain ⟨⟨fits, dependencies⟩, matched⟩ := checked
            obtain ⟨final, matched⟩ := Option.isSome_iff_exists.mp matched
            simp only [ExprType.fits, Bool.and_eq_true, beq_iff_eq] at fits
            exact ⟨store, p, type, final, (built_loaded started).run ran, read,
              fits.1.trans sameSort, dependencies, matched⟩
          · cases checked
        · cases checked

/-- **An accepted definition is admissible**: its stream describes a body that is well typed in the
arguments followed by the dummies, whose sorts are allowed, and whose free variables are among those
on which the result is declared to depend. -/
theorem definition_admissible {entry : TermEntry} {proof : List ProofCmd} {value : List UnifyCmd}
    (entries : ∀ (t : Nat) (entry : TermEntry), tables.terms[t]? = some entry →
      Accepted (sorts tables) entry)
    (checked : checkTermDecl tables entry proof = true) (defined : entry.value = some value) :
    ∃ body, Statements.termDecl tables.terms entry = some (termDeclaration entry, some body) ∧
      Definition.AdmissibleBody (sorts tables) (terms tables) (termDeclaration entry) body := by
  obtain ⟨accepted, loaded, initialized, definition⟩ := checkTermDecl_accepted checked
  obtain ⟨store, p, type, final, built, read, sameSort, dependencies, matched⟩ :=
    definition value defined
  obtain ⟨slots, body, fresh, decoded, denoted, introduced, apart⟩ :=
    read_definition built.applications (fun x inside =>
      ⟨_, built.arguments x _ (List.getElem?_eq_getElem inside)⟩) matched
  obtain ⟨described, distinct⟩ := describes initialized built introduced apart
  have typed := (denoted.typed built.applications described p body type read).1
  rw [sameSort] at typed
  have declarations : ∀ symbol declaration, terms tables symbol = some declaration →
      declaration.DependenciesBound := by
    intro symbol declaration known
    obtain ⟨other, there, rfl⟩ := Option.map_eq_some_iff.mp known
    exact dependenciesBound (entries symbol other there).admissible
  refine ⟨⟨dummies value, body⟩, by simp [Statements.termDecl, defined, decoded, termDeclaration],
    fun sort member => ?_, typed, ?_⟩
  · obtain ⟨i, stated⟩ := List.getElem?_of_mem member
    have inside := (List.getElem?_eq_some_iff.mp stated).1
    rw [← introduced.length_eq] at inside
    obtain ⟨_, _, _, stated', _, allowed⟩ :=
      dummy_allowed initialized built introduced apart (List.getElem?_eq_getElem inside)
    rwa [Option.some.inj (stated.symm.trans stated')]
  · obtain ⟨free, computed⟩ := typed.freeVariables_exists declarations
    refine ⟨free, Preterm.freeSpine_sound computed, fun x member => ?_⟩
    obtain ⟨r, dependency, rank⟩ := (denoted.free built.applications
      (fun t entry there => (entries t entry there).returns) described distinct p body type read).1
        free (Preterm.freeSpine_sound computed) x member
    have inside := List.getElem?_eq_getElem
      (Finset.mem_range.mp (accepted.returns (dependencies dependency)))
    obtain ⟨other, there, bound, deps⟩ := argument_of_rank initialized inside
    obtain ⟨named, read'⟩ := built.argument there fresh
    have same := distinct x _ r rank ⟨_, other, named, read', bound, deps⟩
    exact Finset.mem_image.mpr ⟨r, dependencies dependency, by
      rw [List.getD_eq_getElem?_getD, inside, Option.getD_some, same]⟩

/-! ## Accepted assertions -/

/-- An allocated expression has a provable sort. -/
def Provable (tables : Tables) (store : List Alloc) (p : Nat) : Prop :=
  ∃ type info, typeAt store p = some type ∧ tables.sorts[type.sort]? = some info ∧
    info.provable = true

theorem step_keeps_hyps {before after : Formats.MMB.State} {command : ProofCmd}
    (other : command ≠ .hyp) (stepped : Formats.MMB.step tables mode before command = some after) :
    after.hyps = before.hyps := by
  cases command with
  | hyp => exact absurd rfl other
  | term t | termSave t =>
    exact (MMBStateScopeSoundness.stepTerm_keeps_scope tables mode before after t _ stepped).2.2
  | dummy sort =>
    obtain ⟨_, _, _, _, rfl⟩ :=
      MMBStateScopeSoundness.step_dummy_shape tables mode before after sort stepped
    rfl
  | thm index | thmSave index =>
    simp only [Formats.MMB.step] at stepped
    split at stepped
    · exact (MMBStateScopeSoundness.stepThm_keeps_scope tables before after index _ stepped).2.2
    · cases stepped
  | ref _ | conv | refl | symm | convCut | convSave | save =>
    simp only [Formats.MMB.step, State.push] at stepped
    repeat' split at stepped
    all_goals first
      | (cases stepped; done)
      | (cases Option.some.inj stepped; rfl)
  | cong =>
    simp only [Formats.MMB.step] at stepped
    split at stepped
    · obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
      obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
      split at stepped
      · split at stepped
        · cases Option.some.inj stepped; rfl
        · cases stepped
      · cases stepped
    · cases stepped
  | unfold =>
    simp only [Formats.MMB.step] at stepped
    split at stepped
    · obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
      split at stepped
      · obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
        obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
        obtain ⟨_, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
        cases Option.some.inj stepped; rfl
      · cases stepped
    · cases stepped

theorem Provable.kept {before after : Formats.MMB.State} {command : ProofCmd}
    (stepped : Formats.MMB.step tables mode before command = some after) {p : Nat}
    (provable : Provable tables before.store p) : Provable tables after.store p := by
  obtain ⟨more, _, grown, _⟩ :=
    MMBStateScopeSoundness.step_store_and_hyp_history tables mode before after command stepped
  obtain ⟨type, info, read, declared, provable⟩ := provable
  obtain ⟨a, there, rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨a.type, info, by
    simp [typeAt, grown, List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1, there],
    declared, provable⟩

/-- The hypotheses that a run records have provable sorts. -/
theorem hypotheses_provable {commands : List ProofCmd} {before after : Formats.MMB.State}
    (held : ∀ p ∈ before.hyps, Provable tables before.store p)
    (ran : Formats.MMB.run tables .assertion before commands = some after) :
    ∀ p ∈ after.hyps, Provable tables after.store p := by
  induction commands generalizing before with
  | nil => cases ran; exact held
  | cons command commands ih =>
    obtain ⟨middle, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    refine ih (fun p member => ?_) ran
    by_cases recorded : command = .hyp
    · subst recorded
      obtain ⟨q, state, type, info, popped, read, declared, provable, rfl⟩ :=
        MMBStateScopeSoundness.step_hyp_shape tables before middle stepped
      have same := State.popExpr_keeps_state before state q popped
      rcases List.mem_cons.mp member with rfl | earlier
      · exact ⟨type, info, read, declared, provable⟩
      · rw [same] at earlier
        exact Provable.kept stepped (held p earlier)
    · rw [step_keeps_hyps recorded stepped] at member
      exact Provable.kept stepped (held p member)

/-- What the machine checks of an entry of the theorem table: the stream of the entry matches an
expression of a provable sort and hypotheses of provable sorts. -/
theorem checkAssertion_accepted {entry : ThmEntry} {commands : List ProofCmd} {isAxiom : Bool}
    (checked : checkAssertion tables entry commands isAxiom = true) :
    ∃ loaded store p hyps final, loadArgs tables.sorts entry.args = some loaded ∧
      Built tables .assertion entry.args store ∧ Provable tables store p ∧
      (∀ h ∈ hyps, Provable tables store h) ∧
      unifyRun store .statement
        ⟨[p], (List.range entry.args.length).map (·, false), [], hyps⟩ entry.unify =
          some final := by
  unfold checkAssertion at checked
  split at checked
  · next after ran =>
    obtain ⟨loaded, initialized, ran⟩ := Option.bind_eq_some_iff.mp ran
    unfold finishAssertion at checked
    dsimp only at checked
    split at checked
    · next p _ =>
      obtain ⟨provable, matched⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨final, matched⟩ := Option.isSome_iff_exists.mp matched
      refine ⟨loaded, after.store, p, after.hyps, final, initialized,
        (built_loaded initialized).run ran, ?_, ?_, matched⟩
      · cases read : after.typeOf p with
        | none => simp [read] at provable
        | some type =>
          cases declared : tables.sorts[type.sort]? with
          | none => simp [read, declared] at provable
          | some info =>
            exact ⟨type, info, read, declared, by simpa [read, declared] using provable⟩
      · obtain ⟨_, _, _, none, _⟩ :=
          MMBExecution.loadArgs_variable_shape tables.sorts entry.args loaded initialized
        exact hypotheses_provable (by simp [none]) ran
    · cases checked
  · cases checked

/-- **An accepted assertion is admissible**: its stream describes a statement whose hypotheses and
conclusion are well typed of provable sorts, in a well-formed context. -/
theorem assertion_admissible {entry : ThmEntry} {commands : List ProofCmd} {isAxiom : Bool}
    (checked : checkAssertion tables entry commands isAxiom = true) :
    ∃ declaration, Statements.theoremDecl tables.terms entry = some declaration ∧
      declaration.arguments = Statements.context entry.args ∧
      TheoremDecl.Admissible (sorts tables) (terms tables) declaration := by
  obtain ⟨loaded, store, p, hyps, final, initialized, built, provable, hypotheses, matched⟩ :=
    checkAssertion_accepted checked
  obtain ⟨hs, conclusion, declared, read, denoted⟩ :=
    read_statement built.applications (fun x inside =>
      ⟨_, built.arguments x _ (List.getElem?_eq_getElem inside)⟩) matched
  obtain ⟨described, _⟩ := describes initialized built (fresh := []) (dummies := []) .nil
    (fun i j q q' type type' _ beyond _ named => by
      rw [List.append_nil, List.getElem?_eq_none (by simpa using beyond)] at named
      cases named)
  simp only [List.map_nil, List.append_nil] at described
  have statement : ∀ q e, Denotes store (List.range entry.args.length) q e →
      Provable tables store q →
      Preterm.IsStatement (sorts tables) (terms tables) (Statements.context entry.args) e := by
    rintro q e denoted ⟨type, info, read, known, provable⟩
    exact ⟨type.sort, info, (denoted.typed built.applications described q e type read).1, known,
      provable⟩
  refine ⟨_, declared, rfl, context_wellFormed initialized, fun e member => ?_,
    statement p conclusion denoted provable⟩
  obtain ⟨i, stated⟩ := List.getElem?_of_mem member
  obtain ⟨q, there, denoted⟩ := forall₂_lookup_left read.flip stated
  exact statement q e denoted (hypotheses q (by simpa using List.mem_of_getElem? there))

end Mettapedia.Languages.MM0.MeTTa.DeclarationSoundness
