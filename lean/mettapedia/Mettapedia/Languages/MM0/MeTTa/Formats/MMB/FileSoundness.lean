module

public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.DeclarationSoundness
public import Mettapedia.Languages.MM0.Kernel.TheoryInvariant

/-!
# An accepted MMB file is an admission run of MM0's kernel

The proof machine verifies the statements of a file in order. Each statement sees only the entries
of the tables that the statements before it declare, and the statements together declare all of them
(`Formats.MMB.verify`). This file proves what an accepted file means for MM0's kernel, from the
acceptance alone and without assumptions about the tables.

* `Represents theory tables`: the theory has exactly the declarations of the tables, as the reader
  of statements reads them.
* `verifyFrom_step`: one accepted statement is one admission (`Kernel.Admission.Authorized`) into
  the theory of the statements before it. For a theorem this includes a proof that the kernel's own
  checker accepts, over the earlier declarations only, so that no theorem can support itself.
* `verify_runs`: an accepted file is an admission run from the empty theory to one that represents
  the tables, and what it admits as an axiom the file states as an axiom.
* `verify_iff`: a file is accepted exactly when its statements declare every entry of the tables and
  each of them is accepted over the entries declared before it. So the statements can be checked in
  any order, and by any check that accepts the same entries.

What is read from the tables does not change when later statements add terms (`theoremDecl_mono`,
`termDecl_mono`), which is why the theory can grow along with them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.MeTTa.FileSoundness

open Formats.MMB Kernel StreamReading DeclarationSoundness
open Statements (boundPositions arityOf)

variable {tables : Tables} {mode : Mode}

/-! ## Readings are kept when terms are added -/

section Monotone

variable {arity arity' : Nat → Option Nat}

/-- A stream that is read with some terms is read in the same way with more terms. -/
theorem decodeExpr_mono (more : ∀ t n, arity t = some n → arity' t = some n)
    (arguments fuel : Nat) :
    (∀ {state : Statements.Decoding} {commands : List UnifyCmd} {result},
      Statements.decodeExpr arity arguments fuel state commands = some result →
      Statements.decodeExpr arity' arguments fuel state commands = some result) ∧
    (∀ {count : Nat} {state : Statements.Decoding} {commands : List UnifyCmd} {result},
      Statements.decodeExprs arity arguments fuel count state commands = some result →
      Statements.decodeExprs arity' arguments fuel count state commands = some result) := by
  induction fuel with
  | zero =>
    constructor
    · intro state commands result read
      cases read
    · intro count state commands result read
      cases count with
      | zero => exact read
      | succ count => cases read
  | succ fuel ih =>
    constructor
    · intro state commands result read
      cases commands with
      | nil => cases read
      | cons command commands =>
        cases command with
        | term t | termSave t =>
          obtain ⟨n, known, read⟩ := Option.bind_eq_some_iff.mp read
          obtain ⟨_, decoded, read⟩ := Option.bind_eq_some_iff.mp read
          exact Option.bind_eq_some_iff.mpr
            ⟨n, more t n known, Option.bind_eq_some_iff.mpr ⟨_, ih.2 decoded, read⟩⟩
        | ref index | dummy sort => exact read
        | hyp => cases read
    · intro count state commands result read
      cases count with
      | zero => exact read
      | succ count =>
        obtain ⟨_, first, read⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨_, others, read⟩ := Option.bind_eq_some_iff.mp read
        exact Option.bind_eq_some_iff.mpr ⟨_, ih.1 first,
          Option.bind_eq_some_iff.mpr ⟨_, ih.2 others, read⟩⟩

theorem decodeHyps_mono (more : ∀ t n, arity t = some n → arity' t = some n) (arguments : Nat) :
    ∀ (fuel : Nat) {state : Statements.Decoding} {commands : List UnifyCmd} {result},
      Statements.decodeHyps arity arguments fuel state commands = some result →
      Statements.decodeHyps arity' arguments fuel state commands = some result
  | 0, _, commands, _, read => by
    cases commands with
    | nil => exact read
    | cons => cases read
  | fuel + 1, _, commands, _, read => by
    cases commands with
    | nil => exact read
    | cons command commands =>
      cases command with
      | hyp =>
        obtain ⟨_, first, read⟩ := Option.bind_eq_some_iff.mp read
        refine Option.bind_eq_some_iff.mpr ⟨_, (decodeExpr_mono more arguments fuel).1 first, ?_⟩
        dsimp only at read ⊢
        split at read
        · cases read
        · next none =>
          rw [ite_eq_right none]
          obtain ⟨_, others, read⟩ := Option.bind_eq_some_iff.mp read
          exact Option.bind_eq_some_iff.mpr ⟨_, decodeHyps_mono more arguments fuel others, read⟩
      | _ => cases read

variable {declared declared' : List TermEntry}

theorem arityOf_mono
    (more : ∀ (t : Nat) (entry : TermEntry), declared[t]? = some entry →
      declared'[t]? = some entry) :
    ∀ t n, arityOf declared t = some n → arityOf declared' t = some n := by
  intro t n known
  obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp known
  exact Option.map_eq_some_iff.mpr ⟨entry, more t entry found, rfl⟩

theorem theoremDecl_mono
    (more : ∀ (t : Nat) (entry : TermEntry), declared[t]? = some entry →
      declared'[t]? = some entry)
    {entry : ThmEntry} {declaration : TheoremDecl}
    (read : Statements.theoremDecl declared entry = some declaration) :
    Statements.theoremDecl declared' entry = some declaration := by
  obtain ⟨_, first, read⟩ := Option.bind_eq_some_iff.mp read
  refine Option.bind_eq_some_iff.mpr
    ⟨_, (decodeExpr_mono (arityOf_mono more) entry.args.length _).1 first, ?_⟩
  dsimp only at read ⊢
  split at read
  · cases read
  · next none =>
    rw [ite_eq_right none]
    obtain ⟨_, others, read⟩ := Option.bind_eq_some_iff.mp read
    exact Option.bind_eq_some_iff.mpr
      ⟨_, decodeHyps_mono (arityOf_mono more) entry.args.length _ others, read⟩

theorem termDecl_mono
    (more : ∀ (t : Nat) (entry : TermEntry), declared[t]? = some entry →
      declared'[t]? = some entry)
    {entry : TermEntry} {result : TermDecl × Option Definition.Body}
    (read : Statements.termDecl declared entry = some result) :
    Statements.termDecl declared' entry = some result := by
  unfold Statements.termDecl at read ⊢
  dsimp only at read ⊢
  split at read
  · exact read
  · obtain ⟨_, first, read⟩ := Option.bind_eq_some_iff.mp read
    exact Option.bind_eq_some_iff.mpr
      ⟨_, (decodeExpr_mono (arityOf_mono more) entry.args.length _).1 first, read⟩

end Monotone

/-! ## The theory of the tables -/

/-- The bodies of the definitions in the tables. -/
def definitions (tables : Tables) : Definition.Signature := fun t =>
  ((tables.terms[t]?).bind (Statements.termDecl tables.terms)).bind Prod.snd

/-- The statements of the axioms and theorems in the tables. -/
def theorems (tables : Tables) : TheoremSignature := fun T =>
  (tables.thms[T]?).bind (Statements.theoremDecl tables.terms)

/-- Every entry of the tables describes a declaration. -/
structure Readable (tables : Tables) : Prop where
  returns : ∀ (t : Nat) (entry : TermEntry), tables.terms[t]? = some entry →
    entry.ret.deps ⊆ Finset.range (boundPositions entry.args).length
  terms : ∀ (t : Nat) (entry : TermEntry), tables.terms[t]? = some entry →
    ∃ body, Statements.termDecl tables.terms entry = some (termDeclaration entry, body)
  theorems : ∀ (T : Nat) (entry : ThmEntry), tables.thms[T]? = some entry →
    ∃ declaration, Statements.theoremDecl tables.terms entry = some declaration

/-- The theory has exactly the declarations of the tables. -/
structure Represents (theory : Theory) (tables : Tables) : Prop where
  sorts : theory.sortSignature = sorts tables
  terms : theory.termSignature = terms tables
  definitions : theory.definitionSignature = definitions tables
  theorems : theory.theoremSignature = theorems tables

theorem lookup_insert {α : Type} (entries : List (Nat × α)) (n i : Nat) (a : α) :
    ((n, a) :: entries).lookup i = if i = n then some a else entries.lookup i := by
  by_cases same : i = n
  · simp [same]
  · have different : (i == n) = false := by simp [same]
    simp [List.lookup_cons, same, different]

theorem getElem?_concat {α : Type} (l : List α) (a : α) (i : Nat) :
    (l ++ [a])[i]? = if i = l.length then some a else l[i]? := by
  rcases Nat.lt_trichotomy i l.length with early | rfl | late
  · rw [List.getElem?_append_left early, ite_eq_right (Nat.ne_of_lt early)]
  · simp
  · rw [ite_eq_right (Nat.ne_of_gt late), List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (Nat.le_of_lt late)]

theorem getElem?_concat_of_some {α : Type} {l : List α} (a : α) :
    ∀ (i : Nat) (b : α), l[i]? = some b → (l ++ [a])[i]? = some b := fun i b found => by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1, found]

variable {theory : Theory} {S : List SortInfo} {E : List TermEntry} {Th : List ThmEntry}

theorem Represents.addSort (represents : Represents theory ⟨S, E, Th⟩) (info : SortInfo) :
    Represents (Admission.insert theory (.sort S.length info)) ⟨S ++ [info], E, Th⟩ := by
  refine ⟨funext fun i => ?_, represents.terms, represents.definitions, represents.theorems⟩
  have old := congrFun represents.sorts i
  simp only [Theory.sortSignature, DeclarationSoundness.sorts] at old
  simp only [Theory.sortSignature, Admission.insert, lookup_insert, DeclarationSoundness.sorts,
    getElem?_concat, old]

theorem Readable.addSort (readable : Readable ⟨S, E, Th⟩) (info : SortInfo) :
    Readable ⟨S ++ [info], E, Th⟩ := ⟨readable.returns, readable.terms, readable.theorems⟩

theorem terms_concat (entry : TermEntry) (i : Nat) :
    terms ⟨S, E ++ [entry], Th⟩ i =
      if i = E.length then some (termDeclaration entry) else terms ⟨S, E, Th⟩ i := by
  simp only [terms, getElem?_concat]
  split <;> rfl

theorem definitions_concat (readable : Readable ⟨S, E, Th⟩) {entry : TermEntry}
    {result : TermDecl × Option Definition.Body}
    (read : Statements.termDecl E entry = some result) (i : Nat) :
    definitions ⟨S, E ++ [entry], Th⟩ i =
      if i = E.length then result.2 else definitions ⟨S, E, Th⟩ i := by
  simp only [definitions, getElem?_concat]
  split
  · simp [termDecl_mono (getElem?_concat_of_some entry) read]
  · cases found : E[i]? with
    | none => rfl
    | some other =>
      obtain ⟨body, old⟩ := readable.terms i other found
      dsimp only at old
      simp [old, termDecl_mono (getElem?_concat_of_some entry) old]

theorem theorems_concat (readable : Readable ⟨S, E, Th⟩) (entry : TermEntry) :
    theorems ⟨S, E ++ [entry], Th⟩ = theorems ⟨S, E, Th⟩ := by
  funext T
  simp only [theorems]
  cases found : Th[T]? with
  | none => rfl
  | some other =>
    obtain ⟨declaration, old⟩ := readable.theorems T other found
    dsimp only at old
    simp [old, theoremDecl_mono (getElem?_concat_of_some entry) old]

theorem Readable.addTerm (readable : Readable ⟨S, E, Th⟩) {entry : TermEntry}
    (returns : entry.ret.deps ⊆ Finset.range (boundPositions entry.args).length)
    {body : Option Definition.Body}
    (read : Statements.termDecl E entry = some (termDeclaration entry, body)) :
    Readable ⟨S, E ++ [entry], Th⟩ := by
  have cases' : ∀ (t : Nat) (other : TermEntry), (E ++ [entry])[t]? = some other →
      other = entry ∨ E[t]? = some other := by
    intro t other found
    rw [getElem?_concat] at found
    split at found
    · exact .inl (Option.some.inj found).symm
    · exact .inr found
  refine ⟨fun t other found => ?_, fun t other found => ?_, fun T other found => ?_⟩
  · rcases cases' t other found with rfl | old
    · exact returns
    · exact readable.returns t other old
  · rcases cases' t other found with rfl | old
    · exact ⟨body, termDecl_mono (getElem?_concat_of_some _) read⟩
    · obtain ⟨body, old⟩ := readable.terms t other old
      exact ⟨body, termDecl_mono (getElem?_concat_of_some _) old⟩
  · obtain ⟨declaration, old⟩ := readable.theorems T other found
    exact ⟨declaration, theoremDecl_mono (getElem?_concat_of_some _) old⟩

theorem Represents.addPrimitive (represents : Represents theory ⟨S, E, Th⟩)
    (readable : Readable ⟨S, E, Th⟩) {entry : TermEntry}
    (read : Statements.termDecl E entry = some (termDeclaration entry, none)) :
    Represents (Admission.insert theory (.term E.length (termDeclaration entry)))
      ⟨S, E ++ [entry], Th⟩ := by
  refine ⟨represents.sorts, funext fun i => ?_, funext fun i => ?_, ?_⟩
  · have old := congrFun represents.terms i
    simp only [Theory.termSignature] at old
    simp [Theory.termSignature, Admission.insert, lookup_insert, terms_concat, old]
  · rw [definitions_concat readable read]
    have old := congrFun represents.definitions i
    simp only [Theory.definitionSignature] at old
    simp only [Theory.definitionSignature, Admission.insert, old]
    split
    · next same => simp [FileSoundness.definitions, same]
    · rfl
  · exact represents.theorems.trans (theorems_concat readable entry).symm

theorem Represents.addDefinition (represents : Represents theory ⟨S, E, Th⟩)
    (readable : Readable ⟨S, E, Th⟩) {entry : TermEntry} {body : Definition.Body}
    (read : Statements.termDecl E entry = some (termDeclaration entry, some body)) :
    Represents (Admission.insert theory (.definition E.length (termDeclaration entry) body))
      ⟨S, E ++ [entry], Th⟩ := by
  refine ⟨represents.sorts, funext fun i => ?_, funext fun i => ?_, ?_⟩
  · have old := congrFun represents.terms i
    simp only [Theory.termSignature] at old
    simp [Theory.termSignature, Admission.insert, lookup_insert, terms_concat, old]
  · rw [definitions_concat readable read]
    have old := congrFun represents.definitions i
    simp only [Theory.definitionSignature] at old
    simp only [Theory.definitionSignature, Admission.insert, lookup_insert, old]
  · exact represents.theorems.trans (theorems_concat readable entry).symm

theorem theorems_append {entry : ThmEntry} {declaration : TheoremDecl}
    (read : Statements.theoremDecl E entry = some declaration) (i : Nat) :
    theorems ⟨S, E, Th ++ [entry]⟩ i =
      if i = Th.length then some declaration else theorems ⟨S, E, Th⟩ i := by
  simp only [theorems, getElem?_concat]
  split
  · simp [read]
  · rfl

theorem Readable.addAssertion (readable : Readable ⟨S, E, Th⟩) {entry : ThmEntry}
    {declaration : TheoremDecl} (read : Statements.theoremDecl E entry = some declaration) :
    Readable ⟨S, E, Th ++ [entry]⟩ := by
  refine ⟨readable.returns, readable.terms, fun T other found => ?_⟩
  simp only [getElem?_concat] at found
  split at found
  · cases found
    exact ⟨declaration, read⟩
  · exact readable.theorems T other found

theorem Represents.addAxiom (represents : Represents theory ⟨S, E, Th⟩) {entry : ThmEntry}
    {declaration : TheoremDecl} (read : Statements.theoremDecl E entry = some declaration) :
    Represents (Admission.insert theory (.axiomDecl Th.length declaration))
      ⟨S, E, Th ++ [entry]⟩ := by
  refine ⟨represents.sorts, represents.terms, represents.definitions, funext fun i => ?_⟩
  have old := congrFun represents.theorems i
  simp only [Theory.theoremSignature] at old
  simp only [Theory.theoremSignature, Admission.insert, lookup_insert, theorems_append read, old]

theorem Represents.addTheorem (represents : Represents theory ⟨S, E, Th⟩) {entry : ThmEntry}
    {declaration : TheoremDecl} (read : Statements.theoremDecl E entry = some declaration)
    (dummies : List Nat) (proof : ProofWitness) :
    Represents (Admission.insert theory (.theoremDecl Th.length declaration dummies proof))
      ⟨S, E, Th ++ [entry]⟩ := by
  refine ⟨represents.sorts, represents.terms, represents.definitions, funext fun i => ?_⟩
  have old := congrFun represents.theorems i
  simp only [Theory.theoremSignature] at old
  simp only [Theory.theoremSignature, Admission.insert, lookup_insert, theorems_append read, old]

/-! ## An accepted theorem -/

theorem termDecl_primitive {declared : List TermEntry} {entry : TermEntry}
    (undefined : entry.value = none) :
    Statements.termDecl declared entry = some (termDeclaration entry, none) := by
  simp [Statements.termDecl, undefined, termDeclaration]

theorem termDecl_definition {declared : List TermEntry} {entry : TermEntry} {value : List UnifyCmd}
    {declaration : TermDecl} {body : Option Definition.Body} (defined : entry.value = some value)
    (read : Statements.termDecl declared entry = some (declaration, body)) :
    ∃ b, body = some b := by
  simp only [Statements.termDecl, defined] at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  split at read
  · cases read
  · cases Option.some.inj read
    exact ⟨_, rfl⟩

/-- The tables agree with the kernel environment that they describe. -/
theorem kernelDeclarations (valid : theory.WellFormed) (represents : Represents theory tables)
    (readable : Readable tables) :
    ExecutedSoundness.KernelDeclarations (terms tables) (definitions tables) (theorems tables)
      tables where
  terms t entry found := by
    obtain ⟨body, read⟩ := readable.terms t entry found
    exact ⟨_, body, read, by simp [terms, found]⟩
  definitions t entry commands found defined := by
    obtain ⟨body, read⟩ := readable.terms t entry found
    obtain ⟨body, rfl⟩ := termDecl_definition defined read
    have known : definitions tables t = some body := by simp [definitions, found, read]
    have declared : terms tables t = some (termDeclaration entry) := by simp [terms, found]
    obtain ⟨declaration, declared', admissible⟩ :=
      valid.definitions t body (by rw [represents.definitions, known])
    rw [represents.terms, declared] at declared'
    obtain rfl := Option.some.inj declared'
    have typed := admissible.typed
    rw [represents.terms] at typed
    exact ⟨_, body, read, declared, known, typed⟩
  theorems T entry found := by
    obtain ⟨declaration, read⟩ := readable.theorems T entry found
    exact ⟨declaration, read, by simp [theorems, found, read]⟩
  arities t declaration declared := by
    obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp declared
    simp [arityOf, found, termDeclaration, Statements.context]

/-- The dummies of a run have allowed sorts. -/
theorem dummySorts_allowed {commands : List ProofCmd} {before after : Formats.MMB.State}
    (ran : Formats.MMB.run tables mode before commands = some after) :
    ∀ sort ∈ MMBStateScopeSoundness.dummySorts commands, Allowed (sorts tables) sort := by
  induction commands generalizing before with
  | nil => exact fun _ member => nomatch member
  | cons command commands ih =>
    obtain ⟨middle, stepped, onward⟩ := Option.bind_eq_some_iff.mp ran
    intro sort member
    cases command with
    | dummy other =>
      rcases List.mem_cons.mp member with rfl | later
      · obtain ⟨info, declared, notStrict, notFree, _⟩ :=
          MMBStateScopeSoundness.step_dummy_shape tables mode before middle sort stepped
        exact ⟨info, declared, notStrict, notFree⟩
      · exact ih onward sort later
    | _ => exact ih onward sort member

/-- **An accepted theorem is one that MM0's kernel admits**: its proof stream yields a proof that
the kernel's checker accepts, over the declarations that precede it. -/
theorem theorem_authorized (valid : theory.WellFormed) (represents : Represents theory tables)
    (readable : Readable tables) {entry : ThmEntry} {commands : List ProofCmd} {index : Nat}
    (fresh : theory.theoremSignature index = none)
    (checked : checkAssertion tables entry commands false = true) :
    ∃ declaration proof, Statements.theoremDecl tables.terms entry = some declaration ∧
      Admission.Authorized theory (.theoremDecl index declaration
        (MMBStateScopeSoundness.dummySorts commands) proof) := by
  obtain ⟨declaration, read, arguments, admissible⟩ := assertion_admissible checked
  have derived := ExecutedSoundness.checkAssertion_derives
    (kernelDeclarations valid represents readable) entry declaration commands read checked
  obtain ⟨proof, checks⟩ := derived.certificate_exists
  obtain ⟨_, _, _, _, _, ran, _, _⟩ :=
    ExecutedSoundness.checkAssertion_theorem_witnesses entry commands checked
  refine ⟨declaration, proof, read, .theoremDecl fresh ?_ ?_ ?_⟩
  · rw [represents.sorts, represents.terms]
    exact admissible
  · rw [represents.sorts]
    exact dummySorts_allowed ran
  · rw [represents.terms, represents.definitions, represents.theorems, Admission.proofContext,
      arguments]
    exact checks

/-! ## A file -/

/-- The assertions among the statements of a file, in order: `true` for an axiom and `false` for a
theorem. -/
def assertions (kinds : List StatementKind) : List Bool :=
  kinds.filterMap fun
    | .axiomDecl => some true
    | .theoremDecl => some false
    | _ => none

/-- The statements of a file's axioms, without its theorems. -/
def axiomTable (tables : Tables) (kinds : List StatementKind) : TheoremSignature := fun T =>
  if (assertions kinds)[T]? = some true then theorems tables T else none

/-- The first declarations of the tables: `s` sorts, `t` terms, and `T` axioms and theorems. -/
def upTo (tables : Tables) (s t T : Nat) : Tables :=
  ⟨tables.sorts.take s, tables.terms.take t, tables.thms.take T⟩

theorem take_succ_of_getElem? {α : Type} {l : List α} {n : Nat} {a : α} (found : l[n]? = some a) :
    l.take (n + 1) = l.take n ++ [a] ∧ (l.take n).length = n := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  exact ⟨by rw [List.take_add_one, found]; rfl, by simp; omega⟩

/-- **An accepted statement is one admission**, into the theory of the declarations before it. -/
theorem verifyFrom_step {statement : Statement} {statements : List Statement} {s t T : Nat}
    (valid : theory.WellFormed) (represents : Represents theory (upTo tables s t T))
    (readable : Readable (upTo tables s t T))
    (accepted : verifyFrom tables s t T (statement :: statements) = true) :
    ∃ admission s' t' T', T' = T + (assertions [statement.kind]).length ∧
      Admission.Authorized theory admission ∧
      Represents (Admission.insert theory admission) (upTo tables s' t' T') ∧
      Readable (upTo tables s' t' T') ∧ verifyFrom tables s' t' T' statements = true ∧
      ∀ index declaration, admission = .axiomDecl index declaration →
        index = T ∧ assertions [statement.kind] = [true] := by
  cases kind : statement.kind with
  | sort =>
    simp only [verifyFrom, kind, Bool.and_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨⟨inside, _⟩, accepted⟩ := accepted
    obtain ⟨grown, length⟩ := take_succ_of_getElem? (List.getElem?_eq_getElem inside)
    have added := represents.addSort tables.sorts[s]
    rw [length, ← grown] at added
    refine ⟨_, s + 1, t, T, rfl, .sort ?_, added, ?_, accepted, fun _ _ same => nomatch same⟩
    · rw [represents.sorts]
      simp [sorts, upTo]
    · rw [upTo, grown]
      exact readable.addSort _
  | term =>
    simp only [verifyFrom, kind] at accepted
    split at accepted
    · next entry found =>
      obtain ⟨checked, accepted⟩ := Bool.and_eq_true_iff.mp accepted
      obtain ⟨grown, length⟩ := take_succ_of_getElem? found
      obtain ⟨head, _⟩ := checkTermDecl_accepted checked
      have unknown : theory.termSignature t = none := by
        rw [represents.terms]
        simp [terms, upTo]
      have undefined : theory.definitionSignature t = none := by
        rw [represents.definitions]
        simp [definitions, upTo]
      have admissible : TermDecl.Admissible theory.sortSignature (termDeclaration entry) := by
        rw [represents.sorts]
        exact head.admissible
      cases value : entry.value with
      | none =>
        have read := termDecl_primitive (declared := tables.terms.take t) value
        have added := represents.addPrimitive readable read
        rw [length, ← grown] at added
        refine ⟨_, s, t + 1, T, rfl, .term unknown admissible, added, ?_, accepted,
          fun _ _ same => nomatch same⟩
        rw [upTo, grown]
        exact readable.addTerm head.returns read
      | some commands =>
        have entries : ∀ (t' : Nat) (other : TermEntry), (tables.terms.take t)[t']? = some other →
            Accepted (sorts (upTo tables s t T)) other := by
          intro t' other there
          have admitted := valid.terms t' (termDeclaration other) (by
            rw [represents.terms]
            simp [terms, upTo, there])
          rw [represents.sorts] at admitted
          exact ⟨admitted, readable.returns t' other there⟩
        obtain ⟨body, read, admissible'⟩ := definition_admissible entries checked value
        have added := represents.addDefinition readable read
        rw [length, ← grown] at added
        refine ⟨_, s, t + 1, T, rfl, .definition unknown undefined admissible ?_, added, ?_,
          accepted, fun _ _ same => nomatch same⟩
        · rw [represents.sorts, represents.terms]
          exact admissible'
        · rw [upTo, grown]
          exact readable.addTerm head.returns read
    · cases accepted
  | axiomDecl =>
    simp only [verifyFrom, kind] at accepted
    split at accepted
    · next entry found =>
      obtain ⟨checked, accepted⟩ := Bool.and_eq_true_iff.mp accepted
      obtain ⟨grown, length⟩ := take_succ_of_getElem? found
      obtain ⟨declaration, read, _, admissible⟩ := assertion_admissible checked
      have added := represents.addAxiom read
      rw [length, ← grown] at added
      refine ⟨_, s, t, T + 1, rfl, .axiomDecl ?_ ?_, added, ?_, accepted,
        fun _ _ same => by cases same; exact ⟨rfl, rfl⟩⟩
      · rw [represents.theorems]
        simp [theorems, upTo]
      · rw [represents.sorts, represents.terms]
        exact admissible
      · rw [upTo, grown]
        exact readable.addAssertion read
    · cases accepted
  | theoremDecl =>
    simp only [verifyFrom, kind] at accepted
    split at accepted
    · next entry found =>
      obtain ⟨checked, accepted⟩ := Bool.and_eq_true_iff.mp accepted
      obtain ⟨grown, length⟩ := take_succ_of_getElem? found
      have unknown : theory.theoremSignature T = none := by
        rw [represents.theorems]
        simp [theorems, upTo]
      obtain ⟨declaration, proof, read, authorized⟩ :=
        theorem_authorized valid represents readable unknown checked
      have added := represents.addTheorem read
        (MMBStateScopeSoundness.dummySorts statement.proof) proof
      rw [length, ← grown] at added
      refine ⟨_, s, t, T + 1, rfl, authorized, added, ?_, accepted, fun _ _ same => nomatch same⟩
      rw [upTo, grown]
      exact readable.addAssertion read
    · cases accepted

/-- Acceptance of the remaining statements runs the kernel's admission from a theory of the
declarations before them to one of all declarations of the tables. -/
theorem verifyFrom_runs : ∀ (statements : List Statement) {s t T : Nat} {theory : Theory},
    theory.WellFormed → Represents theory (upTo tables s t T) → Readable (upTo tables s t T) →
    verifyFrom tables s t T statements = true →
    ∃ admissions final, Theory.Runs theory admissions final ∧ Represents final tables ∧
      Readable tables ∧ ∀ index declaration, Admission.axiomDecl index declaration ∈ admissions →
        theorems tables index = some declaration ∧ T ≤ index ∧
          (assertions (statements.map (·.kind)))[index - T]? = some true
  | [], s, t, T, theory, _, represents, readable, accepted => by
    simp only [verifyFrom, Bool.and_eq_true, beq_iff_eq] at accepted
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := accepted
    simp only [upTo, List.take_length] at represents readable
    exact ⟨[], theory, .nil theory, represents, readable, fun _ _ member => nomatch member⟩
  | statement :: statements, s, t, T, theory, valid, represents, readable, accepted => by
    obtain ⟨admission, s', t', T', rfl, authorized, represents', readable', accepted', here⟩ :=
      verifyFrom_step valid represents readable accepted
    have step : Theory.Step theory admission (Admission.insert theory admission) :=
      .intro authorized
    obtain ⟨admissions, final, runs, whole, read, stated⟩ :=
      verifyFrom_runs statements (step.wellFormed valid) represents' readable' accepted'
    have kinds : assertions ((statement :: statements).map (·.kind)) =
        assertions [statement.kind] ++ assertions (statements.map (·.kind)) :=
      List.filterMap_append (l := [statement.kind])
    refine ⟨admission :: admissions, final, .cons step runs, whole, read,
      fun index declaration member => ?_⟩
    rcases List.mem_cons.mp member with same | later
    · subst same
      obtain ⟨rfl, first⟩ := here index declaration rfl
      have kept := runs.extends.theorems index declaration
        (by simp [Theory.theoremSignature, Admission.insert])
      rw [whole.theorems] at kept
      exact ⟨kept, Nat.le_refl _, by rw [kinds, first, Nat.sub_self]; rfl⟩
    · obtain ⟨kept, beyond, found⟩ := stated index declaration later
      refine ⟨kept, by omega, ?_⟩
      rwa [kinds, List.getElem?_append_right (by omega), Nat.sub_sub]

/-- **An accepted MMB file is an admission run of MM0's kernel.** The run starts from the empty
theory, ends in one whose declarations are those of the file's tables, and admits as an axiom only
what the file states as one. -/
theorem verify_runs {statements : List Statement} (accepted : verify tables statements = true) :
    ∃ admissions theory, Theory.Runs {} admissions theory ∧ Represents theory tables ∧
      Readable tables ∧ ∀ index declaration, Admission.axiomDecl index declaration ∈ admissions →
        axiomTable tables (statements.map (·.kind)) index = some declaration := by
  obtain ⟨admissions, theory, runs, represents, readable, stated⟩ := verifyFrom_runs statements
    (tables := tables) (s := 0) (t := 0) (T := 0) (theory := {}) Theory.empty_wellFormed
    ⟨funext fun _ => by simp [sorts, upTo, Theory.sortSignature],
      funext fun _ => by simp [terms, upTo, Theory.termSignature],
      funext fun _ => by simp [definitions, upTo, Theory.definitionSignature],
      funext fun _ => by simp [theorems, upTo, Theory.theoremSignature]⟩
    ⟨fun _ _ found => by simp [upTo] at found, fun _ _ found => by simp [upTo] at found,
      fun _ _ found => by simp [upTo] at found⟩ accepted
  refine ⟨admissions, theory, runs, represents, readable, fun index declaration member => ?_⟩
  obtain ⟨kept, _, found⟩ := stated index declaration member
  rw [Nat.sub_zero] at found
  rw [axiomTable, ite_eq_left found, kept]

/-! ## Statement by statement -/

section Each

variable (term : Tables → TermEntry → List ProofCmd → Prop)
  (assertion : Tables → ThmEntry → Bool → List ProofCmd → Prop)

/-- What is asked of a statement after `s` sorts, `t` terms and `T` assertions: with its proof
stream, the entry that it declares is accepted over the entries before it. The flag tells an axiom
from a theorem. -/
def AcceptedAt (tables : Tables) (s t T : Nat) (statement : Statement) : Prop :=
  match statement.kind with
  | .sort => statement.proof = []
  | .term => ∃ entry, tables.terms[t]? = some entry ∧ term (upTo tables s t T) entry statement.proof
  | .axiomDecl | .theoremDecl => ∃ entry, tables.thms[T]? = some entry ∧
      assertion (upTo tables s t T) entry (statement.kind == .axiomDecl) statement.proof

/-- How many of the statements declare a sort, a term, and an axiom or a theorem. -/
def sortCount (statements : List Statement) : Nat := statements.countP (·.kind == .sort)
def termCount (statements : List Statement) : Nat := statements.countP (·.kind == .term)
def assertionCount (statements : List Statement) : Nat :=
  (assertions (statements.map (·.kind))).length

/-- **A file, statement by statement**: the statements declare every entry of the tables, and each
entry is accepted, by `term` or by `assertion`, over the entries that are declared before it. -/
structure EachAccepted (tables : Tables) (statements : List Statement) : Prop where
  sorts : sortCount statements = tables.sorts.length
  terms : termCount statements = tables.terms.length
  assertions : assertionCount statements = tables.thms.length
  each : ∀ preceding statement following, statements = preceding ++ statement :: following →
    AcceptedAt term assertion tables (sortCount preceding) (termCount preceding)
      (assertionCount preceding) statement

variable {term assertion}

/-- What accepts more entries accepts more files. -/
theorem EachAccepted.imp {term' : Tables → TermEntry → List ProofCmd → Prop}
    {assertion' : Tables → ThmEntry → Bool → List ProofCmd → Prop}
    (terms : ∀ {declared entry codes}, term declared entry codes → term' declared entry codes)
    (assertions : ∀ {declared entry isAxiom codes}, assertion declared entry isAxiom codes →
      assertion' declared entry isAxiom codes) {statements : List Statement}
    (accepted : EachAccepted term assertion tables statements) :
    EachAccepted term' assertion' tables statements := by
  refine ⟨accepted.sorts, accepted.terms, accepted.assertions,
    fun preceding statement following split => ?_⟩
  have here := accepted.each preceding statement following split
  unfold AcceptedAt at here ⊢
  split at here
  · exact here
  · obtain ⟨entry, found, here⟩ := here
    exact ⟨entry, found, terms here⟩
  all_goals
    obtain ⟨entry, found, here⟩ := here
    exact ⟨entry, found, assertions here⟩

end Each

/-- What the machine accepts for a term, and for an axiom or a theorem. -/
abbrev TermChecked (declared : Tables) (entry : TermEntry) (codes : List ProofCmd) : Prop :=
  checkTermDecl declared entry codes = true
abbrev AssertionChecked (declared : Tables) (entry : ThmEntry) (isAxiom : Bool)
    (codes : List ProofCmd) : Prop :=
  checkAssertion declared entry codes isAxiom = true

/-- The machine checks the first statement and goes on after the entry that it declares. -/
theorem verifyFrom_cons {statement : Statement} {statements : List Statement} {s t T : Nat} :
    verifyFrom tables s t T (statement :: statements) = true ↔
      AcceptedAt TermChecked AssertionChecked tables s t T statement ∧
        (statement.kind = .sort → s < tables.sorts.length) ∧
        verifyFrom tables (s + sortCount [statement]) (t + termCount [statement])
          (T + assertionCount [statement]) statements = true := by
  cases kind : statement.kind with
  | sort =>
    simp only [verifyFrom, kind, AcceptedAt, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff]
    simp [sortCount, termCount, assertionCount, assertions, kind, and_assoc, and_left_comm]
  | term =>
    simp only [verifyFrom, kind, AcceptedAt]
    cases tables.terms[t]? <;>
      simp [sortCount, termCount, assertionCount, assertions, kind, upTo]
  | axiomDecl | theoremDecl =>
    simp only [verifyFrom, kind, AcceptedAt]
    cases tables.thms[T]? <;>
      simp [sortCount, termCount, assertionCount, assertions, kind, upTo]

theorem verifyFrom_iff : ∀ (statements : List Statement) {s t T : Nat},
    verifyFrom tables s t T statements = true ↔
      (s + sortCount statements = tables.sorts.length ∧
        t + termCount statements = tables.terms.length ∧
        T + assertionCount statements = tables.thms.length) ∧
      ∀ preceding statement following, statements = preceding ++ statement :: following →
        AcceptedAt TermChecked AssertionChecked tables (s + sortCount preceding)
          (t + termCount preceding) (T + assertionCount preceding) statement
  | [], s, t, T => by
    simp [verifyFrom, sortCount, termCount, assertionCount, assertions, and_assoc]
  | first :: statements, s, t, T => by
    have grown (l : List Statement) :
        s + sortCount (first :: l) = s + sortCount [first] + sortCount l ∧
        t + termCount (first :: l) = t + termCount [first] + termCount l ∧
        T + assertionCount (first :: l) = T + assertionCount [first] + assertionCount l := by
      have both : assertions (first.kind :: l.map (·.kind)) =
          assertions [first.kind] ++ assertions (l.map (·.kind)) :=
        List.filterMap_append (l := [first.kind])
      simp only [sortCount, termCount, assertionCount, List.map_cons, List.map_nil, both,
        List.countP_cons, List.countP_nil, List.length_append]
      omega
    rw [verifyFrom_cons, verifyFrom_iff statements, (grown statements).1, (grown statements).2.1,
      (grown statements).2.2]
    constructor
    · rintro ⟨here, _, counts, later⟩
      refine ⟨counts, fun preceding statement following split => ?_⟩
      cases preceding with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj split
        exact here
      | cons other preceding =>
        obtain ⟨rfl, rest⟩ := List.cons.inj split
        rw [(grown preceding).1, (grown preceding).2.1, (grown preceding).2.2]
        exact later preceding statement following rest
    · rintro ⟨counts, all⟩
      refine ⟨all [] first statements rfl, fun kind => ?_, counts,
        fun preceding statement following split => ?_⟩
      · have one : sortCount [first] = 1 := by simp [sortCount, kind]
        omega
      · have later := all (first :: preceding) statement following (by rw [split, List.cons_append])
        rwa [(grown preceding).1, (grown preceding).2.1, (grown preceding).2.2] at later

/-- **A file is accepted exactly when each of its statements is**, over the entries declared before
it, and the statements declare all entries of the tables. So the statements can be checked in any
order, or at the same time. -/
theorem verify_iff {statements : List Statement} :
    verify tables statements = true ↔
      EachAccepted TermChecked AssertionChecked tables statements := by
  rw [verify, verifyFrom_iff]
  simp only [Nat.zero_add]
  exact ⟨fun ⟨⟨sorts, terms, assertions⟩, each⟩ => ⟨sorts, terms, assertions, each⟩,
    fun ⟨sorts, terms, assertions, each⟩ => ⟨⟨sorts, terms, assertions⟩, each⟩⟩

end Mettapedia.Languages.MM0.MeTTa.FileSoundness
