module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Files
public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Restriction

/-!
# The files with accepted proof streams are the admitted theories

The kernel admits a theory declaration by declaration (`Theory.Runs`): a term in a well-formed context, a definition with an
admissible body, an axiom that is an admissible statement, and a theorem with a proof from the declarations before it.
`exists_streams_iff_runs`: **there are proof streams with which `verify` accepts given tables exactly if the tables hold the
declarations of an admitted theory**, with one statement for each admission.

Two conditions are about the tables alone, because the declarations of the kernel do not show them.

* `InOrder`: the sorts, the terms and the assertions are numbered in the order of their admission. A file has no other
  numbers.
* `Described`: every entry can be read, and the machine loads its descriptors.

The theorem follows a theory and a file at the same time. `Progress` relates them between two statements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open Statements (arityOf)
open MeTTa.StreamReading (terms termDeclaration)
open MeTTa.DeclarationSoundness (sorts Allowed)
open MeTTa.FileSoundness
  (upTo Represents Readable definitions theorems lookup_insert take_succ_of_getElem? sortCount termCount assertionCount
    AcceptedAt TermChecked AssertionChecked verifyFrom_cons termDecl_primitive termDecl_definition)

variable {tables : Tables} {theory final : Theory} {admissions : List Admission} {s t T : Nat}

/-! ## Admissions in the order of a file -/

/-- The kind of the statement that makes an admission. -/
def statementKind : Admission → StatementKind
  | .sort .. => .sort
  | .term .. | .definition .. => .term
  | .axiomDecl .. => .axiomDecl
  | .theoremDecl .. => .theoremDecl

/-- **The numbers of the declarations follow the order of the admissions**, after `s` sorts, `t` terms and `T`
assertions. -/
inductive InOrder : Nat → Nat → Nat → List Admission → Prop where
  | nil {s t T : Nat} : InOrder s t T []
  | sort {s t T : Nat} {info : SortInfo} {later : List Admission} :
      InOrder (s + 1) t T later → InOrder s t T (.sort s info :: later)
  | term {s t T : Nat} {declaration : TermDecl} {later : List Admission} :
      InOrder s (t + 1) T later → InOrder s t T (.term t declaration :: later)
  | definition {s t T : Nat} {declaration : TermDecl} {body : Definition.Body} {later : List Admission} :
      InOrder s (t + 1) T later → InOrder s t T (.definition t declaration body :: later)
  | axiomDecl {s t T : Nat} {declaration : TheoremDecl} {later : List Admission} :
      InOrder s t (T + 1) later → InOrder s t T (.axiomDecl T declaration :: later)
  | theoremDecl {s t T : Nat} {declaration : TheoremDecl} {dummies : List Nat} {proof : ProofWitness}
      {later : List Admission} :
      InOrder s t (T + 1) later → InOrder s t T (.theoremDecl T declaration dummies proof :: later)

/-- **Between two statements of a file**: the theory that is admitted so far has the first entries of the tables. -/
structure Progress (tables : Tables) (theory : Theory) (s t T : Nat) : Prop where
  runs : ∃ earlier, Theory.Runs {} earlier theory
  represents : Represents theory (upTo tables s t T)
  readable : Readable (upTo tables s t T)
  sorts : s ≤ tables.sorts.length
  terms : t ≤ tables.terms.length
  thms : T ≤ tables.thms.length

namespace Progress

/-- Before the first statement the theory is empty. -/
theorem start (tables : Tables) : Progress tables {} 0 0 0 where
  runs := ⟨[], .nil _⟩
  represents := ⟨funext fun _ => by simp [MeTTa.DeclarationSoundness.sorts, upTo, Theory.sortSignature],
    funext fun _ => by simp [MeTTa.StreamReading.terms, upTo, Theory.termSignature],
    funext fun _ => by simp [definitions, upTo, Theory.definitionSignature],
    funext fun _ => by simp [theorems, upTo, Theory.theoremSignature]⟩
  readable := ⟨fun _ _ found => by simp [upTo] at found, fun _ _ found => by simp [upTo] at found,
    fun _ _ found => by simp [upTo] at found⟩
  sorts := Nat.zero_le _
  terms := Nat.zero_le _
  thms := Nat.zero_le _

theorem valid (progress : Progress tables theory s t T) : theory.WellFormed := by
  obtain ⟨_, runs⟩ := progress.runs
  exact runs.wellFormed Theory.empty_wellFormed

/-- The arguments of an entry whose declaration is admitted load over the sorts before it. -/
theorem loads (progress : Progress tables theory s t T) {args : List ExprType}
    (formed : ∀ type ∈ args, ∃ info, theory.sortSignature type.sort = some info)
    (whole : (loadArgs tables.sorts args).isSome) : (loadArgs (upTo tables s t T).sorts args).isSome :=
  loads_restrict (fun _ _ => getElem?_of_take) (fun type member => by
    have known := formed type member
    rwa [progress.represents.sorts] at known) whole

/-- The entries before a statement are the tables of an admitted theory. -/
theorem admitted (progress : Progress tables theory s t T) (described : Described tables) :
    Admitted (upTo tables s t T) := by
  obtain ⟨earlier, runs⟩ := progress.runs
  refine ⟨⟨earlier, theory, runs, progress.represents⟩, progress.readable, fun entry member => ?_,
    fun entry member => ?_⟩
  · obtain ⟨i, found⟩ := List.getElem?_of_mem member
    have admissible := progress.valid.terms i (termDeclaration entry)
      (by rw [progress.represents.terms]; simp [MeTTa.StreamReading.terms, found])
    exact progress.loads (fun type member => declared_sorts admissible.context member)
      (described.arguments (List.mem_of_mem_take member))
  · obtain ⟨i, found⟩ := List.getElem?_of_mem member
    obtain ⟨declaration, read⟩ := progress.readable.theorems i entry found
    have admissible := progress.valid.theorems i declaration
      (by rw [progress.represents.theorems]; simp [MeTTa.FileSoundness.theorems, found, read])
    have formed := admissible.context
    rw [declared_arguments read] at formed
    exact progress.loads (fun type member => declared_sorts formed member)
      (described.theorems entry (List.mem_of_mem_take member))

/-- The terms before a statement have the same arities among them as in the whole tables. -/
theorem arities (progress : Progress tables theory s t T) (i : Nat) (declaration : TermDecl)
    (known : theory.termSignature i = some declaration) :
    arityOf (tables.terms.take t) i = arityOf tables.terms i := by
  rw [progress.represents.terms] at known
  obtain ⟨entry, found, _⟩ := Option.map_eq_some_iff.mp known
  have listed : (tables.terms.take t)[i]? = some entry := found
  rw [arityOf, arityOf, listed, getElem?_of_take listed]

theorem runs_after (progress : Progress tables theory s t T) {admission : Admission}
    (authorized : Admission.Authorized theory admission) :
    ∃ earlier, Theory.Runs {} earlier (Admission.insert theory admission) := by
  obtain ⟨earlier, runs⟩ := progress.runs
  exact ⟨_, runs.append (.cons (.intro authorized) (.nil _))⟩

/-! ### The next statement -/

theorem addSort (progress : Progress tables theory s t T) {info : SortInfo} (found : tables.sorts[s]? = some info)
    (authorized : Admission.Authorized theory (.sort s info)) :
    Progress tables (Admission.insert theory (.sort s info)) (s + 1) t T := by
  obtain ⟨grown, length⟩ := take_succ_of_getElem? found
  have added := progress.represents.addSort info
  rw [length, ← grown] at added
  refine ⟨progress.runs_after authorized, added, ?_, (List.getElem?_eq_some_iff.mp found).1, progress.terms, progress.thms⟩
  rw [upTo, grown]
  exact progress.readable.addSort _

theorem addTerm (progress : Progress tables theory s t T) {entry : TermEntry} (found : tables.terms[t]? = some entry)
    (undefined : entry.value = none) (returns : entry.ret.deps ⊆ Finset.range (Statements.boundPositions entry.args).length)
    (authorized : Admission.Authorized theory (.term t (termDeclaration entry))) :
    Progress tables (Admission.insert theory (.term t (termDeclaration entry))) s (t + 1) T := by
  obtain ⟨grown, length⟩ := take_succ_of_getElem? found
  have read := termDecl_primitive (declared := tables.terms.take t) undefined
  have added := progress.represents.addPrimitive progress.readable read
  rw [length, ← grown] at added
  refine ⟨progress.runs_after authorized, added, ?_, progress.sorts, (List.getElem?_eq_some_iff.mp found).1, progress.thms⟩
  rw [upTo, grown]
  exact progress.readable.addTerm returns read

theorem addDefinition (progress : Progress tables theory s t T) {entry : TermEntry} {body : Definition.Body}
    (found : tables.terms[t]? = some entry)
    (read : Statements.termDecl (tables.terms.take t) entry = some (termDeclaration entry, some body))
    (returns : entry.ret.deps ⊆ Finset.range (Statements.boundPositions entry.args).length)
    (authorized : Admission.Authorized theory (.definition t (termDeclaration entry) body)) :
    Progress tables (Admission.insert theory (.definition t (termDeclaration entry) body)) s (t + 1) T := by
  obtain ⟨grown, length⟩ := take_succ_of_getElem? found
  have added := progress.represents.addDefinition progress.readable read
  rw [length, ← grown] at added
  refine ⟨progress.runs_after authorized, added, ?_, progress.sorts, (List.getElem?_eq_some_iff.mp found).1, progress.thms⟩
  rw [upTo, grown]
  exact progress.readable.addTerm returns read

theorem addAxiom (progress : Progress tables theory s t T) {entry : ThmEntry} {declaration : TheoremDecl}
    (found : tables.thms[T]? = some entry)
    (read : Statements.theoremDecl (tables.terms.take t) entry = some declaration)
    (authorized : Admission.Authorized theory (.axiomDecl T declaration)) :
    Progress tables (Admission.insert theory (.axiomDecl T declaration)) s t (T + 1) := by
  obtain ⟨grown, length⟩ := take_succ_of_getElem? found
  have added := progress.represents.addAxiom read
  rw [length, ← grown] at added
  refine ⟨progress.runs_after authorized, added, ?_, progress.sorts, progress.terms, (List.getElem?_eq_some_iff.mp found).1⟩
  rw [upTo, grown]
  exact progress.readable.addAssertion read

theorem addTheorem (progress : Progress tables theory s t T) {entry : ThmEntry} {declaration : TheoremDecl}
    {dummies : List Nat} {proof : ProofWitness} (found : tables.thms[T]? = some entry)
    (read : Statements.theoremDecl (tables.terms.take t) entry = some declaration)
    (authorized : Admission.Authorized theory (.theoremDecl T declaration dummies proof)) :
    Progress tables (Admission.insert theory (.theoremDecl T declaration dummies proof)) s t (T + 1) := by
  obtain ⟨grown, length⟩ := take_succ_of_getElem? found
  have added := progress.represents.addTheorem read dummies proof
  rw [length, ← grown] at added
  refine ⟨progress.runs_after authorized, added, ?_, progress.sorts, progress.terms, (List.getElem?_eq_some_iff.mp found).1⟩
  rw [upTo, grown]
  exact progress.readable.addAssertion read

/-! ### The entry of an admitted declaration is justified -/

theorem term_justified (progress : Progress tables theory s t T) (described : Described tables) {entry : TermEntry}
    (found : tables.terms[t]? = some entry)
    (admissible : TermDecl.Admissible theory.sortSignature (termDeclaration entry))
    (body : ∀ value, entry.value = some value → ∃ body,
      Statements.termDecl (tables.terms.take t) entry = some (termDeclaration entry, some body) ∧
        Definition.AdmissibleBody theory.sortSignature theory.termSignature (termDeclaration entry) body) :
    JustifiedAt tables s t T .term := by
  have listed := List.mem_of_getElem? found
  obtain ⟨info, known, notPure⟩ := admissible.result
  refine ⟨entry, found, ⟨⟨info, ?_, notPure⟩, described.results entry listed, ?_, fun value defined => ?_⟩⟩
  · rwa [progress.represents.sorts] at known
  · refine progress.loads (fun type member => ?_) (described.terms entry listed)
    rcases List.mem_append.mp member with argument | result
    · exact declared_sorts admissible.context argument
    · obtain rfl := List.mem_singleton.mp result
      exact ⟨info, (described.results entry listed).1 ▸ known⟩
  · have found := body value defined
    rwa [progress.represents.sorts, progress.represents.terms] at found

theorem assertion_justified (progress : Progress tables theory s t T) (described : Described tables) {entry : ThmEntry}
    {declaration : TheoremDecl} (found : tables.thms[T]? = some entry)
    (read : Statements.theoremDecl (tables.terms.take t) entry = some declaration)
    (admissible : declaration.Admissible theory.sortSignature theory.termSignature) {isAxiom : Bool}
    (derivable : isAxiom = false → ∃ dummies : List Nat, (∀ sort ∈ dummies, Allowed theory.sortSignature sort) ∧
      Derives theory.termSignature theory.definitionSignature theory.theoremSignature
        (declaration.arguments ++ dummies.map Binder.bound) declaration.hypotheses declaration.conclusion) :
    Justified (upTo tables s t T) entry isAxiom := by
  have formed := admissible.context
  rw [declared_arguments read] at formed
  refine ⟨progress.loads (fun type member => declared_sorts formed member)
    (described.theorems entry (List.mem_of_getElem? found)), declaration, read, ?_, fun isTheorem => ?_⟩
  · rwa [progress.represents.sorts, progress.represents.terms] at admissible
  · have derived := derivable isTheorem
    rwa [progress.represents.sorts, progress.represents.terms, progress.represents.definitions,
      progress.represents.theorems] at derived

/-- An admitted statement is read from the terms before it as from the whole tables. -/
theorem read_before (progress : Progress tables theory s t T) {entry : ThmEntry} {declaration : TheoremDecl}
    (read : Statements.theoremDecl tables.terms entry = some declaration)
    (admissible : declaration.Admissible theory.sortSignature theory.termSignature) :
    Statements.theoremDecl (tables.terms.take t) entry = some declaration := by
  obtain ⟨sort, _, typed, _⟩ := admissible.conclusion
  refine theoremDecl_restrict progress.arities read ⟨sort, typed⟩ fun h member => ?_
  obtain ⟨sort, _, typed, _⟩ := admissible.hypotheses h member
  exact ⟨sort, typed⟩

end Progress

/-! ## From a theory to a file -/

/-- One statement, and then the others. -/
theorem streams_cons {kind : StatementKind} {kinds : List StatementKind} (admitted : Admitted (upTo tables s t T))
    (justified : JustifiedAt tables s t T kind) (inside : kind = .sort → s < tables.sorts.length)
    (others : ∃ statements : List Statement, statements.map (·.kind) = kinds ∧
      verifyFrom tables (s + sortCount [⟨kind, []⟩]) (t + termCount [⟨kind, []⟩]) (T + assertionCount [⟨kind, []⟩])
        statements = true) :
    ∃ statements : List Statement, statements.map (·.kind) = kind :: kinds ∧
      verifyFrom tables s t T statements = true := by
  obtain ⟨statements, same, verified⟩ := others
  obtain ⟨proof, accepted⟩ := (exists_stream_at admitted kind).mpr justified
  refine ⟨⟨kind, proof⟩ :: statements, by simp [same], verifyFrom_cons.mpr ⟨accepted, inside, ?_⟩⟩
  simpa [sortCount, termCount, assertionCount] using verified

/-- A term that is admitted without a body gets none later. -/
theorem undefined_kept (runs : Theory.Runs theory admissions final) {i : Nat} {declaration : TermDecl}
    (known : theory.termSignature i = some declaration) (undefined : theory.definitionSignature i = none) :
    final.definitionSignature i = none := by
  induction runs with
  | nil => exact undefined
  | cons step _ ih =>
    refine ih (step.extends.terms _ _ known) ?_
    cases step with
    | intro authorized =>
      cases authorized with
      | sort | term | axiomDecl | theoremDecl => exact undefined
      | @definition index _ _ fresh _ _ _ =>
        have other : i ≠ index := by
          rintro rfl
          rw [known] at fresh
          cases fresh
        simpa [Theory.definitionSignature, Admission.insert, lookup_insert, other] using undefined

/-- **The remaining admissions have a file**, from the entries that are declared so far. -/
theorem streams_of_runs (described : Described tables) (whole : Represents final tables)
    (ordered : InOrder s t T admissions) : ∀ {theory : Theory}, Theory.Runs theory admissions final →
      Progress tables theory s t T → ∃ statements : List Statement,
        statements.map (·.kind) = admissions.map statementKind ∧ verifyFrom tables s t T statements = true := by
  induction ordered with
  | @nil s t T =>
    intro theory runs progress
    cases runs
    have sorts : s = tables.sorts.length := by
      refine Nat.le_antisymm progress.sorts (Nat.not_lt.mp fun inside => ?_)
      have same := congrFun (whole.sorts.symm.trans progress.represents.sorts) s
      simp [MeTTa.DeclarationSoundness.sorts, upTo, inside] at same
    have terms : t = tables.terms.length := by
      refine Nat.le_antisymm progress.terms (Nat.not_lt.mp fun inside => ?_)
      have same := congrFun (whole.terms.symm.trans progress.represents.terms) t
      simp [MeTTa.StreamReading.terms, upTo, inside] at same
    have thms : T = tables.thms.length := by
      refine Nat.le_antisymm progress.thms (Nat.not_lt.mp fun inside => ?_)
      have same := congrFun (whole.theorems.symm.trans progress.represents.theorems) T
      have found := List.getElem?_eq_getElem inside
      obtain ⟨declaration, read⟩ := described.readable.theorems T _ found
      simp [theorems, upTo, inside, read] at same
    exact ⟨[], rfl, by simp [verifyFrom, sorts, terms, thms]⟩
  | @sort s t T info later _ ih =>
    intro theory runs progress
    cases runs with
    | cons step runs =>
    cases step with
    | intro authorized =>
    have found : tables.sorts[s]? = some info := by
      have kept := runs.extends.sorts s info (by simp [Theory.sortSignature, Admission.insert])
      rwa [whole.sorts] at kept
    exact streams_cons (progress.admitted described) rfl (fun _ => (List.getElem?_eq_some_iff.mp found).1)
      (ih runs (progress.addSort found authorized))
  | @term s t T declaration later _ ih =>
    intro theory runs progress
    cases runs with
    | cons step runs =>
    cases step with
    | intro authorized =>
    have kept := runs.extends.terms t declaration (by simp [Theory.termSignature, Admission.insert])
    rw [whole.terms] at kept
    obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp kept
    have undefined : entry.value = none := by
      have none : definitions tables t = none := by
        rw [← whole.definitions]
        refine undefined_kept runs (declaration := termDeclaration entry)
          (by simp [Theory.termSignature, Admission.insert]) ?_
        change theory.definitionSignature t = none
        rw [progress.represents.definitions]
        simp [definitions, upTo]
      obtain ⟨body, read⟩ := described.readable.terms t entry found
      cases defined : entry.value with
      | none => rfl
      | some value =>
        obtain ⟨body, rfl⟩ := termDecl_definition defined read
        simp [definitions, found, read] at none
    have next := progress.addTerm found undefined (described.readable.returns t entry found) authorized
    cases authorized with
    | term unknown admissible =>
      exact streams_cons (progress.admitted described)
        (progress.term_justified described found admissible (by simp [undefined])) (fun impossible => nomatch impossible)
        (ih runs next)
  | @definition s t T declaration body later _ ih =>
    intro theory runs progress
    cases runs with
    | cons step runs =>
    cases step with
    | intro authorized =>
    have kept := runs.extends.terms t declaration (by simp [Theory.termSignature, Admission.insert])
    have defined := runs.extends.definitions t body (by simp [Theory.definitionSignature, Admission.insert])
    rw [whole.terms] at kept
    rw [whole.definitions] at defined
    obtain ⟨entry, found, rfl⟩ := Option.map_eq_some_iff.mp kept
    have admitted := authorized
    cases admitted with
    | definition _ _ admissible admitted =>
      have read : Statements.termDecl (tables.terms.take t) entry = some (termDeclaration entry, some body) := by
        obtain ⟨body', read⟩ := described.readable.terms t entry found
        obtain rfl : body' = some body := by simpa [definitions, found, read] using defined
        exact termDecl_restrict progress.arities read ⟨_, admitted.typed⟩
      exact streams_cons (progress.admitted described)
        (progress.term_justified described found admissible fun _ _ => ⟨body, read, admitted⟩)
        (fun impossible => nomatch impossible)
        (ih runs (progress.addDefinition found read (described.readable.returns t entry found) authorized))
  | @axiomDecl s t T declaration later _ ih =>
    intro theory runs progress
    cases runs with
    | cons step runs =>
    cases step with
    | intro authorized =>
    have kept := runs.extends.theorems T declaration (by simp [Theory.theoremSignature, Admission.insert])
    rw [whole.theorems] at kept
    obtain ⟨entry, found, read⟩ := Option.bind_eq_some_iff.mp kept
    have admitted := authorized
    cases admitted with
    | axiomDecl _ admissible =>
      have read := progress.read_before read admissible
      exact streams_cons (progress.admitted described)
        ⟨entry, found, progress.assertion_justified described found read admissible fun impossible =>
          absurd (show true = false from impossible) (by decide)⟩
        (fun impossible => nomatch impossible) (ih runs (progress.addAxiom found read authorized))
  | @theoremDecl s t T declaration dummies proof later _ ih =>
    intro theory runs progress
    cases runs with
    | cons step runs =>
    cases step with
    | intro authorized =>
    have kept := runs.extends.theorems T declaration (by simp [Theory.theoremSignature, Admission.insert])
    rw [whole.theorems] at kept
    obtain ⟨entry, found, read⟩ := Option.bind_eq_some_iff.mp kept
    have admitted := authorized
    cases admitted with
    | theoremDecl _ admissible allowed checked =>
      have read := progress.read_before read admissible
      exact streams_cons (progress.admitted described)
        ⟨entry, found, progress.assertion_justified described found read admissible fun _ =>
          ⟨dummies, allowed, checked.derives⟩⟩
        (fun impossible => nomatch impossible) (ih runs (progress.addTheorem found read authorized))

/-- **Every admitted theory has a file**: if described tables hold its declarations, numbered in the order of their
admission, then there are proof streams with which `verify` accepts the tables. -/
theorem exists_streams_of_runs (described : Described tables) (runs : Theory.Runs {} admissions theory)
    (ordered : InOrder 0 0 0 admissions) (represents : Represents theory tables) :
    ∃ statements : List Statement, statements.map (·.kind) = admissions.map statementKind ∧
      verify tables statements = true :=
  streams_of_runs described represents ordered runs (.start tables)

/-! ## From a file to a theory -/

/-- **The remaining statements make admissions**, one each, from the declarations so far. -/
theorem runs_of_streams (described : Described tables) : ∀ (statements : List Statement) {theory : Theory} {s t T : Nat},
    Progress tables theory s t T → verifyFrom tables s t T statements = true →
      ∃ admissions final, Theory.Runs theory admissions final ∧ InOrder s t T admissions ∧
        admissions.map statementKind = statements.map (·.kind) ∧ Represents final tables
  | [], theory, s, t, T, progress, verified => by
    simp only [verifyFrom, Bool.and_eq_true, beq_iff_eq] at verified
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := verified
    have represents := progress.represents
    simp only [upTo, List.take_length] at represents
    exact ⟨[], theory, .nil theory, .nil, rfl, represents⟩
  | ⟨kind, proof⟩ :: statements, theory, s, t, T, progress, verified => by
    obtain ⟨accepted, inside, verified⟩ := verifyFrom_cons.mp verified
    have follow {admission : Admission} (same : statementKind admission = kind)
        (authorized : Admission.Authorized theory admission)
        (order : ∀ {later : List Admission}, InOrder (s + sortCount [⟨kind, proof⟩]) (t + termCount [⟨kind, proof⟩])
          (T + assertionCount [⟨kind, proof⟩]) later → InOrder s t T (admission :: later))
        (next : Progress tables (Admission.insert theory admission) (s + sortCount [⟨kind, proof⟩])
          (t + termCount [⟨kind, proof⟩]) (T + assertionCount [⟨kind, proof⟩])) :
        ∃ admissions final, Theory.Runs theory admissions final ∧ InOrder s t T admissions ∧
          admissions.map statementKind = kind :: statements.map (·.kind) ∧ Represents final tables := by
      obtain ⟨admissions, final, runs, ordered, kinds, whole⟩ := runs_of_streams described statements next verified
      exact ⟨admission :: admissions, final, .cons (.intro authorized) runs, order ordered, by simp [same, kinds], whole⟩
    cases kind with
    | sort =>
      obtain ⟨info, found⟩ : ∃ info, tables.sorts[s]? = some info := ⟨_, List.getElem?_eq_getElem (inside rfl)⟩
      have authorized : Admission.Authorized theory (.sort s info) :=
        .sort (by rw [progress.represents.sorts]; simp [sorts, upTo])
      exact follow rfl authorized .sort (progress.addSort found authorized)
    | term =>
      obtain ⟨entry, found, checked⟩ := accepted
      have justified := (term_accepted_iff_justified (progress.admitted described)).mp ⟨proof, checked⟩
      have returns := described.readable.returns t entry found
      have admissible := (MeTTa.DeclarationSoundness.checkTermDecl_accepted checked).1.admissible
      have unknown : theory.termSignature t = none := by
        rw [progress.represents.terms]
        simp [terms, upTo]
      have undefined : theory.definitionSignature t = none := by
        rw [progress.represents.definitions]
        simp [definitions, upTo]
      rw [← progress.represents.sorts] at admissible
      cases value : entry.value with
      | none =>
        have authorized := Admission.Authorized.term unknown admissible
        exact follow rfl authorized .term (progress.addTerm found value returns authorized)
      | some commands =>
        obtain ⟨body, read, admitted⟩ := justified.body commands value
        rw [← progress.represents.sorts, ← progress.represents.terms] at admitted
        have authorized := Admission.Authorized.definition unknown undefined admissible admitted
        exact follow rfl authorized .definition (progress.addDefinition found read returns authorized)
    | axiomDecl =>
      obtain ⟨entry, found, checked⟩ := accepted
      obtain ⟨declaration, read, _, admissible⟩ := MeTTa.DeclarationSoundness.assertion_admissible checked
      rw [← progress.represents.sorts, ← progress.represents.terms] at admissible
      have unknown : theory.theoremSignature T = none := by
        rw [progress.represents.theorems]
        simp [theorems, upTo]
      have authorized := Admission.Authorized.axiomDecl unknown admissible
      exact follow rfl authorized .axiomDecl (progress.addAxiom found read authorized)
    | theoremDecl =>
      obtain ⟨entry, found, checked⟩ := accepted
      have unknown : theory.theoremSignature T = none := by
        rw [progress.represents.theorems]
        simp [theorems, upTo]
      obtain ⟨declaration, witness, read, authorized⟩ := MeTTa.FileSoundness.theorem_authorized progress.valid
        progress.represents progress.readable unknown checked
      exact follow rfl authorized .theoremDecl (progress.addTheorem found read authorized)

/-- **The files with accepted proof streams are the admitted theories.** For given tables and given kinds of statements,
there are proof streams with which `verify` accepts the file exactly if the entries can be read, their descriptors load, and
they are the declarations of a theory that the kernel admits in this order. -/
theorem exists_streams_iff_runs (kinds : List StatementKind) :
    (∃ statements : List Statement, statements.map (·.kind) = kinds ∧ verify tables statements = true) ↔
      Described tables ∧ ∃ admissions theory, Theory.Runs {} admissions theory ∧ InOrder 0 0 0 admissions ∧
        admissions.map statementKind = kinds ∧ Represents theory tables := by
  constructor
  · rintro ⟨statements, rfl, verified⟩
    have described := described_of_verify verified
    exact ⟨described, runs_of_streams described statements (.start tables) verified⟩
  · rintro ⟨described, admissions, theory, runs, ordered, rfl, represents⟩
    exact exists_streams_of_runs described runs ordered represents

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
