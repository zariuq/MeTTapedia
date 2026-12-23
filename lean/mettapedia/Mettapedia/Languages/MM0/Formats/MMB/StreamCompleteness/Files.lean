module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Bodies

/-!
# Which files have accepted proof streams

`verify` accepts a file only if it accepts each statement over the entries that the statements before it declare. Two
theorems say when there are such streams.

* `exists_streams_iff`: for given tables and given kinds of statements, there are proof streams with which `verify` accepts
  the file exactly if the declarations are justified in this order (`FileJustified`). So each term is admissible, each
  definition has an admissible body, each axiom and each theorem is an admissible statement, and each theorem has a
  derivation, always over the entries before it.
* `extends_iff`: if `verify` accepts a file, then a statement can be added as a theorem exactly if it is justified over the
  tables of the file.

The tables of an accepted file are `Admitted` (`admitted_of_verify`), so this and the theorems on one statement apply to
them. Their entries can be read and have descriptors that the machine loads (`Described`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open MeTTa.FileSoundness
  (Readable upTo AcceptedAt EachAccepted TermChecked AssertionChecked sortCount termCount assertionCount assertions
    verify_iff verify_runs)

variable {tables : Tables} {statements : List Statement} {statement : Statement}

/-! ## More sorts -/

/-- Arguments that load over some sorts load in the same way when there are more sorts. -/
theorem loadArgs_mono {known known' : List SortInfo}
    (more : ∀ (s : Nat) (info : SortInfo), known[s]? = some info → known'[s]? = some info) {args : List ExprType}
    {loaded : State}
    (initialized : loadArgs known args = some loaded) : loadArgs known' args = some loaded := by
  unfold loadArgs at initialized ⊢
  generalize (⟨[], [], [], [], 0, 0⟩ : State) = state at initialized ⊢
  generalize args.zipIdx = entries at initialized ⊢
  induction entries generalizing state with
  | nil => exact initialized
  | cons entry entries ih =>
    obtain ⟨type, position⟩ := entry
    rw [List.foldlM_cons] at initialized ⊢
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp initialized
    obtain ⟨info, found, step⟩ := Option.bind_eq_some_iff.mp first
    exact Option.bind_eq_some_iff.mpr ⟨next, Option.bind_eq_some_iff.mpr ⟨info, more _ _ found, step⟩, ih _ rest⟩

theorem loads_mono {known known' : List SortInfo}
    (more : ∀ (s : Nat) (info : SortInfo), known[s]? = some info → known'[s]? = some info) {args : List ExprType} (loads : (loadArgs known args).isSome) : (loadArgs known' args).isSome := by
  obtain ⟨loaded, initialized⟩ := Option.isSome_iff_exists.mp loads
  rw [loadArgs_mono more initialized]
  rfl

/-- An entry of the beginning of a list is an entry of the list. -/
theorem getElem?_of_take {α : Type} {l : List α} {n i : Nat} {a : α} (found : (l.take n)[i]? = some a) :
    l[i]? = some a := by
  rw [List.getElem?_take] at found
  split at found
  · exact found
  · cases found

/-! ## The last statement of a file -/

section Each

variable {term : Tables → TermEntry → List ProofCmd → Prop} {assertion : Tables → ThmEntry → Bool → List ProofCmd → Prop}

/-- The entries that some statements declare, if they are the first statements of a file. -/
abbrev declaredBy (tables : Tables) (statements : List Statement) : Tables :=
  upTo tables (sortCount statements) (termCount statements) (assertionCount statements)

theorem counts_append (before after : List Statement) :
    sortCount (before ++ after) = sortCount before + sortCount after ∧
      termCount (before ++ after) = termCount before + termCount after ∧
      assertionCount (before ++ after) = assertionCount before + assertionCount after := by
  simp [sortCount, termCount, assertionCount, assertions, List.countP_append]

/-- A statement is accepted over the first entries of the tables as it is over all of them, if its own entry is there. -/
theorem acceptedAt_upTo {s t T s' t' T' : Nat} (sorts : s ≤ s') (terms : t + termCount [statement] ≤ t')
    (thms : T + assertionCount [statement] ≤ T') :
    AcceptedAt term assertion (upTo tables s' t' T') s t T statement ↔ AcceptedAt term assertion tables s t T statement := by
  have same : upTo (upTo tables s' t' T') s t T = upTo tables s t T := by
    simp [upTo, List.take_take, Nat.min_eq_left sorts, Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) terms),
      Nat.min_eq_left (Nat.le_trans (Nat.le_add_right _ _) thms)]
  cases kind : statement.kind with
  | sort => simp [AcceptedAt, kind]
  | term =>
    have inside : t < t' := by simpa [termCount, kind] using terms
    simp [AcceptedAt, kind, same, show (upTo tables s' t' T').terms[t]? = tables.terms[t]? from
      List.getElem?_take_of_lt inside]
  | axiomDecl | theoremDecl =>
    have inside : T < T' := by simpa [assertionCount, assertions, kind] using thms
    simp [AcceptedAt, kind, same, show (upTo tables s' t' T').thms[T]? = tables.thms[T]? from
      List.getElem?_take_of_lt inside]

/-- **A file with one more statement**: the statements before the last one are a file for the entries that they declare, and
the last one is accepted over these. -/
theorem eachAccepted_concat :
    EachAccepted term assertion tables (statements ++ [statement]) ↔
      EachAccepted term assertion (declaredBy tables statements) statements ∧
        AcceptedAt term assertion tables (sortCount statements) (termCount statements) (assertionCount statements)
          statement ∧
        sortCount (statements ++ [statement]) = tables.sorts.length ∧
        termCount (statements ++ [statement]) = tables.terms.length ∧
        assertionCount (statements ++ [statement]) = tables.thms.length := by
  have counts := counts_append statements [statement]
  have within {preceding following : List Statement} {other : Statement}
      (split : statements = preceding ++ other :: following) :
      AcceptedAt term assertion (declaredBy tables statements) (sortCount preceding) (termCount preceding)
          (assertionCount preceding) other ↔
        AcceptedAt term assertion tables (sortCount preceding) (termCount preceding) (assertionCount preceding) other := by
    have first := counts_append preceding (other :: following)
    have second := counts_append [other] following
    rw [List.singleton_append] at second
    rw [← split] at first
    exact acceptedAt_upTo (by omega) (by omega) (by omega)
  constructor
  · rintro ⟨sorts, terms, assertions, each⟩
    refine ⟨⟨?_, ?_, ?_, fun preceding other following split => (within split).mpr
      (each preceding other (following ++ [statement]) (by simp [split]))⟩, each statements statement [] rfl, sorts, terms,
      assertions⟩
    · simp only [upTo, List.length_take]; omega
    · simp only [upTo, List.length_take]; omega
    · simp only [upTo, List.length_take]; omega
  · rintro ⟨first, last, sorts, terms, assertions⟩
    refine ⟨sorts, terms, assertions, fun preceding other following split => ?_⟩
    rcases List.eq_nil_or_concat following with rfl | ⟨following, final, rfl⟩
    · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
      cases same
      exact last
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
      obtain ⟨before, same⟩ := List.append_inj' split rfl
      cases same
      exact (within before).mp (first.each preceding other following before)

end Each

/-! ## The tables of an accepted file -/

/-- **Every entry of the tables can be read, and the machine loads its descriptors.** The kernel's declarations do not
show the second: a descriptor may name a rank that no argument has, or give a bound argument a rank that is not its own. -/
structure Described (tables : Tables) : Prop where
  readable : Readable tables
  /-- The result of a term has the sort of the term and is not a bound variable. -/
  results : ∀ entry ∈ tables.terms, entry.ret.sort = entry.sort ∧ entry.ret.bound = false
  terms : ∀ entry ∈ tables.terms, (loadArgs tables.sorts (entry.args ++ [entry.ret])).isSome
  theorems : ∀ entry ∈ tables.thms, (loadArgs tables.sorts entry.args).isSome

/-- The arguments of a term load without its result. -/
theorem Described.arguments (described : Described tables) {entry : TermEntry} (member : entry ∈ tables.terms) :
    (loadArgs tables.sorts entry.args).isSome := by
  obtain ⟨loaded, initialized⟩ := Option.isSome_iff_exists.mp (described.terms entry member)
  rw [MeTTa.MMBExecution.validated_return_initializes_arguments _ _ _ _ initialized (described.results entry member).2]
  rfl

/-- The machine loads the descriptors of each entry that an accepted file declares. -/
theorem descriptors_of_accepted (statements : List Statement) : ∀ {tables : Tables},
    EachAccepted TermChecked AssertionChecked tables statements →
      (∀ entry ∈ tables.terms, (entry.ret.sort = entry.sort ∧ entry.ret.bound = false) ∧
        (loadArgs tables.sorts (entry.args ++ [entry.ret])).isSome) ∧
        ∀ entry ∈ tables.thms, (loadArgs tables.sorts entry.args).isSome := by
  induction statements using List.reverseRecOn with
  | nil =>
    intro tables accepted
    have terms : tables.terms = [] := List.eq_nil_of_length_eq_zero accepted.terms.symm
    have thms : tables.thms = [] := List.eq_nil_of_length_eq_zero accepted.assertions.symm
    simp [terms, thms]
  | append_singleton statements statement ih =>
    intro tables accepted
    obtain ⟨first, last, _, terms, assertions⟩ := eachAccepted_concat.mp accepted
    have before := ih first
    have counts := counts_append statements [statement]
    have more : ∀ s info, (declaredBy tables statements).sorts[s]? = some info → tables.sorts[s]? = some info :=
      fun _ _ => getElem?_of_take
    constructor
    · intro entry member
      obtain ⟨t, found⟩ := List.getElem?_of_mem member
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rcases Nat.lt_or_ge t (termCount statements) with old | new
      · obtain ⟨result, loads⟩ :=
          before.1 entry (List.mem_of_getElem? ((List.getElem?_take_of_lt old).trans found))
        exact ⟨result, loads_mono more loads⟩
      · cases kind : statement.kind with
        | term =>
          have one : termCount [statement] = 1 := by simp [termCount, kind]
          obtain rfl : t = termCount statements := by omega
          simp only [AcceptedAt, kind] at last
          obtain ⟨entry', found', checked⟩ := last
          obtain rfl := Option.some.inj (found.symm.trans found')
          obtain ⟨_, result, loads⟩ := checkTermDecl_head checked
          exact ⟨result, loads_mono more loads⟩
        | sort | axiomDecl | theoremDecl =>
          have none : termCount [statement] = 0 := by simp [termCount, kind]
          omega
    · intro entry member
      obtain ⟨T, found⟩ := List.getElem?_of_mem member
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rcases Nat.lt_or_ge T (assertionCount statements) with old | new
      · exact loads_mono more
          (before.2 entry (List.mem_of_getElem? ((List.getElem?_take_of_lt old).trans found)))
      · cases kind : statement.kind with
        | axiomDecl | theoremDecl =>
          have one : assertionCount [statement] = 1 := by simp [assertionCount, MeTTa.FileSoundness.assertions, kind]
          obtain rfl : T = assertionCount statements := by omega
          simp only [AcceptedAt, kind] at last
          obtain ⟨entry', found', checked⟩ := last
          obtain rfl := Option.some.inj (found.symm.trans found')
          obtain ⟨loaded, _, _, _, _, initialized, _⟩ := MeTTa.DeclarationSoundness.checkAssertion_accepted checked
          exact loads_mono more (by rw [initialized]; rfl)
        | sort | term =>
          have none : assertionCount [statement] = 0 := by simp [assertionCount, MeTTa.FileSoundness.assertions, kind]
          omega

/-- The entries of an accepted file can be read, and their descriptors load. -/
theorem described_of_verify (accepted : verify tables statements = true) : Described tables := by
  obtain ⟨_, _, _, _, readable, _⟩ := verify_runs accepted
  have loads := descriptors_of_accepted statements (verify_iff.mp accepted)
  exact ⟨readable, fun entry member => (loads.1 entry member).1, fun entry member => (loads.1 entry member).2, loads.2⟩

/-- **The tables of an accepted file hold the declarations of an admitted theory.** -/
theorem admitted_of_verify (accepted : verify tables statements = true) : Admitted tables := by
  obtain ⟨admissions, theory, runs, represents, readable, _⟩ := verify_runs accepted
  have described := described_of_verify accepted
  exact ⟨⟨admissions, theory, runs, represents⟩, readable, fun _ member => described.arguments member,
    described.theorems⟩

/-! ## Whole files -/

/-- What is asked of one statement: the entry that it declares is justified over the entries before it. -/
abbrev JustifiedAt (tables : Tables) (s t T : Nat) (kind : StatementKind) : Prop :=
  AcceptedAt (fun declared entry _ => TermJustified declared entry)
    (fun declared entry isAxiom _ => Justified declared entry isAxiom) tables s t T ⟨kind, []⟩

/-- **The declarations of a file are justified**: statements of these kinds declare every entry of the tables, and each
entry is justified over the entries before it. -/
def FileJustified (tables : Tables) (kinds : List StatementKind) : Prop :=
  EachAccepted (fun declared entry _ => TermJustified declared entry)
    (fun declared entry isAxiom _ => Justified declared entry isAxiom) tables (kinds.map fun kind => ⟨kind, []⟩)

/-- **One statement has an accepted stream exactly if its entry is justified** over the entries before it. -/
theorem exists_stream_at {s t T : Nat} (admitted : Admitted (upTo tables s t T)) (kind : StatementKind) :
    (∃ proof, AcceptedAt TermChecked AssertionChecked tables s t T ⟨kind, proof⟩) ↔ JustifiedAt tables s t T kind := by
  cases kind with
  | sort => simp [AcceptedAt]
  | term =>
    constructor
    · rintro ⟨proof, entry, found, checked⟩
      exact ⟨entry, found, (term_accepted_iff_justified admitted).mp ⟨proof, checked⟩⟩
    · rintro ⟨entry, found, justified⟩
      obtain ⟨proof, checked⟩ := (term_accepted_iff_justified admitted).mpr justified
      exact ⟨proof, entry, found, checked⟩
  | axiomDecl | theoremDecl =>
    constructor
    · rintro ⟨proof, entry, found, checked⟩
      exact ⟨entry, found, (accepted_iff_justified admitted).mp ⟨proof, checked⟩⟩
    · rintro ⟨entry, found, justified⟩
      obtain ⟨proof, checked⟩ := (accepted_iff_justified admitted).mpr justified
      exact ⟨proof, entry, found, checked⟩

/-- The numbers of the entries that are declared depend only on the kinds of the statements. -/
theorem counts_kinds (statements : List Statement) :
    let bare : List Statement := (statements.map (·.kind)).map fun kind => ⟨kind, []⟩
    sortCount bare = sortCount statements ∧ termCount bare = termCount statements ∧
      assertionCount bare = assertionCount statements := by
  simp [sortCount, termCount, assertionCount, List.countP_map, Function.comp_def]

/-- **There are streams with which `verify` accepts a file exactly if its declarations are justified.** -/
theorem exists_streams_iff (kinds : List StatementKind) : ∀ {tables : Tables},
    (∃ statements : List Statement, statements.map (·.kind) = kinds ∧ verify tables statements = true) ↔
      FileJustified tables kinds := by
  induction kinds using List.reverseRecOn with
  | nil =>
    intro tables
    simp only [List.map_eq_nil_iff, exists_eq_left, verify_iff, FileJustified, List.map_nil]
    exact ⟨fun ⟨sorts, terms, assertions, _⟩ => ⟨sorts, terms, assertions, by simp⟩,
      fun ⟨sorts, terms, assertions, _⟩ => ⟨sorts, terms, assertions, by simp⟩⟩
  | append_singleton kinds kind ih =>
    intro tables
    -- a file with one more statement, on both sides
    have whole (statements : List Statement) (same : statements.map (·.kind) = kinds) :
        FileJustified tables (kinds ++ [kind]) ↔ FileJustified (declaredBy tables statements) kinds ∧
          JustifiedAt tables (sortCount statements) (termCount statements) (assertionCount statements) kind ∧
          sortCount (statements ++ [⟨kind, []⟩]) = tables.sorts.length ∧
          termCount (statements ++ [⟨kind, []⟩]) = tables.terms.length ∧
          assertionCount (statements ++ [⟨kind, []⟩]) = tables.thms.length := by
      subst same
      obtain ⟨sorts, terms, assertions⟩ := counts_kinds statements
      simp only [FileJustified, List.map_append, List.map_cons, List.map_nil, eachAccepted_concat, counts_append, declaredBy,
        sorts, terms, assertions]
    have number (statements : List Statement) (proof : List ProofCmd) :
        sortCount (statements ++ [⟨kind, proof⟩]) = sortCount (statements ++ [⟨kind, []⟩]) ∧
          termCount (statements ++ [⟨kind, proof⟩]) = termCount (statements ++ [⟨kind, []⟩]) ∧
          assertionCount (statements ++ [⟨kind, proof⟩]) = assertionCount (statements ++ [⟨kind, []⟩]) := by
      simp [sortCount, termCount, assertionCount]
    constructor
    · rintro ⟨statements', split, accepted⟩
      obtain ⟨statements, last, rfl, same, final⟩ := List.map_eq_append_iff.mp split
      obtain ⟨⟨kind', proof⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.mp final
      obtain ⟨first, here, counts⟩ := eachAccepted_concat.mp (verify_iff.mp accepted)
      have before := verify_iff.mpr first
      rw [(number statements proof).1, (number statements proof).2.1, (number statements proof).2.2] at counts
      exact (whole statements same).mpr
        ⟨ih.mp ⟨statements, same, before⟩, (exists_stream_at (admitted_of_verify before) kind').mp ⟨proof, here⟩, counts⟩
    · intro justified
      have bare : (kinds.map fun kind => (⟨kind, []⟩ : Statement)).map (·.kind) = kinds := by simp [Function.comp_def]
      obtain ⟨statements, same, before⟩ := ih.mpr ((whole _ bare).mp justified).1
      obtain ⟨_, here, counts⟩ := (whole statements same).mp justified
      have numbers := counts_kinds statements
      simp only [same] at numbers
      rw [declaredBy, numbers.1, numbers.2.1, numbers.2.2] at before
      obtain ⟨proof, accepted⟩ := (exists_stream_at (admitted_of_verify before) kind).mpr here
      rw [← (number statements proof).1, ← (number statements proof).2.1, ← (number statements proof).2.2] at counts
      exact ⟨statements ++ [⟨kind, proof⟩], by simp [same],
        verify_iff.mpr (eachAccepted_concat.mpr ⟨verify_iff.mp before, accepted, counts⟩)⟩

/-- **A statement can be added to an accepted file as a theorem exactly if it is justified over the tables of the file**, so
exactly if the machine loads its arguments, the kernel admits it as a statement, and it has a derivation. -/
theorem extends_iff (accepted : verify tables statements = true) (entry : ThmEntry) :
    (∃ proof, verify { tables with thms := tables.thms ++ [entry] } (statements ++ [⟨.theoremDecl, proof⟩]) = true) ↔
      Justified tables entry false := by
  have before := verify_iff.mp accepted
  have declared : declaredBy { tables with thms := tables.thms ++ [entry] } statements = tables := by
    simp [declaredBy, upTo, before.sorts, before.terms, before.assertions]
  rw [← accepted_iff_justified (admitted_of_verify accepted)]
  refine exists_congr fun proof => ?_
  have last : AcceptedAt TermChecked AssertionChecked { tables with thms := tables.thms ++ [entry] } (sortCount statements)
      (termCount statements) (assertionCount statements) ⟨.theoremDecl, proof⟩ ↔
        checkAssertion tables entry proof false = true := by
    simp only [AcceptedAt]
    rw [show upTo { tables with thms := tables.thms ++ [entry] } (sortCount statements) (termCount statements)
      (assertionCount statements) = tables from declared, before.assertions]
    simp [show (StatementKind.theoremDecl == StatementKind.axiomDecl) = false from rfl]
  obtain ⟨sorts, terms, assertions⟩ := counts_append statements [⟨.theoremDecl, proof⟩]
  rw [verify_iff, eachAccepted_concat, declared, last, sorts, terms, assertions, before.sorts, before.terms,
    before.assertions]
  simp [before, sortCount, termCount, assertionCount, MeTTa.FileSoundness.assertions]

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
