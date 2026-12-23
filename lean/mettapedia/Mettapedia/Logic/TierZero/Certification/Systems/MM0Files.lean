module

public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Theory
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Proofs
public import Mettapedia.Languages.MM0.MeTTa.Formats.MMB.FileSoundness

/-!
# MM0's binary files: an accepted file proves its theorems from its axioms

An MMB file has tables of sorts, terms and assertions, and a list of statements, each with a stream
of proof commands. The proof machine verifies the statements in order (`Formats.MMB.verify`). It is
MM0's own checker on MM0's own certificates, and this module judges it at the level of whole files.

* **The claim** is what a file states (`Contents`): its tables, and which of its statements are
  sorts, terms, axioms and theorems. **The certificate** is the list of statements with their proof
  streams.
* **What a file claims** (`Meaning`): the tables are the declarations of a well-formed theory of
  MM0's kernel, each of them declared by one statement, and every theorem is provable by MM0's three
  rules from the file's axioms alone. The theorems that a proof cites are eliminated; the
  definitions of the file may be unfolded. As for proof files of resolved declarations
  (`ProofFile.Meaning`), the arguments of a theorem are followed by dummy variables of sorts that
  MM0 admits for them.
* **Soundness** (`checker_sound`): whatever the tables and the streams are, a file that the machine
  accepts makes a true claim. The soundness of a single stream (`streamChecker_sound`) assumes that
  the tables agree with a kernel environment. Here nothing is assumed: the agreement follows from
  the acceptance of the statements before it (`FileSoundness.verify_runs`).
* **The clauses of the definition `MM0Proofs` check whole files** (`verify_iff_clauses`,
  `meaning_of_clauses`): the machine accepts a file exactly when the clauses accept the stream of
  each of its statements, over the entries of the tables that the statements before it declare.
* **Exact authority** (`checker_authority`): some proof streams are accepted for a file exactly if each
  of its declarations is justified by the ones before it (`StreamCompleteness.FileJustified`). `Meaning`
  does not speak of the order, so the checker is not complete for it (`checker_incomplete`): a theorem
  that stands before the axiom that it needs makes a true claim, and no proof streams are accepted for it.
* **Not proved here**: that the axioms of a file are those of a specification, which is the subject of
  `ProofFile`; and the reading of the tables from bytes.

Controls (`Controls`): a file with a definition whose body has a dummy variable is accepted, and its
theorem, proved by unfolding the definition, is provable from its one axiom. Refused are the same
file with a proof that cites the theorem itself, and a definition whose dummy escapes. If the axiom
is left out, the claim is false, and no proof streams at all are accepted for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.MM0.BinaryFile

open Mettapedia.Languages.MM0 Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.Kernel (Theory TheoremDecl Binder)
open MeTTa.StreamReading (terms)
open MeTTa.DeclarationSoundness (sorts)
open MeTTa.FileSoundness
  (definitions theorems assertions axiomTable Represents Readable EachAccepted verify_iff)
open MM0Proofs (Command accepts declared builds establishes)
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)
open ProofFile (DummySorts)

/-- What a file states, without its proofs: the tables, and the kinds of its statements in order. -/
structure Contents where
  tables : Tables
  kinds : List StatementKind

/-- The proof scope of a statement over the file's axioms alone: the terms and definitions of the
file, its axioms, the statement's arguments followed by `dummies`, and the statement's
hypotheses. -/
def Contents.scope (contents : Contents) (declaration : TheoremDecl) (dummies : List Nat) :
    Kernel.BorrowedProofCursor.Scope where
  signature := terms contents.tables
  definitions := definitions contents.tables
  theorems := axiomTable contents.tables contents.kinds
  context := declaration.arguments ++ dummies.map Binder.bound
  hypotheses := declaration.hypotheses

/-- **What a file claims.** -/
structure Meaning (contents : Contents) : Prop where
  /-- Its tables are the declarations of a well-formed theory. -/
  theory : ∃ theory : Theory, theory.WellFormed ∧ Represents theory contents.tables
  /-- Every entry of its tables describes a declaration. -/
  readable : Readable contents.tables
  /-- Every entry of its table of assertions is an axiom or a theorem of the file. -/
  complete : (assertions contents.kinds).length = contents.tables.thms.length
  /-- Every theorem is provable from the axioms of the file. -/
  provable : ∀ (T : Nat) (declaration : TheoremDecl), (assertions contents.kinds)[T]? = some false →
    theorems contents.tables T = some declaration →
    ∃ dummies, DummySorts (sorts contents.tables) dummies ∧
      (signature (contents.scope declaration dummies)).Provable declaration.conclusion

/-- **An accepted file makes a true claim.** -/
theorem meaning_of_accepted {tables : Tables} {statements : List Statement}
    (accepted : verify tables statements = true) : Meaning ⟨tables, statements.map (·.kind)⟩ := by
  obtain ⟨admissions, theory, runs, represents, readable, axioms⟩ :=
    MeTTa.FileSoundness.verify_runs accepted
  have justified := (ProofFile.runs_justified runs (ProofFile.justified_empty _) axioms).1
  refine ⟨⟨theory, runs.wellFormed Theory.empty_wellFormed, represents⟩, readable,
    (verify_iff.mp accepted).assertions, fun T declaration stated read => ?_⟩
  rcases justified T declaration (by rw [represents.theorems]; exact read) with assumed | derivable
  · rw [axiomTable, stated] at assumed
    cases assumed
  · obtain ⟨dummies, allowed, derived⟩ := derivable
    rw [represents.sorts] at allowed
    rw [represents.terms, represents.definitions] at derived
    exact ⟨dummies, allowed, (provable_iff _ _).mpr derived⟩

/-- **MM0's checker for binary files**: the claim is what a file states, the certificate its
statements with their proof streams. -/
def checker : Checker Contents (List Statement) where
  check contents statements :=
    decide (statements.map (·.kind) = contents.kinds) && verify contents.tables statements

/-- **The checker for binary files is sound.** -/
theorem checker_sound : checker.Sound Meaning := by
  rintro ⟨tables, kinds⟩ statements accepted
  obtain ⟨same, accepted⟩ := Bool.and_eq_true_iff.mp accepted
  obtain rfl := of_decide_eq_true same
  exact meaning_of_accepted accepted

/-- So no proof streams are accepted for a false claim. -/
theorem checker_refuses {contents : Contents} (false_ : ¬ Meaning contents)
    (statements : List Statement) : checker.check contents statements = false := by
  cases accepted : checker.check contents statements with
  | false => rfl
  | true => exact absurd (checker_sound _ _ accepted) false_

/-! ## The clauses of the definition check whole files -/

/-- What the clauses of `MM0Proofs` accept for the declaration of a term: the declaration is in
order, and for a defined term they run commands that the opcodes write to a state that holds the
body. -/
def TermByClauses (tables : Tables) (entry : TermEntry) (codes : List ProofCmd) : Prop :=
  match entry.value with
  | none => (declared tables entry).isSome = true ∧ codes = []
  | some body => ∃ proof, proof.mapM Command.code? = some codes ∧
      accepts tables .definition (declared tables entry) (builds tables entry body) proof = true

/-- What they accept for an axiom or a theorem: from the arguments of the statement they run
commands that the opcodes write to a state that states the axiom, or proves the theorem. -/
def AssertionByClauses (tables : Tables) (entry : ThmEntry) (isAxiom : Bool)
    (codes : List ProofCmd) : Prop :=
  ∃ proof, proof.mapM Command.code? = some codes ∧
    accepts tables .assertion (loadArgs tables.sorts entry.args) (establishes tables entry isAxiom)
      proof = true

theorem checkTermDecl_iff (tables : Tables) (entry : TermEntry) (codes : List ProofCmd) :
    checkTermDecl tables entry codes = true ↔ TermByClauses tables entry codes := by
  unfold TermByClauses
  split
  case h_2 body defined => exact MM0Proofs.term_iff tables entry defined codes
  case h_1 primitive =>
    unfold checkTermDecl declared
    rw [primitive]
    cases tables.sorts[entry.sort]? with
    | none => simp
    | some info =>
      simp only [Option.bind_some]
      cases (!info.pure && entry.ret.sort == entry.sort && decide (entry.ret.bound = false)) <;>
        cases loadArgs tables.sorts (entry.args ++ [entry.ret]) <;> simp

/-- **MM0's checker accepts a file exactly when the clauses accept each of its streams**, over the
entries declared before it. -/
theorem verify_iff_clauses {tables : Tables} {statements : List Statement} :
    verify tables statements = true ↔
      EachAccepted TermByClauses AssertionByClauses tables statements := by
  rw [verify_iff]
  exact ⟨.imp (checkTermDecl_iff _ _ _).mp (MM0Proofs.assertion_iff _ _ _ _).mp,
    .imp (checkTermDecl_iff _ _ _).mpr (MM0Proofs.assertion_iff _ _ _ _).mpr⟩

/-- **So a file whose streams the clauses accept makes a true claim.** -/
theorem meaning_of_clauses {tables : Tables} {statements : List Statement}
    (accepted : EachAccepted TermByClauses AssertionByClauses tables statements) :
    Meaning ⟨tables, statements.map (·.kind)⟩ :=
  meaning_of_accepted (verify_iff_clauses.mpr accepted)

/-! ## Controls -/

namespace Controls

/-- The type of a closed expression, and that of the first bound variable. -/
def closed : ExprType := ⟨0, false, ∅⟩
def variable₀ : ExprType := ⟨0, true, {0}⟩

/-- One provable sort; a term `all x`; the definition `truth := all y`, whose body has the dummy
`y`; and the statements `⊢ all x` for every `x`, and `⊢ truth`. -/
def tables : Tables where
  sorts := [{ provable := true }]
  terms := [⟨0, [variable₀], closed, none⟩, ⟨0, [], closed, some [.term 0, .dummy 0]⟩]
  thms := [⟨[variable₀], [.term 0, .ref 0]⟩, ⟨[], [.term 1]⟩]

/-- The first statement about `all` is an axiom, and `⊢ truth` is a theorem. -/
def file : Contents := ⟨tables, [.sort, .term, .term, .axiomDecl, .theoremDecl]⟩

/-- The statements before the theorem. -/
def preceding : List Statement :=
  [⟨.sort, []⟩, ⟨.term, []⟩, ⟨.term, [.dummy 0, .term 0]⟩, ⟨.axiomDecl, [.ref 0, .term 0]⟩]

/-- The proof builds `truth`, and `all y` for a dummy `y`; it applies the axiom to `y` and converts
the result by unfolding `truth`. -/
def proof : List ProofCmd :=
  [.term 1, .dummy 0, .ref 0, .termSave 0, .thm 0, .conv, .ref 1, .unfold, .refl]

theorem file_accepted : checker.check file (preceding ++ [⟨.theoremDecl, proof⟩]) = true := by
  decide

/-- So `truth` is provable from the axiom about `all`. -/
theorem truth_provable : ∃ dummies, DummySorts (sorts tables) dummies ∧
    (signature (file.scope ⟨[], [], .term 1⟩ dummies)).Provable (.term 1) :=
  (checker_sound _ _ file_accepted).provable 1 ⟨[], [], .term 1⟩ rfl (by decide)

/-- A proof that cites the theorem itself is refused. -/
theorem circular_refused :
    checker.check file (preceding ++ [⟨.theoremDecl, [.term 1, .thm 1]⟩]) = false := by
  decide

/-- The clauses accept each stream of the file, and not each stream of the circular one. -/
theorem file_by_clauses : EachAccepted TermByClauses AssertionByClauses tables
    (preceding ++ [⟨.theoremDecl, proof⟩]) :=
  verify_iff_clauses.mp (by decide)

theorem circular_by_clauses : ¬ EachAccepted TermByClauses AssertionByClauses tables
    (preceding ++ [⟨.theoremDecl, [.term 1, .thm 1]⟩]) := fun accepted =>
  absurd (verify_iff_clauses.mpr accepted) (by decide)

/-- A definition whose value is its own dummy variable is refused: the variable would be free in a
closed expression. -/
theorem escaping_dummy_refused :
    verify ⟨[{ provable := true }], [⟨0, [], closed, some [.dummy 0]⟩], []⟩
      [⟨.sort, []⟩, ⟨.term, [.dummy 0]⟩] = false := by
  decide

/-- The file without its axiom. -/
def unfounded : Contents :=
  ⟨{ tables with thms := [⟨[], [.term 1]⟩] }, [.sort, .term, .term, .theoremDecl]⟩

/-- Its claim is false: nothing is derivable without axioms and hypotheses. -/
theorem unfounded_fails : ¬ Meaning unfounded := by
  intro holds
  obtain ⟨dummies, _, provable⟩ := holds.provable 0 ⟨[], [], .term 1⟩ rfl (by decide)
  have derived := (provable_iff _ _).mp provable
  have none : axiomTable unfounded.tables unfounded.kinds = fun _ => none := by
    funext T
    cases T <;> rfl
  simp only [Contents.scope, none] at derived
  exact Kernel.no_derivation_without_hypotheses_or_theorems _ _ _ _ derived

/-- So the machine accepts no proof streams for it. -/
theorem unfounded_refused (statements : List Statement) :
    checker.check unfounded statements = false :=
  checker_refuses unfounded_fails statements

end Controls

/-! ## Which files have accepted proof streams -/

section Completeness
open StreamCompleteness (FileJustified exists_streams_iff)

/-- **MM0's checker for binary files has exact authority**: it accepts some proof streams for what a file states exactly if
each declaration is justified by the ones before it. -/
theorem checker_authority : checker.Authority fun contents => FileJustified contents.tables contents.kinds where
  sound := by
    rintro ⟨tables, kinds⟩ statements accepted
    obtain ⟨same, accepted⟩ := Bool.and_eq_true_iff.mp accepted
    exact (exists_streams_iff kinds).mp ⟨statements, of_decide_eq_true same, accepted⟩
  complete := by
    rintro ⟨tables, kinds⟩ justified
    obtain ⟨statements, same, accepted⟩ := (exists_streams_iff kinds).mpr justified
    exact ⟨statements, Bool.and_eq_true_iff.mpr ⟨decide_eq_true same, accepted⟩⟩

/-! ## The order of the declarations -/

/-- The control file with its theorem before its axiom. -/
def reversed : Contents :=
  ⟨{ Controls.tables with thms := Controls.tables.thms.reverse }, [.sort, .term, .term, .theoremDecl, .axiomDecl]⟩

/-- Its claim is true: the theorem is provable from the axiom of the file. -/
theorem reversed_holds : Meaning reversed := by
  obtain ⟨⟨theory, valid, represents⟩, readable, _, _⟩ := checker_sound _ _ Controls.file_accepted
  let swapped : Kernel.Theory := { theory with
    theorems := [(0, ⟨[], [], .term 1⟩), (1, ⟨[.bound 0], [], .app (.term 0) (.var 0)⟩)] }
  have same : swapped.theoremSignature = theorems reversed.tables := by
    funext T
    match T with
    | 0 => exact (by decide : some (⟨[], [], .term 1⟩ : Kernel.TheoremDecl) = theorems reversed.tables 0)
    | 1 => exact (by decide : some (⟨[.bound 0], [], .app (.term 0) (.var 0)⟩ : Kernel.TheoremDecl) =
        theorems reversed.tables 1)
    | n + 2 => rfl
  refine ⟨⟨swapped, ⟨valid.terms, valid.definitions, fun T declaration known => ?_⟩, represents.sorts, represents.terms,
    represents.definitions, same⟩, ⟨readable.returns, readable.terms, fun T entry known => ?_⟩, rfl,
    fun T declaration stated known => ?_⟩
  · rw [same] at known
    match T, known with
    | 0, known => exact valid.theorems 1 declaration (by rw [represents.theorems]; exact known)
    | 1, known => exact valid.theorems 0 declaration (by rw [represents.theorems]; exact known)
    | n + 2, known => cases known
  · match T, known with
    | 0, known => exact readable.theorems 1 entry known
    | 1, known => exact readable.theorems 0 entry known
    | n + 2, known => cases known
  · match T, stated, known with
    | 0, _, known =>
      obtain rfl := Option.some.inj ((by decide : theorems reversed.tables 0 = some ⟨[], [], .term 1⟩).symm.trans known)
      refine ⟨[0], fun sort member => ?_, (provable_iff _ _).mpr ?_⟩
      · obtain rfl := List.mem_singleton.mp member
        exact ⟨{ provable := true }, rfl, rfl, rfl⟩
      · exact ((Kernel.ProofWitness.check_iff _ _ _ _ _
          (.conversion (.symm (.unfold 1 [] [0])) (.theoremApp 1 [.var 0] [])) _).mp (by decide +kernel)).derives
    | 1, stated, _ => cases stated
    | n + 2, stated, _ => cases stated

/-- **No proof streams are accepted for it**: at the place of the theorem nothing is derivable. -/
theorem reversed_refused (statements : List Statement) : checker.check reversed statements = false := by
  refine Bool.eq_false_iff.mpr fun accepted => ?_
  obtain ⟨entry, found, justified⟩ := (checker_authority.sound _ _ accepted).each
    [⟨.sort, []⟩, ⟨.term, []⟩, ⟨.term, []⟩] ⟨.theoremDecl, []⟩ [⟨.axiomDecl, []⟩] rfl
  obtain rfl : (⟨[], [.term 1]⟩ : ThmEntry) = entry := Option.some.inj found
  obtain ⟨declaration, declared, _, derivable⟩ := justified.statement
  obtain rfl := Option.some.inj ((by decide : Statements.theoremDecl (Controls.tables.terms.take 2) ⟨[], [.term 1]⟩ =
    some ⟨[], [], .term 1⟩).symm.trans declared)
  obtain ⟨_, _, derived⟩ := derivable rfl
  exact Kernel.no_derivation_without_hypotheses_or_theorems _ _ _ _ derived

/-- **So the checker is not complete for `Meaning`.** -/
theorem checker_incomplete : ¬ checker.CertificateComplete Meaning := by
  intro complete
  obtain ⟨statements, accepted⟩ := complete _ reversed_holds
  rw [reversed_refused] at accepted
  cases accepted

end Completeness

end Mettapedia.Logic.TierZero.Certification.Systems.MM0.BinaryFile
