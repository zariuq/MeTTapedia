module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Proving
public import Mettapedia.Languages.MM0.Kernel.VariableValues

/-!
# Which statements have an accepted proof stream

`accepted_iff_justified`: over tables that hold the declarations of an admitted theory (`Admitted`), the machine accepts
some stream for an entry exactly if the entry is `Justified`. This means that the machine loads its arguments, that it
declares a statement which the kernel admits, and, for a theorem, that the statement has a derivation in which the
arguments are followed by dummies whose sorts are neither strict nor free.

* Such tables meet the conditions under which every derivation has a stream (`coherent`). In particular, variables that
  convert into each other are equal in an admitted theory. The machine needs this: `cong` has no way to close a goal
  between two variables.
* The conclusion of a derivable statement is a statement of the arguments alone (`conclusion_statement`), because an entry
  whose stream introduces a dummy declares nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open MeTTa.StreamReading (terms)
open MeTTa.DeclarationSoundness (Allowed sorts)
open MeTTa.FileSoundness (definitions theorems Represents Readable)

variable {tables : Tables} {theory : Theory} {admissions : List Admission} {entry : ThmEntry} {declaration : TheoremDecl}
  {dummies : List Nat}

/-! ## The conclusion of a derivable statement -/

/-- An expression in which only variables of a context occur is typed without what follows the context. -/
theorem typed_of_extension {signature : TermSignature} {context extra remaining : Context} {e : Preterm} {sort : Nat}
    (typed : Preterm.HasType signature (context ++ extra) e remaining sort)
    (inside : ∀ x, Preterm.Occurs x e → x < context.length) : Preterm.HasType signature context e remaining sort := by
  induction typed with
  | var known => exact .var (by rwa [List.getElem?_append_left (inside _ .var)] at known)
  | term known => exact .term known
  | bound _ known ih =>
    exact .bound (ih fun x occurs => inside x (.function occurs))
      (by rwa [List.getElem?_append_left (inside _ (.argument .var))] at known)
  | regular _ _ first second =>
    exact .regular (first fun x occurs => inside x (.function occurs)) (second fun x occurs => inside x (.argument occurs))

/-- **The conclusion that an entry declares mentions no dummy**, so it is a statement of the arguments alone if it is one of
the context of a proof. -/
theorem conclusion_statement {listed : List TermEntry}
    (declared : Statements.theoremDecl listed entry = some declaration) {signature : SortSignature}
    {termSignature : TermSignature}
    (statement : declaration.conclusion.IsStatement signature termSignature
      (declaration.arguments ++ dummies.map Binder.bound)) :
    declaration.conclusion.IsStatement signature termSignature declaration.arguments := by
  obtain ⟨sort, info, typed, known, provable⟩ := statement
  refine ⟨sort, info, typed_of_extension typed fun x occurs => ?_, known, provable⟩
  rw [declared_arguments declared, Statements.context, List.length_map]
  obtain ⟨⟨conclusion, next, others⟩, first, read⟩ := Option.bind_eq_some_iff.mp declared
  have bounded := (MeTTa.MMBDefinitionUnificationSoundness.decodeExpr_scoped _ _ _ _ _ _ _ _
    (MeTTa.MMBDefinitionUnificationSoundness.SourceSlotsScoped.initial entry.args.length) first).2.2
  dsimp only at read
  split at read
  · cases read
  · next closed =>
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    have none : next.dummies = [] := not_not.mp closed
    simpa [none] using bounded x occurs

/-! ## Tables of an admitted theory -/

/-- The tables of an admitted theory meet the conditions under which every derivation has a stream. -/
theorem coherent (runs : Theory.Runs {} admissions theory) (represents : Represents theory tables)
    (cited : ∀ entry ∈ tables.thms, (loadArgs tables.sorts entry.args).isSome) : Coherent tables where
  equal _ _ _ _ converts := runs.variable_eq (by rw [represents.terms, represents.definitions]; exact converts)
  typed T declaration known := by
    obtain ⟨sort, _, typed, _⟩ := ((runs.wellFormed Theory.empty_wellFormed).theorems T declaration
      (by rw [represents.theorems]; exact known)).conclusion
    exact ⟨sort, represents.terms ▸ typed⟩
  cited := cited

/-- **The tables hold the declarations of an admitted theory**, and the machine loads the arguments of each entry. A file
establishes this for the entries that its statements have declared (`Files`). -/
structure Admitted (tables : Tables) : Prop where
  theory : ∃ admissions theory, Theory.Runs {} admissions theory ∧ Represents theory tables
  readable : Readable tables
  terms : ∀ entry ∈ tables.terms, (loadArgs tables.sorts entry.args).isSome
  theorems : ∀ entry ∈ tables.thms, (loadArgs tables.sorts entry.args).isSome

theorem Admitted.coherent (admitted : Admitted tables) : Coherent tables := by
  obtain ⟨_, _, runs, represents⟩ := admitted.theory
  exact StreamCompleteness.coherent runs represents admitted.theorems

/-! ## One statement -/

/-- **What a statement needs to have an accepted stream.** -/
structure Justified (tables : Tables) (entry : ThmEntry) (isAxiom : Bool) : Prop where
  /-- The machine loads the arguments. -/
  loads : (loadArgs tables.sorts entry.args).isSome
  /-- The entry declares a statement that the kernel admits, and a theorem has a derivation. -/
  statement : ∃ declaration, Statements.theoremDecl tables.terms entry = some declaration ∧
    declaration.Admissible (sorts tables) (terms tables) ∧
    (isAxiom = false → ∃ dummies : List Nat, (∀ sort ∈ dummies, Allowed (sorts tables) sort) ∧
      Derives (terms tables) (definitions tables) (theorems tables) (declaration.arguments ++ dummies.map Binder.bound)
        declaration.hypotheses declaration.conclusion)

/-- **The machine accepts some stream for a statement exactly if the statement is justified.** -/
theorem accepted_iff_justified (admitted : Admitted tables) {isAxiom : Bool} :
    (∃ commands, checkAssertion tables entry commands isAxiom = true) ↔ Justified tables entry isAxiom := by
  constructor
  · rintro ⟨commands, checked⟩
    obtain ⟨loaded, _, _, _, _, initialized, _⟩ := MeTTa.DeclarationSoundness.checkAssertion_accepted checked
    obtain ⟨declaration, declared, arguments, admissible⟩ := MeTTa.DeclarationSoundness.assertion_admissible checked
    refine ⟨by rw [initialized]; rfl, declaration, declared, admissible, fun isTheorem => ?_⟩
    subst isTheorem
    obtain ⟨_, theory, runs, represents⟩ := admitted.theory
    obtain ⟨_, _, _, _, _, ran, _, _⟩ :=
      MeTTa.ExecutedSoundness.checkAssertion_theorem_witnesses entry commands checked
    refine ⟨_, MeTTa.FileSoundness.dummySorts_allowed ran, ?_⟩
    rw [arguments]
    exact MeTTa.ExecutedSoundness.checkAssertion_derives (MeTTa.FileSoundness.kernelDeclarations
      (runs.wellFormed Theory.empty_wellFormed) represents admitted.readable) entry declaration commands declared checked
  · rintro ⟨loads, declaration, declared, admissible, derivable⟩
    cases isAxiom with
    | true => exact exists_axiom_proof declared loads admissible
    | false =>
      obtain ⟨dummies, allowed, derived⟩ := derivable rfl
      exact exists_proof admitted.coherent declared loads admissible allowed derived

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
