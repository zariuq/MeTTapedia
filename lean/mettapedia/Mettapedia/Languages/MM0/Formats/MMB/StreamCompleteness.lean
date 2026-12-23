module

public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Theories
public import Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness.Conditions

/-!
# Every proof of MM0 has a stream that the machine accepts

In the binary format of MM0 the proof of a theorem is a stream of commands for a machine with a stack and a heap. The
soundness of the machine says that a stream which it accepts proves its statement by the inferences of MM0's kernel. Here is
the converse, and what both say together. The kernel is that of `Mettapedia.Languages.MM0.Kernel`; the machine is that of
`Formats.MMB.Machine`, which has no bound on the number of variables.

* **Completeness** (`exists_stream`). The tables hold the declarations of an admitted theory. If the kernel derives the
  statement of an entry, with any dummies whose sorts are neither strict nor free, then the machine accepts some stream for
  the entry.
* **Exactness** (`accepted_iff_derivable`). It accepts some stream exactly if there is such a derivation. In
  `accepted_iff_justified` and `term_accepted_iff_justified` nothing is assumed about the entry: they say for every entry of
  an assertion or a term when it has an accepted stream.
* **Files** (`exists_streams_iff_runs`). There are proof streams with which `verify` accepts given tables exactly if these
  hold the declarations of a theory that the kernel admits in this order. `exists_streams_iff` says it entry by entry, and
  `extends_iff` for one more theorem after an accepted file.

## Conditions

Completeness asks for a derivation of the statement that the entry declares, and for five conditions. None of them can be
dropped (`complete_iff`; the counterexamples are in `Conditions`).

* The tables hold the declarations of an *admitted* theory. Then the conclusions of the assertions are statements, and
  variables that convert into each other are equal. The construction uses both: the machine has no command that closes a goal
  between two different variables.
* The *arguments of the assertions in the tables load*, and so do *those of the entry*. The kernel's declarations do not show
  this, because a descriptor may name a rank that no argument has. In a file that is accepted they load.
* The *hypotheses are statements* over the arguments. The machine records a hypothesis only if it has a provable sort, and
  the derivation need not use it.
* The *dummies* have sorts that are neither strict nor free.

For the conclusion nothing is assumed. It has a provable sort because the conclusions of the theory's assertions and the
hypotheses have one, and it mentions no dummy because an entry that introduces one declares nothing.

## The construction

Between two parts of a stream the state is *shared* (`Shared`): no expression has two allocations, and every allocation is
on the heap. Then each comparison of allocations that the machine makes is a comparison of expressions.

1. Every typed expression can be built from a shared state, and the state remains shared (`Building`).
2. The unify stream of a statement or a definition succeeds on every instance that is in a shared state (`Matching`).
3. A theorem applies where the kernel applies it (`Applying`), because the dependencies that the machine records in a proof
   are the bound variables on which the expression may depend. In the body of a definition they are its free variables
   (`Dependencies`).
4. A conversion is a chain of single unfoldings (`Kernel.Converts.steps`), and the goal of each is closed (`Converting`).
5. By induction every derivation has a stream (`Proving`). The dummies of the derivation are introduced where they are used
   first, in the order of this use; those that are not used are left out.

## Not covered

The theorems give the existence of a stream, not a function that computes it, and no bound on its length. The encoder of the
library (`ProofEncoding`) is not used; it refuses conversions.

The streams here are lists of commands, and the dependencies of an expression are any finite set. In the bytes of a file
(`Encode`, `Decode`) a descriptor has room for 55 bound variables, and a checker that keeps the dependencies of a proof in a
machine word has such a bound for the dummies as well. A derivation that needs more variables has a stream here, and such a
checker refuses it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness

open Kernel
open MeTTa.StreamReading (terms)
open MeTTa.DeclarationSoundness (Allowed sorts)
open MeTTa.FileSoundness (definitions theorems Represents)

variable {tables : Tables} {entry : ThmEntry} {declaration : TheoremDecl}

/-- A statement that is derived from statements is admissible. -/
theorem admissible_of_derives {theory : Theory} {dummies : List Nat} (valid : theory.WellFormed)
    (represents : Represents theory tables)
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (loads : (loadArgs tables.sorts entry.args).isSome)
    (hypotheses : ∀ h ∈ declaration.hypotheses,
      h.IsStatement theory.sortSignature theory.termSignature declaration.arguments)
    (derived : Derives theory.termSignature theory.definitionSignature theory.theoremSignature
      (declaration.arguments ++ dummies.map Binder.bound) declaration.hypotheses declaration.conclusion) :
    declaration.Admissible theory.sortSignature theory.termSignature where
  context := by
    obtain ⟨_, initialized⟩ := Option.isSome_iff_exists.mp loads
    rw [declared_arguments declared, represents.sorts]
    exact MeTTa.DeclarationSoundness.context_wellFormed initialized
  hypotheses := hypotheses
  conclusion := conclusion_statement declared (Derives.statement
    (fun h member => by
      obtain ⟨sort, info, typed, known, provable⟩ := hypotheses h member
      exact ⟨sort, info, typed.weakenContext _, known, provable⟩)
    (fun T cited known => (valid.theorems T cited known).conclusion) derived)

/-- **Completeness: every statement that the kernel derives has a stream that the machine accepts.** -/
theorem exists_stream {admissions : List Admission} {theory : Theory} (runs : Theory.Runs {} admissions theory)
    (represents : Represents theory tables)
    (cited : ∀ other ∈ tables.thms, (loadArgs tables.sorts other.args).isSome)
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (loads : (loadArgs tables.sorts entry.args).isSome)
    (hypotheses : ∀ h ∈ declaration.hypotheses,
      h.IsStatement theory.sortSignature theory.termSignature declaration.arguments)
    {dummies : List Nat} (allowed : ∀ sort ∈ dummies, Allowed theory.sortSignature sort)
    (derived : Derives theory.termSignature theory.definitionSignature theory.theoremSignature
      (declaration.arguments ++ dummies.map Binder.bound) declaration.hypotheses declaration.conclusion) :
    ∃ commands, checkAssertion tables entry commands false = true := by
  have admissible := admissible_of_derives (runs.wellFormed Theory.empty_wellFormed) represents declared loads hypotheses
    derived
  rw [represents.sorts, represents.terms] at admissible
  rw [represents.sorts] at allowed
  rw [represents.terms, represents.definitions, represents.theorems] at derived
  exact exists_proof (coherent runs represents cited) declared loads admissible allowed derived

/-- **The five conditions suffice, and none can be dropped**: completeness holds under some of them only if these are all. -/
theorem complete_iff (asked : Condition → Prop) : Complete asked ↔ ∀ condition, asked condition := by
  refine ⟨Complete.asks_all, fun all tables entry declaration dummies holds declared derived => ?_⟩
  obtain ⟨_, _, runs, represents⟩ := holds .theory (all _)
  have hypotheses := holds .hypotheses (all _)
  have allowed := holds .dummies (all _)
  simp only [Condition.Holds, ← represents.sorts, ← represents.terms] at hypotheses allowed
  rw [← represents.terms, ← represents.definitions, ← represents.theorems] at derived
  exact exists_stream runs represents (holds .cited (all _)) declared (holds .loads (all _)) hypotheses allowed derived

/-- **Exactness: the machine accepts some stream exactly if the statement has a derivation**, with dummies whose sorts are
neither strict nor free. -/
theorem accepted_iff_derivable (admitted : Admitted tables)
    (declared : Statements.theoremDecl tables.terms entry = some declaration)
    (loads : (loadArgs tables.sorts entry.args).isSome)
    (hypotheses : ∀ h ∈ declaration.hypotheses, h.IsStatement (sorts tables) (terms tables) declaration.arguments) :
    (∃ commands, checkAssertion tables entry commands false = true) ↔
      ∃ dummies : List Nat, (∀ sort ∈ dummies, Allowed (sorts tables) sort) ∧
        Derives (terms tables) (definitions tables) (theorems tables)
          (declaration.arguments ++ dummies.map Binder.bound) declaration.hypotheses declaration.conclusion := by
  constructor
  · intro accepted
    obtain ⟨_, declared', _, derivable⟩ := ((accepted_iff_justified admitted).mp accepted).statement
    obtain rfl := Option.some.inj (declared.symm.trans declared')
    exact derivable rfl
  · rintro ⟨dummies, allowed, derived⟩
    exact (complete_iff fun _ => True).mpr (fun _ => trivial) tables entry declaration dummies (fun
      | .theory, _ => admitted.theory
      | .cited, _ => admitted.theorems
      | .loads, _ => loads
      | .hypotheses, _ => hypotheses
      | .dummies, _ => allowed) declared derived

end Mettapedia.Languages.MM0.Formats.MMB.StreamCompleteness
