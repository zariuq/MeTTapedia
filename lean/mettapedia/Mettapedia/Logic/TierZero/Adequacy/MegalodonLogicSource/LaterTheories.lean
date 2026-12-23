module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.PreambleLines

/-!
# The page's two later theories are Megalodon's preamble

`Logic()` and `SetTheory()` are read from the file (`Logic.language_eq`, `SetTheory.language_eq`). `connectives` and
`egal` are the environments that the kernel builds from the declarations of the preamble (`Preamble`). Each line of the
page is a declaration of the preamble, and none is missing (`PreambleLines`).

* `Logic.agreement`, `SetTheory.agreement`: the theory derives a proposition from hypotheses, in a context of
  variables, exactly when the kernel accepts the sequent in the environment. `code` writes the operations of the page
  as the names applied to their arguments: `p /\ q` is `and p q`, `exists x, p` at the type `A` is `ex A (fun x => p)`,
  and `{F | x in X}` is `Repl X (fun x => F)`.
* `Logic.execution_agreement`, `SetTheory.execution_agreement`: so does the program that the general translation of
  definitions gives for the theory.
* `Logic.agreement_proof`, `SetTheory.agreement_proof`: a theorem with type variables is derived exactly when the
  kernel's checker accepts a proof of it, with quantifiers for these variables in front.
* `Logic.exists_statement`, `SetTheory.exists_statement`: every statement of the kernel over the environment is one of
  the theory, up to computation. `exists_sequent` is the theorem for sequents.

The theorems are for the terms that are written with the operations of the page (`Plain`). The only inferences are the
lines of the file and those of equality. That the axioms of the set theory are consistent is not claimed.
-/

@[expose] public section

set_option autoImplicit false
-- one of the two theories is called `Logic`, like the directory
set_option linter.dupNamespace false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.GSLT.Compilation.Hosting.Premises (CallReturn.Evaluation)
open FamilyFormation (DerivesWith reconstructed EqualityLaw programWith)

variable {d : Nat}

/-! ## The connectives -/

namespace Logic

/-- The theory alone: its operations, over `d` type variables and the kernel's base types, and no other names. -/
abbrev frame (d : Nat) := noNames (logical ++ []) (Params d)

/-- The terms of the theory. -/
abbrev T (Γ : List (Srt d)) (s : Srt d) := MegalodonLogicSource.T (frame d) Γ s

/-- The kernel's term for a term of the theory. -/
abbrev code {Γ : List (Srt d)} {s : Srt d} (t : T Γ s) : Tm := write (calls connectiveNames) t

/-- What the theory derives from hypotheses in a context, by the lines of the file and those of equality. -/
abbrev Derives (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Srt d)} (hs : List (T Γ prop))
    (p : T Γ prop) : Prop :=
  DerivesWith (reconstructed signature) (frame d) C EqualityLaw ⟨Γ, hs.map «theorem», «theorem» p⟩

/-- **`Logic()` states the connectives of the preamble**, line by line. -/
def transcription : Transcription (logical ++ []) rules connectives connectiveNames where
  lines := definitions
  labels := definitionLabels
  read := lines_read
  admitted := connectives_admitted
  dictionary := connectives_dictionary
  transcribed := definitions_transcribed (names := []) connectives_define
  definitions := connectives_defined
  theorems := by decide +kernel

/-- **`Logic()` is the logic of the kernel with the connectives of the preamble.** -/
theorem agreement (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Simple d)} (hs : List (T (Γ.map sort) prop))
    (p : T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Derives C hs p ↔ Accepts connectives ⟨d, Γ.map reify, hs.map code⟩ (code p) :=
  transcription.agreement C hs p plain

/-- **The translated theory, too**: the program that the general translation gives for `Logic()` answers a sequent
exactly when the kernel accepts it. -/
theorem execution_agreement (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Simple d)}
    (hs : List (T (Γ.map sort) prop)) (p : T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    (∃ tree, CallReturn.Evaluation (programWith (reconstructed signature) (frame d) C EqualityLaw)
        (.call ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) () tree) ↔
      Accepts connectives ⟨d, Γ.map reify, hs.map code⟩ (code p) :=
  transcription.execution_agreement C hs p plain

/-- **Theorems with type variables**: the checker accepts a proof when these are quantified in front. -/
theorem agreement_proof (C : GuardedPremises.Interpretation (frame d)) (p : T (d := d) [] prop)
    (plain : Plain p) : Derives C [] p ↔ HasProof connectives (typeAlls d (code p)) :=
  (transcription.presents C).agreement_proof p plain

/-- The same for the inferences of the checking file. -/
theorem agreement_closed (C : GuardedPremises.Interpretation (frame d)) (p : T (d := d) [] prop)
    (plain : Plain p) :
    Derives C [] p ↔ Accepts connectives ⟨0, [], []⟩ (typeAlls d (code p)) :=
  (transcription.presents C).agreement_closed p plain

/-- **Every sequent of the kernel over the connectives is one of `Logic()`**, up to computation. -/
theorem exists_sequent {Θ : List Tp} {H : List Tm} {q : Tm} (types : ∀ a ∈ Θ, a.plainWellFormed d = true)
    (typed : ∀ t ∈ q :: H, inferTerm connectives d Θ t = some .prop) :
    ∃ (Γ : List (Simple d)) (hs : List (T (Γ.map sort) prop)) (p : T (Γ.map sort) prop),
      Γ.map reify = Θ ∧ (∀ r ∈ p :: hs, Plain r) ∧ SameNormal connectives (code p) q ∧
        List.Forall₂ (SameNormal connectives) (hs.map code) H ∧
          ∀ C : GuardedPremises.Interpretation (frame d), Derives C hs p ↔ Accepts connectives ⟨d, Θ, H⟩ q :=
  transcription.exists_sequent connectives_returned types typed

/-- **Every statement of the kernel over the connectives is one of `Logic()`**, up to computation: the theory derives it
exactly when the checker accepts a proof, and exactly when the kernel accepts it by the inferences of the checking
file. -/
theorem exists_statement {p : Tm} (statement : checkProposition connectives 0 [] p = true) :
    ∃ (d : Nat) (q : T (d := d) [] prop), Plain q ∧ SameNormal connectives (typeAlls d (code q)) p ∧
      ∀ C : GuardedPremises.Interpretation (frame d), (Derives C [] q ↔ HasProof connectives p) ∧
        (Derives C [] q ↔ Accepts connectives ⟨0, [], []⟩ p) :=
  transcription.exists_statement connectives_returned statement

end Logic

/-! ## The set theory -/

namespace SetTheory

/-- The theory alone: its operations, over `d` type variables and the kernel's base types, and no other names. -/
abbrev frame (d : Nat) := noNames (logical ++ setOperations) (Params d)

/-- The terms of the theory. -/
abbrev T (Γ : List (Srt d)) (s : Srt d) := MegalodonLogicSource.T (frame d) Γ s

/-- The kernel's term for a term of the theory. -/
abbrev code {Γ : List (Srt d)} {s : Srt d} (t : T Γ s) : Tm := write (calls (connectiveNames ++ setNames)) t

/-- What the theory derives from hypotheses in a context, by the lines of the file and those of equality. -/
abbrev Derives (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Srt d)} (hs : List (T Γ prop))
    (p : T Γ prop) : Prop :=
  DerivesWith (reconstructed signature) (frame d) C EqualityLaw ⟨Γ, hs.map «theorem», «theorem» p⟩

/-- **`SetTheory()` states the whole of the preamble**, line by line. -/
def transcription : Transcription (logical ++ setOperations) rules egal (connectiveNames ++ setNames) where
  lines := definitions ++ setLines
  labels := definitionLabels ++ setLabels
  read := lines_read
  admitted := egal_admitted
  dictionary := egal_dictionary
  transcribed := List.rel_append (definitions_transcribed egal_define) setLines_transcribed
  definitions := egal_defined
  theorems := egal_known

/-- **`SetTheory()` is the logic of the kernel with the declarations of the preamble.** -/
theorem agreement (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Simple d)} (hs : List (T (Γ.map sort) prop))
    (p : T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    Derives C hs p ↔ Accepts egal ⟨d, Γ.map reify, hs.map code⟩ (code p) :=
  transcription.agreement C hs p plain

/-- **The translated theory, too**: the program that the general translation gives for `SetTheory()` answers a sequent
exactly when the kernel accepts it. -/
theorem execution_agreement (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Simple d)}
    (hs : List (T (Γ.map sort) prop)) (p : T (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    (∃ tree, CallReturn.Evaluation (programWith (reconstructed signature) (frame d) C EqualityLaw)
        (.call ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) () tree) ↔
      Accepts egal ⟨d, Γ.map reify, hs.map code⟩ (code p) :=
  transcription.execution_agreement C hs p plain

/-- **Theorems with type variables**: the checker accepts a proof when these are quantified in front. -/
theorem agreement_proof (C : GuardedPremises.Interpretation (frame d)) (p : T (d := d) [] prop)
    (plain : Plain p) : Derives C [] p ↔ HasProof egal (typeAlls d (code p)) :=
  (transcription.presents C).agreement_proof p plain

/-- The same for the inferences of the checking file. -/
theorem agreement_closed (C : GuardedPremises.Interpretation (frame d)) (p : T (d := d) [] prop)
    (plain : Plain p) :
    Derives C [] p ↔ Accepts egal ⟨0, [], []⟩ (typeAlls d (code p)) :=
  (transcription.presents C).agreement_closed p plain

/-- **Every sequent of the kernel over the preamble is one of `SetTheory()`**, up to computation. -/
theorem exists_sequent {Θ : List Tp} {H : List Tm} {q : Tm} (types : ∀ a ∈ Θ, a.plainWellFormed d = true)
    (typed : ∀ t ∈ q :: H, inferTerm egal d Θ t = some .prop) :
    ∃ (Γ : List (Simple d)) (hs : List (T (Γ.map sort) prop)) (p : T (Γ.map sort) prop),
      Γ.map reify = Θ ∧ (∀ r ∈ p :: hs, Plain r) ∧ SameNormal egal (code p) q ∧
        List.Forall₂ (SameNormal egal) (hs.map code) H ∧
          ∀ C : GuardedPremises.Interpretation (frame d), Derives C hs p ↔ Accepts egal ⟨d, Θ, H⟩ q :=
  transcription.exists_sequent egal_returned types typed

/-- **Every statement of the kernel over the preamble is one of `SetTheory()`**, up to computation: the theory derives
it exactly when the checker accepts a proof, and exactly when the kernel accepts it by the inferences of the checking
file. -/
theorem exists_statement {p : Tm} (statement : checkProposition egal 0 [] p = true) :
    ∃ (d : Nat) (q : T (d := d) [] prop), Plain q ∧ SameNormal egal (typeAlls d (code q)) p ∧
      ∀ C : GuardedPremises.Interpretation (frame d), (Derives C [] q ↔ HasProof egal p) ∧
        (Derives C [] q ↔ Accepts egal ⟨0, [], []⟩ p) :=
  transcription.exists_statement egal_returned statement

end SetTheory

/-! ## How the operations are written in the kernel -/

variable {Γ : List (Srt d)}

/-- `p /\ q` is `and p q`. -/
theorem code_conj (p q : Logic.T Γ prop) : Logic.code (conj p q) =
    .app (.app (.named "and") (Logic.code p)) (Logic.code q) := by kernel_rfl

/-- `exists x, p` is `ex A (fun x => p)`. -/
theorem code_exist {a : Srt d} (p : Logic.T (a :: Γ) prop) : Logic.code (exist p) =
    .app (.typeApp (.named "ex") (reify (kind a))) (.lam (reify (kind a)) (Logic.code p)) := by kernel_rfl

/-- `{F | x in X}` is `Repl X (fun x => F)`. -/
theorem code_replace (X : SetTheory.T Γ sets) (F : SetTheory.T (sets :: Γ) sets) :
    SetTheory.code (replace X F) =
      .app (.app (.named "Repl") (SetTheory.code X)) (.lam (.base 0) (SetTheory.code F)) := by kernel_rfl

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
