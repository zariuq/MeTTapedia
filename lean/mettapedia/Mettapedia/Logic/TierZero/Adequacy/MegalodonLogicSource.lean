module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Capture
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.TheoryExamples

/-!
# Megalodon's page is Megalodon

`MegalodonLogic.module` writes the logic of Megalodon as a language definition: propositions, sets and functions; the
operations `f x`, `fun x => t`, `p -> q` and `forall x, p`; the equations β and η; and five inferences for
`theorem(p)`. This file compares it with the proofs that Megalodon's kernel accepts. The kernel is its model in Lean
(`MathdataKernel`), with the inferences of the checking file (`Certification.Systems.MegalodonProofs.Rule`).

The theorems of this file concern the page's core theory `HOL()`. The page's later theories are compared with the
declarations of Megalodon's preamble in files that this one imports; see the end. All theorems concern terms that are
written with the operations of the page (`Plain`). There is none about the OCaml program, whose substitution differs
(`Tm.instantiateAt`).

An environment extends the page as its header says (`Stored`): a constant, at types for its type variables, is an
expression; a definition is an equation; and a known theorem holds, at all types. `==` is the equality that the
equations generate (`FamilyFormation.EqualityLaw`).

* `language_eq` and `inferences_read`: the theorems are about what the loader reads from the file.
* `agreement`: for every environment that the kernel builds, the page derives a proposition from hypotheses, in a
  context of variables, exactly when the kernel accepts a proof of it there. For a sequent in normal form this is
  derivability by the inferences of the checking file (`agreement_derives`). `agreement_closed` is the theorem for a
  proposition with type variables, over which the kernel quantifies in front.
* `exists_sequent` and `exists_statement`: every sequent and every statement of the kernel is, up to computation, one of
  the page, and there the two agree.
* `same_statements`: the kernel's checker lets a term with free term variables stand below a type binder, and the
  checking file does not. This condition refuses proofs, but no statement.
* `agreement_obtained` and `agreement_written`: the page derives what the checking file lets one obtain, and what the
  proofs that are written in its language state.
* `execution_agreement`: so does the program that the general translation of definitions gives for the page.

The page exchanges equal propositions, which are equal in any number of steps. The kernel compares normal forms, and
bounds the number of steps to reach them. `Accepts` asks for some bound: hypotheses and conclusion have normal forms
within it, and the kernel's inferences derive the sequent of these. That a bound exists is a part of the theorem: terms
of the page are simply typed, definitions do not depend on themselves, and so every normalization ends.

The conditions on environments are those that the kernel enforces when it adds a declaration (`Admitted`). They matter:
with a definition that mentions itself the page would derive every proposition (`curry_derives`).

The kernel applies a proof to a type without a check that this is a type of its scope. The checking file checks it, and
`HasProof` asks for it.

The general theory gives a meaning `C` to the guards of inferences. The page has no guards, so the theorems hold for
every `C`, and there is one (`exists_interpretation`).

## The later theories

`Logic()` defines eight connectives. `SetTheory()` adds Egal's primitives, definitions and axioms. The kernel builds the
environments `connectives` and `egal` from the declarations of the preamble (`Preamble`), and it admits both.

* `Logic.agreement` and `SetTheory.agreement`: the theory, as the loader reads it from the file, derives a sequent
  exactly when the kernel accepts the sequent in that environment. Nothing is added to the theory: its definitions and
  axioms are the lines of the file. Computation shows that each of these lines is a declaration of the preamble
  (`definitions_transcribed`, `setLines_transcribed`), and that no definition or axiom of the environment lacks its line
  (`connectives_defined`, `egal_defined`, `egal_known`).
* `Logic.execution_agreement` and `SetTheory.execution_agreement`: so does the translated program. By
  `accepts_iff_obtained` the same sequents are what the checking file lets one obtain in these environments.
* `Logic.exists_statement` and `SetTheory.exists_statement`: every statement of the kernel there is, up to computation,
  one of the theory.
* `Logic.conservative`: `Logic()` derives nothing new about the core. So it does not derive `False`
  (`Logic.falsity_not_derived`). That `SetTheory()` is consistent is not claimed.
* `TheoryExamples`: theorems of both theories, and a page with one letter of `or_def` changed. That page derives
  `p \/ q -> p`, which `Logic()` and the kernel do not.

## The proof

A theory of the page is the core with a list of further operations and lines, and the core is the one without any
(`extension`, `signature`). So the core and the later theories have one proof, for the sets of sequents that present an
environment (`Presents`): what such a set contains holds in every simply typed logic of the environment, and it contains
the known theorems and equates the symbols of the page with the constants. What the core derives over an environment is
such a set (`presents`), and so is what a theory derives whose lines state the environment (`Transcription.presents`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Languages.Megalodon.ProofJudgment (Context)
open Mettapedia.Logic (Derives)
open Mettapedia.Logic.TierZero.Certification.ProofLanguage (Obtained)
open Mettapedia.Logic.TierZero.Certification.Systems
open Mettapedia.Logic.TierZero.Certification.Systems.MegalodonProofs (Rule Apart host definition entries writeProof
  obtained_iff derives_iff_proposition derivable_iff_written)
open Mettapedia.Logic.TierZero.Certification.Systems.MegalodonProofs.Value (states)
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.OSLF.Framework.FiniteModels (Valuation eval)

variable {d : Nat} {environment : Environment}

/-- **The page is the logic of the kernel.** Over the constants, definitions and known theorems of an environment that
the kernel admits, the page derives a sequent exactly when the kernel accepts it. -/
theorem agreement (admitted : Admitted environment) (C : GuardedPremises.Interpretation (frame environment d))
    {Γ : List (Simple d)} (hs : List (T (frame environment d) (Γ.map sort) prop))
    (p : T (frame environment d) (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    PageDerives environment C ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔
      Accepts environment ⟨d, Γ.map reify, hs.map code⟩ (code p) :=
  (presents admitted.checked C).agreement hs p plain

/-- For a sequent in normal form, this is derivability by the inferences of the checking file. -/
theorem agreement_derives (admitted : Admitted environment)
    (C : GuardedPremises.Interpretation (frame environment d)) {Γ : List (Simple d)}
    (hs : List (T (frame environment d) (Γ.map sort) prop)) (p : T (frame environment d) (Γ.map sort) prop)
    (plain : ∀ q ∈ p :: hs, Plain q) (normal : ∀ t ∈ code p :: hs.map code, Computes environment t t) :
    PageDerives environment C ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔
      ∃ fuel, Derives (Rule environment fuel) ⟨⟨d, Γ.map reify, hs.map code⟩, code p⟩ :=
  (agreement admitted C hs p plain).trans (accepts_iff_derives normal)

/-- **Polymorphic theorems.** The page derives a closed proposition with `d` type variables exactly when the kernel
accepts it with `d` type quantifiers in front. -/
theorem agreement_closed (admitted : Admitted environment) (C : GuardedPremises.Interpretation (frame environment d))
    (p : T (frame environment d) [] prop) (plain : Plain p) :
    PageDerives environment C ⟨[], [], «theorem» p⟩ ↔ Accepts environment ⟨0, [], []⟩ (typeAlls d (code p)) :=
  (presents admitted.checked C).agreement_closed p plain

/-! ## Every sequent of the kernel -/

/-- **Every sequent of the kernel can be asked of the page.** For propositions `q` and `H` in a context of plain types
there is a sequent of the page with the same normal forms, and the page derives it exactly when the kernel accepts `q`
from `H`. -/
theorem exists_sequent (admitted : Admitted environment) {Θ : List Tp} {H : List Tm} {q : Tm}
    (types : ∀ a ∈ Θ, a.plainWellFormed d = true)
    (typed : ∀ t ∈ q :: H, inferTerm environment d Θ t = some .prop) :
    ∃ (Γ : List (Simple d)) (hs : List (T (frame environment d) (Γ.map sort) prop))
      (p : T (frame environment d) (Γ.map sort) prop), Γ.map reify = Θ ∧ (∀ r ∈ p :: hs, Plain r) ∧
        SameNormal environment (code p) q ∧ List.Forall₂ (SameNormal environment) (hs.map code) H ∧
          ∀ C : GuardedPremises.Interpretation (frame environment d),
            PageDerives environment C ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔
              Accepts environment ⟨d, Θ, H⟩ q :=
  Presents.exists_sequent (presents admitted.checked) returns_constants admitted.checked types typed

/-- **Every statement of the kernel can be asked of the page.** Let `p` be a proposition that the kernel admits as a
statement. There is a proposition of the page, with a type variable for each type quantifier of `p`, that has the same
normal form when these quantifiers are put in front. The page derives it exactly when the checker accepts a proof of
`p`, and exactly when the kernel accepts `p` by the inferences of the checking file. -/
theorem exists_statement (admitted : Admitted environment) {p : Tm}
    (statement : checkProposition environment 0 [] p = true) :
    ∃ (d : Nat) (q : T (frame environment d) [] prop), Plain q ∧
      SameNormal environment (typeAlls d (code q)) p ∧
        ∀ C : GuardedPremises.Interpretation (frame environment d),
          (PageDerives environment C ⟨[], [], «theorem» q⟩ ↔ HasProof environment p) ∧
            (PageDerives environment C ⟨[], [], «theorem» q⟩ ↔ Accepts environment ⟨0, [], []⟩ p) := by
  obtain ⟨d, r, rfl, typed⟩ := exists_typeAlls statement
  rw [Nat.zero_add] at typed
  exact ⟨d, Presents.exists_statement (presents admitted.checked) returns_constants admitted.checked typed⟩

/-- **A condition of the checking file costs no statement.** The checking file refuses a proof in which a term with free
term variables is applied to a type or abstracted over one. The kernel's checker accepts such proofs
(`MegalodonProofs.Controls.term_scope_refused`). In an environment that the kernel admits, every statement that has a
proof for the checker is also derived by the inferences of the checking file. -/
theorem same_statements (admitted : Admitted environment) {p : Tm}
    (statement : checkProposition environment 0 [] p = true) :
    HasProof environment p ↔ Accepts environment ⟨0, [], []⟩ p := by
  obtain ⟨d, q, _, _, both⟩ := exists_statement admitted statement
  obtain ⟨C⟩ := exists_interpretation (frame environment d)
  exact (both C).1.symm.trans (both C).2

/-! ## The checking file and the translated program -/

/-- **What the kernel accepts is what the checking file lets one obtain**, for the normal forms of the hypotheses and of
the proposition. -/
theorem accepts_iff_obtained (Γ : Context) (p : Tm) : Accepts environment Γ p ↔
    ∃ fuel hs q, List.Forall₂ (fun h h' => normalize environment fuel h = some h') Γ.hypotheses hs ∧
      normalize environment fuel p = some q ∧
        Obtained (host environment fuel) definition states (fun _ => False) ⟨⟨Γ.typeDepth, Γ.terms, hs⟩, q⟩ :=
  exists_congr fun fuel => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    (derives_iff_proposition _).trans (obtained_iff environment fuel _).symm

/-- **It is what written proofs state** when the checking file is asked about them. The environment must leave the names
free that the checking file has for itself. -/
theorem accepts_iff_written (apart : Apart environment) {scope : List MegalodonProofs.Kind} {Γ : Context}
    (fits : MegalodonProofs.Fits scope Γ) (p : Tm) (valuation : Valuation MegalodonProofs.Value) :
    Accepts environment Γ p ↔
      ∃ fuel hs q, List.Forall₂ (fun h h' => normalize environment fuel h = some h') Γ.hypotheses hs ∧
        normalize environment fuel p = some q ∧ ∃ proof e, writeProof scope proof = some e ∧
          (eval (host environment fuel) valuation (entries scope) (.apply "prove" [e])).states
            ⟨⟨Γ.typeDepth, Γ.terms, hs⟩, q⟩ :=
  exists_congr fun _ => exists_congr fun hs => exists_congr fun _ => and_congr_right fun same =>
    and_congr_right fun _ => derivable_iff_written apart _ (scope := scope) fun kind => by
      have here := fits kind
      cases kind with
      | type | term => exact here
      | hypothesis => exact same.length_eq.symm.trans here

section
variable (admitted : Admitted environment) (C : GuardedPremises.Interpretation (frame environment d))
  {Γ : List (Simple d)} (hs : List (T (frame environment d) (Γ.map sort) prop))
  (p : T (frame environment d) (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q)
include admitted plain

/-- **The logic page and the checking file agree**: what the page derives is what the checking file lets one obtain. -/
theorem agreement_obtained : PageDerives environment C ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔
    ∃ fuel normal q, List.Forall₂ (fun h h' => normalize environment fuel h = some h') (hs.map code) normal ∧
      normalize environment fuel (code p) = some q ∧
        Obtained (host environment fuel) definition states (fun _ => False) ⟨⟨d, Γ.map reify, normal⟩, q⟩ :=
  (agreement admitted C hs p plain).trans (accepts_iff_obtained _ _)

/-- It is what the proofs written in the checking file's language state. -/
theorem agreement_written (apart : Apart environment) {scope : List MegalodonProofs.Kind}
    (fits : MegalodonProofs.Fits scope ⟨d, Γ.map reify, hs.map code⟩) (valuation : Valuation MegalodonProofs.Value) :
    PageDerives environment C ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔
      ∃ fuel normal q, List.Forall₂ (fun h h' => normalize environment fuel h = some h') (hs.map code) normal ∧
        normalize environment fuel (code p) = some q ∧ ∃ proof e, writeProof scope proof = some e ∧
          (eval (host environment fuel) valuation (entries scope) (.apply "prove" [e])).states
            ⟨⟨d, Γ.map reify, normal⟩, q⟩ :=
  (agreement admitted C hs p plain).trans (accepts_iff_written apart fits _ valuation)

/-- **The translated page is Megalodon.** The program that the general translation gives for the page and the
environment answers a sequent exactly when the kernel accepts it. -/
theorem execution_agreement : (∃ tree, CallReturn.Evaluation
      (FamilyFormation.programWith (FamilyFormation.reconstructed signature) (frame environment d) C
        (FamilyFormation.EqualityLaw ⊔ Stored environment d))
      (.call ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) () tree) ↔
      Accepts environment ⟨d, Γ.map reify, hs.map code⟩ (code p) :=
  (FamilyFormation.executionWith_iff _ _ C _ _).trans (agreement admitted C hs p plain)
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
