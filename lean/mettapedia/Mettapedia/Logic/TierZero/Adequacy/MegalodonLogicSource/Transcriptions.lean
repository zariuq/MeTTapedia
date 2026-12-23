module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.TranscribedLines
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Presentations
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Admission

/-!
# A theory of the page that states an environment derives what the kernel accepts in it

`Transcription` collects what one compares between a theory of the page and an environment: the operations have the
declared types, the lines are the definitions and the known theorems, and none of these is missing. All of it is finite,
and the kernel of Lean computes it.

Then the theory derives a sequent exactly when the kernel accepts it in that environment (`Transcription.agreement`),
for all terms that are written with the operations of the page. The theory has no other inferences than those of the
file and equality.

When the function of each operation is its name (`Returned`), every proposition of the kernel over the environment is,
up to computation, one of the theory (`Transcription.exists_sequent`, `Transcription.exists_statement`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises (CallReturn.Evaluation)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx)
open GuardedPremises (Query)
open FamilyFormation (Reading DerivesWith EqualityLaw programWith executionWith_iff)

variable {ks : List (Parametric.Scheme H Constructor)} {rs : List (Parametric.Scheme H ParametricDecode.Rule)}
  {d : Nat} {environment : Environment} {names : List Name}

/-- **The theory with the operations `ks` and the lines `rs` states what the environment stores.** -/
structure Transcription (ks : List (Parametric.Scheme H Constructor))
    (rs : List (Parametric.Scheme H ParametricDecode.Rule)) (environment : Environment) (names : List Name) where
  /-- The lines of the theory besides those of the core. -/
  lines : List (Reading (extension ks rs))
  /-- What they are about: the definition of an operation, or a known theorem. -/
  labels : List (Fin ks.length ⊕ Name)
  read : FamilyFormation.readings (extension ks rs) = .ok (inferences ++ lines)
  admitted : Admitted environment
  dictionary : Dictionary environment ks names
  transcribed : List.Forall₂ (Transcribes environment names) lines labels
  definitions : ∀ k : Fin ks.length,
    ((Head.named (names.getD k "")).body? environment).isSome = true → .inl k ∈ labels
  theorems : ∀ t ∈ environment.known, .inr t.name ∈ labels

/-- What the theory derives, by the lines of the file and equality. -/
abbrev TheoryDerives (ks : List (Parametric.Scheme H Constructor))
    (rs : List (Parametric.Scheme H ParametricDecode.Rule))
    (C : GuardedPremises.Interpretation (noNames ks (Params d))) : Query Judged (noNames ks (Params d)) → Prop :=
  DerivesWith (FamilyFormation.reconstructed (extension ks rs)) (noNames ks (Params d)) C EqualityLaw

/-! ## From an operation to its name and back -/

/-- **The function of an operation is its name**: the kernel computes the name from the operation abstracted over its
arguments, and this function is written with the operations of the page. -/
def Returned (ks : List (Parametric.Scheme H Constructor)) (names : List Name) : Prop :=
  ∀ (k : Fin ks.length) {d : Nat} (τ : Parameter (ks.get k).names → Srt d) (Γ : List (Srt d)),
    (∃ fuel, Tm.normalize fuel (write (calls names) (inContext Γ (function (.operation k τ)))) =
      some (typeApps (.named (names.getD k "")) (types (chosen τ)))) ∧
      ((∀ x, PlainSort (τ x)) →
        Plain (inContext Γ (function (.operation k τ : Symbol (noNames ks (Params d))))))

theorem plain_returned (k : Fin ks.length) {τ : Parameter (ks.get k).names → Srt d} {Γ : List (Srt d)}
    (plain : ∀ x, PlainSort (τ x))
    (same : sortsIn (inContext Γ (function (.operation k τ : Symbol (noNames ks (Params d))))) =
      some ((typesIn (function (.operation k (ownSorts _) : Symbol (noNames ks (Params (ks.get k).names.length))))).map
        (sortAt (chosen τ)))) :
    Plain (inContext Γ (function (.operation k τ : Symbol (noNames ks (Params d))))) :=
  plain_of_types plain _ same

theorem write_heq {Γ : List (Srt d)} {s s' : Srt d} (same : s = s') {t : T (noNames ks (Params d)) Γ s}
    {t' : T (noNames ks (Params d)) Γ s'} (h : HEq t t') : write (calls names) t = write (calls names) t' := by
  subst same
  cases h
  rfl

theorem plain_heq {Γ : List (Srt d)} {s s' : Srt d} (same : s = s') {t : T (noNames ks (Params d)) Γ s}
    {t' : T (noNames ks (Params d)) Γ s'} (h : HEq t t') (plain : Plain t) : Plain t' := by
  subst same
  cases h
  exact plain

/-- The kernel's term for a term in a context of simple types is that of a simply typed term in this context. -/
theorem exists_coded (named : List.Forall₂ (Named environment) ks names) {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d}
    (t : T (noNames ks (Params d)) (Δ.map sort) (sort a)) :
    ∃ m : STerm environment Δ a, Codes m (write (calls names) t) := by
  have found : ∃ m : STerm environment ((Δ.map sort).map kind) (kind (sort a)), Codes m (write (calls names) t) :=
    ⟨_, codes_write (codes_calls named) t⟩
  rwa [map_kind_sort, kind_sort] at found

/-- Then the functions of the operations stand for the constants of the environment. -/
theorem Returned.returns (returned : Returned ks names) (dictionary : Dictionary environment ks names) :
    Returns (calls names) (operationOf (d := d) dictionary) := by
  intro Δ a c
  obtain ⟨k, τ, plain, head, kinds, sorted⟩ := exists_operation dictionary c
  have written := inContext_heq (Δ.map sort) sorted (operationOf_heq dictionary c plain head kinds)
  refine ⟨plain_heq sorted written ((returned k τ (Δ.map sort)).2 plain), ?_⟩
  obtain ⟨fuel, computed⟩ := (returned k τ (Δ.map sort)).1
  rw [write_heq sorted written] at computed
  obtain ⟨n, codes⟩ := exists_coded dictionary.named
    (onPage (operationOf dictionary) (.const c : STerm environment Δ a))
  have constant := only_constant (Δ := Δ) c (ts := types (chosen τ)) (by rw [types_eq, kinds])
  rw [head] at constant
  obtain ⟨_, same, conv⟩ := constant.converts codes.1 codes.2 computed
  cases same
  exact ⟨n, codes, conv⟩

/-! ## The theory is the logic of the environment -/

namespace Transcription
variable (page : Transcription ks rs environment names)
include page

/-- Each further line states something that the environment stores. -/
theorem states {r : Reading (extension ks rs)} (mem : r ∈ page.lines) :
    ∃ label, Transcribes environment names r label := by
  obtain ⟨label, -, one⟩ :=
    exists_line (List.Forall₂.flip (R := flip (Transcribes environment names)) page.transcribed) mem
  exact ⟨label, one⟩

variable (C : GuardedPremises.Interpretation (noNames ks (Params d)))

/-- **What the theory derives is the logic of the environment**: its lines hold in every simply typed logic of the
environment, and they give what the environment stores. -/
theorem presents : Presents environment (TheoryDerives ks rs C) (calls names) (operationOf page.dictionary) :=
  presents_of_lines page.read
    (fun _ mem => by
      obtain ⟨_, one⟩ := page.states mem
      cases one <;> rfl)
    stable_equalityLaw page.admitted.checked (codes_calls page.dictionary.named)
    (fun theory => ⟨fun _ mem =>
        have ⟨_, one⟩ := page.states mem
        one.valid page.dictionary page.admitted.checked theory,
      (FamilyFormation.equality_iff _).mpr valid_equality⟩)
    (fun closed holds equality => stores_of_lines page.dictionary page.admitted.checked page.transcribed
      page.definitions page.theorems closed ((FamilyFormation.equality_iff _).mp equality) holds)
    (shown_operations page.dictionary)

/-- **The theory is the logic of the environment.** It derives a sequent exactly when the kernel accepts it. -/
theorem agreement {Γ : List (Simple d)} (hs : List (T (noNames ks (Params d)) (Γ.map sort) prop))
    (p : T (noNames ks (Params d)) (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    TheoryDerives ks rs C ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔
      Accepts environment ⟨d, Γ.map reify, hs.map (write (calls names))⟩ (write (calls names) p) :=
  (page.presents C).agreement hs p plain

/-- **The translated theory is this logic, too.** The program that the general translation gives for the theory answers
a sequent exactly when the kernel accepts it. -/
theorem execution_agreement {Γ : List (Simple d)} (hs : List (T (noNames ks (Params d)) (Γ.map sort) prop))
    (p : T (noNames ks (Params d)) (Γ.map sort) prop) (plain : ∀ q ∈ p :: hs, Plain q) :
    (∃ tree, CallReturn.Evaluation (programWith (FamilyFormation.reconstructed (extension ks rs))
        (noNames ks (Params d)) C EqualityLaw) (.call ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩) () tree) ↔
      Accepts environment ⟨d, Γ.map reify, hs.map (write (calls names))⟩ (write (calls names) p) :=
  (executionWith_iff _ _ C _ _).trans (page.agreement C hs p plain)

/-- **Every sequent of the kernel can be asked of the theory.** For propositions `q` and `H` in a context of plain types
there is a sequent of the page with the same normal forms, and the theory derives it exactly when the kernel accepts
`q` from `H`. -/
theorem exists_sequent (returned : Returned ks names) {Θ : List Tp} {H : List Tm} {q : Tm}
    (types : ∀ a ∈ Θ, a.plainWellFormed d = true)
    (typed : ∀ t ∈ q :: H, inferTerm environment d Θ t = some .prop) :
    ∃ (Γ : List (Simple d)) (hs : List (T (noNames ks (Params d)) (Γ.map sort) prop))
      (p : T (noNames ks (Params d)) (Γ.map sort) prop), Γ.map reify = Θ ∧ (∀ r ∈ p :: hs, Plain r) ∧
        SameNormal environment (write (calls names) p) q ∧
          List.Forall₂ (SameNormal environment) (hs.map (write (calls names))) H ∧
            ∀ C : GuardedPremises.Interpretation (noNames ks (Params d)),
              TheoryDerives ks rs C ⟨Γ.map sort, hs.map «theorem», «theorem» p⟩ ↔ Accepts environment ⟨d, Θ, H⟩ q :=
  Presents.exists_sequent page.presents (returned.returns page.dictionary) page.admitted.checked types typed

/-- **Every statement of the kernel can be asked of the theory.** Let `p` be a proposition that the kernel admits as a
statement in the environment. There is a proposition of the page, with a type variable for each type quantifier of `p`,
that has the same normal form when these quantifiers are put in front. The theory derives it exactly when the checker
accepts a proof of `p`, and exactly when the kernel accepts `p` by the inferences of the checking file. -/
theorem exists_statement (returned : Returned ks names) {p : Tm}
    (statement : checkProposition environment 0 [] p = true) :
    ∃ (d : Nat) (q : T (noNames ks (Params d)) [] prop), Plain q ∧
      SameNormal environment (typeAlls d (write (calls names) q)) p ∧
        ∀ C : GuardedPremises.Interpretation (noNames ks (Params d)),
          (TheoryDerives ks rs C ⟨[], [], «theorem» q⟩ ↔ HasProof environment p) ∧
            (TheoryDerives ks rs C ⟨[], [], «theorem» q⟩ ↔ Accepts environment ⟨0, [], []⟩ p) := by
  obtain ⟨d, r, rfl, typed⟩ := exists_typeAlls statement
  rw [Nat.zero_add] at typed
  exact ⟨d, Presents.exists_statement page.presents (returned.returns page.dictionary) page.admitted.checked typed⟩

end Transcription

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
