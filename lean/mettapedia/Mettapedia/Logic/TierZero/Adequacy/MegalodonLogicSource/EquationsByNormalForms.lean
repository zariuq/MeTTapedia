module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.TheoryExamples

/-!
# Megalodon's normalizer decides equations of the page

On Megalodon's page `x == y` holds up to computation and the definitions. For terms that are written with the operations
of the page (`Plain`) the kernel's normalizer decides this.

* `Presents.equation_iff`: a set of sequents that is the logic of an environment contains the equation of two plain
  terms exactly when the kernel computes the same normal form for both. The hypotheses do not matter. For the theories
  of the page these are `Logic.equation_iff` and `SetTheory.equation_iff`.
* `sameNormalForm` compares normal forms as a program. The kernel's normalizer gets a bound for its steps, and the
  program looks for a bound that is large enough. There is one for every term of the page (`Presents.ends`).

In the examples, `(fun p => p -> p) False` equals `(forall p, p) -> False`, which takes a computation and the definition
of `False` (`applied_equal`). `False` does not equal `forall p, p -> p`, under any hypotheses (`falsity_unequal`).
-/

@[expose] public section

set_option autoImplicit false
-- one of the two theories is called `Logic`, like the directory
set_option linter.dupNamespace false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL (Ctx)
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open GuardedPremises (Query)
open FamilyFormation (DerivesWith reconstructed EqualityLaw equation)

variable {ks : List (Parametric.Scheme H Constructor)} {d : Nat} {environment : Environment}
  {B : Frame (Constructor.signature (Terms ks) (Params d))}

/-! ## The normal form as a program -/

/-- The normalizer of the kernel ends on a term, for some bound on its steps. -/
abbrev Ends (environment : Environment) (t : Tm) : Prop :=
  ∃ fuel, (MathdataKernel.normalize environment fuel t).isSome = true

/-- **The normal form of a term on which the normalizer ends**, with the least bound for which it does. -/
def normalForm {t : Tm} (ends : Ends environment t) : Tm :=
  (MathdataKernel.normalize environment (Nat.find ends) t).get (Nat.find_spec ends)

/-- **Whether two terms have the same normal form.** -/
def sameNormalForm {t u : Tm} (ends : Ends environment t) (ends' : Ends environment u) : Bool :=
  decide (normalForm ends = normalForm ends')

theorem Computes.ends {t u : Tm} (h : Computes environment t u) : Ends environment t := by
  obtain ⟨bound, computes⟩ := h
  exact ⟨bound, Option.isSome_iff_exists.mpr ⟨u, computes bound (Nat.le_refl _)⟩⟩

theorem computes_normalForm {t : Tm} (ends : Ends environment t) : Computes environment t (normalForm ends) :=
  ⟨_, fun _ le => normalize_mono le (Option.some_get (Nat.find_spec ends)).symm⟩

/-- The program answers yes exactly when the kernel computes the same normal form for both terms. -/
theorem sameNormalForm_iff {t u : Tm} (ends : Ends environment t) (ends' : Ends environment u) :
    sameNormalForm ends ends' = true ↔ SameNormal environment t u := by
  refine decide_eq_true_iff.trans ⟨fun same => ⟨_, computes_normalForm ends, same ▸ computes_normalForm ends'⟩, ?_⟩
  rintro ⟨r, one, two⟩
  exact ((computes_normalForm ends).unique one).trans (two.unique (computes_normalForm ends'))

/-- The kernel computes the same normal form for two terms exactly when their simply typed terms are convertible. -/
theorem sameNormal_iff_alike (checked : Checked environment) {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d}
    {m n : STerm environment Δ a} {t u : Tm} (one : Codes m t) (two : Codes n u) :
    SameNormal environment t u ↔ Alike m n := by
  obtain ⟨pure, rfl⟩ := one
  obtain ⟨pure', rfl⟩ := two
  have reads := reads_erase (environment := environment) pure
  have reads' := reads_erase (environment := environment) pure'
  refine ⟨fun same => ?_, sameNormal_of_conv checked reads reads'⟩
  have normals : normal m = normal n :=
    erase_injective (reads.pure_normal checked) (reads'.pure_normal checked)
      ((reads.final_eq checked).symm.trans (same.final_eq.trans (reads'.final_eq checked)))
  have conv : BetaEtaConv (expand m) (expand n) :=
    .trans _ _ _ (normal_conv m) (normals ▸ .symm _ _ (normal_conv n))
  exact conv

/-! ## Equations in the logic of an environment -/

namespace Presents
variable {D : Query Judged B → Prop} {heads : Heads B} {κ : Written B environment}
  (presents : Presents environment D heads κ)
include presents

/-- **The normalizer ends on every term of the page.** -/
theorem ends {Γ : List (Srt d)} {s : Srt d} (t : T B Γ s) : Ends environment (write heads t) := by
  obtain ⟨g, agree, -⟩ := presents.sound
  have codes := codes_write agree t
  exact codes.2 ▸ ((reads_erase codes.1).computes presents.checked).ends

/-- **The two sides of an equation have the same normal form**, for all terms. -/
theorem sameNormal {Γ : List (Srt d)} {s : Srt d} {hs : List (T B Γ prop)} {l r : T B Γ s}
    (derived : D ⟨Γ, hs.map «theorem», equation (js := judgments) l r⟩) :
    SameNormal environment (write heads l) (write heads r) := by
  obtain ⟨g, agree, sound⟩ := presents.sound
  exact (sameNormal_iff_alike presents.checked (codes_write agree l) (codes_write agree r)).mpr
    ((sound (accepted_theory presents.checked) _ derived).alike rfl)

variable {Γ : List (Simple d)} {a : Simple d} {l r : T B (Γ.map sort) (sort a)}

/-- **Plain terms with the same normal form are equal**, under all hypotheses. -/
theorem same_of_sameNormal (left : Plain l) (right : Plain r)
    (same : SameNormal environment (write heads l) (write heads r)) : Same D l r := by
  have equality := presents.stores.equality
  have shown {t : T B (Γ.map sort) (sort a)} (plain : Plain t) :=
    Shown.at (α := a) (shown equality presents.stores.closed presents.symbols t plain)
  obtain ⟨m, codes, one⟩ := shown left
  obtain ⟨n, codes', two⟩ := shown right
  have conv := (sameNormal_iff_alike presents.checked codes codes').mp same
  exact .trans equality one (.trans equality (presents.stores.same presents.checked conv) (.symm equality two))

/-- **The equation of two plain terms is derived exactly when the kernel computes the same normal form for both.** The
hypotheses do not matter. -/
theorem equation_iff (hs : List (T B (Γ.map sort) prop)) (left : Plain l) (right : Plain r) :
    D ⟨Γ.map sort, hs.map «theorem», equation (js := judgments) l r⟩ ↔
      SameNormal environment (write heads l) (write heads r) :=
  ⟨presents.sameNormal, fun same => presents.same_of_sameNormal left right same _⟩
end Presents

/-! ## The two theories -/

namespace Logic

/-- The normalizer ends on every term of the theory. -/
theorem ends {Γ : List (Srt d)} {s : Srt d} (t : T Γ s) : Ends connectives (code t) := by
  obtain ⟨C⟩ := exists_interpretation (frame d)
  exact (transcription.presents C).ends t

/-- **`Logic()` derives an equation of plain terms exactly when both have the same normal form**, which the program
decides. -/
theorem equation_iff (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Simple d)} {a : Simple d}
    (hs : List (T (Γ.map sort) prop)) {l r : T (Γ.map sort) (sort a)} (left : Plain l) (right : Plain r) :
    DerivesWith (reconstructed signature) (frame d) C EqualityLaw
        ⟨Γ.map sort, hs.map «theorem», equation (js := judgments) l r⟩ ↔
      sameNormalForm (ends l) (ends r) = true :=
  ((transcription.presents C).equation_iff hs left right).trans (sameNormalForm_iff _ _).symm
end Logic

namespace SetTheory

/-- The normalizer ends on every term of the theory. -/
theorem ends {Γ : List (Srt d)} {s : Srt d} (t : T Γ s) : Ends egal (code t) := by
  obtain ⟨C⟩ := exists_interpretation (frame d)
  exact (transcription.presents C).ends t

/-- **The same for `SetTheory()`.** Its axioms give theorems, and no further equations. -/
theorem equation_iff (C : GuardedPremises.Interpretation (frame d)) {Γ : List (Simple d)} {a : Simple d}
    (hs : List (T (Γ.map sort) prop)) {l r : T (Γ.map sort) (sort a)} (left : Plain l) (right : Plain r) :
    DerivesWith (reconstructed signature) (frame d) C EqualityLaw
        ⟨Γ.map sort, hs.map «theorem», equation (js := judgments) l r⟩ ↔
      sameNormalForm (ends l) (ends r) = true :=
  ((transcription.presents C).equation_iff hs left right).trans (sameNormalForm_iff _ _).symm
end SetTheory

/-! ## Examples -/

namespace Examples

/-- Unfold the normalizer, and let Lean's kernel compute the normal form. -/
local macro "run_normalizer" : tactic =>
  `(tactic| (simp only [MathdataKernel.normalize, deltaNormalize_eq]; decide +kernel))

/-- `(fun p => p -> p) False`. -/
def applied : Logic.T (d := 0) [] prop := Ap (Lam (a := prop) (Imp v₀ v₀)) falsity

/-- `(forall p, p) -> False`. -/
def implied : Logic.T (d := 0) [] prop := Imp falsum falsity

/-- `forall p, p -> p`. -/
def trivial : Logic.T (d := 0) [] prop := All (a := prop) (Imp v₀ v₀)

/-- **An equation that holds by a computation and a definition.** -/
theorem applied_equal (C : GuardedPremises.Interpretation (Logic.frame 0)) :
    DerivesWith (reconstructed Logic.signature) (Logic.frame 0) C EqualityLaw
      ⟨[], [], equation (js := judgments) applied implied⟩ := by
  have left : MathdataKernel.normalize connectives 2 (Logic.code applied) =
      some (.imp (.all .prop (.db 0)) (.all .prop (.db 0))) := by run_normalizer
  have right : MathdataKernel.normalize connectives 2 (Logic.code implied) =
      some (.imp (.all .prop (.db 0)) (.all .prop (.db 0))) := by run_normalizer
  exact ((Logic.transcription.presents C).equation_iff (Γ := []) (a := .prop) []
    (plain_of_sorts [.prop, .prop, .prop, .prop] (by kernel_rfl)) (plain_of_sorts [.prop] (by kernel_rfl))).mpr
      ⟨_, ⟨2, fun _ le => normalize_mono le left⟩, ⟨2, fun _ le => normalize_mono le right⟩⟩

theorem falsity_computed : MathdataKernel.normalize connectives 2 (Logic.code (falsity : Logic.T (d := 0) [] prop)) =
    some (.all .prop (.db 0)) := by run_normalizer

/-- `False` has the same normal form as its definition `forall p, p`. -/
theorem falsity_falsum : SameNormal connectives (Logic.code (falsity : Logic.T (d := 0) [] prop))
    (Logic.code (falsum : Logic.T (d := 0) [] prop)) := by
  have right : MathdataKernel.normalize connectives 2 (Logic.code (falsum : Logic.T (d := 0) [] prop)) =
      some (.all .prop (.db 0)) := by run_normalizer
  exact ⟨_, ⟨2, fun _ le => normalize_mono le falsity_computed⟩, ⟨2, fun _ le => normalize_mono le right⟩⟩

/-- `False` does not have the same normal form as `forall p, p -> p`. -/
theorem falsity_trivial : ¬ SameNormal connectives (Logic.code (falsity : Logic.T (d := 0) [] prop))
    (Logic.code trivial) := by
  have right : MathdataKernel.normalize connectives 2 (Logic.code trivial) =
      some (.all .prop (.imp (.db 0) (.db 0))) := by run_normalizer
  intro same
  have values := same.final_eq
  rw [final_of_normalize falsity_computed, final_of_normalize right] at values
  cases values

/-- **An equation that does not hold**, whatever is assumed. -/
theorem falsity_unequal (C : GuardedPremises.Interpretation (Logic.frame 0)) (hs : List (Logic.T (d := 0) [] prop)) :
    ¬ DerivesWith (reconstructed Logic.signature) (Logic.frame 0) C EqualityLaw
      ⟨[], hs.map «theorem», equation (js := judgments) falsity trivial⟩ := fun derived =>
  falsity_trivial ((Logic.transcription.presents C).sameNormal derived)
end Examples

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
