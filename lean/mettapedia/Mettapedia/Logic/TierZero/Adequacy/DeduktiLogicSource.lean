module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Completeness
public import Mettapedia.GSLT.Dedukti.Confluence

/-!
# Dedukti's page is the λΠ-calculus modulo rewriting

`DeduktiLogic.module` writes the logic of Dedukti as a language definition: one kind of expression, the
judgment `t ∈ A`, the equation β and five inferences. This file compares it with the λΠ-calculus modulo
rewriting (`GSLT.Dedukti.LambdaPiModulo`), whose signatures give constants with their types, definitions and
rewrite rules.

A signature extends the page as its header says (`Declared`): a constant is an expression with an inference for
its type, and a definition or a rewrite rule is an equation. `==` is the equality that the equations generate
(`FamilyFormation.EqualityLaw`).

* `language_eq` and `inferences_read`: the theorems are about what the loader reads from the file.
* `agreement`: for every signature, context, term and type, the page derives `t ∈ A` from the context's
  hypotheses exactly when `t` has the type `A` modulo the rules. `agreement_equal` says that `l == r` is
  convertibility.
* `execution_agreement`: so does the program that the general translation of definitions gives for the page.
* `valid_of_derives` covers every other sequent of the page, with any hypotheses: it holds in the calculus.

No confluence or termination is assumed. The types and the definitions of the signature are closed terms, as
in every signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.GSLT.Dedukti (Theory Conv HasType LambdaPiModulo)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open GuardedPremises (Query Facts)
open FamilyFormation (equation Instances EqualityLaw DerivesWith programWith executionWith_iff derivesWith_closed)

variable {V : Type}

/-! ## A context of the calculus on the page -/

/-- Every type of a context mentions only the variables behind it. -/
def InScope : Ctx → Prop
  | [] => True
  | A :: Δ => LF.WellScoped Δ.length A ∧ InScope Δ

/-- One variable for each type of the context. -/
def scopeOf (Δ : Ctx) : List (Ty H V) := Δ.map fun _ => expr

/-- The variables of a context as expressions of the page. Indices beyond the context are never used. -/
def variableAt : (Δ : Ctx) → Choice (scopeOf (V := V) Δ)
  | [] => fun _ => sort type
  | _ :: Δ => (variableAt Δ).bound

/-- The hypothesis `x ∈ A` for every variable of the context. -/
def hypotheses : (Δ : Ctx) → Facts Judged (names (V := V)) (scopeOf Δ)
  | [] => []
  | A :: Δ => assuming (encode (variableAt Δ) A) (hypotheses Δ)

/-- The variables of a context, read as themselves. -/
def indices : (Δ : Ctx) → Env (scopeOf (V := V) Δ)
  | [] => fun _ x => nomatch x
  | _ :: Δ => (indices Δ).push [expr]

theorem read_variableAt : ∀ Δ : Ctx, ∀ i < Δ.length, read self (indices (V := V) Δ) (variableAt Δ i) = .var i
  | [] => fun _ impossible => absurd impossible (Nat.not_lt_zero _)
  | _ :: Δ => read_bound (read_variableAt Δ)

theorem sorted_indices : ∀ Δ : Ctx, Sorted (indices (V := V) Δ)
  | [] => fun x => nomatch x
  | _ :: Δ => (sorted_indices Δ).push

theorem read_term {Δ : Ctx} {t : LF.Term} (inScope : LF.WellScoped Δ.length t) :
    read self (indices (V := V) Δ) (encode (variableAt Δ) t) = t :=
  read_encode_scoped inScope (read_variableAt Δ)

theorem hypotheses_hold {Θ : Theory} (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) :
    ∀ {Δ : Ctx}, InScope Δ → ∀ j ∈ hypotheses (V := V) Δ, Says self Θ Δ (indices Δ) j
  | [], _ => fun _ mem => absurd mem List.not_mem_nil
  | A :: Δ, inScope => by
    have h := assuming_says self bodies types (encode (variableAt Δ) A) (hypotheses_hold bodies types inScope.2)
    rwa [read_term inScope.1] at h

theorem lookup_hypotheses : ∀ (Δ : Ctx) (i : Nat) (C : LF.Term), ctxLookup Δ i = some C →
    typed (variableAt (V := V) Δ i) (encode (variableAt Δ) C) ∈ hypotheses Δ
  | [] => fun i C found => by simp [Mettapedia.GSLT.Dedukti.ctxLookup_eq_getElem?] at found
  | A :: Δ => assuming_mem (lookup_hypotheses Δ) A

/-! ## The agreement -/

/-- What the page derives together with a signature. -/
abbrev Derives (Θ : Theory) [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V))) :=
  DerivesWith (FamilyFormation.reconstructed signature) names C (EqualityLaw ⊔ Declared Θ)

variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V))) {Θ : Theory}

theorem derives_all (Θ : Theory) : Closed (Derives Θ C) ∧
    FamilyFormation.Equality (js := judgments) (Derives Θ C) ∧ Instances.Holds (Declared Θ) (Derives Θ C) := by
  obtain ⟨closed, further⟩ := derives_closed (C := C) (EqualityLaw ⊔ Declared Θ)
  obtain ⟨equality, declared⟩ := (Instances.holds_sup _ _ _).mp further
  exact ⟨closed, (FamilyFormation.equality_iff _).mp equality, declared⟩

variable (bodies : Θ.ClosedBodies) (types : Θ.ClosedTypes) {Δ : Ctx} (context : InScope Δ)
include bodies types context

/-- **Dedukti's page is the λΠ-calculus modulo rewriting.** For every signature, the page derives `t ∈ A` from
the hypotheses of a context exactly when `t` has the type `A` in that context, modulo the rules of the
signature. -/
theorem agreement {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    Derives Θ C ⟨scopeOf Δ, hypotheses Δ, typed (encode (variableAt Δ) t) (encode (variableAt Δ) A)⟩ ↔
      LambdaPiModulo Θ Δ t A := by
  constructor
  · intro derived
    have h := valid_of_derives bodies types derived Δ (indices Δ) (sorted_indices Δ)
      (hypotheses_hold bodies types context)
    rwa [says_typed, read_term term, read_term type] at h
  · intro typing
    obtain ⟨closed, equality, declared⟩ := derives_all C Θ
    exact typed_mem closed equality declared typing _ _ (lookup_hypotheses Δ)

/-- The page's `==` is convertibility. -/
theorem agreement_equal {l r : LF.Term} (left : LF.WellScoped Δ.length l) (right : LF.WellScoped Δ.length r) :
    Derives Θ C ⟨scopeOf Δ, hypotheses Δ, equation (encode (variableAt Δ) l) (encode (variableAt Δ) r)⟩ ↔
      Conv Θ l r := by
  constructor
  · intro derived
    have h := valid_of_derives bodies types derived Δ (indices Δ) (sorted_indices Δ)
      (hypotheses_hold bodies types context)
    have h := (says_equation self Θ _ _).mp h
    rwa [read_term left, read_term right] at h
  · intro convertible
    obtain ⟨closed, equality, declared⟩ := derives_all C Θ
    exact conv_mem closed equality declared convertible _ _

/-- **The translated page is the λΠ-calculus modulo rewriting.** The program that the general translation gives
for the page, with a signature, answers `t ∈ A` exactly when `t` has the type `A` modulo the signature. -/
theorem execution_agreement {t A : LF.Term} (term : LF.WellScoped Δ.length t) (type : LF.WellScoped Δ.length A) :
    (∃ tree, CallReturn.Evaluation (programWith (FamilyFormation.reconstructed signature) names C
        (EqualityLaw ⊔ Declared Θ))
      (.call ⟨scopeOf Δ, hypotheses Δ, typed (encode (variableAt Δ) t) (encode (variableAt Δ) A)⟩) () tree) ↔
      LambdaPiModulo Θ Δ t A :=
  (executionWith_iff _ _ _ _ _).trans (agreement C bodies types context term type)

/-! ## Examples

The term `λf:P. λx:Q. f x` has the type `P → Q → Q` only if `P` is the same type as `Q → Q`. -/

section
omit bodies types context
open Mettapedia.GSLT.Dedukti.Example (withRule withoutRule)

/-- The types of `P` and `Q` are closed. -/
theorem closed_types (name : String) (A : LF.Term)
    (found : LFTyping.sigT Mettapedia.GSLT.Dedukti.Example.signature name = some A) :
    Mettapedia.GSLT.Dedukti.Closed A := by
  simp only [LFTyping.sigT, Mettapedia.GSLT.Dedukti.Example.signature, LFTyping.lookupType] at found
  split at found
  · cases found; exact .srt
  · split at found
    · cases found; exact .srt
    · cases found

theorem term_scoped : LF.WellScoped 0 Mettapedia.GSLT.Dedukti.Example.term :=
  .lam .con (.lam .con (.app (.var (by decide)) (.var (by decide))))

theorem type_scoped : LF.WellScoped 0 Mettapedia.GSLT.Dedukti.Example.type :=
  .pi .con (.pi .con .con)

/-- With the rewrite rule `P ⟶ Q → Q`, the page derives the typing. -/
theorem derived_with_rule :
    Derives withRule C ⟨[], [], typed (encode (variableAt []) Mettapedia.GSLT.Dedukti.Example.term)
      (encode (variableAt []) Mettapedia.GSLT.Dedukti.Example.type)⟩ :=
  (agreement C (Θ := withRule) (Δ := []) (fun _ _ found => nomatch found) closed_types trivial
    term_scoped type_scoped).mpr Mettapedia.GSLT.Dedukti.Example.typable_with_rule

/-- Without the rule it does not, though the constants are the same. -/
theorem not_derived_without_rule :
    ¬ Derives withoutRule C ⟨[], [], typed (encode (variableAt []) Mettapedia.GSLT.Dedukti.Example.term)
      (encode (variableAt []) Mettapedia.GSLT.Dedukti.Example.type)⟩ := by
  intro derived
  refine Mettapedia.GSLT.Dedukti.Example.untypable_without_rule
    (Mettapedia.GSLT.Dedukti.confluent_of_no_rule (fun _ _ found => nomatch found)
      fun _ impossible => absurd impossible List.not_mem_nil) _
    ((agreement C (Θ := withoutRule) (Δ := []) (fun _ _ found => nomatch found) closed_types trivial
      term_scoped type_scoped).mp derived)
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource

#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.language_eq
#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.inferences_read
#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.valid_of_derives
#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.agreement_equal
#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.execution_agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.derived_with_rule
#print axioms Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.not_derived_without_rule
