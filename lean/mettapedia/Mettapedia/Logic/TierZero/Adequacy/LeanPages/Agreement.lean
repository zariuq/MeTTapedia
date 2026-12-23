module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPages.Completeness
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource

/-!
# Lean's core page derives exactly Lean's typed equality

`LeanLogic.module` writes the core of Lean's logic as the theory `Lean()`: levels, names and expressions, the judgments
`e ≡ f : A`, `x ∈ A` and `l ≈ m`, and eleven inferences. This file compares it with lean4lean's typed equality
`VEnv.IsDefEq`, whose diagonal is typing.

An environment has constants and equations. They are not on the page. They are the lines of a development (`Line`),
closed facts without premises, and so is the equality of two levels.

* `language_eq` and `inferences_read`: the theorems are about what the loader reads from the file.
* `agreement`: the page derives `e ≡ f : A` from the hypotheses of a context, with the lines of an environment, exactly
  when lean4lean's `e ≡ f : A` holds in the context. `agreement_lookup` and `agreement_sameLevel` say the same for the
  other two judgments.
* `execution_agreement`: so does the program that the general translation of definitions gives for the page.
* `readings_agree`: `LeanLogicSource` reads the same theory in another way, and the two readings derive the same.
* `valid_of_derives` covers the sequents with other hypotheses: what the page derives holds in Lean's typed equality.

The terms of the environment are closed, the terms of the judgment are in the scope of the context, and so is every type
in the context. Nothing else is assumed: the constants need not have well-formed types, and no theorem about normal
forms, uniqueness of types or injectivity is used. The page has expressions that are no term of Lean, such as a level
parameter with a negative number. About these only `valid_of_derives` says something.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

open Lean4Lean (VExpr VLevel VEnv Lookup CtxClosed)
open LeanCore (EnvClosed)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs (Lines)
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.OSLF.Binding
open GuardedPremises (Query Facts)
open FamilyFormation (Instances DerivesWith programWith executionWith_iff)

/-- **What the loader reads for `Lean()`** are the declarations that `signature` writes out. -/
theorem language_eq : Lean.language = .ok ⟨Lean.page.families, signature⟩ := by
  rw [← signature_eq]
  exact Lean.language_eq

variable {V : Type}

/-! ## A context of Lean on the page -/

/-- One variable for each type of the context. -/
def scopeOf (Δ : List VExpr) : List (Ty H V) := Δ.map fun _ => expr

/-- The variables of a context as expressions of the page. Indices beyond the context are never used. -/
def variableAt : (Δ : List VExpr) → Choice (scopeOf (V := V) Δ)
  | [] => noVariable
  | _ :: Δ => (variableAt Δ).bound

/-- The hypothesis `x ∈ A` for every variable of the context. -/
def hypotheses : (Δ : List VExpr) → Facts Judged (names (V := V)) (scopeOf Δ)
  | [] => []
  | A :: Δ => assuming (encode (variableAt Δ) A) (hypotheses Δ)

/-- The variables of a context, read as themselves. -/
def indices : (Δ : List VExpr) → Env (scopeOf (V := V) Δ)
  | [] => fun _ x => nomatch x
  | _ :: Δ => (indices Δ).push [expr]

theorem term_variableAt : ∀ Δ : List VExpr, ∀ i < Δ.length, term (indices (V := V) Δ) (variableAt Δ i) = .bvar i
  | [] => fun _ impossible => absurd impossible (Nat.not_lt_zero _)
  | _ :: Δ => term_bound (term_variableAt Δ)

/-- A term of the context is read back from what is written. -/
theorem term_written {Δ : List VExpr} {e : VExpr} (inScope : e.ClosedN Δ.length) :
    term (indices (V := V) Δ) (encode (variableAt Δ) e) = e :=
  term_encode e inScope (term_variableAt Δ)

/-- The hypotheses of a context hold in it. -/
theorem hypotheses_hold {env : VEnv} {U : Nat} (closed : EnvClosed env) :
    ∀ {Δ : List VExpr}, CtxClosed Δ → ∀ j ∈ hypotheses (V := V) Δ, Says env U Δ (indices Δ) j
  | [], _ => fun _ mem => absurd mem List.not_mem_nil
  | A :: Δ, context => by
    have h := assuming_says closed (encode (variableAt Δ) A) (hypotheses_hold (U := U) closed context.1)
    rwa [term_written context.2] at h

/-- Every variable of the context has its type among the hypotheses. -/
theorem lookup_hypotheses : ∀ (Δ : List VExpr) (i : Nat) (A : VExpr), Lookup Δ i A →
    lookup (variableAt (V := V) Δ i) (encode (variableAt Δ) A) ∈ hypotheses Δ
  | [] => fun _ _ found => nomatch found
  | A :: Δ => assuming_mem (lookup_hypotheses Δ) A

/-! ## The agreement -/

/-- What the page derives together with the lines of an environment, for terms with at most `U` level parameters. -/
abbrev Derives (env : VEnv) (U : Nat) [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V))) :=
  DerivesWith (FamilyFormation.reconstructed signature) names C (Lines (Line env U))

variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V))) {env : VEnv} {U : Nat}
  (closed : EnvClosed env) {Δ : List VExpr} (context : CtxClosed Δ)
include closed context

/-- **Lean's core page derives exactly Lean's typed equality.** For every environment of closed terms, the page derives
`e ≡ f : A` from the hypotheses of a context and the lines of the environment exactly when `e` and `f` are equal terms
of the type `A` in that context. -/
theorem agreement {e f A : VExpr} (left : e.ClosedN Δ.length) (right : f.ClosedN Δ.length)
    (type : A.ClosedN Δ.length) :
    Derives env U C ⟨scopeOf Δ, hypotheses Δ,
        equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩ ↔
      env.IsDefEq U Δ e f A := by
  constructor
  · intro derived
    have h := valid_of_derives closed derived Δ (indices Δ) (hypotheses_hold closed context)
    rwa [says_equal, term_written left, term_written right, term_written type] at h
  · intro same
    obtain ⟨inferences, lines⟩ := derives_closed (C := C) (Lines (Line env U))
    exact equal_mem lines inferences closed same (lookup_hypotheses Δ)

/-- The page derives `x ∈ A` exactly when `x` is a variable of the context and `A` its type. -/
theorem agreement_lookup {x A : VExpr} (inScope : x.ClosedN Δ.length) (type : A.ClosedN Δ.length) :
    Derives env U C ⟨scopeOf Δ, hypotheses Δ, lookup (encode (variableAt Δ) x) (encode (variableAt Δ) A)⟩ ↔
      ∃ i, x = .bvar i ∧ Lookup Δ i A := by
  constructor
  · intro derived
    have h := valid_of_derives closed derived Δ (indices Δ) (hypotheses_hold closed context)
    rwa [says_lookup, term_written inScope, term_written type] at h
  · rintro ⟨i, rfl, found⟩
    exact (derives_closed (C := C) (Lines (Line env U))).1.hypothesis (lookup_hypotheses Δ i A found)

/-- The page derives `l ≈ m` exactly when both are levels over the `U` parameters and have the same values. -/
theorem agreement_sameLevel (l m : VLevel) :
    Derives env U C ⟨scopeOf Δ, hypotheses Δ, sameLevel (encodeLevel l) (encodeLevel m)⟩ ↔
      l.WF U ∧ m.WF U ∧ l ≈ m := by
  constructor
  · intro derived
    have h := valid_of_derives closed derived Δ (indices Δ) (hypotheses_hold closed context)
    rwa [says_sameLevel, levelOf_encode, levelOf_encode] at h
  · rintro ⟨wf, wf', same⟩
    exact sameLevel_mem (derives_closed (C := C) (Lines (Line env U))).2 wf wf' same

/-- **The translated page is Lean's typed equality.** The program that the general translation gives for the page, with
the lines of an environment, answers `e ≡ f : A` exactly when it holds in the environment. -/
theorem execution_agreement {e f A : VExpr} (left : e.ClosedN Δ.length) (right : f.ClosedN Δ.length)
    (type : A.ClosedN Δ.length) :
    (∃ tree, CallReturn.Evaluation (programWith (FamilyFormation.reconstructed signature) names C
        (Lines (Line env U)))
      (.call ⟨scopeOf Δ, hypotheses Δ,
        equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩) () tree) ↔
      env.IsDefEq U Δ e f A :=
  (executionWith_iff _ _ _ _ _).trans (agreement C closed context left right type)

/-- **The two ways of reading the file derive the same.** `LeanLogicSource` reads `Lean()` as judgments over lean4lean's
terms, and adds the constants and equations of an environment by inferences with premises about levels. For terms in
scope, the two readings derive the same typed equalities. -/
theorem readings_agree {e f A : VExpr} (left : e.ClosedN Δ.length) (right : f.ClosedN Δ.length)
    (type : A.ClosedN Δ.length) :
    Derives env U C ⟨scopeOf Δ, hypotheses Δ,
        equal (encode (variableAt Δ) e) (encode (variableAt Δ) f) (encode (variableAt Δ) A)⟩ ↔
      LeanLogicSource.derives env U LeanLogicSource.source
        ⟨Δ.length, LeanHypothetical.hyps Δ, LeanHypothetical.eqJ e f A⟩ :=
  (agreement C closed context left right type).trans (LeanLogicSource.derivable_iff env U closed Δ e f A).symm

omit [DecidableEq V] closed context

/-! ## Examples

A proof of `∀ p : Prop, p → p` is derived in every environment. A constant is typed exactly when it is declared: with
the axioms `P : Prop` and `p : P` the page derives `p : P`, and with the first alone it does not. -/

/-- `fun (p : Prop) (h : p) => h`. -/
def identity : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

/-- `∀ p : Prop, p → p`. -/
def identityType : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))

/-- **The page derives that `fun (p : Prop) (h : p) => h` proves `∀ p : Prop, p → p`.** -/
theorem identity_derived [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V)))
    (closed : EnvClosed env) :
    Derives env U C ⟨[], [], equal (encode noVariable identity) (encode noVariable identity)
      (encode noVariable identityType)⟩ :=
  (agreement C closed (Δ := []) trivial (by simp [identity, VExpr.ClosedN]) (by simp [identity, VExpr.ClosedN])
    (by simp [identityType, VExpr.ClosedN])).mpr
      (.lamDF (.sortDF trivial trivial rfl) (.lamDF (.bvar .zero) (.bvar .zero)))

/-- Every constant in a term has the property `P`. -/
def AllConstants (P : Lean.Name → Prop) : VExpr → Prop
  | .bvar _ | .sort _ => True
  | .const c _ => P c
  | .app f a | .lam f a | .forallE f a => AllConstants P f ∧ AllConstants P a

section
variable {P : Lean.Name → Prop}

theorem AllConstants.liftN : (e : VExpr) → (n k : Nat) → AllConstants P e → AllConstants P (e.liftN n k)
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h => h
  | .app f a, n, k, h => ⟨liftN f n k h.1, liftN a n k h.2⟩
  | .lam A b, n, k, h => ⟨liftN A n k h.1, liftN b n (k + 1) h.2⟩
  | .forallE A B, n, k, h => ⟨liftN A n k h.1, liftN B n (k + 1) h.2⟩

theorem AllConstants.inst {a : VExpr} (argument : AllConstants P a) :
    (e : VExpr) → (k : Nat) → AllConstants P e → AllConstants P (e.inst a k)
  | .bvar i, k, _ => by
    unfold VExpr.inst VExpr.instVar
    split
    · trivial
    · split
      · exact liftN a k 0 argument
      · trivial
  | .sort _, _, h | .const _ _, _, h => h
  | .app f b, k, h => ⟨inst argument f k h.1, inst argument b k h.2⟩
  | .lam A b, k, h => ⟨inst argument A k h.1, inst argument b (k + 1) h.2⟩
  | .forallE A B, k, h => ⟨inst argument A k h.1, inst argument B (k + 1) h.2⟩

theorem AllConstants.instL {ls : List VLevel} : (e : VExpr) → AllConstants P e → AllConstants P (e.instL ls)
  | .bvar _, h | .sort _, h | .const _ _, h => h
  | .app f a, h | .lam f a, h | .forallE f a, h => ⟨instL f h.1, instL a h.2⟩

/-- **A typed equality mentions only declared constants**, if this is true of the environment and the context. -/
theorem allConstants_of_isDefEq
    (constants : ∀ c ci, env.constants c = some ci → P c ∧ AllConstants P ci.type)
    (equations : ∀ df, env.defeqs df → AllConstants P df.lhs ∧ AllConstants P df.rhs ∧ AllConstants P df.type)
    {Δ : List VExpr} {e f A : VExpr} (h : env.IsDefEq U Δ e f A) :
    (∀ B ∈ Δ, AllConstants P B) → AllConstants P e ∧ AllConstants P f ∧ AllConstants P A := by
  have lookups {Δ : List VExpr} {i : Nat} {A : VExpr} (found : Lookup Δ i A) :
      (∀ B ∈ Δ, AllConstants P B) → AllConstants P A := by
    induction found with
    | zero => intro all; exact .liftN _ _ _ (all _ (.head _))
    | succ _ ih => intro all; exact .liftN _ _ _ (ih fun B mem => all B (.tail _ mem))
  induction h with
  | bvar found => intro all; exact ⟨trivial, trivial, lookups found all⟩
  | symm _ ih => intro all; exact ⟨(ih all).2.1, (ih all).1, (ih all).2.2⟩
  | trans _ _ ih ih' => intro all; exact ⟨(ih all).1, (ih' all).2.1, (ih all).2.2⟩
  | sortDF => intro _; exact ⟨trivial, trivial, trivial⟩
  | constDF found =>
    intro _
    obtain ⟨name, type⟩ := constants _ _ found
    exact ⟨name, name, .instL _ type⟩
  | appDF _ _ ih ih' =>
    intro all
    obtain ⟨f, g, _, B⟩ := ih all
    obtain ⟨a, b, _⟩ := ih' all
    exact ⟨⟨f, a⟩, ⟨g, b⟩, .inst a _ _ B⟩
  | lamDF _ _ ih ih' =>
    intro all
    obtain ⟨A, A', _⟩ := ih all
    obtain ⟨b, b', B⟩ := ih' (List.forall_mem_cons.mpr ⟨A, all⟩)
    exact ⟨⟨A, b⟩, ⟨A', b'⟩, ⟨A, B⟩⟩
  | forallEDF _ _ ih ih' =>
    intro all
    obtain ⟨A, A', _⟩ := ih all
    obtain ⟨b, b', _⟩ := ih' (List.forall_mem_cons.mpr ⟨A, all⟩)
    exact ⟨⟨A, b⟩, ⟨A', b'⟩, trivial⟩
  | defeqDF _ _ ih ih' => intro all; exact ⟨(ih' all).1, (ih' all).2.1, (ih all).2.1⟩
  | beta _ _ ih ih' =>
    intro all
    obtain ⟨a, _, A⟩ := ih' all
    obtain ⟨e, _, B⟩ := ih (List.forall_mem_cons.mpr ⟨A, all⟩)
    exact ⟨⟨⟨A, e⟩, a⟩, .inst a _ _ e, .inst a _ _ B⟩
  | eta _ ih =>
    intro all
    obtain ⟨e, _, A, B⟩ := ih all
    exact ⟨⟨A, .liftN _ _ _ e, trivial⟩, e, A, B⟩
  | proofIrrel _ _ _ _ ih ih' => intro all; exact ⟨(ih all).1, (ih' all).1, (ih all).2.2⟩
  | extra found =>
    intro _
    obtain ⟨left, right, type⟩ := equations _ found
    exact ⟨.instL _ left, .instL _ right, .instL _ type⟩
end

/-- The axioms `P : Prop` and `p : P`. -/
def withProof : VEnv where
  constants c := if c = `P then some ⟨0, .sort .zero⟩ else if c = `p then some ⟨0, .const `P []⟩ else none
  defeqs _ := False

/-- The axiom `P : Prop` alone. -/
def withoutProof : VEnv where
  constants c := if c = `P then some ⟨0, .sort .zero⟩ else none
  defeqs _ := False

theorem closed_withProof : EnvClosed withProof where
  constants c ci found := by
    simp only [withProof] at found
    split at found
    · cases found; trivial
    · split at found
      · cases found; trivial
      · cases found
  defeqs _ impossible := impossible.elim

/-- The only constant is `P`, and it is a proposition. -/
theorem constants_withoutProof (c : Lean.Name) (ci : Lean4Lean.VConstant) (found : withoutProof.constants c = some ci) :
    c = `P ∧ ci = ⟨0, .sort .zero⟩ := by
  simp only [withoutProof] at found
  split at found
  · next same => cases found; exact ⟨same, rfl⟩
  · cases found

theorem closed_withoutProof : EnvClosed withoutProof where
  constants c ci found := by obtain ⟨_, rfl⟩ := constants_withoutProof c ci found; trivial
  defeqs _ impossible := impossible.elim

variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V)))

/-- With the axiom `p : P` the page derives `p : P`. -/
theorem derived_with_proof :
    Derives withProof 0 C ⟨[], [], equal (encode noVariable (.const `p [])) (encode noVariable (.const `p []))
      (encode noVariable (.const `P []))⟩ :=
  (agreement C closed_withProof (Δ := []) trivial (closed_const _ _) (closed_const _ _) (closed_const _ _)).mpr
    (.constDF (ci := ⟨0, .const `P []⟩) (by simp [withProof]) nofun nofun rfl .nil)

/-- **Without it the page does not.** -/
theorem not_derived_without_proof :
    ¬ Derives withoutProof 0 C ⟨[], [], equal (encode noVariable (.const `p [])) (encode noVariable (.const `p []))
      (encode noVariable (.const `P []))⟩ := by
  intro derived
  have typed := (agreement C closed_withoutProof (Δ := []) trivial (closed_const _ _) (closed_const _ _)
    (closed_const _ _)).mp derived
  have known : `p = `P := (allConstants_of_isDefEq (P := (· = `P))
    (fun c ci found => by obtain ⟨same, rfl⟩ := constants_withoutProof c ci found; exact ⟨same, trivial⟩)
    (fun _ (impossible : False) => impossible.elim) typed (fun _ none => absurd none List.not_mem_nil)).1
  simp at known

end Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core

#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.language_eq
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.inferences_read
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.valid_of_derives
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.agreement_lookup
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.agreement_sameLevel
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.execution_agreement
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.readings_agree
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.identity_derived
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.derived_with_proof
#print axioms Mettapedia.Logic.TierZero.Adequacy.LeanPages.Core.not_derived_without_proof
