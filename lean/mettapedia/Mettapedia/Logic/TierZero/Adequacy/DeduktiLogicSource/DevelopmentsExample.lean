module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Developments
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesMeaning

/-!
# Three signatures of Dedukti

For each signature there is one statement that a checker accepts from its lines, and one that it accepts from none of
them. The checker is the one that is computed from the page. It knows nothing of the three signatures.

* `RuleExample`: two constants with the rewrite rule `P ⟶ Q → Q`, which has no pattern variables. From the lines with
  the rule, `λf:P. λx:Q. f x` has the type `P → Q → Q` (`term_checked`); without the rule it has not
  (`term_not_checked`).
* `Addition`: unary numbers with the two rewrite rules of addition, which have pattern variables. `1 + 1 == 2` is
  accepted (`sum_checked`) and `1 + 1 == 1` is not (`wrong_sum_not_checked`).
* `SimpleTypes.Calculus.Falsity`: simple type theory with one more constant, `false`, and its definition `∀p. p`. The
  term `λp. λh. h p` proves `∀p. false ⇒ p`, because `false` can be replaced by its definition (`exFalso_checked`). No
  term proves `false` (`false_not_checked`). So this library adds a name, and no contradiction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx Decl lift lookupBody)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti
open FamilyFormation (equation)
open JudgmentsWithProofs (ClosedJudgment everywhere checkerFrame Checked)

/-! ## A rewrite rule without pattern variables -/

namespace RuleExample
open Dedukti.Example (withRule withoutRule)

variable {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V)))
  (C' : GuardedPremises.Interpretation (checkerFrame signature SimpleTypes.no_proofs (names (V := V))))
include C

/-- From the lines of the signature with the rule `P ⟶ Q → Q`, the checker accepts a proof of the typing. -/
theorem term_checked : ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line withRule a) ∧
    Checked signature SimpleTypes.no_proofs C'
      ⟨[], [] ++ used.map (everywhere []), typed (closedTerm Example.term) (closedTerm Example.type)⟩ :=
  (typed_iff_checked (Θ := withRule) (fun _ _ found => nomatch found) closed_types C C' (Δ := []) trivial
    term_scoped type_scoped).mp Dedukti.Example.typable_with_rule

/-- From the lines of the signature without the rule, it accepts none. -/
theorem term_not_checked :
    ¬ ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line withoutRule a) ∧
      Checked signature SimpleTypes.no_proofs C'
        ⟨[], [] ++ used.map (everywhere []), typed (closedTerm Example.term) (closedTerm Example.type)⟩ :=
  fun checked => Unconditional.untypable_without_rule _ ((typed_iff_checked (Θ := withoutRule)
    (fun _ _ found => nomatch found) closed_types C C' (Δ := []) trivial term_scoped type_scoped).mpr checked)
end RuleExample

/-! ## Rewrite rules with pattern variables -/

namespace Addition
open Dedukti.Phenomena (unary unarySig zero succ plus plusZero plusSucc unaryCover)

theorem declarations_closed : closedSigTest unarySig = true := by decide

/-- `1 + 1 ⟶ s (0 + 1) ⟶ 2`, with the rules `plus (s x) y ⟶ s (plus x y)` and `plus z y ⟶ y`. -/
theorem sum : Conv unary (plus (succ zero) (succ zero)) (succ (succ zero)) := by
  have first := Conv.rule (theory := unary) (rule := plusSucc) (by simp [unary, Theory.ofSig])
    fun i => if i = 0 then succ zero else zero
  have second := Conv.rule (theory := unary) (rule := plusZero) (by simp [unary, Theory.ofSig]) fun _ => succ zero
  exact .trans _ _ _ first (Conv.app (.refl _) second)

theorem wrong_sum : ¬ Conv unary (plus (succ zero) (succ zero)) (succ zero) := fun same =>
  not_conv_of_normal (confluent_of_orthogonal unary_orthogonal)
    (normal_of_normalTest unaryCover (succ (succ zero)) (by decide))
    (normal_of_normalTest unaryCover (succ zero) (by decide)) (by decide)
    (.trans _ _ _ (.symm _ _ sum) same)

variable {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V)))
  (C' : GuardedPremises.Interpretation (checkerFrame signature SimpleTypes.no_proofs (names (V := V))))
include C

/-- A closed equation holds modulo addition exactly when the checker accepts a proof from the lines. -/
theorem equation_iff_checked {l r : LF.Term} (left : LF.WellScoped 0 l) (right : LF.WellScoped 0 r) :
    Conv unary l r ↔ ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line unary a) ∧
      Checked signature SimpleTypes.no_proofs C'
        ⟨[], [] ++ used.map (everywhere []), equation (closedTerm l) (closedTerm r)⟩ :=
  convertible_iff_checked (closedBodies_of_test _ declarations_closed) (closedTypes_of_test _ declarations_closed) C C'
    (Δ := []) trivial left right

/-- From the lines of the signature, the checker accepts a proof of `1 + 1 == 2`. -/
theorem sum_checked : ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line unary a) ∧
    Checked signature SimpleTypes.no_proofs C' ⟨[], [] ++ used.map (everywhere []),
      equation (closedTerm (plus (succ zero) (succ zero))) (closedTerm (succ (succ zero)))⟩ :=
  (equation_iff_checked C C' (wellScoped_of_test _ 0 (by decide)) (wellScoped_of_test _ 0 (by decide))).mp sum

/-- It accepts no proof of `1 + 1 == 1`. -/
theorem wrong_sum_not_checked :
    ¬ ∃ used : List (ClosedJudgment Judged (names (V := V))), (∀ a ∈ used, Line unary a) ∧
      Checked signature SimpleTypes.no_proofs C' ⟨[], [] ++ used.map (everywhere []),
        equation (closedTerm (plus (succ zero) (succ zero))) (closedTerm (succ zero))⟩ := fun checked =>
  wrong_sum ((equation_iff_checked C C' (wellScoped_of_test _ 0 (by decide))
    (wellScoped_of_test _ 0 (by decide))).mpr checked)
end Addition

/-! ## Simple type theory with a definition -/

namespace SimpleTypes.Calculus.Falsity
open Mettapedia.Logic

/-- Simple type theory with one more constant, `false`, that is defined by `∀p. p`. -/
def library : Theory := Theory.ofSig (declarations ++ [.defn "false" prop falsity]) rewriteRules

theorem library_extends : simpleTypes.Extends library := extends_append _ _ (List.Subset.refl _)

theorem declarations_closed : closedSigTest (declarations ++ [.defn "false" prop falsity]) = true := by decide

/-- `λp:Prop. λh:Prf false. h p`. -/
def exFalso : LF.Term := .lam prop (.lam (prf (.con "false")) (.app (.var 0) (.var 1)))

/-- `∀p. false ⇒ p`. -/
def anything : LF.Term := all o (.lam prop (imp (.con "false") (.var 0)))

/-- **`λp. λh. h p` is a proof of `∀p. false ⇒ p`.** The definition of `false` is used for `h`: its type `Prf false` is
`Πp:Prop. Prf p`. -/
theorem exFalso_typed : LambdaPiModulo library [] exFalso (prf anything) := by
  have old {Γ : Ctx} {t A : LF.Term} (h : LambdaPiModulo simpleTypes Γ t A) : LambdaPiModulo library Γ t A :=
    HasType.mono (LFProfile.Subsumed.refl _) library_extends h
  have proofs {Γ : Ctx} {p : LF.Term} (h : LambdaPiModulo library Γ p prop) :
      LambdaPiModulo library Γ (prf p) (.srt .type) := .app (old (.con (type := .pi prop (.srt .type)) rfl)) h
  have name {Γ : Ctx} : LambdaPiModulo library Γ (.con "false") prop := .con rfl
  have propositions : Conv library (el o) prop := el_o (library_extends.rule _ oRule_mem)
  have unfolded : Conv library (prf (.con "false")) (.pi prop (prf (.var 0))) :=
    .trans _ _ _ (Conv.app (.refl _) (.rel _ _ (Dedukti.Step.root (.delta rfl))))
      (.trans _ _ _ (prf_all_lam (library_extends.rule _ allRule_mem) o prop (.var 0)) (Conv.pi propositions (.refl _)))
  have formed : LambdaPiModulo library [] anything prop :=
    .app (.app (old (.con (type := .pi set (.pi (.pi (el (.var 0)) prop) prop)) rfl)) (old o_typed))
      (.conv (.lam (old prop_typed) (old prop_typed) arrow_rule
        (.app (.app (old (.con (type := .pi prop (.pi prop prop)) rfl)) name) (.var rfl)))
        (Conv.pi (.symm _ _ propositions) (.refl _)) (.pi (old (el_typed o_typed)) (old prop_typed) arrow_rule))
  refine .conv (.lam (old prop_typed) (.pi (proofs name) (proofs (.var rfl)) arrow_rule) arrow_rule
    (.lam (proofs name) (proofs (.var rfl)) arrow_rule (.app (domain := prop) (bodyType := prf (.var 0))
      (.conv (.var rfl) unfolded (.pi (old prop_typed) (proofs (.var rfl)) arrow_rule)) (.var rfl)))) ?_ (proofs formed)
  exact .symm _ _ (.trans _ _ _ (prf_all_lam (library_extends.rule _ allRule_mem) _ _ _)
    (Conv.pi propositions (prf_imp (library_extends.rule _ impRule_mem) (.con "false") (.var 0))))

/-! ### The library has no proof of `false`

The name is replaced by its definition. This keeps types and conversions, so a proof of `false` would be a proof of
`∀p. p` in simple type theory alone, and there is none. -/

/-- The name `false` replaced by its definition. -/
def unfolding : Interpretation where
  meaning name := if name = "false" then falsity else .con name
  closed name := by
    split
    · exact wellScoped_of_test _ 0 (by decide)
    · exact .con

theorem unfolding_respects : unfolding.Respects library simpleTypes where
  body name t found := by
    have : name = "false" ∧ falsity = t := by
      simpa [library, Theory.ofSig, declarations, lookupBody] using found
    obtain ⟨rfl, rfl⟩ := this
    exact .refl _
  rule r member assignment := by
    have member : r ∈ rewriteRules := member
    simp only [rewriteRules, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [inst, inst, unfolding.apply_instantiate, unfolding.apply_instantiate]
    rcases member with rfl | rfl | rfl | rfl
    · exact Conv.rule impRule_mem _
    · exact Conv.rule allRule_mem _
    · exact Conv.rule oRule_mem _
    · exact Conv.rule arrRule_mem _

theorem unfolding_typed : unfolding.Typed LFProfile.standardLF library simpleTypes where
  constType name type found context := by
    rcases Phenomena.lookupType_mem found with member | ⟨_, member⟩
    · simp only [declarations, List.cons_append, List.nil_append, List.mem_cons, Decl.const.injEq, reduceCtorEq,
        List.not_mem_nil, or_false] at member
      rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .con rfl
    · simp only [declarations, List.cons_append, List.nil_append, List.mem_cons, Decl.defn.injEq, reduceCtorEq,
        List.not_mem_nil, or_false, false_or] at member
      obtain ⟨rfl, rfl, rfl⟩ := member
      exact falsity_typed

/-- **No term has the type `Prf false`.** -/
theorem false_not_typed (t : LF.Term) : ¬ LambdaPiModulo library [] t (prf (.con "false")) := fun typing => by
  have unfolded : LambdaPiModulo simpleTypes [] (unfolding.apply t) (prf falsity) :=
    unfolding_respects.hasType unfolding_typed typing
  have formed : LambdaPiModulo simpleTypes [] (all o (.lam (el o) (.var 0))) prop :=
    all_lam_typed o_typed (el_typed o_typed) (.refl _) (.conv (.var rfl) (el_o oRule_mem) prop_typed)
  exact falsity_unprovable (proof_of_typing (Γ := []) (Δ := []) (φ := .all (σ := .prop) (.var .vz))
    (fun _ listed => absurd listed List.not_mem_nil) trivial (t := unfolding.apply t) (.conv unfolded
      (Conv.app (.refl _) (Conv.app (.refl _) (Conv.lam o_prop (.refl _)))) (prf_typed formed)))

section
variable {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) String))
  (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V) String)))
include C

/-- A closed typing holds modulo the library exactly when the checker accepts a proof from its lines, `false ∈ Prop`
and `false == ∀p. p`. -/
theorem typing_iff_checked {t A : LF.Term} (term : LF.WellScoped 0 t) (type : LF.WellScoped 0 A) :
    LambdaPiModulo library [] t A ↔
      ∃ used : List (ClosedJudgment Judged (names (V := V) String)), (∀ a ∈ used, Line library a) ∧
        Checked signature no_proofs C'
          ⟨[], [] ++ used.map (everywhere []), typed (closedTerm t) (closedTerm A)⟩ :=
  typed_library_iff_checked C library_extends (closedBodies_of_test _ declarations_closed)
    (closedTypes_of_test _ declarations_closed) (Δ := []) trivial C' term type

/-- **The checker of simple type theory accepts a proof of `∀p. false ⇒ p`** from the lines of the library. -/
theorem exFalso_checked :
    ∃ used : List (ClosedJudgment Judged (names (V := V) String)), (∀ a ∈ used, Line library a) ∧
      Checked signature no_proofs C'
        ⟨[], [] ++ used.map (everywhere []), typed (closedTerm exFalso) (closedTerm (prf anything))⟩ :=
  (typing_iff_checked C C' (wellScoped_of_test _ 0 (by decide)) (wellScoped_of_test _ 0 (by decide))).mp exFalso_typed

/-- **It accepts no proof of `false`** from these lines. -/
theorem false_not_checked {t : LF.Term} (term : LF.WellScoped 0 t) :
    ¬ ∃ used : List (ClosedJudgment Judged (names (V := V) String)), (∀ a ∈ used, Line library a) ∧
      Checked signature no_proofs C'
        ⟨[], [] ++ used.map (everywhere []), typed (closedTerm t) (closedTerm (prf (.con "false")))⟩ := fun checked =>
  false_not_typed t ((typing_iff_checked C C' term (wellScoped_of_test _ 0 (by decide))).mpr checked)
end
end SimpleTypes.Calculus.Falsity

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
