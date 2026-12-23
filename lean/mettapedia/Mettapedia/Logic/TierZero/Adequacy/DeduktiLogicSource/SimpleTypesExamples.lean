module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypesTyping

/-!
# Proofs in the page's example of simple type theory

Five small facts, first about the λΠ-calculus modulo the four rewrite rules and then, through `agreement`, about the
example `SimpleTypeTheory` as it is read from the file.

* `λp:Prop. λh:Prf p. h` is a proof of `∀p. p ⇒ p` (`identity_derived`), and the translated example answers so
  (`identity_executed`).
* The same term is no proof of `∀p. ∀q. p ⇒ q` (`identity_not_derived`), and neither is `λp:Prop. λq:Prop. λh:Prf p. h`
  (`constantly_not_derived`).
* `λx:El i. λP:El i → Prop. λh:Prf (P x). h` is a proof of `∀x:i. ∀P:i⤳o. P x ⇒ P x` (`reflexivity_derived`): an
  individual is equal to itself.
* `El i == El o` is not derived (`individuals_not_derived`). So a predicate on propositions does not apply to an
  individual, and `∀x:i. ∀P:o⤳o. P x ⇒ P x` is no proposition (`illTyped_not_derived`).
* The equation `El o == Prop` is needed: with the same constants and the other three rewrite rules the first term does
  not have the type `Prf (∀p. p ⇒ p)` (`identity_needs_elO`), and the core page with that signature does not derive
  the typing (`identity_not_derived_without_elO`).

The refusals use confluence: two different normal forms are not convertible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef

/-! ## In the calculus -/

section
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.Relation (Confluent IsNormal)

/-- `λp:Prop. λh:Prf p. h`. -/
def identity : LF.Term := .lam Calculus.prop (.lam (Calculus.prf (.var 0)) (.var 0))

/-- `λp:Prop. λq:Prop. λh:Prf p. h`. -/
def constantly : LF.Term := .lam Calculus.prop (.lam Calculus.prop (.lam (Calculus.prf (.var 1)) (.var 0)))

/-- `∀p. p ⇒ p`. -/
def selfImplication : LF.Term :=
  Calculus.all Calculus.o (.lam Calculus.prop (Calculus.imp (.var 0) (.var 0)))

/-- `∀p. ∀q. p ⇒ q`. -/
def anyImplication : LF.Term :=
  Calculus.all Calculus.o (.lam Calculus.prop
    (Calculus.all Calculus.o (.lam Calculus.prop (Calculus.imp (.var 1) (.var 0)))))

theorem selfImplication_typed : LambdaPiModulo simpleTypes [] selfImplication Calculus.prop :=
  all_lam_typed o_typed prop_typed (.symm _ _ (el_o oRule_mem)) (imp_typed (.var rfl) (.var rfl))

theorem anyImplication_typed : LambdaPiModulo simpleTypes [] anyImplication Calculus.prop :=
  all_lam_typed o_typed prop_typed (.symm _ _ (el_o oRule_mem))
    (all_lam_typed o_typed prop_typed (.symm _ _ (el_o oRule_mem)) (imp_typed (.var rfl) (.var rfl)))

/-- **`λp:Prop. λh:Prf p. h` is a proof of `∀p. p ⇒ p`.** -/
theorem identity_typed : LambdaPiModulo simpleTypes [] identity (Calculus.prf selfImplication) := by
  refine .conv (.lam prop_typed (.pi (prf_typed (.var rfl)) (prf_typed (.var rfl)) arrow_rule) arrow_rule
    (.lam (prf_typed (.var rfl)) (prf_typed (.var rfl)) arrow_rule (.var rfl))) ?_ (prf_typed selfImplication_typed)
  exact .symm _ _ (.trans _ _ _ (prf_all_lam allRule_mem _ _ _)
    (Conv.pi (el_o oRule_mem) (prf_imp impRule_mem (.var 0) (.var 0))))

/-- An abstraction over `A` that proves `∀ a (λz:B. p)` has `El a` as its domain, and its body proves `p`. -/
theorem lam_proves_all {Θ : Theory} (confluent : Confluent (Dedukti.Step Θ)) (headed : Θ.Headed) (rule : Θ.rule allRule)
    {Γ : Ctx} {A B a p t : LF.Term}
    (typing : LambdaPiModulo Θ Γ (.lam A t) (Calculus.prf (Calculus.all a (.lam B p)))) :
    Conv Θ A (Calculus.el a) ∧ ∃ P, LambdaPiModulo Θ (A :: Γ) t P ∧ Conv Θ P (Calculus.prf p) := by
  obtain ⟨P, _, _, _, _, _, _, body, same⟩ := typing.lam_inv
  obtain ⟨domains, bodies⟩ := Conv.pi_injective confluent headed (.trans _ _ _ same (prf_all_lam rule a B p))
  exact ⟨domains, P, body, bodies⟩

/-- **`λp:Prop. λh:Prf p. h` is no proof of `∀p. ∀q. p ⇒ q`**: `Prf p` is not `Prop`. -/
theorem identity_refused : ¬ LambdaPiModulo simpleTypes [] identity (Calculus.prf anyImplication) := by
  intro typing
  obtain ⟨_, P, body, same⟩ := lam_proves_all confluent headed allRule_mem typing
  obtain ⟨Q, _, _, _, _, _, _, _, same'⟩ := body.lam_inv
  obtain ⟨domains, _⟩ := Conv.pi_injective confluent headed
    (.trans _ _ _ same' (.trans _ _ _ same (prf_all_lam allRule_mem _ _ _)))
  exact not_conv_of_normal confluent (prf_var_normal 0) prop_normal (by simp [Calculus.prf, Calculus.prop])
    (.trans _ _ _ domains (el_o oRule_mem))

/-- **`λp:Prop. λq:Prop. λh:Prf p. h` is no proof of `∀p. ∀q. p ⇒ q`**: `Prf p` is not `Prf q`. -/
theorem constantly_refused : ¬ LambdaPiModulo simpleTypes [] constantly (Calculus.prf anyImplication) := by
  intro typing
  obtain ⟨_, P, body, same⟩ := lam_proves_all confluent headed allRule_mem typing
  obtain ⟨Q, _, _, _, _, _, _, inner, same'⟩ := body.lam_inv
  obtain ⟨_, bodies⟩ := Conv.pi_injective confluent headed
    (.trans _ _ _ same' (.trans _ _ _ same (prf_all_lam allRule_mem _ _ _)))
  obtain ⟨R, _, _, _, _, _, _, last, same''⟩ := inner.lam_inv
  obtain ⟨_, results⟩ := Conv.pi_injective confluent headed
    (.trans _ _ _ same'' (.trans _ _ _ bodies (prf_imp impRule_mem _ _)))
  obtain ⟨H, found, same'''⟩ := last.var_inv
  cases found
  exact not_conv_of_normal confluent (prf_var_normal 2) (prf_var_normal 1) (by simp [Calculus.prf])
    (.trans _ _ _ same''' results)

/-! ### Individuals -/

/-- `El i → Prop`, the type of the predicates on individuals. -/
abbrev predicates : LF.Term := .pi (Calculus.el Calculus.i) Calculus.prop

/-- `∀x:i. ∀P:i⤳o. P x ⇒ P x`: an individual is equal to itself, in the sense of Leibniz. -/
def selfEquality : LF.Term :=
  Calculus.all Calculus.i (.lam (Calculus.el Calculus.i)
    (Calculus.all (Calculus.arr Calculus.i Calculus.o) (.lam predicates
      (Calculus.imp (.app (.var 0) (.var 1)) (.app (.var 0) (.var 1))))))

/-- `λx:El i. λP:El i → Prop. λh:Prf (P x). h`. -/
def reflexivity : LF.Term :=
  .lam (Calculus.el Calculus.i) (.lam predicates (.lam (Calculus.prf (.app (.var 0) (.var 1))) (.var 0)))

/-- `∀x:i. ∀P:o⤳o. P x ⇒ P x`: here `P` is a predicate on propositions, and `x` is an individual. -/
def illTyped : LF.Term :=
  Calculus.all Calculus.i (.lam (Calculus.el Calculus.i)
    (Calculus.all (Calculus.arr Calculus.o Calculus.o) (.lam (.pi Calculus.prop Calculus.prop)
      (Calculus.imp (.app (.var 0) (.var 1)) (.app (.var 0) (.var 1))))))

theorem predicates_typed {Γ : Ctx} : LambdaPiModulo simpleTypes Γ predicates (.srt .type) :=
  .pi (el_typed i_typed) prop_typed arrow_rule

/-- `El i → Prop` is `El (i ⤳ o)`. -/
theorem predicates_conv : Conv simpleTypes predicates (Calculus.el (Calculus.arr Calculus.i Calculus.o)) :=
  .symm _ _ (.trans _ _ _ (el_arr arrRule_mem _ _) (Conv.pi (.refl _) (el_o oRule_mem)))

/-- `P x` is a proposition for an individual `x` and a predicate `P` on individuals. -/
theorem instance_typed {Γ : Ctx} : LambdaPiModulo simpleTypes (predicates :: Calculus.el Calculus.i :: Γ)
    (.app (.var 0) (.var 1)) Calculus.prop :=
  .app (domain := Calculus.el Calculus.i) (bodyType := Calculus.prop) (.var rfl) (.var rfl)

theorem selfEquality_typed : LambdaPiModulo simpleTypes [] selfEquality Calculus.prop :=
  all_lam_typed i_typed (el_typed i_typed) (.refl _)
    (all_lam_typed (arr_typed i_typed o_typed) predicates_typed predicates_conv
      (imp_typed instance_typed instance_typed))

/-- **`λx:El i. λP:El i → Prop. λh:Prf (P x). h` is a proof of `∀x:i. ∀P:i⤳o. P x ⇒ P x`.** -/
theorem reflexivity_typed : LambdaPiModulo simpleTypes [] reflexivity (Calculus.prf selfEquality) := by
  have proofs {Γ : Ctx} : LambdaPiModulo simpleTypes
      (Calculus.prf (.app (.var 0) (.var 1)) :: predicates :: Calculus.el Calculus.i :: Γ)
      (Calculus.prf (.app (.var 1) (.var 2))) (.srt .type) :=
    prf_typed (.app (domain := Calculus.el Calculus.i) (bodyType := Calculus.prop) (.var rfl) (.var rfl))
  have implication {Γ : Ctx} : LambdaPiModulo simpleTypes (predicates :: Calculus.el Calculus.i :: Γ)
      (.pi (Calculus.prf (.app (.var 0) (.var 1))) (Calculus.prf (.app (.var 1) (.var 2)))) (.srt .type) :=
    .pi (prf_typed instance_typed) proofs arrow_rule
  refine .conv (.lam (el_typed i_typed) (.pi predicates_typed implication arrow_rule) arrow_rule
    (.lam predicates_typed implication arrow_rule (.lam (prf_typed instance_typed) proofs arrow_rule (.var rfl)))) ?_
    (prf_typed selfEquality_typed)
  exact .symm _ _ (.trans _ _ _ (prf_all_lam allRule_mem _ _ _) (Conv.pi (.refl _)
    (.trans _ _ _ (prf_all_lam allRule_mem _ _ _) (Conv.pi (.symm _ _ predicates_conv) (prf_imp impRule_mem _ _)))))

/-- **Individuals are not propositions**: the types `El i` and `El o` are not convertible. -/
theorem individuals_refused : ¬ Conv simpleTypes (Calculus.el Calculus.i) (Calculus.el Calculus.o) := fun same =>
  not_conv_of_normal confluent el_i_normal prop_normal (by simp [Calculus.el, Calculus.prop])
    (.trans _ _ _ same (el_o oRule_mem))

/-- A predicate on propositions does not apply to an individual: for `P : Prop → Prop` and `x : El i` the term `P x` has
no type. -/
theorem instance_refused {Γ : Ctx} {A : LF.Term} : ¬ LambdaPiModulo simpleTypes
    (.pi Calculus.prop Calculus.prop :: Calculus.el Calculus.i :: Γ) (.app (.var 0) (.var 1)) A := by
  intro typing
  obtain ⟨_, _, predicate, individual, _⟩ := typing.app_inv
  obtain ⟨_, foundPredicate, samePredicate⟩ := predicate.var_inv
  obtain ⟨_, foundIndividual, sameIndividual⟩ := individual.var_inv
  cases foundPredicate
  cases foundIndividual
  have domains := (Conv.pi_injective confluent headed samePredicate).1
  exact individuals_refused
    (.trans _ _ _ sameIndividual (.trans _ _ _ (.symm _ _ domains) (.symm _ _ (el_o oRule_mem))))

/-- **`∀x:i. ∀P:o⤳o. P x ⇒ P x` is no proposition**, and has no other type either. -/
theorem illTyped_refused {A : LF.Term} : ¬ LambdaPiModulo simpleTypes [] illTyped A := by
  intro typing
  obtain ⟨_, _, _, overIndividuals, _⟩ := typing.app_inv
  obtain ⟨_, _, _, _, _, _, _, quantified, _⟩ := overIndividuals.lam_inv
  obtain ⟨_, _, _, overPredicates, _⟩ := quantified.app_inv
  obtain ⟨_, _, _, _, _, _, _, implication, _⟩ := overPredicates.lam_inv
  obtain ⟨_, _, _, conclusion, _⟩ := implication.app_inv
  exact instance_refused conclusion

/-! ### Without the equation `El o == Prop` -/

/-- The same constants with the rewrite rules of `⇒`, `∀` and `⤳` only. -/
def withoutElO : Theory := Theory.ofSig declarations [impRule, allRule, arrRule]

theorem withoutElO_undefined (name : String) : withoutElO.body name = none := undefined name

theorem withoutElO_orthogonal : withoutElO.Orthogonal :=
  orthogonal_of_check [impRule, allRule, arrRule] (fun _ member => member) withoutElO_undefined (by decide)

theorem withoutElO_confluent : Confluent (Dedukti.Step withoutElO) := confluent_of_orthogonal withoutElO_orthogonal

theorem withoutElO_headed : withoutElO.Headed := withoutElO_orthogonal.leftAlgebraic.headed

/-- **Without the rule for `El o` the first typing fails**: `Prop` is then not `El o`. -/
theorem identity_needs_elO : ¬ LambdaPiModulo withoutElO [] identity (Calculus.prf selfImplication) := by
  intro typing
  refine not_conv_of_normal withoutElO_confluent ?_ ?_ (by simp [Calculus.prop, Calculus.el])
    (lam_proves_all withoutElO_confluent withoutElO_headed (by simp [withoutElO, Theory.ofSig]) typing).1
  · exact normal_of_normalTest (Theory.coverOfRules declarations [impRule, allRule, arrRule] undefined)
      Calculus.prop (by decide)
  · exact normal_of_normalTest (Theory.coverOfRules declarations [impRule, allRule, arrRule] undefined)
      (Calculus.el Calculus.o) (by decide)
end

/-! ## On the page

The terms are written with the operations of the page, without names. The last statement is about the core page, where
the constants are names and the rewrite rules are given by the signature. -/

section
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Hosting.Premises
open Mettapedia.GSLT.Dedukti (LambdaPiModulo wellScoped_of_test)
open Mettapedia.OSLF.Binding hiding instantiate
open FamilyFormation (equation EqualityLaw programWith)

variable {V : Type}

/-- `λp:Prop. λh:Prf p. h`. -/
def identityOnPage : T (names (V := V) Empty) [] expr := Lam prop (Lam (App prf (.var .zero)) (.var .zero))

/-- `λp:Prop. λq:Prop. λh:Prf p. h`. -/
def constantlyOnPage : T (names (V := V) Empty) [] expr :=
  Lam prop (Lam prop (Lam (App prf (.var (.succ .zero))) (.var .zero)))

/-- `∀p. p ⇒ p`. -/
def selfImplicationOnPage : T (names (V := V) Empty) [] expr :=
  App (App all o) (Lam prop (App (App imp (.var .zero)) (.var .zero)))

/-- `∀p. ∀q. p ⇒ q`. -/
def anyImplicationOnPage : T (names (V := V) Empty) [] expr :=
  App (App all o) (Lam prop (App (App all o) (Lam prop (App (App imp (.var (.succ .zero))) (.var .zero)))))

/-- `∀x:i. ∀P:i⤳o. P x ⇒ P x`. -/
def selfEqualityOnPage : T (names (V := V) Empty) [] expr :=
  App (App all i) (Lam (App el i) (App (App all (App (App arr i) o)) (Lam (Pi (App el i) prop)
    (App (App imp (App (.var .zero) (.var (.succ .zero)))) (App (.var .zero) (.var (.succ .zero)))))))

/-- `λx:El i. λP:El i → Prop. λh:Prf (P x). h`. -/
def reflexivityOnPage : T (names (V := V) Empty) [] expr :=
  Lam (App el i) (Lam (Pi (App el i) prop) (Lam (App prf (App (.var .zero) (.var (.succ .zero)))) (.var .zero)))

/-- `∀x:i. ∀P:o⤳o. P x ⇒ P x`. -/
def illTypedOnPage : T (names (V := V) Empty) [] expr :=
  App (App all i) (Lam (App el i) (App (App all (App (App arr o) o)) (Lam (Pi prop prop)
    (App (App imp (App (.var .zero) (.var (.succ .zero)))) (App (.var .zero) (.var (.succ .zero)))))))

variable [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) Empty))

/-- The agreement for a term and a type without variables, over the nine constants. -/
theorem closed_agreement {t A : LF.Term} {t' A' : T (names (V := V) Empty) [] expr}
    (term : encode unnamed (variableAt []) t = t') (type : encode unnamed (variableAt []) A = A')
    (inScope : LF.WellScoped 0 t ∧ LF.WellScoped 0 A) (inTerm : Over (· ∈ constants) t)
    (inType : Over (· ∈ constants) A) :
    Derives C ⟨[], [], typed t' A'⟩ ↔ LambdaPiModulo simpleTypes [] t A := by
  subst term type
  exact agreement_over_constants C (Δ := []) trivial (fun _ impossible => absurd impossible List.not_mem_nil)
    inScope.1 inScope.2 inTerm inType

theorem identity_over : Over (· ∈ constants) identity := by
  simp [identity, Over, constants, Calculus.prop, Calculus.prf]

theorem constantly_over : Over (· ∈ constants) constantly := by
  simp [constantly, Over, constants, Calculus.prop, Calculus.prf]

theorem selfImplication_over : Over (· ∈ constants) (Calculus.prf selfImplication) := by
  simp [selfImplication, Over, constants, Calculus.prop, Calculus.prf, Calculus.all, Calculus.o, Calculus.imp]

theorem anyImplication_over : Over (· ∈ constants) (Calculus.prf anyImplication) := by
  simp [anyImplication, Over, constants, Calculus.prop, Calculus.prf, Calculus.all, Calculus.o, Calculus.imp]

theorem selfEquality_over : Over (· ∈ constants) (Calculus.prf selfEquality) := by
  simp [selfEquality, Over, constants, Calculus.prop, Calculus.prf, Calculus.all, Calculus.el, Calculus.i, Calculus.o,
    Calculus.arr, Calculus.imp]

theorem reflexivity_over : Over (· ∈ constants) reflexivity := by
  simp [reflexivity, Over, constants, Calculus.prop, Calculus.prf, Calculus.el, Calculus.i]

theorem illTyped_over : Over (· ∈ constants) illTyped := by
  simp [illTyped, Over, constants, Calculus.prop, Calculus.all, Calculus.el, Calculus.i, Calculus.o, Calculus.arr,
    Calculus.imp]

/-- The agreement for the first typing. -/
theorem identity_agreement : Derives C ⟨[], [], typed identityOnPage (App prf selfImplicationOnPage)⟩ ↔
    LambdaPiModulo simpleTypes [] identity (Calculus.prf selfImplication) :=
  closed_agreement C rfl rfl ⟨wellScoped_of_test _ 0 (by decide), wellScoped_of_test _ 0 (by decide)⟩
    identity_over selfImplication_over

/-- **The page's example proves `∀p. p ⇒ p` by `λp:Prop. λh:Prf p. h`.** -/
theorem identity_derived : Derives C ⟨[], [], typed identityOnPage (App prf selfImplicationOnPage)⟩ :=
  (identity_agreement C).mpr identity_typed

/-- The translated example answers this typing. -/
theorem identity_executed : ∃ tree, CallReturn.Evaluation
    (programWith (FamilyFormation.reconstructed signature) (names Empty) C EqualityLaw)
    (.call ⟨[], [], typed identityOnPage (App prf selfImplicationOnPage)⟩) () tree :=
  (FamilyFormation.executionWith_iff _ _ _ _ _).mpr (identity_derived C)

/-- **It does not prove `∀p. ∀q. p ⇒ q` by the same term.** -/
theorem identity_not_derived :
    ¬ Derives C ⟨[], [], typed identityOnPage (App prf anyImplicationOnPage)⟩ := fun derived =>
  identity_refused ((closed_agreement C rfl rfl
    ⟨wellScoped_of_test _ 0 (by decide), wellScoped_of_test _ 0 (by decide)⟩ identity_over anyImplication_over).mp
      derived)

/-- **Nor by `λp:Prop. λq:Prop. λh:Prf p. h`.** -/
theorem constantly_not_derived :
    ¬ Derives C ⟨[], [], typed constantlyOnPage (App prf anyImplicationOnPage)⟩ := fun derived =>
  constantly_refused ((closed_agreement C rfl rfl
    ⟨wellScoped_of_test _ 0 (by decide), wellScoped_of_test _ 0 (by decide)⟩ constantly_over anyImplication_over).mp
      derived)

/-- **The page's example proves `∀x:i. ∀P:i⤳o. P x ⇒ P x` by `λx:El i. λP:El i → Prop. λh:Prf (P x). h`.** -/
theorem reflexivity_derived : Derives C ⟨[], [], typed reflexivityOnPage (App prf selfEqualityOnPage)⟩ :=
  (closed_agreement C rfl rfl ⟨wellScoped_of_test _ 0 (by decide), wellScoped_of_test _ 0 (by decide)⟩
    reflexivity_over selfEquality_over).mpr reflexivity_typed

/-- **It does not derive `El i == El o`.** -/
theorem individuals_not_derived : ¬ Derives C ⟨[], [], equation (App el i) (App el o)⟩ := fun derived =>
  individuals_refused ((agreement_equal_over_constants C (Δ := []) trivial
    (fun _ impossible => absurd impossible List.not_mem_nil) (l := Calculus.el Calculus.i) (r := Calculus.el Calculus.o)
    (wellScoped_of_test _ 0 (by decide)) (wellScoped_of_test _ 0 (by decide))
    (by simp [Over, constants, Calculus.el, Calculus.i])
    (by simp [Over, constants, Calculus.el, Calculus.o])).mp derived)

/-- **`∀x:i. ∀P:o⤳o. P x ⇒ P x` is no proposition on the page.** -/
theorem illTyped_not_derived : ¬ Derives C ⟨[], [], typed illTypedOnPage prop⟩ := fun derived =>
  illTyped_refused ((closed_agreement C (A := Calculus.prop) rfl rfl
    ⟨wellScoped_of_test _ 0 (by decide), wellScoped_of_test _ 0 (by decide)⟩ illTyped_over
      (by simp [Over, constants, Calculus.prop])).mp derived)

/-- **The equation `El o == Prop` is needed**: the core page with the nine constants and the other three rewrite
rules does not derive the first typing. -/
theorem identity_not_derived_without_elO
    (C : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V))) :
    ¬ DeduktiLogicSource.Derives withoutElO C ⟨[], [], DeduktiLogicSource.typed
      (DeduktiLogicSource.encode (DeduktiLogicSource.variableAt []) identity)
      (DeduktiLogicSource.encode (DeduktiLogicSource.variableAt []) (Calculus.prf selfImplication))⟩ := fun derived =>
  identity_needs_elO ((DeduktiLogicSource.agreement C (Θ := withoutElO) (Δ := []) closedBodies closedTypes trivial
    (wellScoped_of_test _ 0 (by decide)) (wellScoped_of_test _ 0 (by decide))).mp derived)

/-- With the rule the core page derives it. -/
theorem identity_derived_with_elO
    (C : GuardedPremises.Interpretation (DeduktiLogicSource.names (V := V))) :
    DeduktiLogicSource.Derives simpleTypes C ⟨[], [], DeduktiLogicSource.typed
      (DeduktiLogicSource.encode (DeduktiLogicSource.variableAt []) identity)
      (DeduktiLogicSource.encode (DeduktiLogicSource.variableAt []) (Calculus.prf selfImplication))⟩ :=
  (DeduktiLogicSource.agreement C (Δ := []) closedBodies closedTypes trivial
    (wellScoped_of_test _ 0 (by decide)) (wellScoped_of_test _ 0 (by decide))).mpr identity_typed
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
