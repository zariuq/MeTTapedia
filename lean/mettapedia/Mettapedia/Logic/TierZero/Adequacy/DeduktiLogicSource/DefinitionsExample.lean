module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.AcceptedDeclarations
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.DevelopmentsExample

/-!
# Definitions that Dedukti accepts, and definitions that it refuses

* `RuleExample.apply_adds_nothing`: the definition `apply : P → Q → Q := λf:P. λx:Q. f x`, over a signature with the
  rewrite rule `P ⟶ Q → Q`. Its body has this type only because of the rule (`RuleExample.body_needs_rule`).
  `RuleExample.identity_adds_nothing`: the definition `identity : P → P := λx:P. x`, without a rewrite rule.
* `SimpleTypes.Calculus.false_adds_nothing`: the definition `false : Prop := ∀p. p` in simple type theory.
* `SimpleTypes.Calculus.liar_checked`: with the lines of `liar : Prop := liar ⇒ ∀p. p` the checker accepts a proof of
  `∀p. p`. The body mentions the constant, and so no session of Dedukti accepts this declaration (`liar_refused`).
* `SimpleTypes.Calculus.wrong_type_checked`: with the lines of `proof : Prf (∀p. p) := o` it accepts `proof` as a proof
  of `∀p. p`. The body does not have the declared type, and Dedukti refuses it (`wrong_type_refused`).
* `Addition.unfolding_not_exact`: a line `c == z` without a line for the type of `c`. After `c` has been replaced by
  `z`, `c ∈ nat` is derivable, and before it is not. So a typing need not be derivable when it is derivable after
  unfolding. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx Decl sigT lookupType lookupBody)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti
open FamilyFormation (equation)
open JudgmentsWithProofs (checkerFrame Checked FromLines)

/-! ## A body whose type needs a rewrite rule -/

namespace RuleExample
open Dedukti.Example (withRule withoutRule)

theorem apply_new : New withRule "apply" where
  constType n A found := by
    rcases Phenomena.lookupType_mem found with member | ⟨_, member⟩ <;> simp [Dedukti.Example.signature] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Avoids]
  body n t found := by simp [withRule, Theory.ofSig, Dedukti.Example.signature, lookupBody] at found
  rule r member := by
    obtain rfl := List.mem_singleton.mp member
    simp [Dedukti.Example.unfoldP, Avoids]

/-- **`apply : P → Q → Q := λf:P. λx:Q. f x` adds nothing**, where `P ⟶ Q → Q` is a rewrite rule. -/
theorem apply_adds_nothing {s B : LF.Term} (type : LF.WellScoped 0 B) (avoids : ∀ X ∈ [s, B], Avoids "apply" X) :
    LambdaPiModulo (declare withRule "apply" Example.type (some Example.term)) [] s B ↔
      LambdaPiModulo withRule [] s B :=
  typed_declare_iff (Θ := withRule) (fun _ _ found => nomatch found) closed_types (u := .type)
    (.pi (.con rfl) (Example.type_arrow _) (by decide)) Example.typable_with_rule (.inl rfl) apply_new (Δ := []) trivial
    type avoids

/-- Without the rule, the body has no type. -/
theorem body_needs_rule (A : LF.Term) : ¬ LambdaPiModulo withoutRule [] Example.term A :=
  Unconditional.untypable_without_rule A

theorem identity_new : New withoutRule "identity" where
  constType n A found := by
    rcases Phenomena.lookupType_mem found with member | ⟨_, member⟩ <;> simp [Dedukti.Example.signature] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Avoids]
  body n t found := by simp [withoutRule, Theory.ofSig, Dedukti.Example.signature, lookupBody] at found
  rule _ member := absurd member List.not_mem_nil

/-- **`identity : P → P := λx:P. x` adds nothing**, over the signature without rewrite rules. -/
theorem identity_adds_nothing {s B : LF.Term} (type : LF.WellScoped 0 B) (avoids : ∀ X ∈ [s, B], Avoids "identity" X) :
    LambdaPiModulo (declare withoutRule "identity" (.pi (.con "P") (.con "P")) (some (.lam (.con "P") (.var 0)))) []
      s B ↔ LambdaPiModulo withoutRule [] s B :=
  have P_typed {Γ : Ctx} : LambdaPiModulo withoutRule Γ (.con "P") (.srt .type) := .con rfl
  typed_declare_iff (Θ := withoutRule) (fun _ _ found => nomatch found) closed_types (u := .type)
    (.pi P_typed P_typed arrow_rule) (.lam P_typed P_typed arrow_rule (.var rfl)) (.inl rfl) identity_new (Δ := [])
    trivial type avoids
end RuleExample

/-! ## Simple type theory -/

namespace SimpleTypes.Calculus
open Mettapedia.Logic

/-- Every name but the nine of the signature is new. -/
theorem new_constant {c : String} (other : c ∉ constants) : New simpleTypes c where
  constType n A found := by
    have member := declared found
    simp only [constants, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp only [declarations, List.mem_cons, Decl.const.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Avoids, set, el, prop, Ne.symm, other, eq_comm (b := c)]
  body n t found := by
    rw [undefined n] at found
    cases found
  rule r member := by
    have member : r ∈ rewriteRules := member
    simp only [constants, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp only [rewriteRules, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;>
      simp [impRule, allRule, oRule, arrRule, Avoids, prf, imp, all, el, prop, o, arr, other, eq_comm (b := c)]

/-- **`false : Prop := ∀p. p` adds nothing to simple type theory.** The type of the body is `Prop` because of the
rewrite rule `El o ⟶ Prop`. -/
theorem false_adds_nothing {s B : LF.Term} (type : LF.WellScoped 0 B) (avoids : ∀ X ∈ [s, B], Avoids "false" X) :
    LambdaPiModulo (declare simpleTypes "false" prop (some falsity)) [] s B ↔ LambdaPiModulo simpleTypes [] s B :=
  typed_declare_iff closedBodies closedTypes prop_typed falsity_typed (.inl rfl) (new_constant (by decide)) (Δ := [])
    trivial type avoids

/-- No term is a proof of `∀p. p`. -/
theorem no_proof_of_falsity (t : LF.Term) : ¬ LambdaPiModulo simpleTypes [] t (prf falsity) := fun typing =>
  falsity_unprovable (proof_of_typing (Γ := []) (Δ := []) (φ := .all (σ := .prop) (.var .vz))
    (fun _ listed => absurd listed List.not_mem_nil) trivial (t := t) (.conv typing
      (Conv.app (.refl _) (Conv.app (.refl _) (Conv.lam o_prop (.refl _))))
      (prf_typed (all_lam_typed o_typed (el_typed o_typed) (.refl _) (.conv (.var rfl) (el_o oRule_mem) prop_typed)))))

/-! ### A definition that mentions its own constant -/

/-- Simple type theory with the declaration `liar : Prop := liar ⇒ ∀p. p`. -/
def withLiar : Theory := declare simpleTypes "liar" prop (some (imp (.con "liar") falsity))

/-- `λh:Prf liar. h h`. -/
def half : LF.Term := .lam (prf (.con "liar")) (.app (.var 0) (.var 0))

theorem withLiar_extends : simpleTypes.Extends withLiar := declare_extends (new_constant (by decide))

/-- `(λh. h h) (λh. h h)` is a proof of `∀p. p`. -/
theorem paradox : LambdaPiModulo withLiar [] (.app half half) (prf falsity) := by
  have old {Γ : Ctx} {t A : LF.Term} (h : LambdaPiModulo simpleTypes Γ t A) : LambdaPiModulo withLiar Γ t A :=
    HasType.mono (LFProfile.Subsumed.refl _) withLiar_extends h
  have proofs {Γ : Ctx} : LambdaPiModulo withLiar Γ (prf (.con "liar")) (.srt .type) :=
    .app (old (.con (type := .pi prop (.srt .type)) rfl)) (.con rfl)
  have unfolded : Conv withLiar (prf (.con "liar")) (.pi (prf (.con "liar")) (prf falsity)) :=
    .trans _ _ _ (Conv.app (.refl _) (.rel _ _ (Dedukti.Step.root (.delta rfl))))
      (prf_imp (withLiar_extends.rule _ impRule_mem) (.con "liar") falsity)
  have functions {Γ : Ctx} : LambdaPiModulo withLiar Γ (.pi (prf (.con "liar")) (prf falsity)) (.srt .type) :=
    .pi proofs (old (prf_typed falsity_typed)) arrow_rule
  have half_typed : LambdaPiModulo withLiar [] half (.pi (prf (.con "liar")) (prf falsity)) :=
    .lam proofs (old (prf_typed falsity_typed)) arrow_rule
      (.app (domain := prf (.con "liar")) (bodyType := prf falsity) (.conv (.var rfl) unfolded functions) (.var rfl))
  exact .app (bodyType := prf falsity) half_typed (.conv half_typed (.symm _ _ unfolded) proofs)

/-- **No session accepts it**, because `liar` has no type when the body is checked. -/
theorem liar_refused {s out : DeduktiNative.Session} {role : DeduktiNative.Declaration} {typeProof : Nat}
    {bodyProof : Option Nat} {i : Nat} (yes : s.declare role "liar" typeProof bodyProof = some (out, i)) :
    (signatureOf out).body "liar" ≠ some (imp (.con "liar") falsity) :=
  fun body => (accepted_avoids yes body).1.2 rfl

/-! ### A definition with another type -/

/-- Simple type theory with the declaration `proof : Prf (∀p. p) := o`. -/
def withWrongType : Theory := declare simpleTypes "proof" (prf falsity) (some o)

/-- There `proof` is a proof of `∀p. p`. -/
theorem wrong_type : LambdaPiModulo withWrongType [] (.con "proof") (prf falsity) := .con rfl

/-- **Dedukti refuses it**, because `o` does not have this type. -/
theorem wrong_type_refused : ¬ LambdaPiModulo simpleTypes [] o (prf falsity) := no_proof_of_falsity o

section
variable {V : Type} [DecidableEq V] (C : GuardedPremises.Interpretation (names (V := V) String))
  (C' : GuardedPremises.Interpretation (checkerFrame signature no_proofs (names (V := V) String)))
include C

/-- With the lines of a larger signature the checker accepts every typing that holds in it. -/
theorem declared_checked {c : String} (new : New simpleTypes c) {A t s B : LF.Term} (type : LF.WellScoped 0 A)
    (body : LF.WellScoped 0 t) (term : LF.WellScoped 0 s) (typed_in : LF.WellScoped 0 B)
    (typing : LambdaPiModulo (declare simpleTypes c A (some t)) [] s B) :
    FromLines (Line (declare simpleTypes c A (some t))) (Checked signature no_proofs C')
      ⟨[], [], typed (closedTerm s) (closedTerm B)⟩ := by
  have bodies : (declare simpleTypes c A (some t)).ClosedBodies := fun n u found => by
    dsimp only [declare] at found
    split at found
    exacts [Option.some.inj found ▸ body, closedBodies n u found]
  have types : (declare simpleTypes c A (some t)).ClosedTypes := fun n B found => by
    dsimp only [declare] at found
    split at found
    exacts [Option.some.inj found ▸ type, closedTypes n B found]
  exact (typed_library_iff_checked C (declare_extends new) bodies types (Δ := []) trivial C' term typed_in).mp typing

/-- **With the lines `liar ∈ Prop` and `liar == (liar ⇒ ∀p. p)` the checker accepts a proof of `∀p. p`.** -/
theorem liar_checked : FromLines (Line withLiar) (Checked signature no_proofs C')
    ⟨[], [], typed (closedTerm (.app half half)) (closedTerm (prf falsity))⟩ :=
  declared_checked C C' (new_constant (by decide)) .con (wellScoped_of_test _ 0 (by decide))
    (wellScoped_of_test _ 0 (by decide)) (wellScoped_of_test _ 0 (by decide)) paradox

/-- **With the lines `proof ∈ Prf (∀p. p)` and `proof == o` it accepts `proof` as a proof of `∀p. p`.** -/
theorem wrong_type_checked : FromLines (Line withWrongType) (Checked signature no_proofs C')
    ⟨[], [], typed (closedTerm (.con "proof")) (closedTerm (prf falsity))⟩ :=
  declared_checked C C' (new_constant (by decide)) (wellScoped_of_test _ 0 (by decide)) .con .con
    (wellScoped_of_test _ 0 (by decide)) wrong_type
end
end SimpleTypes.Calculus

/-! ## An equation is not a typing -/

namespace Addition
open Dedukti.Phenomena (unary unarySig zero nat)

/-- The signature of unary numbers, with an equation `c == z` and no type for `c`. -/
def untyped : Theory := ⟨unary.constType, fun n => if n = "c" then some zero else unary.body n, unary.rule⟩

/-- **Unfolding does not reflect typings.** With `c` replaced by `z`, the typing `c ∈ nat` becomes `z ∈ nat`, which is
derivable. It is not derivable itself. -/
theorem unfolding_not_exact : Conv untyped (.con "c") zero ∧ LambdaPiModulo untyped [] zero nat ∧
    ¬ LambdaPiModulo untyped [] (.con "c") nat :=
  ⟨.rel _ _ (Dedukti.Step.root (.delta rfl)), .con rfl, fun typing => (scoped_of_typed typing).2 "c" rfl rfl⟩
end Addition

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
