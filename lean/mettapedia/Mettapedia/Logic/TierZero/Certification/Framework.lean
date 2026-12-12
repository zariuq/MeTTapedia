module

public import Mettapedia.Logic.TierZero.Certification.LCF
public import Mettapedia.TypeTheory.JudgmentDerivationAdequacy
public import Mettapedia.TypeTheory.JudgmentPresentationTransport

/-!
# Hosting a logic in a framework: provability, restriction, and adequacy against propositions

A logic `S` is hosted in a framework `T` along a translation of judgment signatures
(`JudgmentDerivation.SignatureMap`): each rule of `S` goes to a rule of `T` concluding the encoded
judgment, and each premise position of the framework rule reads a premise position of the object
rule whose judgment encodes to the framework's premise. Its translation of derivations
(`SignatureMap.translate`) is the interpretation into the pullback of the framework's generated
algebra, and adequacy, an equivalence of derivations commuting with the rules, is
`SignatureMap.equiv`.

## Results

* **Provability is preserved** (`SignatureMap.provable`), and **reflected** as soon as the
  translation is onto the framework's derivations of encoded judgments
  (`SignatureMap.provable_iff`). The identity translation is adequate
  (`JudgmentPresentationTransport.identity_adequate`). Every derivation ends with a rule
  (`Derivation.eq_node`).
* **A framework restricted to a premise-closed set of judgments is a signature**
  (`Signature.restrict`) whose derivations are the framework's (`Signature.restrictEquiv`, along
  the adequate inclusion `Signature.restrictInclusion`): a hosted logic is the framework read at
  its encoded judgments, when the framework has no other rules there.
* **Derivation-level adequacy against a proposition** holds exactly at the judgments with at most
  one derivation, provable exactly when the proposition holds (`Signature.equiv_prop_iff`).
  Syntax-directed signatures have at most one derivation per judgment
  (`Signature.derivation_subsingleton`; positive control `Controls.evenSig_equiv`). Derivations
  multiply at a rule asking for its own conclusion (`Signature.loop_ne`) and along two rules asking
  for each other's conclusions, as symmetry does (`Signature.cycle_ne`), by the well-foundedness of
  subderivations (`Signature.child_acc`); there no bijection with the proofs of any proposition
  exists (`Signature.loop_no_equiv_prop`, `Signature.cycle_no_equiv_prop`).
* **Provability adequacy is strictly weaker than derivation adequacy** (`Controls`): including a
  one-rule signature as the first of two rules at its judgment preserves and reflects provability
  (`Controls.duplicate_provable_iff`), while the second rule's derivation has no preimage
  (`JudgmentDerivation.Controls.inclusion_not_surjective`). A translation identifying two
  judgments of different provability does not reflect provability
  (`Controls.collapse_not_reflects`): its rule map is not onto
  (`Controls.collapse_rules_not_surjective`).
-/

@[expose] public section

set_option autoImplicit false

/-! ## Well-foundedness at a point -/

namespace Mettapedia.Logic.TierZero.Certification

/-- A well-founded relation has no reflexive point. -/
theorem acc_not_self {α : Sort*} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro x _ ih => exact fun hxx => ih x hxx hxx

/-- A well-founded relation has no cycle of length two. -/
theorem acc_not_two_cycle {α : Sort*} {r : α → α → Prop} {a b : α} (h : Acc r a) :
    r b a → r a b → False := by
  induction h generalizing b with
  | intro x _ ih => exact fun hbx hxb => ih b hbx hxb hbx

end Mettapedia.Logic.TierZero.Certification

/-! ## The identity translation -/

namespace Mettapedia.TypeTheory.JudgmentPresentationTransport

open JudgmentDerivation

universe u

/-- The identity translation is adequate. -/
theorem identity_adequate (S : Signature.{u}) : (identity S).Adequate where
  rules _ := Function.bijective_id
  positions _ := Function.bijective_id

end Mettapedia.TypeTheory.JudgmentPresentationTransport

namespace Mettapedia.TypeTheory.JudgmentDerivation

open Mettapedia.Logic.TierZero.Certification (acc_not_self acc_not_two_cycle)

universe u

/-- Every derivation ends with a rule. -/
theorem Derivation.eq_node {S : Signature.{u}} {j : S.Judgment} (d : Derivation S j) :
    ∃ (r : S.Rule j) (premises : (p : S.Premise r) → Derivation S (S.hypothesis r p)),
      d = .node r premises :=
  match d with
  | .node r premises => ⟨r, premises, rfl⟩

/-! ## Preservation and reflection of provability -/

namespace SignatureMap

variable {S T : Signature.{u}} (F : SignatureMap S T)

/-- **Preservation**: what the logic proves, the framework proves of the encoding. -/
theorem provable {j : S.Judgment} (h : S.Provable j) : T.Provable (F.judgment j) :=
  h.elim fun d => ⟨F.translate d⟩

/-- **Provability is preserved and reflected** when every framework rule at an encoded judgment
comes from an object rule and premise positions correspond one to one. -/
theorem provable_iff (rules : ∀ j, Function.Surjective (F.rule (j := j)))
    (positions : ∀ {j : S.Judgment} (r : S.Rule j), Function.Bijective (F.position r))
    (j : S.Judgment) : S.Provable j ↔ T.Provable (F.judgment j) :=
  ⟨F.provable, fun ⟨t⟩ => (F.translate_surjective rules positions t).elim fun d _ => ⟨d⟩⟩

end SignatureMap

/-! ## A framework restricted to a premise-closed set of judgments -/

namespace Signature

variable (T : Signature.{u})

/-- A set of judgments is **closed** under a signature's premises when every rule concluding a
judgment of the set asks only for judgments of the set. -/
def PremiseClosed (P : T.Judgment → Prop) : Prop :=
  ∀ ⦃k : T.Judgment⦄, P k → ∀ (r : T.Rule k) (p : T.Premise r), P (T.hypothesis r p)

/-- The framework read at the judgments of a premise-closed set. -/
def restrict (P : T.Judgment → Prop) (closed : T.PremiseClosed P) : Signature.{u} where
  Judgment := {k // P k}
  Rule k := T.Rule k.1
  Premise r := T.Premise r
  hypothesis {k} r p := ⟨T.hypothesis r p, closed k.2 r p⟩

/-- The restriction includes into the framework. -/
def restrictInclusion (P : T.Judgment → Prop) (closed : T.PremiseClosed P) :
    SignatureMap (T.restrict P closed) T where
  judgment := Subtype.val
  rule r := r
  position _ p := p
  hypothesis _ _ := rfl

theorem restrictInclusion_adequate (P : T.Judgment → Prop) (closed : T.PremiseClosed P) :
    (T.restrictInclusion P closed).Adequate where
  rules _ := Function.bijective_id
  positions _ := Function.bijective_id

/-- **A hosted logic is the framework read at its judgments**: on a premise-closed set, the
restricted signature has exactly the framework's derivations. -/
noncomputable def restrictEquiv (P : T.Judgment → Prop) (closed : T.PremiseClosed P)
    (k : {k // P k}) : Derivation (T.restrict P closed) k ≃ Derivation T k.1 :=
  (T.restrictInclusion P closed).equiv (T.restrictInclusion_adequate P closed)

/-! ## Derivation level against propositional references -/

variable (S : Signature.{u})

/-- One derivation is an immediate subderivation of another, in the total space of
derivations. -/
def Child (y x : Σ j, Derivation S j) : Prop :=
  ∃ (j : S.Judgment) (r : S.Rule j)
    (premises : (p : S.Premise r) → Derivation S (S.hypothesis r p)) (p : S.Premise r),
    x = ⟨j, .node r premises⟩ ∧ y = ⟨_, premises p⟩

/-- **Subderivations are well founded.** -/
theorem child_acc {j : S.Judgment} (d : Derivation S j) : Acc S.Child ⟨j, d⟩ := by
  induction d with
  | node r premises ih =>
      refine ⟨_, ?_⟩
      rintro y ⟨k, r', premises', p, same, rfl⟩
      obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp same
      obtain ⟨rfl, same⟩ := Derivation.node.inj (eq_of_heq same)
      obtain rfl := eq_of_heq same
      exact ih p

/-- **A rule that asks for its own conclusion multiplies derivations**: it turns every derivation
of the conclusion into a different one. -/
theorem loop_ne {j : S.Judgment} (r : S.Rule j) (loop : ∀ p, S.hypothesis r p = j)
    (p₀ : S.Premise r) (d : Derivation S j) :
    Derivation.node r (fun p => cast (congrArg (Derivation S) (loop p).symm) d) ≠ d := by
  intro h
  refine acc_not_self (S.child_acc d)
    ⟨j, r, fun p => cast (congrArg (Derivation S) (loop p).symm) d, p₀, by rw [h], ?_⟩
  exact Sigma.ext (loop p₀).symm (cast_heq _ d).symm

/-- A judgment with two different derivations is not in bijection with the proofs of any
proposition. -/
theorem no_equiv_prop {j : S.Judgment} {d d' : Derivation S j} (different : d ≠ d') (P : Prop) :
    ¬ Nonempty (Derivation S j ≃ PLift P) :=
  fun ⟨e⟩ => different (e.injective (Subsingleton.elim _ _))

/-- **No derivation-level adequacy against a propositional reference** at a provable judgment
that a rule asks for again. -/
theorem loop_no_equiv_prop {j : S.Judgment} (r : S.Rule j) (loop : ∀ p, S.hypothesis r p = j)
    (p₀ : S.Premise r) (provable : S.Provable j) (P : Prop) :
    ¬ Nonempty (Derivation S j ≃ PLift P) := by
  obtain ⟨d⟩ := provable
  exact S.no_equiv_prop (S.loop_ne r loop p₀ d) P

/-- **Exactly where derivation-level adequacy against a proposition holds**: at the judgments with
at most one derivation, provable exactly when the proposition holds. -/
theorem equiv_prop_iff {j : S.Judgment} (P : Prop) :
    Nonempty (Derivation S j ≃ PLift P) ↔
      Subsingleton (Derivation S j) ∧ (S.Provable j ↔ P) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨fun d d' => e.injective (Subsingleton.elim _ _)⟩,
      ⟨fun ⟨d⟩ => (e d).down, fun p => ⟨e.symm ⟨p⟩⟩⟩⟩
  · rintro ⟨sub, h⟩
    exact ⟨{ toFun := fun d => ⟨h.mp ⟨d⟩⟩
             invFun := fun p => Classical.choice (h.mpr p.down)
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => rfl }⟩

/-- **Syntax-directed signatures have at most one derivation per judgment**: when at most one
rule concludes each judgment. -/
theorem derivation_subsingleton (directed : ∀ j, Subsingleton (S.Rule j)) (j : S.Judgment) :
    Subsingleton (Derivation S j) := by
  refine ⟨fun d => ?_⟩
  induction d with
  | node r premises ih =>
      intro d'
      cases d' with
      | node r' premises' =>
          obtain rfl := @Subsingleton.elim _ (directed _) r r'
          exact congrArg (Derivation.node r) (funext fun p => ih p (premises' p))

/-- **Two rules asking for each other's conclusions multiply derivations**, as symmetry does:
going there and back turns every derivation into a different one. -/
theorem cycle_ne {a b : S.Judgment} (r₁ : S.Rule b) (r₂ : S.Rule a)
    (to₁ : ∀ p, S.hypothesis r₁ p = a) (to₂ : ∀ p, S.hypothesis r₂ p = b) (p₁ : S.Premise r₁)
    (p₂ : S.Premise r₂) (d : Derivation S a) :
    Derivation.node r₂ (fun p => cast (congrArg (Derivation S) (to₂ p).symm)
      (Derivation.node r₁ fun p' => cast (congrArg (Derivation S) (to₁ p').symm) d)) ≠ d := by
  intro h
  refine acc_not_two_cycle (S.child_acc d)
    (b := ⟨b, Derivation.node r₁ fun p' => cast (congrArg (Derivation S) (to₁ p').symm) d⟩) ?_ ?_
  · exact ⟨a, r₂, fun p => cast (congrArg (Derivation S) (to₂ p).symm)
      (Derivation.node r₁ fun p' => cast (congrArg (Derivation S) (to₁ p').symm) d), p₂,
      by rw [h], Sigma.ext (to₂ p₂).symm (cast_heq _ _).symm⟩
  · exact ⟨b, r₁, fun p' => cast (congrArg (Derivation S) (to₁ p').symm) d, p₁, rfl,
      Sigma.ext (to₁ p₁).symm (cast_heq _ d).symm⟩

/-- **No derivation-level adequacy against a propositional reference** at a provable judgment on a
two-rule cycle, such as every provable judgment of a relation with a symmetry rule. -/
theorem cycle_no_equiv_prop {a b : S.Judgment} (r₁ : S.Rule b) (r₂ : S.Rule a)
    (to₁ : ∀ p, S.hypothesis r₁ p = a) (to₂ : ∀ p, S.hypothesis r₂ p = b) (p₁ : S.Premise r₁)
    (p₂ : S.Premise r₂) (provable : S.Provable a) (P : Prop) :
    ¬ Nonempty (Derivation S a ≃ PLift P) := by
  obtain ⟨d⟩ := provable
  exact S.no_equiv_prop (S.cycle_ne r₁ r₂ to₁ to₂ p₁ p₂ d) P

end Signature

end Mettapedia.TypeTheory.JudgmentDerivation

/-! ## Controls -/

namespace Mettapedia.Logic.TierZero.Certification.Controls

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation
open JudgmentDerivation.Controls (oneRule twoRules inclusion)

/-- **Provability adequacy without derivation adequacy**: including one rule as the first of two
at the same judgment preserves and reflects provability, though the second rule's derivation has
no preimage (`JudgmentDerivation.Controls.inclusion_not_surjective`). -/
theorem duplicate_provable_iff : oneRule.Provable () ↔ twoRules.Provable () :=
  ⟨inclusion.provable, fun _ => ⟨.node (S := oneRule) (judgment := ()) () fun e => e.elim⟩⟩

/-- A logic with two judgments: `true` provable, `false` not. -/
def split : Signature.{0} where
  Judgment := Bool
  Rule j := PLift (j = true)
  Premise _ := Empty
  hypothesis _ e := e.elim

/-- A translation that identifies the two judgments. -/
def collapse : SignatureMap split oneRule where
  judgment _ := ()
  rule _ := ()
  position _ p := p
  hypothesis _ p := p.elim

theorem split_false_unprovable : ¬ split.Provable false :=
  Signature.not_provable_of_isEmpty split ⟨fun h => Bool.noConfusion h.down⟩

/-- **A translation that identifies judgments of different provability does not reflect
provability**: the framework proves the encoding of `false`, the logic does not prove `false`.
The condition that fails is surjectivity on rules at `false`. -/
theorem collapse_not_reflects :
    oneRule.Provable (collapse.judgment false) ∧ ¬ split.Provable false :=
  ⟨⟨.node (S := oneRule) (judgment := ()) () fun e => e.elim⟩, split_false_unprovable⟩

theorem collapse_rules_not_surjective : ¬ Function.Surjective (collapse.rule (j := false)) :=
  fun onto => split_false_unprovable
    ⟨.node (S := split) (judgment := false) (onto ()).choose fun e => e.elim⟩

/-- Evenness, syntax-directed: `0` is an axiom, `n + 2` needs `n`, and nothing concludes `1`. -/
def evenSig : Signature.{0} where
  Judgment := ℕ
  Rule n := match n with
    | 0 => Unit
    | 1 => Empty
    | _ + 2 => Unit
  Premise {n} _ := match n with
    | 0 => Empty
    | 1 => Empty
    | _ + 2 => Unit
  hypothesis {n} _ _ := match n with
    | m + 2 => m
    | _ => 0

theorem evenSig_directed (n : ℕ) : Subsingleton (evenSig.Rule n) :=
  match n with
  | 0 => inferInstanceAs (Subsingleton Unit)
  | 1 => inferInstanceAs (Subsingleton Empty)
  | _ + 2 => inferInstanceAs (Subsingleton Unit)

theorem evenSig_provable_iff (n : ℕ) : evenSig.Provable n ↔ n % 2 = 0 := by
  constructor
  · intro h
    refine Signature.Provable.induction evenSig (motive := fun n : ℕ => n % 2 = 0) ?_ h
    intro (n : ℕ) r ih
    match n, r, ih with
    | 0, _, _ => rfl
    | 1, r, _ => exact (r : Empty).elim
    | m + 2, _, ih => exact (Nat.add_mod_right m 2).trans (ih ())
  · refine Nat.strong_induction_on n fun n ih even => ?_
    match n, ih, even with
    | 0, _, _ =>
        exact Signature.Provable.rule evenSig (j := (0 : ℕ)) () fun p => (p : Empty).elim
    | 1, _, even => exact absurd even (by decide)
    | m + 2, ih, even =>
        exact Signature.Provable.rule evenSig (j := m + 2) () fun _ =>
          ih m (by omega) ((Nat.add_mod_right m 2).symm.trans even)

/-- **Positive control: derivation-level adequacy against a proposition**, for a syntax-directed
signature: the derivations of `n` are in bijection with the proofs that `n` is even. -/
theorem evenSig_equiv (n : ℕ) :
    Nonempty (JudgmentDerivation.Derivation evenSig n ≃ PLift (n % 2 = 0)) :=
  (evenSig.equiv_prop_iff (n % 2 = 0)).mpr
    ⟨evenSig.derivation_subsingleton evenSig_directed n, evenSig_provable_iff n⟩

end Mettapedia.Logic.TierZero.Certification.Controls
