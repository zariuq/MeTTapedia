module

public import Mettapedia.Logic.TierZero.Certification.Framework

/-!
# Models, interpretations and added axioms: the semantic side of a signature

A **model** of a judgment signature is a predicate on its judgments closed under the rules
(`Signature.Model`); every model is an algebra whose theorem values are proofs
(`Signature.Model.algebra`). Soundness of the rules for a model is the induction principle of
provability (`Signature.Model.sound`); provability is the least model
(`Signature.provable_iff_forall_model`).

An **interpretation** of a logic `S` in a logic `T` along a translation `t` of judgments turns
every rule of `S` into a derived rule of `T`: extended by the translated premises as axioms, `T`
proves the translated conclusion (`Signature.Interpretation`). A shallow semantic embedding of a
logic into higher-order logic, in the style of Benzmüller's universal meta-logical reasoning, is
such an interpretation, with `T` the higher-order logic and `t` the embedding. The two logics may
live in different universes.

## Results

* **An interpretation is sound** (`Signature.Interpretation.provable`), and every translation of
  signatures is one (`SignatureMap.toInterpretation`). An interpretation is a map between
  provabilities, not between derivations: models pull back along it
  (`Signature.Interpretation.pullback`), so the model functor is contravariant.
* **Faithfulness is a separate theorem.** An interpretation reflects provability when the logic is
  complete for the models pulled back from the target
  (`Signature.Interpretation.faithful_of_complete`); a sound interpretation need not be faithful
  (`Controls.sound_not_faithful`).
* **Adding rules changes the signature, so it changes the models that count**: a model closed
  under the added rules is a model of the extension (`Signature.Model.extend`); for axioms,
  closure means that the axioms hold. A judgment refuted by a model in which the axioms hold stays
  unprovable after the axioms are added (`Signature.unprovable_axioms_of_model`): consistency of an
  extension is relative to a model of it, the way consistency strength is measured. An axiom can
  make an unprovable judgment provable (`Signature.axioms_strict`), and every LCF kernel of the
  extension reaches a theorem of every axiom: no checker certifies the consistency of its axioms
  (`Controls.inconsistent_axiom`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.JudgmentDerivation

universe u u'

namespace Signature

variable (S : Signature.{u})

/-- A **model** of a signature: a predicate on judgments closed under the rules. -/
structure Model where
  /-- The judgments that hold in the model. -/
  holds : S.Judgment → Prop
  /-- Every rule whose premises hold has a conclusion that holds. -/
  closed : S.Closed holds

variable {S}

/-- **Soundness for a model**: every provable judgment holds in every model. -/
theorem Model.sound (M : S.Model) {j : S.Judgment} (h : S.Provable j) : M.holds j :=
  Provable.induction S (motive := M.holds) M.closed h

/-- A model is an algebra whose theorem values are proofs. -/
def Model.algebra (M : S.Model) : Algebra.{u, 0} S where
  Carrier j := PLift (M.holds j)
  conclude r args := ⟨M.closed _ r fun p => (args p).down⟩

variable (S) in
/-- Provability is a model. -/
def provableModel : S.Model := ⟨S.Provable, S.provable_closed⟩

variable (S) in
/-- **Provability is the least model.** -/
theorem provable_iff_forall_model (j : S.Judgment) : S.Provable j ↔ ∀ M : S.Model, M.holds j :=
  ⟨fun h M => M.sound h, fun h => h S.provableModel⟩

/-- **A judgment false in a model is not provable.** -/
theorem unprovable_of_model (M : S.Model) {j : S.Judgment} (h : ¬ M.holds j) : ¬ S.Provable j :=
  fun p => h (M.sound p)

/-- **A model closed under the added rules is a model of the extension.** -/
def Model.extend (M : S.Model) (E : Extension S) (added : E.addedSignature.Closed M.holds) :
    E.signature.Model where
  holds := M.holds
  closed := by
    rintro j (r | r) h
    · exact M.closed j r h
    · exact added j r h

/-- **Relative consistency**: a judgment refuted by a model in which the axioms hold stays
unprovable after the axioms are added. -/
theorem unprovable_axioms_of_model (M : S.Model) {X : S.Judgment → Type u}
    (axiomsHold : ∀ j, X j → M.holds j) {j : S.Judgment} (refuted : ¬ M.holds j) :
    ¬ (S.axioms X).signature.Provable j :=
  unprovable_of_model (M.extend (S.axioms X) fun k x _ => axiomsHold k x) refuted

/-! ## Interpretations: derived rules along a translation -/

/-- An **interpretation** of `S` in `T` along a translation `t` of judgments: every rule of `S`
becomes a derived rule of `T`, which proves the translated conclusion from the translated premises
taken as axioms. -/
structure Interpretation (S : Signature.{u}) (T : Signature.{u'}) (t : S.Judgment → T.Judgment) :
    Prop where
  /-- Every rule, translated, is derivable from its translated premises. -/
  derived : ∀ {j : S.Judgment} (r : S.Rule j),
    (T.axioms fun k => ULift (PLift (∃ p, k = t (S.hypothesis r p)))).signature.Provable (t j)

variable {T : Signature.{u'}} {t : S.Judgment → T.Judgment}

/-- **An interpretation is sound.** -/
theorem Interpretation.provable (I : Interpretation S T t) {j : S.Judgment} (h : S.Provable j) :
    T.Provable (t j) := by
  refine Provable.induction S (motive := fun j => T.Provable (t j)) ?_ h
  intro j r premises
  refine axioms_cut (fun k x => ?_) (I.derived r)
  obtain ⟨⟨⟨p, rfl⟩⟩⟩ := x
  exact premises p

/-- A model of the target in which some hypotheses hold is a model of the target with those
hypotheses. -/
theorem Model.holds_withHyps (N : T.Model) {H : T.Judgment → Prop} (hyps : ∀ k, H k → N.holds k)
    {k : T.Judgment} (h : (T.axioms fun k => ULift (PLift (H k))).signature.Provable k) :
    N.holds k :=
  (N.extend (T.axioms fun k => ULift (PLift (H k)))
    fun k x _ => hyps k (ULift.down x).down).sound h

/-- **Models pull back along an interpretation.** -/
def Interpretation.pullback (I : Interpretation S T t) (N : T.Model) : S.Model where
  holds j := N.holds (t j)
  closed := by
    intro j r premises
    refine N.holds_withHyps (fun k hk => ?_) (I.derived r)
    obtain ⟨p, rfl⟩ := hk
    exact premises p

/-- An interpretation is **faithful** when it reflects provability. -/
def Interpretation.Faithful (_ : Interpretation S T t) : Prop :=
  ∀ j, T.Provable (t j) → S.Provable j

/-- **Faithfulness from completeness**: if every judgment true in all models pulled back from the
target is provable, the interpretation is faithful. -/
theorem Interpretation.faithful_of_complete (I : Interpretation S T t)
    (complete : ∀ j, (∀ N : T.Model, (I.pullback N).holds j) → S.Provable j) : I.Faithful :=
  fun j h => complete j fun N => N.sound h

end Signature

/-- **Every translation of signatures is an interpretation**: a rule is a one-step derived
rule. -/
theorem SignatureMap.toInterpretation {S T : Signature.{u}} (F : SignatureMap S T) :
    Signature.Interpretation S T F.judgment where
  derived {j} r := by
    refine Signature.Provable.rule _ (.inl (F.rule r)) fun p => ?_
    change (T.axioms _).signature.Provable (T.hypothesis (F.rule r) p)
    rw [← F.hypothesis r p]
    exact Signature.provable_axiom ⟨⟨⟨F.position r p, rfl⟩⟩⟩

end Mettapedia.TypeTheory.JudgmentDerivation

/-! ## Controls -/

namespace Mettapedia.Logic.TierZero.Certification.Controls

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation

universe v

/-- A logic proving every judgment. -/
def all : Signature.{0} where
  Judgment := Bool
  Rule _ := Unit
  Premise _ := Empty
  hypothesis _ e := e.elim

/-- The identity translation is an interpretation of `split` in `all`. -/
theorem intoAll : Signature.Interpretation split all id where
  derived _ := Signature.Provable.rule _ (.inl ()) fun e => e.elim

/-- **A sound interpretation that is not faithful**: the target proves the translation of
`false`. -/
theorem sound_not_faithful : ¬ intoAll.Faithful :=
  fun faithful => split_false_unprovable
    (faithful false (Signature.Provable.rule all (j := false) () fun e => e.elim))

/-- The model "is `true`" refutes `false`. -/
def isTrue : split.Model where
  holds j := j = true
  closed _ r _ := r.down

/-- Adding an axiom that holds in the model keeps `false` unprovable. -/
theorem consistent_extension :
    ¬ (split.axioms fun j => PLift (j = true)).signature.Provable false :=
  Signature.unprovable_axioms_of_model isTrue (fun _ x => x.down)
    fun h : false = true => Bool.noConfusion h

/-- **Adding `false` as an axiom**: the extension proves it, and every LCF kernel of the extension
reaches a theorem of it. The checker is sound for the extension; the extension's consistency is
not the checker's business. -/
theorem inconsistent_axiom :
    (split.axioms fun j => PLift (j = false)).signature.Provable false ∧
      ¬ split.Provable false ∧
      ∀ A : Algebra.{0, v} (split.axioms fun j => PLift (j = false)).signature,
        ∃ th : A.Carrier false, A.Reachable th :=
  have axiomProvable :=
    Signature.provable_axiom (S := split) (X := fun j => PLift (j = false)) ⟨rfl⟩
  ⟨axiomProvable, split_false_unprovable, fun A => A.exists_reachable axiomProvable⟩

end Mettapedia.Logic.TierZero.Certification.Controls
