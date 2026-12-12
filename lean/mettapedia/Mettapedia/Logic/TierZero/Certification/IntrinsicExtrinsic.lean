module

public import Mettapedia.Logic.TierZero.Certification.Framework

/-!
# Intrinsic sorts and extrinsic typing: the bridge, with equations and conversion of sorts

A dependent theory has two presentations.

* **Intrinsic** (Church style): a judgment signature `σ` whose judgments are sorts, e.g. `Tm A`
  for a type `A`. Its generated derivations `Derivation σ A` are the intrinsically typed syntax:
  only well-sorted terms exist.
* **Extrinsic** (Curry style): a raw-term core, with no typing in it (`Signature.RawSyntax`: a raw
  constructor for each rule of `σ`), and a second stage of **typing judgments** `t : A` over raw
  terms (`Signature.typing raw`, a judgment signature over `T × σ.Judgment`), one typing rule per
  rule of `σ`. This is the shape of a simply-sorted language extended by a judgment stage, as the
  logical-framework and calculus-of-constructions judgments over raw terms are.

## Results

* **Intrinsic terms are typing derivations** (`Signature.intrinsicEquiv`): for every intrinsic
  signature and every raw syntax, `Derivation σ A ≃ Σ t, Derivation (typing raw) (t, A)`. The map
  is the interpretation in an algebra of `σ` (`Signature.liftAlgebra`), so it commutes with the
  rules; its inverse is the translation along the signature map forgetting the raw terms
  (`Signature.forget`, along `Prod.snd`). So dependent sorts are reached compositionally from a
  simply-sorted core by one typing stage, with nothing lost at the level of derivations.
* **The well-typed fragment is the generated syntax exactly when erasure is injective**: reading
  an intrinsic term as its raw term (`erase`) is always onto the raw terms typable at `A`
  (`erase_onto`), and the induced map to the well-typed fragment
  `{t // (typing raw).Provable (t, A)}` is a bijection exactly when erasure is injective
  (`wellTyped_bijective_iff`); then typing derivations are unique (`typing_subsingleton`) and
  `Derivation σ A ≃ {t // (typing raw).Provable (t, A)}` (`wellTypedEquiv`).
* **Without injective erasure the claim fails** (`Controls.erasure_loses`): two intrinsic terms
  with one raw term have two typing derivations, and the well-typed fragment has one element. A
  Curry-style presentation then presents the same typability but not the same terms.
* **Equations on terms cross the bridge** when erasure is injective. The rule congruence that
  equations `E : Equations σ` generate on intrinsic terms (`JudgmentEquationInitiality.Congruence`)
  erases to extrinsic definitional equality (`congruence_erase`), and extrinsic equality reads back
  (`xconv_congruence`), so `bridge_iff`; the well-typed fragment modulo extrinsic equality is the
  presented syntax `Presented E A`, the intrinsic syntax modulo the equations
  (`wellTypedQuotientEquiv`). Without injective erasure equality does not cross
  (`Controls.forgetful_equality_loses`).
* **Conversion of sorts crosses as a quotient of sorts.** Conversion along the fibres of a map of
  judgments extends a signature by one-premise rules (`Signature.withConversion`, an
  `Extension`); its provability is that of the signature pushed along the map (`Signature.push`,
  `withConversion_provable_iff`). Converting a judgment to itself is a loop, so conversion
  multiplies derivations and only provability crosses it (`withConversion_no_equiv_prop`). For a
  map of sorts `q`, such as the quotient map of an equivalence on sorts: typing with conversion is
  typing over the quotient sorts (`conversion_typing_iff`); a raw term is typable with conversion
  exactly when it is the erasure of an intrinsic term over the quotient sort
  (`conversion_typable_iff`); and with injective erasure the raw terms typable with conversion are
  the intrinsic terms over the quotient sort (`conversionEquiv`). This is initiality with
  conversion, for sorts given with their equivalence. Controls: conversion changes typing
  (`Controls.constant_not_second`, `Controls.constant_second_by_conversion`) and multiplies
  derivations (`Controls.constant_conversion_no_equiv_prop`).

Not covered: sorts that depend on terms. When the sorts are terms of the same syntax, typed with
it and converted by its equations (Martin-Löf type theory, pure type systems), the sort of a
rule's conclusion depends on the terms of its premises, which a signature over a fixed set of
sorts cannot express. The bridge is then Streicher's initiality theorem: a partial interpretation
of raw terms, coherent over all typing derivations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.JudgmentDerivation

open JudgmentEquationInitiality (Equations Congruence Presented)

universe u

namespace Signature

/-- A **raw syntax** for an intrinsic signature: a raw term for each intrinsic rule applied to raw
arguments. It carries no typing. -/
structure RawSyntax (σ : Signature.{u}) (T : Type u) where
  build : {A : σ.Judgment} → (r : σ.Rule A) → (σ.Premise r → T) → T

variable {σ : Signature.{u}} {T : Type u}

/-- **The typing judgments** `t : A` over raw terms, one typing rule per intrinsic rule: a rule
concluding `t : A` is a rule of `σ` at `A` with raw arguments whose raw term is `t`; its premises
type the arguments. -/
def typing (raw : RawSyntax σ T) : Signature.{u} where
  Judgment := T × σ.Judgment
  Rule p := {x : Σ r : σ.Rule p.2, (σ.Premise r → T) // raw.build x.1 x.2 = p.1}
  Premise x := σ.Premise x.1.1
  hypothesis x s := (x.1.2 s, σ.hypothesis x.1.1 s)

variable (raw : RawSyntax σ T)

/-- The algebra of `σ` whose theorems at `A` are raw terms with a typing derivation at `A`. -/
def liftAlgebra : Algebra.{u, u} σ where
  Carrier A := Σ t : T, Derivation (typing raw) (t, A)
  conclude {A} r args :=
    ⟨raw.build r (fun s => (args s).1),
      .node (S := typing raw) (judgment := (raw.build r (fun s => (args s).1), A))
        ⟨⟨r, fun s => (args s).1⟩, rfl⟩ (fun s => (args s).2)⟩

/-- An intrinsic term with its raw term and typing derivation: its interpretation in
`liftAlgebra`. -/
def toTyped {A : σ.Judgment} (d : Derivation σ A) : Σ t : T, Derivation (typing raw) (t, A) :=
  interpret (liftAlgebra raw) d

/-- **Erasure**: the raw term of an intrinsic term. -/
def erase {A : σ.Judgment} (d : Derivation σ A) : T := (toTyped raw d).1

/-- Forgetting the raw terms is a signature map from the typing judgments to the intrinsic
signature, along the projection to the sort. -/
def forget : SignatureMap (typing raw) σ where
  judgment := Prod.snd
  rule x := x.1.1
  position _ s := s
  hypothesis _ _ := rfl

theorem forget_toTyped {A : σ.Judgment} (d : Derivation σ A) :
    (forget raw).translate (toTyped raw d).2 = d := by
  induction d with
  | node r children ih =>
      change Derivation.node r (fun s => (forget raw).translate (toTyped raw (children s)).2) =
        Derivation.node r children
      congr 1
      funext s
      exact ih s

theorem typed_congr {A : σ.Judgment} {t : T} (r : σ.Rule A) (a ts : σ.Premise r → T)
    (built : raw.build r ts = t)
    (x : (s : σ.Premise r) → Derivation (typing raw) (a s, σ.hypothesis r s))
    (ch : (s : σ.Premise r) → Derivation (typing raw) (ts s, σ.hypothesis r s))
    (same : ∀ s, (⟨a s, x s⟩ : Σ t : T, Derivation (typing raw) (t, σ.hypothesis r s)) =
      ⟨ts s, ch s⟩) :
    (⟨raw.build r a, .node (S := typing raw) (judgment := (raw.build r a, A)) ⟨⟨r, a⟩, rfl⟩ x⟩ :
        Σ t : T, Derivation (typing raw) (t, A)) =
      ⟨t, .node (S := typing raw) (judgment := (t, A)) ⟨⟨r, ts⟩, built⟩ ch⟩ := by
  have equal : a = ts := funext fun s => congrArg Sigma.fst (same s)
  subst equal
  have children : x = ch := funext fun s => eq_of_heq (Sigma.mk.inj_iff.mp (same s)).2
  subst children
  subst built
  rfl

theorem toTyped_forget {p : T × σ.Judgment} (D : Derivation (typing raw) p) :
    toTyped raw ((forget raw).translate D) = ⟨p.1, D⟩ := by
  refine Derivation.rec
    (motive := fun p D => toTyped raw ((forget raw).translate D) = ⟨p.1, D⟩) ?_ D
  rintro ⟨t, A⟩ ⟨⟨r, ts⟩, h⟩ children ih
  change (⟨raw.build r (fun s => (toTyped raw ((forget raw).translate (children s))).1),
      .node (S := typing raw)
        (judgment := (raw.build r (fun s => (toTyped raw ((forget raw).translate
          (children s))).1), A))
        ⟨⟨r, fun s => (toTyped raw ((forget raw).translate (children s))).1⟩, rfl⟩
        (fun s => (toTyped raw ((forget raw).translate (children s))).2)⟩ :
      Σ t : T, Derivation (typing raw) (t, A)) = _
  exact typed_congr raw r _ ts h _ children ih

/-- **Intrinsic terms are typing derivations**: an intrinsic term at `A` is a raw term with a
typing derivation at `A`, and conversely. -/
def intrinsicEquiv (A : σ.Judgment) :
    Derivation σ A ≃ Σ t : T, Derivation (typing raw) (t, A) where
  toFun := toTyped raw
  invFun D := (forget raw).translate D.2
  left_inv := forget_toTyped raw
  right_inv D := toTyped_forget raw D.2

/-- Erasure is onto the typable raw terms. -/
theorem erase_onto {A : σ.Judgment} {t : T} (h : (typing raw).Provable (t, A)) :
    ∃ d : Derivation σ A, erase raw d = t := by
  obtain ⟨D⟩ := h
  exact ⟨(forget raw).translate D, congrArg Sigma.fst (toTyped_forget raw D)⟩

/-- The raw term of an intrinsic term is typable at its sort. -/
theorem erase_typable {A : σ.Judgment} (d : Derivation σ A) :
    (typing raw).Provable (erase raw d, A) :=
  ⟨(toTyped raw d).2⟩

/-- The map from intrinsic terms to the **well-typed fragment** of the raw terms. -/
def toWellTyped (A : σ.Judgment) (d : Derivation σ A) :
    {t : T // (typing raw).Provable (t, A)} :=
  ⟨erase raw d, erase_typable raw d⟩

theorem toWellTyped_surjective (A : σ.Judgment) : Function.Surjective (toWellTyped raw A) := by
  rintro ⟨t, h⟩
  obtain ⟨d, rfl⟩ := erase_onto raw h
  exact ⟨d, rfl⟩

/-- **The well-typed fragment is the generated syntax exactly when erasure is injective.** -/
theorem wellTyped_bijective_iff (A : σ.Judgment) :
    Function.Bijective (toWellTyped raw A) ↔ Function.Injective (erase raw (A := A)) := by
  constructor
  · intro bij d d' same
    exact bij.1 (Subtype.ext same)
  · intro inj
    exact ⟨fun d d' same => inj (congrArg Subtype.val same), toWellTyped_surjective raw A⟩

/-- With injective erasure, typing derivations are unique. -/
theorem typing_subsingleton {A : σ.Judgment} (inj : Function.Injective (erase raw (A := A)))
    (t : T) : Subsingleton (Derivation (typing raw) (t, A)) := by
  refine ⟨fun D D' => ?_⟩
  have same : (forget raw).translate D = (forget raw).translate D' := by
    apply inj
    change (toTyped raw ((forget raw).translate D)).1 =
      (toTyped raw ((forget raw).translate D')).1
    rw [toTyped_forget, toTyped_forget]
  have := congrArg (toTyped raw) same
  rw [toTyped_forget, toTyped_forget] at this
  exact eq_of_heq (Sigma.mk.inj_iff.mp this).2

/-- **The well-typed fragment is the generated syntax** when erasure is injective. -/
noncomputable def wellTypedEquiv {A : σ.Judgment} (inj : Function.Injective (erase raw (A := A))) :
    Derivation σ A ≃ {t : T // (typing raw).Provable (t, A)} :=
  Equiv.ofBijective (toWellTyped raw A) ((wellTyped_bijective_iff raw A).mpr inj)

/-! ## Equations on terms: the bridge for definitional equality -/

theorem erase_node {A : σ.Judgment} (r : σ.Rule A)
    (ds : (s : σ.Premise r) → Derivation σ (σ.hypothesis r s)) :
    erase raw (.node r ds) = raw.build r fun s => erase raw (ds s) :=
  rfl

/-- **Extrinsic definitional equality** `t ≡ t' : A` on raw terms: reflexive on typable terms,
symmetric, transitive, a congruence for every rule, and containing the erased equations. -/
inductive XConv (E : Equations σ) : T → T → σ.Judgment → Prop
  | ax {A : σ.Judgment} {l r : Derivation σ A} : E l r → XConv E (erase raw l) (erase raw r) A
  | refl {t : T} {A : σ.Judgment} : (typing raw).Provable (t, A) → XConv E t t A
  | symm {t t' : T} {A : σ.Judgment} : XConv E t t' A → XConv E t' t A
  | trans {t t' t'' : T} {A : σ.Judgment} : XConv E t t' A → XConv E t' t'' A → XConv E t t'' A
  | cong {A : σ.Judgment} (r : σ.Rule A) {ts ts' : σ.Premise r → T} :
      (∀ s, XConv E (ts s) (ts' s) (σ.hypothesis r s)) →
        XConv E (raw.build r ts) (raw.build r ts') A

variable {raw} in
/-- Extrinsically equal terms are typable. -/
theorem XConv.typable {E : Equations σ} {t t' : T} {A : σ.Judgment} (h : XConv raw E t t' A) :
    (typing raw).Provable (t, A) ∧ (typing raw).Provable (t', A) := by
  induction h with
  | ax => exact ⟨erase_typable raw _, erase_typable raw _⟩
  | refl typed => exact ⟨typed, typed⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | @cong A r ts ts' _ ih =>
      exact ⟨Provable.rule (typing raw) (j := (raw.build r ts, A)) ⟨⟨r, ts⟩, rfl⟩
          fun s => (ih s).1,
        Provable.rule (typing raw) (j := (raw.build r ts', A)) ⟨⟨r, ts'⟩, rfl⟩ fun s => (ih s).2⟩

/-- **The congruence generated by the equations erases to extrinsic equality.** -/
theorem congruence_erase {E : Equations σ} {A : σ.Judgment} {d d' : Derivation σ A}
    (h : Congruence E d d') : XConv raw E (erase raw d) (erase raw d') A := by
  induction h with
  | equation hE => exact .ax hE
  | refl d => exact .refl (erase_typable raw d)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | node r _ _ _ ih =>
      rw [erase_node, erase_node]
      exact .cong r ih

/-- **With injective erasure, extrinsic equality reads back as the congruence generated by the
equations.** -/
theorem xconv_congruence (inj : ∀ A, Function.Injective (erase raw (A := A)))
    {E : Equations σ} {t t' : T} {A : σ.Judgment} (h : XConv raw E t t' A) :
    ∀ d d' : Derivation σ A, erase raw d = t → erase raw d' = t' → Congruence E d d' := by
  induction h with
  | ax hE =>
      intro d d' hd hd'
      rw [inj _ hd, inj _ hd']
      exact .equation hE
  | refl _ =>
      intro d d' hd hd'
      rw [inj _ (hd.trans hd'.symm)]
      exact .refl d'
  | symm _ ih =>
      intro d d' hd hd'
      exact .symm (ih d' d hd' hd)
  | trans h₁ _ ih₁ ih₂ =>
      intro d d' hd hd'
      obtain ⟨d₁, hd₁⟩ := erase_onto raw (XConv.typable h₁).2
      exact .trans (ih₁ d d₁ hd hd₁) (ih₂ d₁ d' hd₁ hd')
  | @cong A r ts ts' hs ih =>
      intro d d' hd hd'
      have pre : ∀ s, ∃ c c' : Derivation σ (σ.hypothesis r s),
          erase raw c = ts s ∧ erase raw c' = ts' s := by
        intro s
        obtain ⟨c, hc⟩ := erase_onto raw (XConv.typable (hs s)).1
        obtain ⟨c', hc'⟩ := erase_onto raw (XConv.typable (hs s)).2
        exact ⟨c, c', hc, hc'⟩
      choose ch ch' hch hch' using pre
      have left : d = .node r ch :=
        inj _ (by rw [hd, erase_node]; congr 1; funext s; exact (hch s).symm)
      have right : d' = .node r ch' :=
        inj _ (by rw [hd', erase_node]; congr 1; funext s; exact (hch' s).symm)
      rw [left, right]
      exact .node r ch ch' fun s => ih s (ch s) (ch' s) (hch s) (hch' s)

/-- **The bridge for definitional equality**: with injective erasure, two intrinsic terms are
congruent exactly when their raw terms are extrinsically equal. -/
theorem bridge_iff (inj : ∀ A, Function.Injective (erase raw (A := A))) {E : Equations σ}
    {A : σ.Judgment} (d d' : Derivation σ A) :
    XConv raw E (erase raw d) (erase raw d') A ↔ Congruence E d d' :=
  ⟨fun h => xconv_congruence raw inj h d d' rfl rfl, congruence_erase raw⟩

/-- Extrinsic equality on the typable raw terms as a setoid. -/
def xconvSetoid (E : Equations σ) (A : σ.Judgment) :
    Setoid {t : T // (typing raw).Provable (t, A)} where
  r t t' := XConv raw E t.1 t'.1 A
  iseqv := ⟨fun t => .refl t.2, .symm, .trans⟩

/-- **Initiality with equations on terms**: with injective erasure, the well-typed fragment modulo
extrinsic equality is the presented syntax, the intrinsic syntax modulo the equations. -/
noncomputable def wellTypedQuotientEquiv (inj : ∀ A, Function.Injective (erase raw (A := A)))
    (E : Equations σ) (A : σ.Judgment) : Presented E A ≃ Quotient (xconvSetoid raw E A) :=
  Quotient.congr (wellTypedEquiv raw (inj A)) fun d d' => (bridge_iff raw inj d d').symm

/-! ## Conversion of sorts: the bridge over quotient sorts -/

section Conversion

variable {K Q : Type u}

/-- **A signature pushed along a map of judgments**: a rule at `k` is a rule at any judgment over
`k`, with its premises pushed. -/
def push (τ : Signature.{u}) (e : τ.Judgment → K) : Signature.{u} where
  Judgment := K
  Rule k := {x : Σ j, τ.Rule j // e x.1 = k}
  Premise x := τ.Premise x.1.2
  hypothesis x s := e (τ.hypothesis x.1.2 s)

/-- **Conversion along the fibres of a map**: the extension by one rule at `j` for each judgment
`j'` over the same point, with `j'` as its only premise. -/
def withConversion (τ : Signature.{u}) (e : τ.Judgment → K) : Extension τ where
  Rule j := {j' : τ.Judgment // e j' = e j}
  Premise _ := PUnit
  hypothesis x _ := x.1

/-- **A conversion rule is a quotient of judgments**: with conversion along the fibres of `e`, a
judgment is provable exactly when its image is provable in the signature pushed along `e`. -/
theorem withConversion_provable_iff (τ : Signature.{u}) (e : τ.Judgment → K) (j : τ.Judgment) :
    (τ.withConversion e).signature.Provable j ↔ (τ.push e).Provable (e j) := by
  constructor
  · intro h
    refine Provable.induction (τ.withConversion e).signature
      (motive := fun j => (τ.push e).Provable (e j)) ?_ h
    rintro j (r | ⟨j', same⟩) ih
    · exact Provable.rule (τ.push e) (j := e j) ⟨⟨j, r⟩, rfl⟩ ih
    · exact same ▸ ih PUnit.unit
  · intro h
    suffices ∀ k, (τ.push e).Provable k → ∀ j, e j = k →
        (τ.withConversion e).signature.Provable j from this _ h j rfl
    intro k hk
    refine Provable.induction (τ.push e)
      (motive := fun k => ∀ j, e j = k → (τ.withConversion e).signature.Provable j) ?_ hk
    rintro k ⟨⟨j₀, r⟩, fibre⟩ ih j hj
    have base : (τ.withConversion e).signature.Provable j₀ :=
      Provable.rule (τ.withConversion e).signature (j := j₀) (.inl r) fun s => ih s _ rfl
    exact Provable.rule (τ.withConversion e).signature (j := j)
      (.inr ⟨j₀, fibre.trans hj.symm⟩) fun _ => base

/-- **Conversion multiplies derivations**: converting a judgment to itself asks for its own
conclusion, so at a provable judgment the derivations are in bijection with the proofs of no
proposition. Only provability crosses a conversion rule. -/
theorem withConversion_no_equiv_prop (τ : Signature.{u}) (e : τ.Judgment → K) {j : τ.Judgment}
    (provable : (τ.withConversion e).signature.Provable j) (P : Prop) :
    ¬ Nonempty (Derivation (τ.withConversion e).signature j ≃ PLift P) :=
  (τ.withConversion e).signature.loop_no_equiv_prop (.inr ⟨j, rfl⟩) (fun _ => rfl) PUnit.unit
    provable P

/-- The raw syntax over pushed sorts: a raw term for each intrinsic rule at any sort. -/
def RawSyntax.push (q : σ.Judgment → Q) : RawSyntax (σ.push q) T where
  build x args := raw.build x.1.2 args

/-- Typing pushed along a map of sorts is typing for the pushed raw syntax. -/
theorem push_typing_provable_iff (q : σ.Judgment → Q) (p : T × Q) :
    ((typing raw).push (Prod.map id q)).Provable p ↔ (typing (raw.push q)).Provable p := by
  constructor
  · intro h
    refine Provable.induction ((typing raw).push (Prod.map id q))
      (motive := fun p => (typing (raw.push q)).Provable p) ?_ h
    rintro ⟨t, k⟩ ⟨⟨⟨t', A⟩, ⟨⟨r, args⟩, built⟩⟩, fibre⟩ ih
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj fibre
    exact Provable.rule (typing (raw.push q)) (j := (t', q A)) ⟨⟨⟨⟨A, r⟩, rfl⟩, args⟩, built⟩ ih
  · intro h
    refine Provable.induction (typing (raw.push q))
      (motive := fun p => ((typing raw).push (Prod.map id q)).Provable p) ?_ h
    rintro ⟨t, k⟩ ⟨⟨y, args⟩, built⟩ ih
    exact Provable.rule ((typing raw).push (Prod.map id q)) (j := (t, k))
      ⟨⟨(t, y.1.1), ⟨⟨y.1.2, args⟩, built⟩⟩, congrArg (Prod.mk t) y.2⟩ ih

/-- **Typing with conversion of sorts is typing over the quotient sorts.** -/
theorem conversion_typing_iff (q : σ.Judgment → Q) (t : T) (A : σ.Judgment) :
    ((typing raw).withConversion (Prod.map id q)).signature.Provable (t, A) ↔
      (typing (raw.push q)).Provable (t, q A) :=
  ((typing raw).withConversion_provable_iff (Prod.map id q) (t, A)).trans
    (push_typing_provable_iff raw q (t, q A))

/-- **A raw term is typable with conversion exactly when it is the erasure of an intrinsic term
over the quotient sort.** -/
theorem conversion_typable_iff (q : σ.Judgment → Q) (t : T) (A : σ.Judgment) :
    ((typing raw).withConversion (Prod.map id q)).signature.Provable (t, A) ↔
      ∃ d : Derivation (σ.push q) (q A), erase (raw.push q) d = t :=
  (conversion_typing_iff raw q t A).trans
    ⟨erase_onto (raw.push q), fun ⟨d, h⟩ => h ▸ erase_typable (raw.push q) d⟩

/-- **Initiality with conversion of sorts**: when erasure over the quotient sorts is injective,
the raw terms typable at `A` with conversion are the intrinsic terms at the class of `A`. -/
noncomputable def conversionEquiv (q : σ.Judgment → Q) (A : σ.Judgment)
    (inj : Function.Injective (erase (raw.push q) (A := q A))) :
    Derivation (σ.push q) (q A) ≃
      {t : T // ((typing raw).withConversion (Prod.map id q)).signature.Provable (t, A)} :=
  (wellTypedEquiv (raw.push q) inj).trans
    (Equiv.subtypeEquivRight fun t => (conversion_typing_iff raw q t A).symm)

end Conversion

end Signature

end Mettapedia.TypeTheory.JudgmentDerivation

/-! ## Controls -/

namespace Mettapedia.Logic.TierZero.Certification.Controls

open Mettapedia.TypeTheory Mettapedia.TypeTheory.JudgmentDerivation
open JudgmentEquationInitiality (Congruence)
open JudgmentDerivation.Signature (RawSyntax typing erase erase_typable toWellTyped
  wellTyped_bijective_iff XConv conversion_typable_iff withConversion_no_equiv_prop)
open JudgmentDerivation.Controls (twoRules)

universe u

/-! One sort and two intrinsic constants of it: the signature `twoRules`. -/

/-- A raw syntax that erases which constant was used. -/
def forgetful : RawSyntax twoRules Unit where
  build _ _ := ()

/-- A raw syntax that keeps it. -/
def faithful : RawSyntax twoRules Bool where
  build r _ := r

theorem constants_differ :
    JudgmentDerivation.Derivation.node (S := twoRules) (judgment := ()) true (fun e => e.elim) ≠
      .node (S := twoRules) (judgment := ()) false fun e => e.elim :=
  fun h => Bool.noConfusion (JudgmentDerivation.Derivation.node.inj h).1

/-- **Erasure that loses data**: the two intrinsic constants have one raw term, so the
well-typed fragment (one element) is not the intrinsic syntax (two). -/
theorem erasure_loses : ¬ Function.Injective (erase forgetful (A := ())) ∧
    ¬ Function.Bijective (toWellTyped forgetful ()) := by
  have notInj : ¬ Function.Injective (erase forgetful (A := ())) :=
    fun inj => constants_differ (inj rfl)
  exact ⟨notInj, fun bij => notInj ((wellTyped_bijective_iff forgetful ()).mp bij)⟩

/-- Erasure that keeps the constant is injective, so the well-typed fragment is the intrinsic
syntax. -/
theorem faithful_injective : Function.Injective (erase faithful (A := ())) := by
  intro d d' same
  obtain ⟨r, ch, rfl⟩ := JudgmentDerivation.Derivation.eq_node d
  obtain ⟨r', ch', rfl⟩ := JudgmentDerivation.Derivation.eq_node d'
  have : r = r' := same
  subst this
  congr 1
  funext e
  exact e.elim

/-- With no equations, the generated congruence is equality. -/
theorem congruence_none {S : Signature.{u}} {j : S.Judgment}
    {d d' : JudgmentDerivation.Derivation S j} (h : Congruence (fun {_} _ _ => False) d d') :
    d = d' := by
  induction h with
  | equation hE => exact hE.elim
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | node r _ _ _ ih =>
      congr 1
      funext s
      exact ih s

/-- **Without injective erasure, equality does not cross**: the forgetful raw syntax makes the two
constants extrinsically equal, with no equations, while they are not congruent. -/
theorem forgetful_equality_loses :
    XConv forgetful (fun {_} _ _ => False)
        (erase forgetful (.node (S := twoRules) (judgment := ()) true fun e => e.elim))
        (erase forgetful (.node (S := twoRules) (judgment := ()) false fun e => e.elim)) () ∧
      ¬ Congruence (fun {_} _ _ => False)
        (.node (S := twoRules) (judgment := ()) true fun e => e.elim)
        (.node (S := twoRules) (judgment := ()) false fun e => e.elim) :=
  ⟨.refl (erase_typable forgetful _), fun h => constants_differ (congruence_none h)⟩

/-- **With an equation, both sides agree**: the faithful raw syntax and the equation identifying
the two constants. -/
theorem faithful_equation :
    XConv faithful (fun {_} l r =>
        l = .node (S := twoRules) (judgment := ()) true (fun e => e.elim) ∧
          r = .node (S := twoRules) (judgment := ()) false fun e => e.elim) true false () :=
  .ax (l := .node (S := twoRules) (judgment := ()) true fun e => e.elim)
    (r := .node (S := twoRules) (judgment := ()) false fun e => e.elim) ⟨rfl, rfl⟩

/-! Two sorts and one constant, at the first: the signature `split`. -/

/-- The constant's raw term. -/
def constantRaw : RawSyntax split Unit where
  build _ _ := ()

/-- Without conversion, the constant does not have the second sort. -/
theorem constant_not_second : ¬ (typing constantRaw).Provable ((), false) :=
  Signature.not_provable_of_isEmpty _ ⟨fun x => Bool.noConfusion x.1.1.down⟩

/-- **Conversion of sorts changes typing**: identifying the two sorts, the constant has the second
sort as well, as the erasure of an intrinsic term over the identified sort. -/
theorem constant_second_by_conversion :
    ((typing constantRaw).withConversion (Prod.map id fun _ : Bool => ())).signature.Provable
      ((), false) :=
  (conversion_typable_iff constantRaw (fun _ => ()) () false).mpr
    ⟨.node (S := split.push fun _ => ()) (judgment := ()) ⟨⟨true, ⟨rfl⟩⟩, rfl⟩ fun e => e.elim,
      rfl⟩

/-- Conversion multiplies derivations: the converted typing is in bijection with no
proposition. -/
theorem constant_conversion_no_equiv_prop (P : Prop) :
    ¬ Nonempty (JudgmentDerivation.Derivation
      ((typing constantRaw).withConversion (Prod.map id fun _ : Bool => ())).signature
        ((), false) ≃ PLift P) :=
  withConversion_no_equiv_prop _ _ constant_second_by_conversion P

end Mettapedia.Logic.TierZero.Certification.Controls
