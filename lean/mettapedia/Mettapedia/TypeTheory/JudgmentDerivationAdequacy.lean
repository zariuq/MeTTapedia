module

public import Mettapedia.TypeTheory.JudgmentDerivationPolynomial

/-!
# Adequate translations: equivalences of derivations

A translation of judgment signatures (`SignatureMap`) sends rules to rules and reads each target
premise position as a source position. Its translation of derivations (`SignatureMap.translate`)
is the fold into the target's generated algebra.

* **Injectivity** (`translate_injective`): when the rule map is injective at every judgment and
  every source position is read.
* **Surjectivity onto the encoded judgments** (`translate_surjective`): when every target rule at
  an encoded judgment comes from a source rule, and positions correspond one to one. The map of
  judgments need not be injective.
* **Adequacy is an equivalence of derivations** (`Adequate`, `equiv`): bijective rule maps and
  bijective position maps give `Derivation S j ≃ Derivation T (F.judgment j)`, commuting with the
  rules (`translate_node`). This is the compositional bijection of Harper, Honsell and Plotkin,
  stated for judgment signatures.

Controls (`Controls`, on the two-rule signature `Controls.twoRules` of
`JudgmentDerivationPolynomial`): a relabelling of the two rules is adequate (`swap_adequate`), so
its translation is an equivalence; the inclusion into a signature with one more rule at the same
judgment is injective and not surjective (`inclusion_not_surjective`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.JudgmentDerivation

universe u

namespace SignatureMap

variable {S T : Signature.{u}} (F : SignatureMap S T)

theorem translate_node {j : S.Judgment} (r : S.Rule j)
    (premises : (p : S.Premise r) → Derivation S (S.hypothesis r p)) :
    F.translate (Derivation.node r premises) = Derivation.node (F.rule r) fun p =>
      cast (congrArg (Derivation T) (F.hypothesis r p)) (F.translate (premises (F.position r p))) :=
  rfl

/-- The translation is injective when rules are mapped injectively and every source position is
read. -/
theorem translate_injective (rules : ∀ j, Function.Injective (F.rule (j := j)))
    (positions : ∀ {j : S.Judgment} (r : S.Rule j), Function.Surjective (F.position r))
    {j : S.Judgment} : Function.Injective (F.translate (j := j)) := by
  intro d₁
  induction d₁ with
  | @node k r₁ ch₁ ih =>
      intro d₂ same
      cases d₂ with
      | node r₂ ch₂ =>
          rw [translate_node, translate_node] at same
          obtain ⟨sameRule, sameChildren⟩ := Derivation.node.inj same
          obtain rfl := rules k sameRule
          have children := eq_of_heq sameChildren
          congr 1
          funext x
          obtain ⟨y, rfl⟩ := positions r₁ x
          exact ih (F.position r₁ y) ((cast_inj _).mp (congrFun children y))

/-- The translation is onto the derivations of encoded judgments when every target rule at an
encoded judgment comes from a source rule and positions correspond one to one. -/
theorem translate_surjective (rules : ∀ j, Function.Surjective (F.rule (j := j)))
    (positions : ∀ {j : S.Judgment} (r : S.Rule j), Function.Bijective (F.position r))
    {j : S.Judgment} : Function.Surjective (F.translate (j := j)) := by
  intro t
  suffices all : ∀ (k : T.Judgment) (t : Derivation T k) (j : S.Judgment), F.judgment j = k →
      ∃ d : Derivation S j, HEq (F.translate d) t by
    obtain ⟨d, hd⟩ := all _ t j rfl
    exact ⟨d, eq_of_heq hd⟩
  intro k t
  induction t with
  | @node k s ch ih =>
      intro j hj
      subst hj
      obtain ⟨r, rfl⟩ := rules j s
      have each : ∀ x : S.Premise r, ∃ dx : Derivation S (S.hypothesis r x),
          ∀ y, F.position r y = x → HEq (F.translate dx) (ch y) := by
        intro x
        obtain ⟨y₀, rfl⟩ := (positions r).2 x
        obtain ⟨d₀, hd₀⟩ := ih y₀ _ (F.hypothesis r y₀)
        refine ⟨d₀, fun y hy => ?_⟩
        obtain rfl := (positions r).1 hy
        exact hd₀
      choose ds hds using each
      refine ⟨Derivation.node r ds, heq_of_eq ?_⟩
      rw [translate_node]
      congr 1
      funext y
      exact cast_eq_iff_heq.mpr (hds _ y rfl)

/-- The conditions of an **adequate** translation. The map of judgments need not be injective. -/
structure Adequate : Prop where
  rules : ∀ j, Function.Bijective (F.rule (j := j))
  positions : ∀ {j : S.Judgment} (r : S.Rule j), Function.Bijective (F.position r)

/-- **Adequacy is an equivalence of derivations.** -/
noncomputable def equiv (adequate : F.Adequate) {j : S.Judgment} :
    Derivation S j ≃ Derivation T (F.judgment j) :=
  Equiv.ofBijective F.translate
    ⟨F.translate_injective (fun j => (adequate.rules j).1) (fun r => (adequate.positions r).2),
      F.translate_surjective (fun j => (adequate.rules j).2) adequate.positions⟩

theorem equiv_apply (adequate : F.Adequate) {j : S.Judgment} (d : Derivation S j) :
    F.equiv adequate d = F.translate d :=
  rfl

end SignatureMap

namespace Controls

/-- One rule concluding one judgment, without premises. -/
abbrev oneRule : Signature.{0} where
  Judgment := Unit
  Rule _ := Unit
  Premise _ := Empty
  hypothesis _ position := position.elim

/-- Relabelling the two rules. -/
def swap : SignatureMap twoRules twoRules where
  judgment j := j
  rule r := (!r : Bool)
  position _ p := p
  hypothesis _ p := p.elim

theorem swap_adequate : swap.Adequate where
  rules _ := ⟨fun a b h => by simpa [swap] using h, fun b => ⟨!b, by simp [swap]⟩⟩
  positions _ := ⟨fun p => p.elim, fun p => p.elim⟩

/-- The inclusion of one rule as the first of two. -/
def inclusion : SignatureMap oneRule twoRules where
  judgment j := j
  rule _ := true
  position _ p := p
  hypothesis _ p := p.elim

theorem inclusion_injective : Function.Injective (inclusion.translate (j := ())) :=
  inclusion.translate_injective (fun _ _ _ _ => rfl) fun _ p => p.elim

/-- **The extra rule has no preimage**: the inclusion is not surjective. -/
theorem inclusion_not_surjective : ¬ Function.Surjective (inclusion.translate (j := ())) := by
  intro onto
  obtain ⟨d, hd⟩ := onto (Derivation.node (S := twoRules) (judgment := ()) false fun p => p.elim)
  match d, hd with
  | .node _ _, hd =>
      rw [SignatureMap.translate_node] at hd
      exact Bool.noConfusion (Derivation.node.inj hd).1

end Controls

end Mettapedia.TypeTheory.JudgmentDerivation
