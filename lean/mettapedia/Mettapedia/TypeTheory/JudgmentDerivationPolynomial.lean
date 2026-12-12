module

public import Mettapedia.TypeTheory.JudgmentDerivation
public import Mettapedia.TypeTheory.IndexedPolynomial

/-!
# The rules of a judgment signature as an indexed polynomial functor

The rules of a signature form an indexed polynomial functor over its judgments, in one context: a
shape at a judgment is a rule concluding it, its positions are the rule's premise positions, and
each position asks for that premise's judgment (`Signature.polynomial`).

* **Derivations are the least fixed point of that functor** (`derivationEquiv`): a derivation and
  its tree determine each other, constructor by constructor.
* **Interpreting is folding** (`interpret_eq_fold`): the interpretation of a derivation in a rule
  algebra is the polynomial fold of its tree in the corresponding polynomial algebra
  (`Algebra.toPolynomial`).

Controls (`Controls`): two rules concluding one judgment give two different trees
(`trees_differ`), so the reading keeps the rule choice that provability forgets; reading the
chosen rule by interpretation and by folding gives the same value (`readRule_agree`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.JudgmentDerivation

universe u v

/-- **The rules as an indexed polynomial functor** over the judgments, in one context. -/
abbrev Signature.polynomial (S : Signature.{u}) :
    IndexedPolynomial.{0, u, u, u} Unit (fun _ => S.Judgment) where
  Shape _ judgment := S.Rule judgment
  Position rule := S.Premise rule
  next rule position := S.hypothesis rule position

variable {S : Signature.{u}}

/-- A derivation as a tree of the rules' polynomial. -/
def Derivation.toFix {judgment : S.Judgment} :
    Derivation S judgment → IndexedPolynomial.Fix S.polynomial () judgment
  | .node rule premises => .roll rule fun position => Derivation.toFix (premises position)

/-- A tree of the rules' polynomial as a derivation. -/
def Derivation.ofFix {judgment : S.Judgment} :
    IndexedPolynomial.Fix S.polynomial () judgment → Derivation S judgment
  | .roll rule children => .node rule fun position => Derivation.ofFix (children position)

theorem Derivation.ofFix_toFix {judgment : S.Judgment} (derivation : Derivation S judgment) :
    Derivation.ofFix derivation.toFix = derivation := by
  induction derivation with
  | node rule premises ih =>
      change Derivation.node rule
          (fun position => Derivation.ofFix (Derivation.toFix (premises position))) =
        Derivation.node rule premises
      congr 1
      funext position
      exact ih position

theorem Derivation.toFix_ofFix {judgment : S.Judgment}
    (tree : IndexedPolynomial.Fix S.polynomial () judgment) :
    (Derivation.ofFix tree).toFix = tree := by
  refine IndexedPolynomial.Fix.rec
    (motive := fun judgment tree => (Derivation.ofFix tree).toFix = tree) ?_ tree
  intro judgment rule children ih
  change IndexedPolynomial.Fix.roll rule
      (fun position => (Derivation.ofFix (children position)).toFix) =
    IndexedPolynomial.Fix.roll rule children
  congr 1
  funext position
  exact ih position

/-- **Derivations are the least fixed point of the rules' polynomial.** -/
def derivationEquiv (judgment : S.Judgment) :
    Derivation S judgment ≃ IndexedPolynomial.Fix S.polynomial () judgment where
  toFun := Derivation.toFix
  invFun := Derivation.ofFix
  left_inv := Derivation.ofFix_toFix
  right_inv := Derivation.toFix_ofFix

/-- A rule algebra as an algebra of the rules' polynomial. -/
def Algebra.toPolynomial (A : Algebra.{u, v} S) :
    IndexedPolynomial.Algebra S.polynomial (fun _ judgment => A.Carrier judgment) where
  act _ _ layer := match layer with
    | ⟨rule, premises⟩ => A.conclude rule premises

/-- **Interpreting is folding**: the interpretation of a derivation in a rule algebra is the
polynomial fold of its tree. -/
theorem interpret_eq_fold (A : Algebra.{u, v} S) {judgment : S.Judgment}
    (derivation : Derivation S judgment) :
    interpret A derivation =
      IndexedPolynomial.Fix.fold S.polynomial A.toPolynomial.act () judgment derivation.toFix := by
  induction derivation with
  | node rule premises ih =>
      change A.conclude rule (fun position => interpret A (premises position)) =
        A.conclude rule (fun position => IndexedPolynomial.Fix.fold S.polynomial
          A.toPolynomial.act () _ (Derivation.toFix (premises position)))
      congr 1
      funext position
      exact ih position

namespace Controls

/-- Two rules concluding one judgment, without premises. -/
abbrev twoRules : Signature.{0} where
  Judgment := Unit
  Rule _ := Bool
  Premise _ := Empty
  hypothesis _ position := position.elim

/-- **The reading keeps the rule choice**: the two derivations are two different trees. -/
theorem trees_differ :
    (Derivation.node (S := twoRules) (judgment := ()) true fun e => e.elim).toFix ≠
      (Derivation.node (S := twoRules) (judgment := ()) false fun e => e.elim).toFix :=
  fun same => Bool.noConfusion (IndexedPolynomial.Fix.roll.inj same).1

/-- The algebra reading which rule concluded. -/
def readRule : Algebra.{0, 0} twoRules where
  Carrier _ := Bool
  conclude rule _ := rule

theorem readRule_agree :
    interpret readRule (Derivation.node (S := twoRules) (judgment := ()) true fun e => e.elim) =
        true ∧
      IndexedPolynomial.Fix.fold twoRules.polynomial readRule.toPolynomial.act () ()
        (Derivation.node (S := twoRules) (judgment := ()) true fun e => e.elim).toFix = true :=
  ⟨rfl, rfl⟩

end Controls

end Mettapedia.TypeTheory.JudgmentDerivation
