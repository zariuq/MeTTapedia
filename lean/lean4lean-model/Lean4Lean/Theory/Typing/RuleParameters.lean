module

public import Lean4Lean.Theory.Typing.Pattern
public import Lean4Lean.Theory.Typing.Strong
public import Lean4Lean.Theory.Typing.EnvLemmas
public import Lean4Lean.Theory.Typing.RuleFormat

@[expose] public section

namespace Lean4Lean
open Lean4Lean

namespace VEnv

open VExpr

/-- Equality up to proofs of one proposition: the two terms agree except at subterms that are
proofs of the same proposition. -/
inductive IrrelEq (env : VEnv) (U : Nat) : List VExpr → VExpr → VExpr → Prop where
  | refl : IrrelEq env U Γ e e
  | app :
    env.HasType U Γ f (.forallE A B) → env.HasType U Γ f' (.forallE A B) →
    env.HasType U Γ a A → env.HasType U Γ a' A →
    IrrelEq env U Γ f f' → IrrelEq env U Γ a a' → IrrelEq env U Γ (.app f a) (.app f' a')
  | lam : env.HasType U Γ A (.sort u) → IrrelEq env U (A::Γ) b b' →
    IrrelEq env U Γ (.lam A b) (.lam A b')
  | proofIrrel :
    env.HasType U Γ P (.sort .zero) → env.HasType U Γ h P → env.HasType U Γ h' P →
    IrrelEq env U Γ h h'

class Params where
  env : VEnv
  henv : env.WF
  univs : Nat
  Pat : (p : Pattern) → p.RHS × p.Check → Prop
  pat_simple : Pat p r → ∃ sp : SimplePattern, p = sp.toPattern
  pat_uniq : Pat p₁ r → Pat p₂ r' → Subpattern p₃ p₁ → p₂.inter p₃ = some p₄ →
    p₁ = p₂ ∧ p₂ = p₃ ∧ r ≍ r'
  pat_wf : Pat p r → p.Matches e m1 m2 → HasType env univs Γ e A →
    r.2.OK (IsDefEqU env univs Γ) m1 m2 → IsDefEqU env univs Γ e (r.1.apply m1 m2)
  pat_app_l : Pat p r → Subpattern (.app p₁ p₂) p → ¬Subpattern (.app p₃ p₄) p₁
  pat_app_l_uniq : Pat p r → Pat p' r' → Subpattern (.app p₁ p₂) p →
    Subpattern (.app p₁' p₂') p' → Subpattern (.var p₃) p₁ → p₁'.inter p₃ = none
  pat_app_uniq : Pat p r → Pat p' r' → Subpattern (.app p₁ p₂) p →
    Subpattern (.app p₁' p₂') p' → Subpattern p₃ p₁ → Subpattern p₃' p₂' → p₃.inter p₃' = none
  /-- An instance of a rule whose left side is an application (an ι rule), at a major premise
  that is a proof, is itself a proof: no such rule eliminates from a proposition into a larger
  sort. It restricts how the rules present large eliminations from propositions, and does not
  follow from the other fields: presenting the large elimination of `inductive T : Prop | intro`
  by its ι rule satisfies them, and `NormalEq.parRed` fails for that package (the recursor at a
  variable of type `T` is definitionally a Π-type but irreducible).
  Packages satisfy it when every large elimination from a proposition is unconditional K (no
  index condition: `True`, `And`, `Acc`) and is presented by a rule on the recursor constant,
  which fires at any major premise; for the remaining ι rules (small eliminations, and types
  that are never propositions) it is a typing fact, discharged like `pat_wf`, by inversion.
  Packages with conditional K (`Eq`, `HEq`, `Quot` at `Prop`) do not satisfy it yet: no rule on
  the recursor constant presents those eliminations. -/
  pat_irrel : Pat (.app p₁ p₂) r → (Pattern.app p₁ p₂).Matches (.app f b) m1 m2 →
    OnCtx Γ (IsType env univs) → HasType env univs Γ (.app f b) A →
    HasType env univs Γ P (.sort .zero) → HasType env univs Γ b P →
    ∃ Q, HasType env univs Γ Q (.sort .zero) ∧ HasType env univs Γ (.app f b) Q
  /-- The major premise of a rule whose left side is an application, an applied constructor,
  never has a Π-type. For the ι rules of inductive types this is an inversion fact of the typing
  judgment (an applied type former is not definitionally a Π-type), still open. Its only use is
  the second rule case of `NormalEq.parRed`, through `NormalEq.parRed_extra_app`, which takes it as
  an explicit argument. -/
  pat_major_not_pi : Pat (.app p₁ p₂) r → p₂.Matches b m1 m2 → OnCtx Γ (IsType env univs) →
    ¬HasType env univs Γ b (.forallE A B)
  /-- The rules cover the environment. Every equation of the environment, at every universe
  instantiation, abstracts its two bodies `L` and `R` over one telescope `Δ`: the computation rules
  of inductive types and quotients are such abstractions, definitions have an empty `Δ`. Under `Δ`,
  `L` either is `R` up to proofs of one proposition (`IrrelEq`), or becomes so once a rule fires at
  the head of `L`, applied to further arguments, and the β-redexes of the rule's right side applied
  to them are contracted. -/
  extra_pat : env.defeqs df → (∀ l ∈ ls, l.WF univs) → ls.length = df.uvars →
    ∃ Δ L R L', df.lhs.instL ls = lamTel Δ L ∧ df.rhs.instL ls = lamTel Δ R ∧
      (L' = L ∨ ∃ L₀ es p r m1 m2 Θ b as, L = appN L₀ es ∧ Pat p r ∧ p.Matches L₀ m1 m2 ∧
        (∀ Γ, OnCtx (Δ.reverse ++ Γ) (IsType env univs) →
          r.2.OK (IsDefEqU env univs (Δ.reverse ++ Γ)) m1 m2) ∧
        appN (r.1.apply m1 m2) es = appN (lamTel Θ b) as ∧ as.length = Θ.length ∧
        L' = substArgs b as) ∧
      ∀ Γ, OnCtx (Δ.reverse ++ Γ) (IsType env univs) → IrrelEq env univs (Δ.reverse ++ Γ) L' R

/-- **The computation rules of inductive types fit `Params.extra_pat`.** For the computation rule
of a constructor there are an ι pattern and a right-hand side such that, once they are among the
rules with no side condition, every universe instance of the computation rule has the form
`Params.extra_pat` asks for: the rule fires on the left body under the telescope and the
β-reduced right-hand side is the right body. -/
theorem _root_.Lean4Lean.VInductDecl.iotaRule_extraForm {decl : VInductDecl} {m d : Nat}
    {c : VConstructor} (hcl : (decl.iotaRule m d c).rhs.Closed) :
    ∃ (sp : SimplePattern) (rhs : sp.toPattern.RHS), ∀ (env : VEnv) (univs : Nat)
      (Pat : (p : Pattern) → p.RHS × p.Check → Prop), Pat sp.toPattern (rhs, .true) →
      ∀ ls : List VLevel, ls.length = decl.recUvars →
      ∃ Δ L R L', (decl.iotaRule m d c).lhs.instL ls = lamTel Δ L ∧
        (decl.iotaRule m d c).rhs.instL ls = lamTel Δ R ∧
        (L' = L ∨ ∃ L₀ es p r m1 m2 Θ b as, L = appN L₀ es ∧ Pat p r ∧ p.Matches L₀ m1 m2 ∧
          (∀ Γ, OnCtx (Δ.reverse ++ Γ) (IsType env univs) →
            r.2.OK (IsDefEqU env univs (Δ.reverse ++ Γ)) m1 m2) ∧
          appN (r.1.apply m1 m2) es = appN (lamTel Θ b) as ∧ as.length = Θ.length ∧
          L' = substArgs b as) ∧
        ∀ Γ, OnCtx (Δ.reverse ++ Γ) (IsType env univs) → IrrelEq env univs (Δ.reverse ++ Γ) L' R := by
  obtain ⟨sp, rhs, h⟩ := VInductDecl.iotaRule_patternForm hcl
  refine ⟨sp, rhs, fun env univs Pat hPat ls hls => ?_⟩
  obtain ⟨Δ, L, R, m2, hL, hR, hm, happ, hsub⟩ := h ls hls
  exact ⟨Δ, L, R, R, hL, hR, .inr ⟨L, [], _, _, ls, m2, Δ, R, bvarsFrom 0 Δ.length, rfl, hPat, hm,
    fun _ _ => trivial, happ, by simp, hsub.symm⟩, fun _ _ => .refl⟩

end VEnv
end Lean4Lean
