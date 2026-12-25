module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.OneVariableIdentities
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Rewriting
public import Mettapedia.UniversalAlgebra.FiniteSeparation.SingleLaw.Undecidable

/-!
# The undecidable law has no convergent presentation

Facts about `undecidableLaw`, whose sides are `lawLargeSide` and `lawSmallSide`.

* `baseLaws_length`: it packs 60 equations.
* `undecidableLaw_oriented_terminating`: read from the large to the small side it terminates,
  because the small side is a subterm of the large one.
* `undecidableLaw_oriented_not_confluent`, `undecidableLaw_oriented_not_ground_confluent`: it is not
  confluent, neither on terms with variables nor on ground terms. The terms `r(x) ∧ r(x)` and `r(x)`
  are equal and both in normal form, since every instance of the large side has at least 575
  symbols.
* `undecidableLaw_reverse_not_rule`: the other direction is not a rule, since the large side has
  more variables.
* `no_convergent_with_comm_op`: no convergent system in one binary operation, whose right sides only
  use variables of their left sides, presents a theory in which some term `C(x, y)` is commutative.
  No term in `x` and `y` is fixed by exchanging them.
* `no_exact_convergent_presentation_of_undecidableLaw`: so no such system presents the theory of
  this law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.NoConvergentPresentation

open Magma Encodings.BinaryConstantFree Magma.Variables SingleLaw.DefinableRetractOneBasing
open SingleLaw.Undecidable Magma.Rewriting Relation

/-! ## 1. The sides of the law, and their sizes -/

/-- The large side of `undecidableLaw` is its second component, the small side is the first, `rT
(.var 1)`. -/
def lawLargeSide : MagmaTerm := undecidableLaw.2
def lawSmallSide : MagmaTerm := undecidableLaw.1

theorem baseLaws_length : baseLaws.length = 60 := by decide

theorem lawSmallSide_eq : lawSmallSide = rT (.var 1) := rfl

/-- Total tree node count (each `.var` counts 1; each `.ap` counts 1 plus both children). -/
def termSize : MagmaTerm → ℕ
  | .var _ => 1
  | .ap a b => 1 + termSize a + termSize b

theorem termSize_pos : ∀ t : MagmaTerm, 1 ≤ termSize t
  | .var _ => le_refl 1
  | .ap a b => by have := termSize_pos a; simp [termSize]; omega

theorem termSize_rT (t : MagmaTerm) : termSize (rT t) = 4 * termSize t + 3 := by
  simp only [rT, termSize]; omega

theorem termSize_shT (a b : MagmaTerm) : termSize (shT a b) = 4 * termSize a + 4 * termSize b + 7 := by
  simp only [shT, termSize_rT, termSize]; omega

theorem termSize_notT (a : MagmaTerm) : termSize (notT a) = 8 * termSize a + 7 := by
  simp only [notT, termSize_shT]; omega

theorem termSize_andT (a b : MagmaTerm) : termSize (andT a b) = 32 * termSize a + 32 * termSize b + 63 := by
  simp only [andT, termSize_notT, termSize_shT]; omega

theorem termSize_xorInnerT (a b : MagmaTerm) :
    termSize (xorInnerT a b) = 36 * termSize a + 36 * termSize b + 71 := by
  simp only [xorInnerT, termSize, termSize_shT]; omega

theorem termSize_xorT (a b : MagmaTerm) : termSize (xorT a b) = 144 * termSize a + 144 * termSize b + 287 := by
  simp only [xorT, termSize_rT, termSize_xorInnerT]; omega

theorem termSize_xorT_ge (a b : MagmaTerm) : 575 ≤ termSize (xorT a b) := by
  have ha := termSize_pos a
  have hb := termSize_pos b
  rw [termSize_xorT]; omega

theorem termSize_rT_var (n : ℕ) : termSize (rT (.var n)) = 7 := by
  rw [termSize_rT]; rfl

theorem termSize_andT_rT_var (n : ℕ) : termSize (andT (rT (.var n)) (rT (.var n))) = 511 := by
  rw [termSize_andT, termSize_rT_var]

/-! ## 2. Termination from the large to the small side -/

/-- `StrictSubterm u v` means `u` occurs strictly inside `v`. -/
inductive StrictSubterm (u : MagmaTerm) : MagmaTerm → Prop
  | left (a b : MagmaTerm) : u = a → StrictSubterm u (.ap a b)
  | right (a b : MagmaTerm) : u = b → StrictSubterm u (.ap a b)
  | inLeft {a b : MagmaTerm} : StrictSubterm u a → StrictSubterm u (.ap a b)
  | inRight {a b : MagmaTerm} : StrictSubterm u b → StrictSubterm u (.ap a b)

theorem strictSubterm_trans {u v w : MagmaTerm} (h1 : StrictSubterm u v) (h2 : StrictSubterm v w) :
    StrictSubterm u w := by
  induction h2 with
  | left a b heq => subst heq; exact .inLeft h1
  | right a b heq => subst heq; exact .inRight h1
  | inLeft _ ih => exact .inLeft ih
  | inRight _ ih => exact .inRight ih

theorem strictSubterm_subst {u v : MagmaTerm} (h : StrictSubterm u v) (σ : ℕ → MagmaTerm) :
    StrictSubterm (u.subst σ) (v.subst σ) := by
  induction h with
  | left a b heq => subst heq; exact .left _ _ rfl
  | right a b heq => subst heq; exact .right _ _ rfl
  | inLeft _ ih => exact .inLeft ih
  | inRight _ ih => exact .inRight ih

theorem strictSubterm_termSize_lt {u v : MagmaTerm} (h : StrictSubterm u v) : termSize u < termSize v := by
  induction h with
  | left a b heq => subst heq; have := termSize_pos b; simp only [termSize]; omega
  | right a b heq => subst heq; have := termSize_pos a; simp only [termSize]; omega
  | inLeft _ ih => simp only [termSize]; omega
  | inRight _ ih => simp only [termSize]; omega

theorem strictSubterm_rT (t : MagmaTerm) : StrictSubterm t (rT t) :=
  .inLeft (.left t t rfl)

theorem strictSubterm_shT_left (a b : MagmaTerm) : StrictSubterm a (shT a b) :=
  strictSubterm_trans (.left a b rfl) (strictSubterm_rT (.ap a b))

theorem strictSubterm_shT_right (a b : MagmaTerm) : StrictSubterm b (shT a b) :=
  strictSubterm_trans (.right a b rfl) (strictSubterm_rT (.ap a b))

theorem strictSubterm_xorT_left (a b : MagmaTerm) : StrictSubterm a (xorT a b) :=
  strictSubterm_trans (strictSubterm_shT_left a (shT a b))
    (strictSubterm_trans (.left _ _ rfl) (strictSubterm_rT _))

theorem strictSubterm_xorT_right (a b : MagmaTerm) : StrictSubterm b (xorT a b) :=
  strictSubterm_trans (strictSubterm_shT_left b (shT a b))
    (strictSubterm_trans (.right _ _ rfl) (strictSubterm_rT _))

/-- For every list `E`, the term `(tarskiOneLaw E).1`, which is `rT (.var
1)`, is a proper subterm of `(tarskiOneLaw E).2`. -/
theorem strictSubterm_tarskiOneLaw (E : List (MagmaTerm × MagmaTerm)) :
    StrictSubterm (tarskiOneLaw E).1 (tarskiOneLaw E).2 := by
  simp only [tarskiOneLaw]
  have h1 : StrictSubterm (rT (.var 1)) (xorT (rT (.var 0)) (rT (.var 1))) :=
    strictSubterm_xorT_right _ _
  have h2 : StrictSubterm (xorT (rT (.var 0)) (rT (.var 1)))
      (xorT (xorT (rT (.var 2)) (rT (.var 2))) (xorT (rT (.var 0)) (rT (.var 1)))) :=
    strictSubterm_xorT_right _ _
  have h3 : StrictSubterm
      (xorT (xorT (rT (.var 2)) (rT (.var 2))) (xorT (rT (.var 0)) (rT (.var 1))))
      (xorT (xorT (xorT (rT (.var 2)) (rT (.var 2))) (xorT (rT (.var 0)) (rT (.var 1))))
            (xorT (xorT (tarskiPair E).1 (tarskiPair E).2) (rT (.var 0)))) :=
    strictSubterm_xorT_left _ _
  exact strictSubterm_trans h1 (strictSubterm_trans h2 h3)

theorem strictSubterm_Q_P : StrictSubterm lawSmallSide lawLargeSide := strictSubterm_tarskiOneLaw baseLaws

theorem termSize_mrew_lt_of_strictSubterm {R : List (MagmaTerm × MagmaTerm)}
    (hsub : ∀ r ∈ R, StrictSubterm r.2 r.1) {s t : MagmaTerm} (h : MRew R s t) :
    termSize t < termSize s := by
  induction h with
  | root hr σ => exact strictSubterm_termSize_lt (strictSubterm_subst (hsub _ hr) σ)
  | apL _ ih => simp [termSize]; omega
  | apR _ ih => simp [termSize]; omega

/-- Read from the large to the small side, the law terminates: every step makes the term smaller. -/
theorem undecidableLaw_oriented_terminating : Terminating [(lawLargeSide, lawSmallSide)] := by
  refine Subrelation.wf (fun h => termSize_mrew_lt_of_strictSubterm ?_ h)
    (InvImage.wf termSize Nat.lt_wfRel.wf)
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact strictSubterm_Q_P

/-- In the other direction the law is not a rewrite rule: variable `0` occurs in the large side
only, and terms would grow. -/
theorem undecidableLaw_reverse_not_rule :
    lawSmallSide.occurs 0 = false ∧ lawLargeSide.occurs 0 = true ∧ termSize lawSmallSide < termSize lawLargeSide := by
  have hq : lawSmallSide.occurs 0 = false := by decide
  have hsub0 : StrictSubterm (.var 0) lawLargeSide := by
    have h1 : StrictSubterm (.var 0) (rT (.var 0)) := strictSubterm_rT (.var 0)
    have h2 : StrictSubterm (rT (.var 0)) (xorT (rT (.var 0)) (rT (.var 1))) :=
      strictSubterm_xorT_left _ _
    have h3 : StrictSubterm (xorT (rT (.var 0)) (rT (.var 1)))
        (xorT (xorT (rT (.var 2)) (rT (.var 2))) (xorT (rT (.var 0)) (rT (.var 1)))) :=
      strictSubterm_xorT_right _ _
    have h4 : StrictSubterm
        (xorT (xorT (rT (.var 2)) (rT (.var 2))) (xorT (rT (.var 0)) (rT (.var 1)))) lawLargeSide :=
      strictSubterm_xorT_left _ _
    exact strictSubterm_trans h1 (strictSubterm_trans h2 (strictSubterm_trans h3 h4))
  have hoccurs : ∀ u v : MagmaTerm, StrictSubterm u v → ∀ i, u.occurs i = true → v.occurs i = true := by
    intro u v h
    induction h with
    | left a b heq => subst heq; intro i hi; simp [MagmaTerm.occurs, hi]
    | right a b heq => subst heq; intro i hi; simp [MagmaTerm.occurs, hi]
    | inLeft _ ih => intro i hi; simp [MagmaTerm.occurs, ih i hi]
    | inRight _ ih => intro i hi; simp [MagmaTerm.occurs, ih i hi]
  exact ⟨hq, hoccurs (.var 0) lawLargeSide hsub0 0 (by simp [MagmaTerm.occurs]),
    strictSubterm_termSize_lt strictSubterm_Q_P⟩

/-! ## 3. The oriented law is not confluent -/

theorem subst_rT (σ : ℕ → MagmaTerm) (t : MagmaTerm) : (rT t).subst σ = rT (t.subst σ) := rfl
theorem subst_shT (σ : ℕ → MagmaTerm) (a b : MagmaTerm) : (shT a b).subst σ = shT (a.subst σ) (b.subst σ) := rfl
theorem subst_xorInnerT (σ : ℕ → MagmaTerm) (a b : MagmaTerm) :
    (xorInnerT a b).subst σ = xorInnerT (a.subst σ) (b.subst σ) := rfl
theorem subst_xorT (σ : ℕ → MagmaTerm) (a b : MagmaTerm) :
    (xorT a b).subst σ = xorT (a.subst σ) (b.subst σ) := rfl

/-- Every instance of the large side has `termSize ≥ 575`. -/
theorem termSize_lawLargeSide_subst_ge (σ : ℕ → MagmaTerm) : 575 ≤ termSize (lawLargeSide.subst σ) := by
  change 575 ≤ termSize ((xorT _ _).subst σ)
  rw [subst_xorT]
  exact termSize_xorT_ge _ _

/-- Every term with `termSize < 575` is in normal form. -/
theorem isNF_lawLargeSide_of_size_lt {t : MagmaTerm} (hlt : termSize t < 575) : IsNF [(lawLargeSide, lawSmallSide)] t := by
  intro t' hstep
  induction hstep with
  | root hr σ =>
      simp only [List.mem_singleton] at hr
      cases hr
      have := termSize_lawLargeSide_subst_ge σ
      dsimp only at hlt
      omega
  | apL _ ih =>
      simp only [termSize] at hlt
      exact ih (by omega)
  | apR _ ih =>
      simp only [termSize] at hlt
      exact ih (by omega)

/-- The orientation does not matter for models. -/
theorem models_oriented_iff {M : Type} (op : M → M → M) :
    MModels op [(lawLargeSide, lawSmallSide)] ↔ MModels op [undecidableLaw] := by
  simp only [MModels, List.mem_singleton, forall_eq, lawLargeSide, lawSmallSide]
  exact ⟨fun h γ => (h γ).symm, fun h γ => (h γ).symm⟩

/-- `andT (rT (.var 0)) (rT (.var 0)) ≈ rT (.var 0)` follows from the law. -/
theorem derives_oriented_rIdem :
    Derives [(lawLargeSide, lawSmallSide)] (andT (rT (.var 0)) (rT (.var 0))) (rT (.var 0)) := by
  rw [derives_iff_valid]
  intro M op hM γ
  have hL : MModels op [undecidableLaw] := (models_oriented_iff op).mp hM
  have ⟨_, _, _, hBase⟩ := models_of_tarskiOneLaw op baseLaws baseLaws_inRetract hL
  have hr : rIdem ∈ baseLaws := mem_baseLaws_ring (by simp [ringLaws])
  exact hBase rIdem hr γ

/-- The terms `andT (rT (.var 0)) (rT (.var 0))` of size 511 and `rT (.var 0)` of size 7 are
different normal forms, but equal under the law. So the oriented law terminates and is not
confluent. -/
theorem undecidableLaw_oriented_not_confluent :
    IsNF [(lawLargeSide, lawSmallSide)] (andT (rT (.var 0)) (rT (.var 0))) ∧
    IsNF [(lawLargeSide, lawSmallSide)] (rT (.var 0)) ∧
    andT (rT (.var 0)) (rT (.var 0)) ≠ rT (.var 0) ∧
    Derives [(lawLargeSide, lawSmallSide)] (andT (rT (.var 0)) (rT (.var 0))) (rT (.var 0)) ∧
    ¬ Confluent [(lawLargeSide, lawSmallSide)] := by
  have hnf1 : IsNF [(lawLargeSide, lawSmallSide)] (andT (rT (.var 0)) (rT (.var 0))) :=
    isNF_lawLargeSide_of_size_lt (by rw [termSize_andT_rT_var]; omega)
  have hnf2 : IsNF [(lawLargeSide, lawSmallSide)] (rT (.var 0)) :=
    isNF_lawLargeSide_of_size_lt (by rw [termSize_rT_var]; omega)
  have hne : andT (rT (.var 0)) (rT (.var 0)) ≠ rT (.var 0) := fun h => by
    have hsz := congrArg termSize h
    rw [termSize_andT_rT_var, termSize_rT_var] at hsz
    omega
  refine ⟨hnf1, hnf2, hne, derives_oriented_rIdem, ?_⟩
  intro hconf
  have hconv : IsConvergent [(lawLargeSide, lawSmallSide)] := ⟨undecidableLaw_oriented_terminating, hconf⟩
  exact hne ((convergent_derives_iff_same_nf hconv ReflTransGen.refl hnf1
    ReflTransGen.refl hnf2).mp derives_oriented_rIdem)

/-! ### Ground terms over one constant -/

/-- Ground binary terms over a single fresh constant `c` (`Fin k` parameterized). -/
inductive ConstantTerm (k : ℕ) : Type
  | const : Fin k → ConstantTerm k
  | ap : ConstantTerm k → ConstantTerm k → ConstantTerm k
  deriving DecidableEq

def constantTermSize {k : ℕ} : ConstantTerm k → ℕ
  | .const _ => 1
  | .ap a b => 1 + constantTermSize a + constantTermSize b

def evalConst {k : ℕ} (σ : ℕ → ConstantTerm k) : MagmaTerm → ConstantTerm k
  | .var n => σ n
  | .ap a b => .ap (evalConst σ a) (evalConst σ b)

/-- Ground one-step rewrite under a pure binary rule list `R`. -/
inductive GroundRew {k : ℕ} (R : List (MagmaTerm × MagmaTerm)) : ConstantTerm k → ConstantTerm k → Prop
  | root {r : MagmaTerm × MagmaTerm} : r ∈ R → ∀ σ : ℕ → ConstantTerm k,
      GroundRew R (evalConst σ r.1) (evalConst σ r.2)
  | apL {a a' b : ConstantTerm k} : GroundRew R a a' → GroundRew R (.ap a b) (.ap a' b)
  | apR {a b b' : ConstantTerm k} : GroundRew R b b' → GroundRew R (.ap a b) (.ap a b')

/-- Canonical bijection between ground `ConstantTerm k` and `MagmaTerm` over variables `< k`. -/
def constantsToVariables {k : ℕ} : ConstantTerm k → MagmaTerm
  | .const i => .var i.val
  | .ap a b => .ap (constantsToVariables a) (constantsToVariables b)

theorem constantsToVariables_size {k : ℕ} : ∀ t : ConstantTerm k, termSize (constantsToVariables t) = constantTermSize t
  | .const _ => rfl
  | .ap a b => by simp [constantsToVariables, termSize, constantTermSize, constantsToVariables_size a, constantsToVariables_size b]

theorem constantsToVariables_evalConst {k : ℕ} (σ : ℕ → ConstantTerm k) :
    ∀ t : MagmaTerm, constantsToVariables (evalConst σ t) = t.subst (fun n => constantsToVariables (σ n))
  | .var _ => rfl
  | .ap a b => by
      simp [evalConst, constantsToVariables, MagmaTerm.subst, constantsToVariables_evalConst σ a, constantsToVariables_evalConst σ b]

theorem groundRew_to_mrew {k : ℕ} {R : List (MagmaTerm × MagmaTerm)} {s t : ConstantTerm k}
    (h : GroundRew R s t) : MRew R (constantsToVariables s) (constantsToVariables t) := by
  induction h with
  | root hr σ => rw [constantsToVariables_evalConst, constantsToVariables_evalConst]; exact MRew.root hr _
  | apL _ ih => exact MRew.apL ih
  | apR _ ih => exact MRew.apR ih

/-- The oriented law is not confluent on ground terms over one constant. -/
theorem undecidableLaw_oriented_not_ground_confluent :
    let c0 : ConstantTerm 1 := .const 0
    let lhsG := evalConst (fun _ => c0) (andT (rT (.var 0)) (rT (.var 0)))
    let rhsG := evalConst (fun _ => c0) (rT (.var 0))
    (∀ u, ¬ GroundRew [(lawLargeSide, lawSmallSide)] lhsG u) ∧
    (∀ u, ¬ GroundRew [(lawLargeSide, lawSmallSide)] rhsG u) ∧
    lhsG ≠ rhsG ∧
    EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) lhsG rhsG ∧
    ¬ (∀ a b c : ConstantTerm 1,
        ReflTransGen (GroundRew [(lawLargeSide, lawSmallSide)]) a b →
        ReflTransGen (GroundRew [(lawLargeSide, lawSmallSide)]) a c →
        ∃ d, ReflTransGen (GroundRew [(lawLargeSide, lawSmallSide)]) b d ∧
             ReflTransGen (GroundRew [(lawLargeSide, lawSmallSide)]) c d) := by
  intro c0 lhsG rhsG
  have h1 : constantsToVariables lhsG = andT (rT (.var 0)) (rT (.var 0)) := by
    simp only [lhsG, constantsToVariables_evalConst]
    have : (fun _ : ℕ => constantsToVariables c0) = fun _ => MagmaTerm.var 0 := rfl
    rw [this]
    have hsub : ∀ t : MagmaTerm, varsLt 1 t → t.subst (fun _ => .var 0) = t := by
      intro t ht
      induction t with
      | var n =>
          simp only [varsLt] at ht
          have hn : n = 0 := by omega
          rw [hn]; rfl
      | ap a b iha ihb => simp [MagmaTerm.subst, iha ht.1, ihb ht.2]
    have hlt1 : varsLt 1 (andT (rT (.var 0)) (rT (.var 0))) := by
      simp [andT, notT, shT, rT, varsLt]
    exact hsub _ hlt1
  have h2 : constantsToVariables rhsG = rT (.var 0) := by
    simp only [rhsG, constantsToVariables_evalConst]
    rfl
  have hnfL : ∀ u, ¬ GroundRew [(lawLargeSide, lawSmallSide)] lhsG u := fun u hu =>
    undecidableLaw_oriented_not_confluent.1 (constantsToVariables u) (h1 ▸ groundRew_to_mrew hu)
  have hnfR : ∀ u, ¬ GroundRew [(lawLargeSide, lawSmallSide)] rhsG u := fun u hu =>
    undecidableLaw_oriented_not_confluent.2.1 (constantsToVariables u) (h2 ▸ groundRew_to_mrew hu)
  have hne : lhsG ≠ rhsG := fun heq =>
    undecidableLaw_oriented_not_confluent.2.2.1 (by rw [← h1, ← h2, heq])
  -- Lift `Derives [(lawLargeSide, lawSmallSide)]` to `EqvGen (GroundRew [(lawLargeSide, lawSmallSide)])` via `evalConst (fun _ => c0)`
  have heqv_lift : ∀ s t : MagmaTerm, Derives [(lawLargeSide, lawSmallSide)] s t →
      EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) (evalConst (fun _ => c0) s) (evalConst (fun _ => c0) t) := by
    intro s t hd
    induction hd with
    | ax hr σ =>
        have hev : ∀ u : MagmaTerm, evalConst (fun _ => c0) (u.subst σ) =
            evalConst (fun n => evalConst (fun _ => c0) (σ n)) u := by
          intro u; induction u with
          | var _ => rfl
          | ap a b iha ihb => simp [MagmaTerm.subst, evalConst, iha, ihb]
        rw [hev, hev]
        exact EqvGen.rel _ _ (GroundRew.root hr _)
    | refl _ => exact EqvGen.refl _
    | symm _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    | cong _ _ ih1 ih2 =>
        have hapL : ∀ a a' b : ConstantTerm 1, EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) a a' →
            EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) (.ap a b) (.ap a' b) := by
          intro a a' b h; induction h with
          | rel _ _ hs => exact EqvGen.rel _ _ (GroundRew.apL hs)
          | refl => exact EqvGen.refl _
          | symm _ _ _ ih => exact EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact EqvGen.trans _ _ _ i1 i2
        have hapR : ∀ a b b' : ConstantTerm 1, EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) b b' →
            EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) (.ap a b) (.ap a b') := by
          intro a b b' h; induction h with
          | rel _ _ hs => exact EqvGen.rel _ _ (GroundRew.apR hs)
          | refl => exact EqvGen.refl _
          | symm _ _ _ ih => exact EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact EqvGen.trans _ _ _ i1 i2
        exact EqvGen.trans _ _ _ (hapL _ _ _ ih1) (hapR _ _ _ ih2)
  have heqv : EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) lhsG rhsG := heqv_lift _ _ derives_oriented_rIdem
  refine ⟨hnfL, hnfR, hne, heqv, ?_⟩
  intro hconf
  -- Confluence of GroundRew gives Church-Rosser on EqvGen:
  have hcr : ∀ x y : ConstantTerm 1, EqvGen (GroundRew [(lawLargeSide, lawSmallSide)]) x y →
      ∃ d, ReflTransGen (GroundRew [(lawLargeSide, lawSmallSide)]) x d ∧
           ReflTransGen (GroundRew [(lawLargeSide, lawSmallSide)]) y d := by
    intro x y h
    induction h with
    | rel _ _ hs => exact ⟨_, ReflTransGen.single hs, ReflTransGen.refl⟩
    | refl => exact ⟨_, ReflTransGen.refl, ReflTransGen.refl⟩
    | symm _ _ _ ih => obtain ⟨d, h1, h2⟩ := ih; exact ⟨d, h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
        obtain ⟨u1, h1x, h1m⟩ := ih1
        obtain ⟨u2, h2m, h2z⟩ := ih2
        obtain ⟨d, hd1, hd2⟩ := hconf _ u1 u2 h1m h2m
        exact ⟨d, h1x.trans hd1, h2z.trans hd2⟩
  obtain ⟨d, hdL, hdR⟩ := hcr lhsG rhsG heqv
  have hl : lhsG = d := by
    cases hdL using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (hnfL _)
  have hr : rhsG = d := by
    cases hdR using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (hnfR _)
  exact hne (hl.trans hr.symm)

/-! ## 4. No convergent presentation

No term in one binary operation with variables in `{0, 1}` is fixed by exchanging `0` and `1`. So a
rewrite system, finite or infinite, whose right sides only use variables of their left sides is not
convergent if it makes some term `C(x, y)` commutative. In particular no such system presents the
theory of `undecidableLaw`, neither on terms with variables nor on ground terms over two constants. -/

/-- Variable swap `0 ↔ 1`, fixing all `n ≥ 2`. -/
def swap01 : ℕ → MagmaTerm
  | 0 => .var 1
  | 1 => .var 0
  | n => .var n

theorem subst_comp (σ τ : ℕ → MagmaTerm) :
    ∀ t : MagmaTerm, (t.subst σ).subst τ = t.subst (fun n => (σ n).subst τ)
  | .var _ => rfl
  | .ap a b => by simp [MagmaTerm.subst, subst_comp σ τ a, subst_comp σ τ b]

theorem swap01_invol (t : MagmaTerm) : (t.subst swap01).subst swap01 = t := by
  rw [subst_comp]
  have h : (fun n => (swap01 n).subst swap01) = MagmaTerm.var := by
    funext n; cases n with | zero => rfl | succ m => cases m <;> rfl
  rw [h, subst_var]

/-- No term in the variables `0` and `1` is fixed by `swap01`. -/
theorem no_swap01_fixed_point : ∀ t : MagmaTerm, varsLt 2 t → t.subst swap01 ≠ t
  | .var 0, _ => by simp [MagmaTerm.subst, swap01]
  | .var 1, _ => by simp [MagmaTerm.subst, swap01]
  | .var (n + 2), h => by simp [varsLt] at h
  | .ap a _, ⟨ha, _⟩ => fun heq => by
      simp only [MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      exact no_swap01_fixed_point a ha heq.1

/-- Every rewrite step is closed under substitution `σ` (in particular `swap01`). -/
theorem mrew_subst {R : List (MagmaTerm × MagmaTerm)} (σ : ℕ → MagmaTerm) {a b : MagmaTerm} (h : MRew R a b) :
    MRew R (a.subst σ) (b.subst σ) := by
  induction h with
  | root hr τ =>
      rw [subst_comp, subst_comp]
      exact MRew.root hr _
  | apL _ ih => exact MRew.apL ih
  | apR _ ih => exact MRew.apR ih

theorem mrewStar_subst {R : List (MagmaTerm × MagmaTerm)} (σ : ℕ → MagmaTerm) {a b : MagmaTerm} (h : MRewStar R a b) :
    MRewStar R (a.subst σ) (b.subst σ) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (mrew_subst σ hs)

theorem isNF_swap01 {R : List (MagmaTerm × MagmaTerm)} {t : MagmaTerm} (hnf : IsNF R t) : IsNF R (t.subst swap01) := by
  intro u hu
  have hback := mrew_subst swap01 hu
  rw [swap01_invol] at hback
  exact hnf _ hback

/-- Variable preservation: `Vars(r) ⊆ Vars(ℓ)` for every rule `(ℓ, r) ∈ R`. -/
def VarPreserving (R : List (MagmaTerm × MagmaTerm)) : Prop :=
  ∀ r ∈ R, ∀ i, r.2.occurs i = true → r.1.occurs i = true

private theorem occurs_varsLt {m : ℕ} : ∀ t : MagmaTerm, varsLt m t ↔ ∀ i, t.occurs i = true → i < m
  | .var n => by
      constructor
      · intro hn i hi; simp only [MagmaTerm.occurs, beq_iff_eq] at hi; subst hi; exact hn
      · intro h; exact h n (by simp [MagmaTerm.occurs])
  | .ap a b => by
      simp only [varsLt, MagmaTerm.occurs, Bool.or_eq_true, occurs_varsLt a, occurs_varsLt b]
      exact ⟨fun ⟨ha, hb⟩ i h => h.elim (ha i) (hb i),
             fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩⟩

private theorem varsLt_of_subst_varsLt {m : ℕ} {t : MagmaTerm} {σ : ℕ → MagmaTerm}
    (ht : varsLt m (t.subst σ)) : ∀ i, t.occurs i = true → varsLt m (σ i) := by
  induction t with
  | var n =>
      intro i hi
      simp only [MagmaTerm.occurs, beq_iff_eq] at hi
      subst hi; exact ht
  | ap a b iha ihb =>
      intro i hi
      simp only [MagmaTerm.occurs, Bool.or_eq_true] at hi
      rcases hi with ha | hb
      · exact iha ht.1 i ha
      · exact ihb ht.2 i hb

private theorem subst_varsLt_of {m : ℕ} {t : MagmaTerm} {σ : ℕ → MagmaTerm}
    (h : ∀ i, t.occurs i = true → varsLt m (σ i)) : varsLt m (t.subst σ) := by
  induction t with
  | var n => exact h n (by simp [MagmaTerm.occurs])
  | ap a b iha ihb =>
      exact ⟨iha (fun i hi => h i (by simp [MagmaTerm.occurs, hi])),
             ihb (fun i hi => h i (by simp [MagmaTerm.occurs, hi]))⟩

theorem mrew_preserves_varsLt {R : List (MagmaTerm × MagmaTerm)} (hvp : VarPreserving R) {m : ℕ}
    {a b : MagmaTerm} (h : MRew R a b) (ha : varsLt m a) : varsLt m b := by
  induction h with
  | root hr σ =>
      apply subst_varsLt_of
      intro i hi
      exact varsLt_of_subst_varsLt ha i (hvp _ hr i hi)
  | apL _ ih => exact ⟨ih ha.1, ha.2⟩
  | apR _ ih => exact ⟨ha.1, ih ha.2⟩

theorem mrewStar_preserves_varsLt {R : List (MagmaTerm × MagmaTerm)} (hvp : VarPreserving R) {m : ℕ}
    {a b : MagmaTerm} (h : MRewStar R a b) (ha : varsLt m a) : varsLt m b := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact mrew_preserves_varsLt hvp hs ih

/-- A rewrite system whose right sides only use variables of their left sides, and which derives
`t ≈ t.subst swap01` for a term `t` in the variables `0` and `1`, is not convergent. -/
theorem no_convergent_with_comm_op (R : List (MagmaTerm × MagmaTerm)) (hvp : VarPreserving R)
    (t : MagmaTerm) (ht : varsLt 2 t) (hcomm : Derives R t (t.subst swap01)) :
    ¬ IsConvergent R := by
  intro hconv
  obtain ⟨nf, hred, hnf⟩ := exists_nf_of_terminating hconv.term t
  have hred_sw : MRewStar R (t.subst swap01) (nf.subst swap01) := mrewStar_subst swap01 hred
  have hnf_sw : IsNF R (nf.subst swap01) := isNF_swap01 hnf
  have heq : nf = nf.subst swap01 :=
    (convergent_derives_iff_same_nf hconv hred hnf hred_sw hnf_sw).mp hcomm
  have hvars : varsLt 2 nf := mrewStar_preserves_varsLt hvp hred ht
  exact no_swap01_fixed_point nf hvars heq.symm

/-- The law proves `andT (rT (.var 0)) (rT (.var 1)) ≈ andT (rT (.var 1)) (rT (.var 0))`. So no
rewrite system whose right sides only use variables of their left sides is both convergent and an
exact presentation of the law. -/
theorem no_exact_convergent_presentation_of_undecidableLaw (R : List (MagmaTerm × MagmaTerm))
    (hvp : VarPreserving R) (hex : ExactPresentation [undecidableLaw] R) :
    ¬ IsConvergent R := by
  let t : MagmaTerm := andT (rT (.var 0)) (rT (.var 1))
  have ht : varsLt 2 t := by simp [t, andT, notT, shT, rT, varsLt]
  have htsw : t.subst swap01 = andT (rT (.var 1)) (rT (.var 0)) := rfl
  have hcomm_L1 : Derives [undecidableLaw] t (t.subst swap01) := by
    rw [derives_iff_valid, htsw]
    intro M op hL γ
    have ⟨_, _, _, hBase⟩ := models_of_tarskiOneLaw op baseLaws baseLaws_inRetract hL
    have hr : rComm ∈ baseLaws := mem_baseLaws_ring (by simp [ringLaws])
    exact hBase rComm hr γ
  exact no_convergent_with_comm_op R hvp t ht ((hex t (t.subst swap01)).mp hcomm_L1)

/-- The same on ground terms over two constants `a` and `b`: exchanging them commutes with rewriting
and fixes no ground term. -/
def swapConst01 : ConstantTerm 2 → ConstantTerm 2
  | .const ⟨0, _⟩ => .const ⟨1, by omega⟩
  | .const ⟨1, _⟩ => .const ⟨0, by omega⟩
  | .ap x y => .ap (swapConst01 x) (swapConst01 y)

theorem swapConst01_invol : ∀ t : ConstantTerm 2, swapConst01 (swapConst01 t) = t
  | .const ⟨0, _⟩ => rfl
  | .const ⟨1, _⟩ => rfl
  | .ap x y => by simp [swapConst01, swapConst01_invol x, swapConst01_invol y]

theorem no_swapConst01_fixed_point : ∀ t : ConstantTerm 2, swapConst01 t ≠ t
  | .const ⟨0, _⟩ => fun h => by cases h
  | .const ⟨1, _⟩ => fun h => by cases h
  | .ap x _ => fun h => by
      simp only [swapConst01, ConstantTerm.ap.injEq] at h
      exact no_swapConst01_fixed_point x h.1

theorem swapConst01_evalConst (σ : ℕ → ConstantTerm 2) :
    ∀ t : MagmaTerm, swapConst01 (evalConst σ t) = evalConst (fun n => swapConst01 (σ n)) t
  | .var _ => rfl
  | .ap x y => by simp [evalConst, swapConst01, swapConst01_evalConst σ x, swapConst01_evalConst σ y]

theorem groundRew_swapConst01 {R : List (MagmaTerm × MagmaTerm)} {a b : ConstantTerm 2}
    (h : GroundRew R a b) : GroundRew R (swapConst01 a) (swapConst01 b) := by
  induction h with
  | root hr σ => rw [swapConst01_evalConst, swapConst01_evalConst]; exact GroundRew.root hr _
  | apL _ ih => exact GroundRew.apL ih
  | apR _ ih => exact GroundRew.apR ih

theorem groundRewStar_swapConst01 {R : List (MagmaTerm × MagmaTerm)} {a b : ConstantTerm 2}
    (h : ReflTransGen (GroundRew R) a b) :
    ReflTransGen (GroundRew R) (swapConst01 a) (swapConst01 b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (groundRew_swapConst01 hs)

theorem no_ground_convergent_exact_presentation_of_undecidableLaw (R : List (MagmaTerm × MagmaTerm))
    (hex : ExactPresentation [undecidableLaw] R)
    (hterm : WellFounded (fun b a : ConstantTerm 2 => GroundRew R a b)) :
    ¬ (∀ a b c : ConstantTerm 2,
        ReflTransGen (GroundRew R) a b → ReflTransGen (GroundRew R) a c →
        ∃ d, ReflTransGen (GroundRew R) b d ∧ ReflTransGen (GroundRew R) c d) := by
  intro hconf
  let c0 : ConstantTerm 2 := .const ⟨0, by omega⟩
  let c1 : ConstantTerm 2 := .const ⟨1, by omega⟩
  let σ0 : ℕ → ConstantTerm 2 := fun n => if n = 0 then c0 else c1
  let t : MagmaTerm := andT (rT (.var 0)) (rT (.var 1))
  let tG : ConstantTerm 2 := evalConst σ0 t
  have hcomm_R : Derives R t (andT (rT (.var 1)) (rT (.var 0))) := by
    apply (hex _ _).mp
    rw [derives_iff_valid]
    intro M op hL γ
    have ⟨_, _, _, hBase⟩ := models_of_tarskiOneLaw op baseLaws baseLaws_inRetract hL
    exact hBase rComm (mem_baseLaws_ring (by simp [ringLaws])) γ
  have hswG : evalConst σ0 (andT (rT (.var 1)) (rT (.var 0))) = swapConst01 tG := by
    simp only [tG, swapConst01_evalConst]
    have hcongr : ∀ u : MagmaTerm, varsLt 2 u →
        evalConst (fun n => swapConst01 (σ0 n)) u =
          evalConst σ0 (u.subst swap01) := by
      intro u hu
      induction u with
      | var n =>
          simp only [varsLt] at hu
          match n with
          | 0 => rfl
          | 1 => rfl
          | k + 2 => omega
      | ap a b iha ihb =>
          simp [evalConst, MagmaTerm.subst, iha hu.1, ihb hu.2]
    exact (hcongr t (by simp [t, andT, notT, shT, rT, varsLt])).symm
  -- Lift `Derives R` to `EqvGen (GroundRew R)`
  have heqv_lift : ∀ s u : MagmaTerm, Derives R s u →
      EqvGen (GroundRew R) (evalConst σ0 s) (evalConst σ0 u) := by
    intro s u hd
    induction hd with
    | ax hr τ =>
        have hev : ∀ w : MagmaTerm, evalConst σ0 (w.subst τ) =
            evalConst (fun n => evalConst σ0 (τ n)) w := by
          intro w; induction w with
          | var _ => rfl
          | ap a b iha ihb => simp [MagmaTerm.subst, evalConst, iha, ihb]
        rw [hev, hev]; exact EqvGen.rel _ _ (GroundRew.root hr _)
    | refl _ => exact EqvGen.refl _
    | symm _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    | cong _ _ ih1 ih2 =>
        have hapL : ∀ a a' b : ConstantTerm 2, EqvGen (GroundRew R) a a' →
            EqvGen (GroundRew R) (.ap a b) (.ap a' b) := by
          intro a a' b h; induction h with
          | rel _ _ hs => exact EqvGen.rel _ _ (GroundRew.apL hs)
          | refl => exact EqvGen.refl _
          | symm _ _ _ ih => exact EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact EqvGen.trans _ _ _ i1 i2
        have hapR : ∀ a b b' : ConstantTerm 2, EqvGen (GroundRew R) b b' →
            EqvGen (GroundRew R) (.ap a b) (.ap a b') := by
          intro a b b' h; induction h with
          | rel _ _ hs => exact EqvGen.rel _ _ (GroundRew.apR hs)
          | refl => exact EqvGen.refl _
          | symm _ _ _ ih => exact EqvGen.symm _ _ ih
          | trans _ _ _ _ _ i1 i2 => exact EqvGen.trans _ _ _ i1 i2
        exact EqvGen.trans _ _ _ (hapL _ _ _ ih1) (hapR _ _ _ ih2)
  have heqv : EqvGen (GroundRew R) tG (swapConst01 tG) := by
    rw [← hswG]; exact heqv_lift _ _ hcomm_R
  -- Normalize `tG` using ground termination:
  have hexNF : ∀ x : ConstantTerm 2, ∃ nf, ReflTransGen (GroundRew R) x nf ∧ ∀ y, ¬ GroundRew R nf y := by
    intro x
    induction x using hterm.induction with
    | h x ih =>
        by_cases hred : ∃ y, GroundRew R x y
        · obtain ⟨y, hy⟩ := hred
          obtain ⟨nf, hstar, hnf⟩ := ih y hy
          exact ⟨nf, ReflTransGen.head hy hstar, hnf⟩
        · push Not at hred
          exact ⟨x, ReflTransGen.refl, hred⟩
  obtain ⟨nf, hred, hnf⟩ := hexNF tG
  have hnf_sw : ∀ y, ¬ GroundRew R (swapConst01 nf) y := fun y hy => by
    have hb := groundRew_swapConst01 hy
    rw [swapConst01_invol] at hb
    exact hnf _ hb
  have hcr : ∀ x y : ConstantTerm 2, EqvGen (GroundRew R) x y →
      ∃ d, ReflTransGen (GroundRew R) x d ∧ ReflTransGen (GroundRew R) y d := by
    intro x y h
    induction h with
    | rel _ _ hs => exact ⟨_, ReflTransGen.single hs, ReflTransGen.refl⟩
    | refl => exact ⟨_, ReflTransGen.refl, ReflTransGen.refl⟩
    | symm _ _ _ ih => obtain ⟨d, h1, h2⟩ := ih; exact ⟨d, h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
        obtain ⟨u1, h1x, h1m⟩ := ih1
        obtain ⟨u2, h2m, h2z⟩ := ih2
        obtain ⟨d, hd1, hd2⟩ := hconf _ u1 u2 h1m h2m
        exact ⟨d, h1x.trans hd1, h2z.trans hd2⟩
  obtain ⟨u, htu, hswu⟩ := hcr tG (swapConst01 tG) heqv
  obtain ⟨d1, hd1a, hd1b⟩ := hconf tG nf u hred htu
  obtain ⟨d2, hd2a, hd2b⟩ := hconf (swapConst01 tG) (swapConst01 nf) u (groundRewStar_swapConst01 hred) hswu
  have hnf1 : nf = d1 := by
    cases hd1a using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (hnf _)
  have hnf2 : swapConst01 nf = d2 := by
    cases hd2a using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (hnf_sw _)
  subst hnf1; subst hnf2
  obtain ⟨w, hw1, hw2⟩ := hconf u nf (swapConst01 nf) hd1b hd2b
  have heq1 : nf = w := by
    cases hw1 using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (hnf _)
  have heq2 : swapConst01 nf = w := by
    cases hw2 using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hs _ _ => exact absurd hs (hnf_sw _)
  exact no_swapConst01_fixed_point nf (heq2.trans heq1.symm)

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.NoConvergentPresentation
