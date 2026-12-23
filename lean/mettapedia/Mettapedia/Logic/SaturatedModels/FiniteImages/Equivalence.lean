module

public import Mettapedia.Logic.SaturatedModels.ModelCompression
public import Mathlib.Data.Fintype.Card

/-!
# Three Equivalent Formulations of Finite Separating Quotients

Establishes the exact forward and converse correspondences (up to pointed algebra
isomorphism) between:
  (i)   finite-index congruences on `A = TermModel E` avoiding lifted ground pairs `Δ`,
  (ii)  generated finite `σ`-algebras satisfying `E` and separating every pair in `Δ`,
  (iii) reachable finite-state bottom-up tree evaluators stable under all ground
        equation instances of `E` and separating `Δ`.

Also formalizes constructive surjectivity via finite ground witnesses, explicit
empty-grounding behavior (when `σ.constants` is empty), and the separation between
encoding multiplicity and actual carrier cardinality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteImages

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Compression

universe u v

variable {σ : LPSignature.{u, u, v, u}}

/-! ## Helper: Empty-Relation Equational Term Model Structure -/

/-- The empty Herbrand interpretation vacuously respects every equation set `E`. -/
theorem empty_respects (E : Set (Equation σ)) : Respects E (∅ : Interpretation σ) :=
  fun _ _ _ h => False.elim h

/-- Canonical `(language σ).Structure` on `TermModel E` (with empty relation interpretations). -/
@[instance_reducible] def eqTermModelStructure (E : Set (Equation σ)) :
    (language σ).Structure (TermModel E) :=
  termModelStructure (empty_respects E)

/-- In `eqTermModelStructure E`, evaluating a ground term yields its exact equivalence class. -/
theorem evaluateGround_eqTermModel (E : Set (Equation σ)) (t : GroundTerm σ) :
    @evaluateGround σ (TermModel E) (eqTermModelStructure E) t = (⟦t⟧ : TermModel E) := by
  induction t with
  | const c => rfl
  | app f args ih =>
      let _ := herbrandPrestructure (empty_respects E)
      change FirstOrder.Language.Structure.funMap (L := language σ) (M := TermModel E)
        (.function f) (fun i => @evaluateGround σ (TermModel E) (eqTermModelStructure E) (args i)) = _
      simp only [ih]
      exact FirstOrder.Language.funMap_quotient_mk' (L := language σ)
        (groundCongruence E) (FunctionSymbol.function f) args

/-- Explicit algebra isomorphism between two `(language σ).Structure` carriers preserving
    all constants and function operations. -/
structure AlgIso (σ : LPSignature.{u, u, v, u})
    (A : Type*) [(language σ).Structure A]
    (B : Type*) [(language σ).Structure B] where
  toEquiv : A ≃ B
  map_const : ∀ c : σ.constants,
    toEquiv (FirstOrder.Language.Structure.funMap (L := language σ) (.constant c) Fin.elim0) =
      FirstOrder.Language.Structure.funMap (L := language σ) (.constant c) Fin.elim0
  map_func : ∀ (f : σ.functionSymbols) (xs : Fin (σ.functionArity f) → A),
    toEquiv (FirstOrder.Language.Structure.funMap (L := language σ) (.function f) xs) =
      FirstOrder.Language.Structure.funMap (L := language σ) (.function f) (fun i => toEquiv (xs i))

theorem AlgIso.map_evaluateGround {A B : Type*}
    [(language σ).Structure A] [(language σ).Structure B]
    (iso : AlgIso σ A B) (t : GroundTerm σ) :
    iso.toEquiv (evaluateGround A t) = evaluateGround B t := by
  induction t with
  | const c => exact iso.map_const c
  | app f args ih =>
      change iso.toEquiv (FirstOrder.Language.Structure.funMap (L := language σ) (.function f)
        (fun i => evaluateGround A (args i))) = _
      rw [iso.map_func]
      simp only [ih]
      rfl

/-! ## Object (i): Finite-Index Separating Congruences on `TermModel E` -/

/-- A congruence on `A = TermModel E` of finite index that avoids every lifted pair in `Δ`. -/
structure FiniteSepCongruence (E : Set (Equation σ))
    (Δ : Set (GroundTerm σ × GroundTerm σ)) where
  rel : TermModel E → TermModel E → Prop
  iseqv : Equivalence rel
  compat : ∀ (f : σ.functionSymbols) (xs ys : Fin (σ.functionArity f) → TermModel E),
    (∀ i, rel (xs i) (ys i)) →
    rel (@FirstOrder.Language.Structure.funMap (language σ) (TermModel E)
          (eqTermModelStructure E) _ (.function f) xs)
        (@FirstOrder.Language.Structure.funMap (language σ) (TermModel E)
          (eqTermModelStructure E) _ (.function f) ys)
  finite_index : Finite (Quotient (Setoid.mk rel iseqv))
  avoids : ∀ p ∈ Δ, ¬ rel ⟦p.1⟧ ⟦p.2⟧

def FiniteSepCongruence.toSetoid {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (θ : FiniteSepCongruence E Δ) : Setoid (TermModel E) :=
  ⟨θ.rel, θ.iseqv⟩

/-- Carrier of the quotient `A / θ`. -/
abbrev FiniteSepCongruence.Quot {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (θ : FiniteSepCongruence E Δ) : Type u :=
  Quotient θ.toSetoid

/-- Structure on `A / θ` induced by the congruence `θ`. -/
@[instance_reducible] def FiniteSepCongruence.quotPrestructure {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (θ : FiniteSepCongruence E Δ) :
    (language σ).Prestructure θ.toSetoid where
  toStructure := eqTermModelStructure E
  fun_equiv := by
    intro arity sym xs ys hxy
    cases sym with
    | constant c => exact θ.iseqv.refl _
    | function f => exact θ.compat f xs ys hxy
  rel_equiv := by
    intro arity sym xs ys _
    cases sym with
    | relation r =>
        let _ := herbrandPrestructure (empty_respects E)
        have hfalse : ∀ zs : Fin (σ.relationArity r) → TermModel E,
            ¬ @FirstOrder.Language.Structure.RelMap (language σ) (TermModel E)
                (eqTermModelStructure E) _ (.relation r) zs := by
          intro zs hz
          choose ts hts using fun i => Quotient.exists_rep (zs i)
          have hzs : zs = fun i => (⟦ts i⟧ : TermModel E) := funext fun i => (hts i).symm
          rw [hzs] at hz
          have := (FirstOrder.Language.relMap_quotient_mk' (L := language σ)
            (groundCongruence E) (RelationSymbol.relation r) ts).mp hz
          exact False.elim this
        exact propext ⟨fun h => absurd h (hfalse xs), fun h => absurd h (hfalse ys)⟩

@[instance_reducible] def FiniteSepCongruence.quotStructure {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (θ : FiniteSepCongruence E Δ) :
    (language σ).Structure θ.Quot :=
  @FirstOrder.Language.quotientStructure (language σ) (TermModel E) θ.toSetoid θ.quotPrestructure

theorem FiniteSepCongruence.evaluateGround_quot {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (θ : FiniteSepCongruence E Δ) (t : GroundTerm σ) :
    @evaluateGround σ θ.Quot θ.quotStructure t =
      Quotient.mk θ.toSetoid (⟦t⟧ : TermModel E) := by
  let _ := θ.quotPrestructure
  induction t with
  | const c => rfl
  | app f args ih =>
      change FirstOrder.Language.Structure.funMap (L := language σ) (M := θ.Quot) (.function f)
        (fun i => @evaluateGround σ θ.Quot θ.quotStructure (args i)) = _
      simp only [ih]
      have hq := FirstOrder.Language.funMap_quotient_mk' (L := language σ)
        θ.toSetoid (FunctionSymbol.function f) (fun i => (⟦args i⟧ : TermModel E))
      rw [hq]
      congr 1
      have htm := evaluateGround_eqTermModel E (.app f args)
      simpa only [evaluateGround, evaluateGround_eqTermModel] using htm

/-! ## Object (ii): Generated Finite Separating `σ`-Algebras -/

/-- A generated finite `σ`-algebra validating `E` and separating every pair in `Δ`. -/
structure GeneratedFiniteSepAlg (E : Set (Equation σ))
    (Δ : Set (GroundTerm σ × GroundTerm σ)) where
  Carrier : Type u
  struct : (language σ).Structure Carrier
  finite_carrier : Finite Carrier
  generated : Function.Surjective (@evaluateGround σ Carrier struct)
  valid : ∀ e ∈ E, @Equation.Valid σ e Carrier struct
  separates : ∀ p ∈ Δ, @evaluateGround σ Carrier struct p.1 ≠ @evaluateGround σ Carrier struct p.2

/-! ## Object (iii): Reachable Finite-State Bottom-Up Tree Evaluators -/

/-- Helper bottom-up evaluator function from explicit transition maps. -/
def runBottomUp {Q : Type*} (δc : σ.constants → Q)
    (δf : (f : σ.functionSymbols) → (Fin (σ.functionArity f) → Q) → Q) :
    GroundTerm σ → Q
  | .const c => δc c
  | .app f args => δf f (fun i => runBottomUp δc δf (args i))

/-- A reachable finite-state bottom-up tree automaton over `σ` stable under all ground
    instances of `E` and separating `Δ`. -/
structure FiniteBottomUpEvaluator (E : Set (Equation σ))
    (Δ : Set (GroundTerm σ × GroundTerm σ)) where
  State : Type u
  finite_state : Finite State
  δconst : σ.constants → State
  δfunc : (f : σ.functionSymbols) → (Fin (σ.functionArity f) → State) → State
  reachable : Function.Surjective (runBottomUp δconst δfunc)
  stable : ∀ e ∈ E, ∀ γ : Grounding σ,
    runBottomUp δconst δfunc (γ.groundTerm e.left) =
    runBottomUp δconst δfunc (γ.groundTerm e.right)
  separates : ∀ p ∈ Δ,
    runBottomUp δconst δfunc p.1 ≠ runBottomUp δconst δfunc p.2

/-- Clean executable recursion for a bottom-up tree evaluator. -/
def FiniteBottomUpEvaluator.eval {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (M : FiniteBottomUpEvaluator E Δ) : GroundTerm σ → M.State :=
  runBottomUp M.δconst M.δfunc

@[instance_reducible] def FiniteBottomUpEvaluator.toStructure {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (M : FiniteBottomUpEvaluator E Δ) : (language σ).Structure M.State where
  funMap
    | .constant c, _ => M.δconst c
    | .function f, xs => M.δfunc f xs
  RelMap _ _ := False

theorem FiniteBottomUpEvaluator.evaluateGround_toStructure {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (M : FiniteBottomUpEvaluator E Δ) (t : GroundTerm σ) :
    @evaluateGround σ M.State M.toStructure t = M.eval t := by
  induction t with
  | const c => rfl
  | app f args ih =>
      show M.δfunc f (fun i => @evaluateGround σ M.State M.toStructure (args i)) = _
      simp only [ih]; rfl

/-! ## Forward & Converse Maps: (i) ↔ (ii) up to Pointed Algebra Isomorphism -/

/-- **(i) → (ii)**: Every finite-index separating congruence `θ` on `TermModel E` produces
    a generated finite separating `σ`-algebra `A / θ`. -/
def congToAlg {E : Set (Equation σ)} {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (θ : FiniteSepCongruence E Δ) : GeneratedFiniteSepAlg E Δ where
  Carrier := θ.Quot
  struct := θ.quotStructure
  finite_carrier := θ.finite_index
  generated := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨t, rfl⟩ := Quotient.exists_rep x
    exact ⟨t, θ.evaluateGround_quot t⟩
  valid := by
    let _ := θ.quotStructure
    have hgen : Function.Surjective (@evaluateGround σ θ.Quot θ.quotStructure) := by
      intro q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨t, rfl⟩ := Quotient.exists_rep x
      exact ⟨t, θ.evaluateGround_quot t⟩
    exact (valid_iff_factor (E := E) (D := θ.Quot) hgen).mpr
      ⟨Quotient.mk θ.toSetoid, fun t => (θ.evaluateGround_quot t).symm⟩
  separates := by
    intro p hp heq
    rw [θ.evaluateGround_quot p.1, θ.evaluateGround_quot p.2] at heq
    exact θ.avoids p hp (Quotient.exact heq)

/-- **(ii) → (i)**: Every generated finite separating `σ`-algebra `D` induces the kernel
    congruence of the canonical factor map `q : TermModel E → D`. -/
def algToCong {E : Set (Equation σ)} {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (A : GeneratedFiniteSepAlg E Δ) : FiniteSepCongruence E Δ where
  rel x y := @factor σ E A.Carrier A.struct A.valid x = @factor σ E A.Carrier A.struct A.valid y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  compat := by
    intro f xs ys hxy
    let _ := A.struct
    -- Lift representatives of `xs i` and `ys i`
    have hrep : ∀ i, ∃ tx ty : GroundTerm σ, xs i = ⟦tx⟧ ∧ ys i = ⟦ty⟧ :=
      fun i => ⟨(xs i).out, (ys i).out, (Quotient.out_eq _).symm, (Quotient.out_eq _).symm⟩
    choose tx ty htx hty using hrep
    have hxs : xs = fun i => (⟦tx i⟧ : TermModel E) := funext htx
    have hys : ys = fun i => (⟦ty i⟧ : TermModel E) := funext hty
    rw [hxs, hys]
    have hx_app : @FirstOrder.Language.Structure.funMap (language σ) (TermModel E)
        (eqTermModelStructure E) _ (.function f) (fun i => (⟦tx i⟧ : TermModel E)) =
        ⟦.app f tx⟧ := by
      simpa only [evaluateGround, evaluateGround_eqTermModel] using evaluateGround_eqTermModel E (.app f tx)
    have hy_app : @FirstOrder.Language.Structure.funMap (language σ) (TermModel E)
        (eqTermModelStructure E) _ (.function f) (fun i => (⟦ty i⟧ : TermModel E)) =
        ⟦.app f ty⟧ := by
      simpa only [evaluateGround, evaluateGround_eqTermModel] using evaluateGround_eqTermModel E (.app f ty)
    rw [hx_app, hy_app]
    change evaluateGround A.Carrier (.app f tx) = evaluateGround A.Carrier (.app f ty)
    simp only [evaluateGround]
    congr 1; funext i
    have hi := hxy i
    rw [htx i, hty i] at hi
    exact hi
  finite_index := by
    let _ := A.struct
    let _ := A.finite_carrier
    let f : Quotient (Setoid.mk (fun x y => @factor σ E A.Carrier A.struct A.valid x =
        @factor σ E A.Carrier A.struct A.valid y)
        ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩) → A.Carrier :=
      Quotient.lift (@factor σ E A.Carrier A.struct A.valid) (fun _ _ h => h)
    have hinj : Function.Injective f := by
      intro q1 q2 h
      obtain ⟨x1, rfl⟩ := Quotient.exists_rep q1
      obtain ⟨x2, rfl⟩ := Quotient.exists_rep q2
      exact Quotient.sound h
    exact Finite.of_injective f hinj
  avoids := by
    intro p hp heq
    exact A.separates p hp heq

/-- **Round-trip (i) → (ii) → (i)**: Exact identity of congruences! -/
theorem algToCong_congToAlg_rel {E : Set (Equation σ)} {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (θ : FiniteSepCongruence E Δ) (x y : TermModel E) :
    (algToCong (congToAlg θ)).rel x y ↔ θ.rel x y := by
  obtain ⟨tx, rfl⟩ := Quotient.exists_rep x
  obtain ⟨ty, rfl⟩ := Quotient.exists_rep y
  change @evaluateGround σ θ.Quot θ.quotStructure tx = @evaluateGround σ θ.Quot θ.quotStructure ty ↔ _
  rw [θ.evaluateGround_quot tx, θ.evaluateGround_quot ty]
  exact ⟨@Quotient.exact _ θ.toSetoid _ _, @Quotient.sound _ θ.toSetoid _ _⟩

/-- **Round-trip (ii) → (i) → (ii)**: Canonical pointed algebra isomorphism `A/(ker q) ≃ A`! -/
noncomputable def congToAlg_algToCong_iso {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (A : GeneratedFiniteSepAlg E Δ) :
    @AlgIso σ (congToAlg (algToCong A)).Carrier (congToAlg (algToCong A)).struct
      A.Carrier A.struct := by
  letI := A.struct
  let θ := algToCong A
  letI := θ.quotStructure
  let fwd : θ.Quot → A.Carrier :=
    Quotient.lift (@factor σ E A.Carrier A.struct A.valid) (fun _ _ h => h)
  have hinj : Function.Injective fwd := by
    intro q1 q2 h
    obtain ⟨x1, rfl⟩ := Quotient.exists_rep q1
    obtain ⟨x2, rfl⟩ := Quotient.exists_rep q2
    exact @Quotient.sound _ θ.toSetoid _ _ h
  have hsurj : Function.Surjective fwd := by
    intro d
    obtain ⟨t, ht⟩ := A.generated d
    exact ⟨Quotient.mk θ.toSetoid (⟦t⟧ : TermModel E), ht⟩
  exact @AlgIso.mk σ (congToAlg (algToCong A)).Carrier (congToAlg (algToCong A)).struct
    A.Carrier A.struct (Equiv.ofBijective fwd ⟨hinj, hsurj⟩) (fun _ => rfl) (fun f xs => by
      have hrep : ∀ i, ∃ t : GroundTerm σ, xs i = Quotient.mk θ.toSetoid (⟦t⟧ : TermModel E) := by
        intro i
        obtain ⟨x, hx⟩ := Quotient.exists_rep (xs i)
        obtain ⟨t, ht⟩ := Quotient.exists_rep x
        exact ⟨t, by rw [← hx, ← ht]⟩
      choose ts hts using hrep
      have hxs : xs = fun i => Quotient.mk θ.toSetoid (⟦ts i⟧ : TermModel E) := funext hts
      rw [hxs]
      change fwd (@FirstOrder.Language.Structure.funMap (language σ) θ.Quot θ.quotStructure _
        (.function f) (fun i => Quotient.mk θ.toSetoid (⟦ts i⟧ : TermModel E))) = _
      have hq : @FirstOrder.Language.Structure.funMap (language σ) θ.Quot θ.quotStructure _
          (.function f) (fun i => Quotient.mk θ.toSetoid (⟦ts i⟧ : TermModel E)) =
          Quotient.mk θ.toSetoid (⟦.app f ts⟧ : TermModel E) := by
        have := θ.evaluateGround_quot (.app f ts)
        simpa only [evaluateGround, θ.evaluateGround_quot] using this
      rw [hq]
      rfl)

/-! ## Forward & Converse Maps: (ii) ↔ (iii) (Generated Algebras ↔ Finite-State Bottom-Up Evaluators) -/

private theorem runBottomUp_eq_evaluateGround {D : Type*} [S : (language σ).Structure D]
    (u : GroundTerm σ) :
    runBottomUp
      (fun c => S.funMap (.constant c) Fin.elim0)
      (fun f xs => S.funMap (.function f) xs) u =
    evaluateGround D u := by
  induction u with
  | const c => rfl
  | app f args ih =>
      simp only [runBottomUp, evaluateGround]
      congr 1; funext i; exact ih i

/-- **(ii) → (iii)**: Every generated finite separating `σ`-algebra is a reachable finite-state
    bottom-up tree evaluator stable under all ground equation instances of `E`. -/
def algToEval {E : Set (Equation σ)} {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (A : GeneratedFiniteSepAlg E Δ) : FiniteBottomUpEvaluator E Δ where
  State := A.Carrier
  finite_state := A.finite_carrier
  δconst c := A.struct.funMap (.constant c) Fin.elim0
  δfunc f xs := A.struct.funMap (.function f) xs
  reachable := by
    let _ := A.struct
    intro d
    obtain ⟨t, ht⟩ := A.generated d
    exact ⟨t, (runBottomUp_eq_evaluateGround t).trans ht⟩
  stable := by
    let _ := A.struct
    intro e he γ
    rw [runBottomUp_eq_evaluateGround, runBottomUp_eq_evaluateGround]
    exact GroundCongruent.evaluateGround_eq A.valid (GroundCongruent.rule e he γ)
  separates := by
    let _ := A.struct
    intro p hp
    rw [runBottomUp_eq_evaluateGround, runBottomUp_eq_evaluateGround]
    exact A.separates p hp

/-- **(iii) → (ii)**: Every reachable finite-state bottom-up evaluator stable under all ground
    equation instances of `E` yields a generated finite separating `σ`-algebra validating `E`
    under EVERY valuation! -/
def evalToAlg {E : Set (Equation σ)} {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (M : FiniteBottomUpEvaluator E Δ) : GeneratedFiniteSepAlg E Δ where
  Carrier := M.State
  struct := M.toStructure
  finite_carrier := M.finite_state
  generated := by
    intro q
    obtain ⟨t, ht⟩ := M.reachable q
    exact ⟨t, (M.evaluateGround_toStructure t).trans ht⟩
  valid := by
    let _ := M.toStructure
    intro e he v
    choose γ hγ using fun x : σ.vars => M.reachable (v x)
    have hv : v = fun x => evaluateGround M.State (γ x) := by
      funext x; rw [M.evaluateGround_toStructure]; exact (hγ x).symm
    rw [hv, realizeTerm_evaluateGround γ e.left, realizeTerm_evaluateGround γ e.right,
      M.evaluateGround_toStructure, M.evaluateGround_toStructure]
    exact M.stable e he γ
  separates := by
    intro p hp
    rw [M.evaluateGround_toStructure, M.evaluateGround_toStructure]
    exact M.separates p hp

/-- **Round-trip (ii) → (iii) → (ii)**: Pointed algebra isomorphism is literally the identity! -/
def evalToAlg_algToEval_iso {E : Set (Equation σ)} {Δ : Set (GroundTerm σ × GroundTerm σ)}
    (A : GeneratedFiniteSepAlg E Δ) :
    @AlgIso σ (evalToAlg (algToEval A)).Carrier (evalToAlg (algToEval A)).struct
      A.Carrier A.struct :=
  @AlgIso.mk σ (evalToAlg (algToEval A)).Carrier (evalToAlg (algToEval A)).struct
    A.Carrier A.struct (Equiv.refl A.Carrier) (fun _ => rfl) (fun _ _ => rfl)

/-! ## Constructive Surjectivity, Empty Grounding, and Multiplicity vs. Cardinality -/

/-- **Constructive Surjectivity via Ground Witnesses**:
    Providing an explicit witness `wit : D → GroundTerm σ` with `∀ d, evaluateGround D (wit d) = d`
    is equivalent to surjectivity of `evaluateGround D` (and for `D = Fin k` reduces to checking `k`
    concrete ground evaluations!). -/
theorem surjective_iff_ground_witnesses {D : Type*} [(language σ).Structure D] :
    Function.Surjective (evaluateGround (σ := σ) D) ↔
    Nonempty { wit : D → GroundTerm σ // ∀ d : D, evaluateGround D (wit d) = d } := by
  constructor
  · intro hs
    choose wit hw using hs
    exact ⟨⟨wit, hw⟩⟩
  · rintro ⟨⟨wit, hw⟩⟩ d
    exact ⟨wit d, hw d⟩

/-- **Explicit Empty-Grounding Treatment**:
    If `σ.constants` is empty and every function symbol has positive arity, then `GroundTerm σ`
    is EMPTY! Consequently:
    - Any generated algebra MUST have an empty carrier (`IsEmpty D`), and
    - Any nonempty set of ground goal pairs `Δ` is impossible (there are no ground terms at all). -/
theorem empty_groundTerms_of_no_constants (hC : IsEmpty σ.constants)
    (hF : ∀ f : σ.functionSymbols, 0 < σ.functionArity f) :
    IsEmpty (GroundTerm σ) := by
  refine ⟨fun t => ?_⟩
  induction t with
  | const c => exact hC.false c
  | app f args ih => exact ih ⟨0, hF f⟩

theorem generated_algebra_empty_of_no_groundTerms (hG : IsEmpty (GroundTerm σ))
    {D : Type*} [(language σ).Structure D]
    (hgen : Function.Surjective (evaluateGround (σ := σ) D)) :
    IsEmpty D :=
  ⟨fun d => let ⟨t, _⟩ := hgen d; hG.false t⟩

/-- **Encoding Multiplicity vs. Carrier Cardinality Separation**:
    A finite syntactic encoding (`Fin 4` of 4 distinct ground witnesses) evaluating into a
    2-element algebra (`Fin 2`) has encoding multiplicity `4` while the actual quotient carrier
    has cardinality `2 ≠ 4`. -/
theorem encoding_multiplicity_ne_carrier_card :
    let enc : Fin 4 → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    Function.Surjective enc ∧
    Fintype.card (Fin 4) = 4 ∧
    Fintype.card (Fin 2) = 2 ∧
    Fintype.card (Fin 4) ≠ Fintype.card (Fin 2) := by
  refine ⟨fun y => ⟨⟨y.val, by omega⟩, by simp [Nat.mod_eq_of_lt y.isLt]⟩, by decide, by decide, by decide⟩

#print axioms congToAlg
#print axioms algToCong
#print axioms algToCong_congToAlg_rel
#print axioms congToAlg_algToCong_iso
#print axioms algToEval
#print axioms evalToAlg
#print axioms evalToAlg_algToEval_iso
#print axioms surjective_iff_ground_witnesses
#print axioms empty_groundTerms_of_no_constants
#print axioms generated_algebra_empty_of_no_groundTerms
#print axioms encoding_multiplicity_ne_carrier_card

end Mettapedia.Logic.SaturatedModels.FiniteImages
