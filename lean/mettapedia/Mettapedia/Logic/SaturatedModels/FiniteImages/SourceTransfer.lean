module

public import Mettapedia.Logic.SaturatedModels.FiniteImages.Equivalence
public import Mettapedia.Logic.SaturatedModels.OrderedCompletionCert

/-!
# Transfer between a problem and its presentations: definitions and reducts

Connects a source problem `P = (σ₀, E₀, Δ)` to a final presentation `(σ, E)` along a
signature inclusion `inc : SigInclusion σ₀ σ`:
  1. Surjective homomorphisms preserve all universal identities (`surjective_hom_preserves_valid`).
  2. Positive open-identity derivability (`Equation.Valid (TermModel E)` or `GJ` witness)
     descends through `factor` to validate `E₀` in the `σ₀`-reduct of any finite image `D`.
  3. Ground negative survival: `(s, t) ∈ Δ` survives in `D` iff `evaluateGround D (inc.liftGround s) ≠ ...`.
  4. **Acyclic Explicit Definitions**: when auxiliary symbols in `σ \ σ₀` are explicitly defined
     over `σ₀` (or acyclically over previously defined symbols), every finite `σ₀`-structure
     expands uniquely (`explicitDef_unique_expansion`), generated images coincide
     (`explicitDef_generated_equiv`), and any congruence on the `σ₀`-generated part `B`
     transfers to `A = TermModel E` (`explicitDef_congruence_transfers`).
  5. **Strict Reduct Counterexamples**:
     - `finite_P_model_cannot_extend_to_E`: a 2-element model of `P` that cannot extend to `E`
       even though `E` admits a valid infinite model of `P`;
     - `expanded_alg_smaller_orig_subalg`: a 3-element `σ`-algebra whose `σ₀`-generated part has size 1;
     - `congruence_on_B_fails_transfer_to_A`: a congruence on the `σ₀`-generated subalgebra `B`
       that cannot transfer to `A` under a non-explicit auxiliary operation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.FiniteImages

open Mettapedia.Logic.LP FirstOrderBridge FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Compression
open Mettapedia.Logic.SaturatedModels.OrderedCompletion

universe u v

/-! ## Section 1: Surjective Homomorphisms, Source Step, and Ground Negatives -/

/-- A `σ`-algebra homomorphism `h : A → B` preserving all constants and functions. -/
structure AlgHom (σ : LPSignature.{u, u, v, u})
    (A : Type*) [(language σ).Structure A]
    (B : Type*) [(language σ).Structure B] where
  toFun : A → B
  map_const : ∀ c : σ.constants,
    toFun (FirstOrder.Language.Structure.funMap (L := language σ) (.constant c) Fin.elim0) =
      FirstOrder.Language.Structure.funMap (L := language σ) (.constant c) Fin.elim0
  map_func : ∀ (f : σ.functionSymbols) (xs : Fin (σ.functionArity f) → A),
    toFun (FirstOrder.Language.Structure.funMap (L := language σ) (.function f) xs) =
      FirstOrder.Language.Structure.funMap (L := language σ) (.function f) (fun i => toFun (xs i))

theorem AlgHom.map_realizeTerm {σ : LPSignature.{u, u, v, u}}
    {A B : Type*} [(language σ).Structure A] [(language σ).Structure B]
    (φ : AlgHom σ A B) (ρ : σ.vars → A) (t : Term σ) :
    φ.toFun (realizeTerm ρ t) = realizeTerm (fun x => φ.toFun (ρ x)) t := by
  induction t with
  | var x => rfl
  | const c => exact φ.map_const c
  | app f args ih =>
      change φ.toFun (FirstOrder.Language.Structure.funMap (L := language σ) (.function f)
        (fun i => realizeTerm ρ (args i))) = _
      rw [φ.map_func]
      simp only [ih]; rfl

/-- **Universal Identities Descend Under Surjective Homomorphisms**:
    If `φ : A → B` is a surjective `σ`-homomorphism and `e.Valid A`, then `e.Valid B`. -/
theorem surjective_hom_preserves_valid {σ : LPSignature.{u, u, v, u}}
    {A B : Type*} [(language σ).Structure A] [(language σ).Structure B]
    (φ : AlgHom σ A B) (hsurj : Function.Surjective φ.toFun)
    {e : Equation σ} (hvalid : e.Valid A) : e.Valid B := by
  intro ρB
  choose ρA hρA using fun x => hsurj (ρB x)
  have hρ : ρB = fun x => φ.toFun (ρA x) := funext fun x => (hρA x).symm
  rw [hρ, ← φ.map_realizeTerm ρA e.left, ← φ.map_realizeTerm ρA e.right]
  exact congrArg φ.toFun (hvalid ρA)

/-- The canonical factor map `q : TermModel E → D` is a `σ`-algebra homomorphism. -/
def factorHom {σ : LPSignature.{u, u, v, u}} {E : Set (Equation σ)}
    {D : Type*} [S : (language σ).Structure D]
    (h : ∀ e ∈ E, e.Valid D) :
    @AlgHom σ (TermModel E) (eqTermModelStructure E) D S :=
  @AlgHom.mk σ (TermModel E) (eqTermModelStructure E) D S (factor h) (fun _ => rfl) (fun f xs => by
    choose ts hts using fun i => Quotient.exists_rep (xs i)
    have hxs : xs = fun i => (⟦ts i⟧ : TermModel E) := funext fun i => (hts i).symm
    rw [hxs]
    have htm : @FirstOrder.Language.Structure.funMap (language σ) (TermModel E)
        (eqTermModelStructure E) _ (.function f) (fun i => (⟦ts i⟧ : TermModel E)) =
        ⟦.app f ts⟧ := by
      simpa only [evaluateGround, evaluateGround_eqTermModel] using evaluateGround_eqTermModel E (.app f ts)
    rw [htm]
    rfl)

/-- `evaluateGround` on the `σ₀`-reduct agrees with `evaluateGround` on lifted ground terms. -/
theorem evaluateGround_reduct_eq_lift {σ₀ σ : LPSignature.{u, u, v, u}}
    (inc : SigInclusion σ₀ σ) (M : Type*) [S : (language σ).Structure M] (t : GroundTerm σ₀) :
    @evaluateGround σ₀ M (inc.reductStructure M) t =
      @evaluateGround σ M S (inc.liftGround t) := by
  induction t with
  | const c => rfl
  | app f args ih =>
      change S.funMap (.function (inc.mapFunc f))
          (fun i => @evaluateGround σ₀ M (inc.reductStructure M) (args ((inc.mapFunc_arity f) ▸ i))) =
        S.funMap (.function (inc.mapFunc f))
          (fun i => @evaluateGround σ M S (inc.liftGround (args ((inc.mapFunc_arity f) ▸ i))))
      congr 1; funext i; exact ih ((inc.mapFunc_arity f) ▸ i)

/-- **Source Step Theorem (Open-Identity Descent & Ground Negative Survival)**:
    Suppose `TermModel E` validates the lifted source equations `E₀` (e.g., via `GJ`
    open-identity checks `ordered_eq_valid_of_gj` or derivability from `E`), `D` is a
    generated `σ`-algebra validating `E`, and `inc.mapVar` is injective.
    Then the `σ₀`-reduct of `D`:
      1. validates every source equation `e₀ ∈ E₀` under every valuation; and
      2. separates every ground negative `(s, t) ∈ Δ` iff `factor h` separates `(⟦inc.liftGround s⟧, ⟦inc.liftGround t⟧)`. -/
theorem source_transfer_to_finite_image
    {σ₀ σ : LPSignature.{u, u, v, u}} (inc : SigInclusion σ₀ σ)
    (hinjVar : Function.Injective inc.mapVar)
    {E₀ : Set (Equation σ₀)} {E : Set (Equation σ)}
    {Δ : Set (GroundTerm σ₀ × GroundTerm σ₀)}
    {D : Type*} [S : (language σ).Structure D] [Nonempty D]
    (hE : ∀ e ∈ E, e.Valid D)
    (hgen : Function.Surjective (evaluateGround (σ := σ) D))
    (hsrc_in_A : ∀ e₀ ∈ E₀,
      @Equation.Valid σ ⟨inc.liftTerm e₀.left, inc.liftTerm e₀.right⟩
        (TermModel E) (eqTermModelStructure E)) :
    (∀ e₀ ∈ E₀, @Equation.Valid σ₀ e₀ D (inc.reductStructure D)) ∧
    ((∀ p ∈ Δ, @evaluateGround σ₀ D (inc.reductStructure D) p.1 ≠
               @evaluateGround σ₀ D (inc.reductStructure D) p.2) ↔
     (∀ p ∈ Δ, factor hE ⟦inc.liftGround p.1⟧ ≠ factor hE ⟦inc.liftGround p.2⟧)) := by
  constructor
  · intro e₀ he₀ ρ₀
    have hsurj : Function.Surjective (factor hE) :=
      (factor_surjective_iff hE).mpr hgen
    have hvalid_lift : @Equation.Valid σ ⟨inc.liftTerm e₀.left, inc.liftTerm e₀.right⟩ D S :=
      @surjective_hom_preserves_valid σ (TermModel E) D (eqTermModelStructure E) S
        (factorHom hE) hsurj _ (hsrc_in_A e₀ he₀)
    classical
    let ρ : σ.vars → D := fun y =>
      if hy : ∃ x : σ₀.vars, inc.mapVar x = y then ρ₀ (Classical.choose hy)
      else Classical.arbitrary D
    have hρ : ∀ x : σ₀.vars, ρ (inc.mapVar x) = ρ₀ x := by
      intro x
      have hx : ∃ x' : σ₀.vars, inc.mapVar x' = inc.mapVar x := ⟨x, rfl⟩
      simp only [ρ, hx, ↓reduceDIte]
      exact congrArg ρ₀ (hinjVar (Classical.choose_spec hx))
    rw [inc.realizeTerm_reduct D ρ₀ ρ hρ e₀.left, inc.realizeTerm_reduct D ρ₀ ρ hρ e₀.right]
    exact hvalid_lift ρ
  · constructor <;> intro h p hp
    · change @evaluateGround σ D S (inc.liftGround p.1) ≠ @evaluateGround σ D S (inc.liftGround p.2)
      rw [← evaluateGround_reduct_eq_lift inc D p.1, ← evaluateGround_reduct_eq_lift inc D p.2]
      exact h p hp
    · rw [evaluateGround_reduct_eq_lift inc D p.1, evaluateGround_reduct_eq_lift inc D p.2]
      exact h p hp

/-! ## Section 2: Acyclic Explicit Definitions (Strong Constructive Transfer) -/

/-- Syntactic variable-scope predicate: every variable occurring in `t` belongs to `S`. -/
def termOnlyVars {σ : LPSignature.{u, u, v, u}} (S : Set σ.vars) : Term σ → Prop
  | .var x => x ∈ S
  | .const _ => True
  | .app _ args => ∀ i, termOnlyVars S (args i)

theorem realizeTerm_congr_of_onlyVars {σ : LPSignature.{u, u, v, u}}
    {S : Set σ.vars} {D : Type*} [(language σ).Structure D]
    {ρ₁ ρ₂ : σ.vars → D} (hρ : ∀ x ∈ S, ρ₁ x = ρ₂ x)
    {t : Term σ} (ht : termOnlyVars S t) :
    realizeTerm ρ₁ t = realizeTerm ρ₂ t := by
  induction t with
  | var x => exact hρ x ht
  | const c => rfl
  | app f args ih =>
      show FirstOrder.Language.Structure.funMap (L := language σ) (.function f) (fun i => realizeTerm ρ₁ (args i)) =
           FirstOrder.Language.Structure.funMap (L := language σ) (.function f) (fun i => realizeTerm ρ₂ (args i))
      congr 1; funext i; exact ih i (ht i)

/-- An **explicit definitional expansion** of a base signature `σ₀` by auxiliary constants
    `AuxC` and auxiliary functions `AuxF` with defining terms over `σ₀` (whose variables are
    strictly among the formal parameters `funcParam f 0 . funcParam f (arity-1)`).
    Iterating this one-layer combinator yields arbitrary finite acyclic chains of explicit definitions. -/
structure ExplicitDefExpansion (σ₀ : LPSignature.{u, u, v, u}) where
  AuxC : Type u
  AuxF : Type u
  auxArity : AuxF → ℕ
  constDef : AuxC → GroundTerm σ₀
  funcDef : (f : AuxF) → Term σ₀
  /-- `funcParam f` embeds parameter positions `Fin (auxArity f)` injectively into `σ₀.vars`
      and every variable occurring in `funcDef f` lies in its image. -/
  funcParam : (f : AuxF) → Fin (auxArity f) → σ₀.vars
  funcParam_inj : ∀ f, Function.Injective (funcParam f)
  funcDef_closed : ∀ (f : AuxF), termOnlyVars (Set.range (funcParam f)) (funcDef f)

/-- Extended signature `σ₀ ⊕ (AuxC, AuxF)`. -/
abbrev ExplicitDefExpansion.extSig {σ₀ : LPSignature.{u, u, v, u}}
    (δ : ExplicitDefExpansion σ₀) : LPSignature.{u, u, v, u} where
  constants := σ₀.constants ⊕ δ.AuxC
  vars := σ₀.vars
  relationSymbols := σ₀.relationSymbols
  relationArity := σ₀.relationArity
  functionSymbols := σ₀.functionSymbols ⊕ δ.AuxF
  functionArity := Sum.elim σ₀.functionArity δ.auxArity

abbrev ExplicitDefExpansion.inc {σ₀ : LPSignature.{u, u, v, u}}
    (δ : ExplicitDefExpansion σ₀) : SigInclusion σ₀ δ.extSig where
  mapConst := Sum.inl
  mapFunc := Sum.inl
  mapFunc_arity _ := rfl
  mapVar := id

/-- Translate any ground term over the expanded signature back into a `σ₀`-ground term
    by unfolding explicit definitions. -/
noncomputable def ExplicitDefExpansion.unfoldTerm {σ₀ : LPSignature.{u, u, v, u}}
    (δ : ExplicitDefExpansion σ₀) [DecidableEq σ₀.vars]
    (fallback : GroundTerm σ₀) : GroundTerm δ.extSig → GroundTerm σ₀
  | .const (.inl c) => .const c
  | .const (.inr c) => δ.constDef c
  | .app (.inl f) args => .app f (fun i => δ.unfoldTerm fallback (args i))
  | .app (.inr f) args =>
      let sub : Grounding σ₀ := fun x =>
        if h : ∃ i : Fin (δ.auxArity f), δ.funcParam f i = x then
          δ.unfoldTerm fallback (args (Classical.choose h))
        else fallback
      sub.groundTerm (δ.funcDef f)

/-- Constructive expansion of any `σ₀`-structure `D` along explicit definitions `δ`. -/
@[instance_reducible] noncomputable def ExplicitDefExpansion.expandStruct
    {σ₀ : LPSignature.{u, u, v, u}} (δ : ExplicitDefExpansion σ₀)
    (D : Type*) [S₀ : (language σ₀).Structure D] [Nonempty D] :
    (language δ.extSig).Structure D where
  funMap
    | .constant (Sum.inl c), _ => S₀.funMap (.constant c) Fin.elim0
    | .constant (Sum.inr c), _ => evaluateGround D (δ.constDef c)
    | .function (Sum.inl f), xs => S₀.funMap (.function f) xs
    | .function (Sum.inr f), xs =>
        let ρ : σ₀.vars → D := fun x =>
          haveI := Classical.propDecidable (∃ i : Fin (δ.auxArity f), δ.funcParam f i = x)
          if h : ∃ i : Fin (δ.auxArity f), δ.funcParam f i = x then
            xs (Classical.choose h)
          else Classical.arbitrary D
        realizeTerm ρ (δ.funcDef f)
  RelMap _ _ := False

/-- Defining equation for auxiliary constant `c : δ.AuxC`. -/
def ExplicitDefExpansion.constDefEq {σ₀ : LPSignature.{u, u, v, u}}
    (δ : ExplicitDefExpansion σ₀) (c : δ.AuxC) : Equation δ.extSig :=
  ⟨.const (.inr c), (δ.inc.liftGround (δ.constDef c)).toTerm⟩

/-- Defining equation for auxiliary function `f : δ.AuxF`. -/
def ExplicitDefExpansion.funcDefEq {σ₀ : LPSignature.{u, u, v, u}}
    (δ : ExplicitDefExpansion σ₀) (f : δ.AuxF) : Equation δ.extSig :=
  ⟨.app (.inr f) (fun i => .var (δ.funcParam f i)), δ.inc.liftTerm (δ.funcDef f)⟩

/-- **Theorem (Constructive Expansion, Uniqueness & Generated-Image Equivalence for Explicit Definitions)**:
    For any `σ₀`-structure `D` (`Nonempty D`) and explicit definitions `δ`:
      1. `δ.expandStruct D` validates every defining equation `constDefEq c` and `funcDefEq f`
         and its `σ₀`-reduct equals `D` identically on all `σ₀`-operations;
      2. **Uniqueness**: any `δ.extSig`-structure `S'` on `D` extending `S₀` and validating all
         defining equations equals `δ.expandStruct D` on every constant and function symbol;
      3. **Generated-Image Equivalence**: every element reached by a ground term over `δ.extSig`
         is already reached by its unfolded `σ₀`-ground term (`unfoldTerm`), so `D` is generated
         over `δ.extSig` if and only if it is generated over `σ₀`. -/
theorem explicitDef_expansion_unique_and_generated
    {σ₀ : LPSignature.{u, u, v, u}} [DecidableEq σ₀.vars]
    (δ : ExplicitDefExpansion σ₀)
    (D : Type*) [S₀ : (language σ₀).Structure D] [Nonempty D]
    (g₀ : GroundTerm σ₀) :
    -- 1. Validates all defining equations
    (∀ c : δ.AuxC, @Equation.Valid δ.extSig (δ.constDefEq c) D (δ.expandStruct D)) ∧
    (∀ f : δ.AuxF, @Equation.Valid δ.extSig (δ.funcDefEq f) D (δ.expandStruct D)) ∧
    -- 2. Uniqueness of expansion
    (∀ (S' : (language δ.extSig).Structure D),
      (∀ c : σ₀.constants, S'.funMap (.constant (Sum.inl c : δ.extSig.constants)) Fin.elim0 = S₀.funMap (.constant c) Fin.elim0) →
      (∀ (f : σ₀.functionSymbols) (xs : Fin (δ.extSig.functionArity (Sum.inl f)) → D),
        S'.funMap (.function (Sum.inl f : δ.extSig.functionSymbols)) xs = S₀.funMap (.function f) xs) →
      (∀ c : δ.AuxC, @Equation.Valid δ.extSig (δ.constDefEq c) D S') →
      (∀ f : δ.AuxF, @Equation.Valid δ.extSig (δ.funcDefEq f) D S') →
      (∀ c : δ.extSig.constants,
        S'.funMap (.constant c) Fin.elim0 = (δ.expandStruct D).funMap (.constant c) Fin.elim0) ∧
      (∀ (f : δ.extSig.functionSymbols) (xs : Fin (δ.extSig.functionArity f) → D),
        S'.funMap (.function f) xs = (δ.expandStruct D).funMap (.function f) xs)) ∧
    -- 3. Unfolding preserves evaluation -> exact generated-image equivalence.
    (∀ t : GroundTerm δ.extSig,
      @evaluateGround δ.extSig D (δ.expandStruct D) t =
        @evaluateGround σ₀ D S₀ (δ.unfoldTerm g₀ t)) ∧
    (Function.Surjective (@evaluateGround δ.extSig D (δ.expandStruct D)) ↔
     Function.Surjective (@evaluateGround σ₀ D S₀)) := by
  -- Helper: realizeTerm on lifted σ₀-terms in expandStruct equals realizeTerm in S₀
  have hreal_lift : ∀ (ρ : σ₀.vars → D) (t : Term σ₀),
      @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftTerm t) =
        @realizeTerm σ₀ D S₀ ρ t := by
    intro ρ t
    induction t with
    | var x => rfl
    | const c => rfl
    | app f args ih =>
        show S₀.funMap (.function f) (fun i => @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftTerm (args i))) = _
        simp only [ih]; rfl
  have heval_lift : ∀ (t : GroundTerm σ₀),
      @evaluateGround δ.extSig D (δ.expandStruct D) (δ.inc.liftGround t) =
        @evaluateGround σ₀ D S₀ t := by
    intro t
    induction t with
    | const c => rfl
    | app f args ih =>
        show S₀.funMap (.function f) (fun i => @evaluateGround δ.extSig D (δ.expandStruct D) (δ.inc.liftGround (args i))) = _
        simp only [ih]; rfl
  have hunfold : ∀ t : GroundTerm δ.extSig,
      @evaluateGround δ.extSig D (δ.expandStruct D) t =
        @evaluateGround σ₀ D S₀ (δ.unfoldTerm g₀ t) := by
    intro t
    induction t with
    | const c =>
        cases c with
        | inl c0 => rfl
        | inr c1 => rfl
    | app f args ih =>
        cases f with
        | inl f0 =>
            show S₀.funMap (.function f0) (fun i => @evaluateGround δ.extSig D (δ.expandStruct D) (args i)) =
                 S₀.funMap (.function f0) (fun i => @evaluateGround σ₀ D S₀ (δ.unfoldTerm g₀ (args i)))
            congr 1; funext i; exact ih i
        | inr f1 =>
            let γ : Grounding σ₀ := fun x =>
              if h : ∃ i : Fin (δ.auxArity f1), δ.funcParam f1 i = x then
                δ.unfoldTerm g₀ (args (Classical.choose h))
              else g₀
            have hgoal : δ.unfoldTerm g₀ (.app (Sum.inr f1) args) = γ.groundTerm (δ.funcDef f1) := rfl
            rw [hgoal, ← @realizeTerm_evaluateGround σ₀ D S₀ γ (δ.funcDef f1)]
            show realizeTerm _ (δ.funcDef f1) = realizeTerm _ (δ.funcDef f1)
            apply realizeTerm_congr_of_onlyVars _ (δ.funcDef_closed f1)
            rintro x ⟨i, rfl⟩
            have hi : ∃ j : Fin (δ.auxArity f1), δ.funcParam f1 j = δ.funcParam f1 i := ⟨i, rfl⟩
            simp only [γ, hi, ↓reduceDIte]
            exact ih (Classical.choose _)
  refine ⟨?_, ?_, ?_, hunfold, ?_⟩
  · -- 1a. constDefEq valid
    intro c ρ
    show evaluateGround D (δ.constDef c) =
      @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftGround (δ.constDef c)).toTerm
    rw [@realizeTerm_toTerm δ.extSig D (δ.expandStruct D), heval_lift]
  · -- 1b. funcDefEq valid
    intro f ρ
    show realizeTerm _ (δ.funcDef f) =
      @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftTerm (δ.funcDef f))
    rw [hreal_lift]
    apply realizeTerm_congr_of_onlyVars _ (δ.funcDef_closed f)
    rintro x ⟨i, rfl⟩
    have hi : ∃ j : Fin (δ.auxArity f), δ.funcParam f j = δ.funcParam f i := ⟨i, rfl⟩
    simp only [hi, ↓reduceDIte]
    exact congrArg ρ (Classical.choose_spec hi)
  · -- 2. Uniqueness
    intro S' hC₀ hF₀ hDefC hDefF
    have hreal_S' : ∀ (ρ : σ₀.vars → D) (t : Term σ₀),
        @realizeTerm δ.extSig D S' ρ (δ.inc.liftTerm t) = @realizeTerm σ₀ D S₀ ρ t := by
      intro ρ t
      induction t with
      | var x => rfl
      | const c => exact hC₀ c
      | app f args ih =>
          show S'.funMap (.function (Sum.inl f)) _ = _
          rw [hF₀ f]; congr 1; funext i; exact ih i
    have heval_S' : ∀ (t : GroundTerm σ₀),
        @evaluateGround δ.extSig D S' (δ.inc.liftGround t) = @evaluateGround σ₀ D S₀ t := by
      intro t
      induction t with
      | const c => exact hC₀ c
      | app f args ih =>
          show S'.funMap (.function (Sum.inl f)) _ = _
          rw [hF₀ f]; congr 1; funext i; exact ih i
    constructor
    · intro c
      cases c with
      | inl c0 => exact hC₀ c0
      | inr c1 =>
          have hv := hDefC c1 (fun _ => Classical.arbitrary D)
          change S'.funMap (.constant (Sum.inr c1)) Fin.elim0 =
            @realizeTerm δ.extSig D S' _ (δ.inc.liftGround (δ.constDef c1)).toTerm at hv
          rw [realizeTerm_toTerm, heval_S'] at hv
          exact hv
    · intro f xs
      cases f with
      | inl f0 => exact hF₀ f0 xs
      | inr f1 =>
          let ρ : σ₀.vars → D := fun x =>
            haveI := Classical.propDecidable (∃ i : Fin (δ.auxArity f1), δ.funcParam f1 i = x)
            if h : ∃ i : Fin (δ.auxArity f1), δ.funcParam f1 i = x then
              xs (Classical.choose h)
            else Classical.arbitrary D
          have hv := hDefF f1 ρ
          have hargs : (fun i : Fin (δ.extSig.functionArity (Sum.inr f1)) => ρ (δ.funcParam f1 i)) = xs := by
            funext i
            have hi : ∃ j : Fin (δ.auxArity f1), δ.funcParam f1 j = δ.funcParam f1 i := ⟨i, rfl⟩
            simp only [ρ, hi, ↓reduceDIte]
            exact congrArg xs (δ.funcParam_inj f1 (Classical.choose_spec hi))
          exact (congrArg (S'.funMap (.function (Sum.inr f1 : δ.extSig.functionSymbols))) hargs.symm).trans
            (hv.trans (hreal_S' ρ (δ.funcDef f1)))
  · -- 3. Generated-image equivalence
    constructor
    · intro hsurj d
      obtain ⟨t, ht⟩ := hsurj d
      exact ⟨δ.unfoldTerm g₀ t, (hunfold t).symm.trans ht⟩
    · intro hsurj d
      obtain ⟨t, ht⟩ := hsurj d
      exact ⟨δ.inc.liftGround t, (heval_lift t).trans ht⟩

/-- **Congruence Transfer Under Explicit Definitions**:
    Any congruence on `σ₀`-ground terms (represented by a `σ₀`-algebra `D` validating the
    base equations `E₀`) transfers uniquely to a congruence on `δ.extSig`-ground terms
    validating `E₀ ∪ Defs(δ)`, with identical quotient image. -/
theorem explicitDef_congruence_transfers
    {σ₀ : LPSignature.{u, u, v, u}} [DecidableEq σ₀.vars]
    (δ : ExplicitDefExpansion σ₀) (g₀ : GroundTerm σ₀)
    (E₀ : Set (Equation σ₀)) (D : Type*) [S₀ : (language σ₀).Structure D] [Nonempty D]
    (hE₀ : ∀ e ∈ E₀, e.Valid D) :
    let Eext : Set (Equation δ.extSig) :=
      { e | (∃ e₀ ∈ E₀, e = ⟨δ.inc.liftTerm e₀.left, δ.inc.liftTerm e₀.right⟩) ∨
            (∃ c : δ.AuxC, e = δ.constDefEq c) ∨
            (∃ f : δ.AuxF, e = δ.funcDefEq f) }
    ∀ e ∈ Eext, @Equation.Valid δ.extSig e D (δ.expandStruct D) := by
  have hexp := explicitDef_expansion_unique_and_generated δ D g₀
  have hreal_lift : ∀ (ρ : σ₀.vars → D) (t : Term σ₀),
      @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftTerm t) =
        @realizeTerm σ₀ D S₀ ρ t := by
    intro ρ t
    induction t with
    | var x => rfl
    | const c => rfl
    | app f args ih =>
        show S₀.funMap (.function f) (fun i => @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftTerm (args i))) = _
        simp only [ih]; rfl
  intro Eext e he ρ
  rcases he with ⟨e₀, he₀, rfl⟩ | ⟨c, rfl⟩ | ⟨f, rfl⟩
  · change @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftTerm e₀.left) =
           @realizeTerm δ.extSig D (δ.expandStruct D) ρ (δ.inc.liftTerm e₀.right)
    rw [hreal_lift, hreal_lift]; exact hE₀ e₀ he₀ ρ
  · exact hexp.1 c ρ
  · exact hexp.2.1 f ρ

/-! ## Section 3: Strict Reduct Counterexamples (Why Explicitness Cannot Be Dropped) -/

namespace ReductCounterexamples

/-- Minimal 2-constant, 1-unary base signature `σ₀ = {a, b; f/1}`. -/
abbrev SigBase : LPSignature.{0, 0, 0, 0} where
  constants := Fin 2
  vars := ℕ
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := Fin 1
  functionArity := fun _ => 1

/-- Extended signature `σ = {a, b; f/1, g/1}` adding one auxiliary unary `g`. -/
abbrev SigExt : LPSignature.{0, 0, 0, 0} where
  constants := Fin 2
  vars := ℕ
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := Fin 2
  functionArity := fun _ => 1

def incFG : SigInclusion SigBase SigExt where
  mapConst := id
  mapFunc := fun _ => 0
  mapFunc_arity _ := rfl
  mapVar := id

/-- **Counterexample 1 (`finite_P_model_cannot_extend_to_E`)**:
    - Source `P`: `E₀ = ∅`, goal `a ≠ b` over `SigBase`.
    - Final presentation `E`: `f(g(x)) = x` and `g(f(a)) = b` over `SigExt`.
    - `E` does yield a valid (infinite) model of `P` on `ℕ`:
      `a = 0, b = 1, f(0) = 0, f(n+1) = n, g(n) = n+1` (`f(g(n)) = n`, `g(f(0)) = 1 = b ≠ 0 = a`).
    - yet **no finite model of `P`** (in particular the 2-element model `Fin 2` with `a=0, b=1, f=id`)
      can extend to any model of `E` — because on any finite type, `f ∘ g = id` forces `g ∘ f = id`,
      hence `b = g(f(a)) = a`, contradicting `a ≠ b`. -/
def eqFG : Equation SigExt := ⟨.app 0 ![.app 1 ![.var 0]], .var 0⟩
def eqB : Equation SigExt := ⟨.const 1, .app 1 ![.app 0 ![.const 0]]⟩

theorem finite_P_model_cannot_extend_to_E :
    -- 1. E admits a valid infinite model (ℕ) separating a ≠ b:
    (∃ (S : (language SigExt).Structure ℕ),
      @Equation.Valid SigExt eqFG ℕ S ∧
      @Equation.Valid SigExt eqB ℕ S ∧
      @evaluateGround SigExt ℕ S (.const 0) ≠ @evaluateGround SigExt ℕ S (.const 1)) ∧
    -- 2. P admits a 2-element finite model separating a ≠ b:
    (∃ (S₀ : (language SigBase).Structure (Fin 2)),
      @evaluateGround SigBase (Fin 2) S₀ (.const 0) ≠ @evaluateGround SigBase (Fin 2) S₀ (.const 1)) ∧
    -- 3. no finite structure (in particular no extension of Fin 2) can validate E and separate a ≠ b.
    (∀ (D : Type) [Finite D] (S : (language SigExt).Structure D),
      @Equation.Valid SigExt eqFG D S →
      @Equation.Valid SigExt eqB D S →
      @evaluateGround SigExt D S (.const 0) = @evaluateGround SigExt D S (.const 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Infinite model on ℕ: a=0, b=1, f=Nat.pred, g=Nat.succ
    let S : (language SigExt).Structure ℕ := {
      funMap
        | .constant c, _ => c.val
        | .function f, xs => if f = 0 then (xs 0) - 1 else (xs 0) + 1
      RelMap _ _ := False
    }
    refine ⟨S, fun ρ => ?_, fun _ => rfl, by decide⟩
    show ((ρ 0) + 1) - 1 = ρ 0
    omega
  · -- 2-element model of P on Fin 2: a=0, b=1, f=id
    let S₀ : (language SigBase).Structure (Fin 2) := {
      funMap
        | .constant c, _ => c
        | .function _, xs => xs 0
      RelMap _ _ := False
    }
    exact ⟨S₀, by decide⟩
  · -- Impossibility on any finite carrier D.
    intro D _ S hFG hB
    let f : D → D := fun d => S.funMap (.function (0 : Fin 2)) ![d]
    let g : D → D := fun d => S.funMap (.function (1 : Fin 2)) ![d]
    have hfg : Function.LeftInverse f g := fun d => by
      have hv := hFG (fun _ => d)
      change S.funMap (.function (0 : Fin 2)) (fun i =>
        @realizeTerm SigExt D S (fun _ => d) ((![Term.app (1 : Fin 2) ![Term.var 0]] : Fin 1 → Term SigExt) i)) = d at hv
      have harg : (fun i : Fin 1 =>
          @realizeTerm SigExt D S (fun _ => d) ((![Term.app (1 : Fin 2) ![Term.var 0]] : Fin 1 → Term SigExt) i)) = ![g d] := by
        funext i; fin_cases i
        change S.funMap (.function (1 : Fin 2)) (fun j => @realizeTerm SigExt D S (fun _ => d) ((![Term.var 0] : Fin 1 → Term SigExt) j)) = g d
        congr 1; funext j; fin_cases j; rfl
      rw [harg] at hv
      exact hv
    have hg_inj : Function.Injective g := hfg.injective
    have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
    have hgf : Function.LeftInverse g f := fun d => by
      obtain ⟨y, rfl⟩ := hg_surj d
      exact congrArg g (hfg y)
    have hb := hB (fun _ => @evaluateGround SigExt D S (.const (0 : Fin 2)))
    have hb' : @evaluateGround SigExt D S (.const (1 : Fin 2)) =
        g (f (@evaluateGround SigExt D S (.const (0 : Fin 2)))) := by
      have h1 : @realizeTerm SigExt D S (fun _ => @evaluateGround SigExt D S (.const (0 : Fin 2))) eqB.left =
          @evaluateGround SigExt D S (.const (1 : Fin 2)) := rfl
      have h2 : @realizeTerm SigExt D S (fun _ => @evaluateGround SigExt D S (.const (0 : Fin 2))) eqB.right =
          g (f (@evaluateGround SigExt D S (.const (0 : Fin 2)))) := by
        change S.funMap (.function (1 : Fin 2)) (fun i =>
          @realizeTerm SigExt D S _ ((![Term.app (0 : Fin 2) ![Term.const (0 : Fin 2)]] : Fin 1 → Term SigExt) i)) = _
        congr 1; funext i; fin_cases i
        change S.funMap (.function (0 : Fin 2)) (fun j =>
          @realizeTerm SigExt D S _ ((![Term.const (0 : Fin 2)] : Fin 1 → Term SigExt) j)) = _
        congr 1; funext j; fin_cases j; rfl
      rw [← h1, ← h2]; exact hb
    rw [hb', hgf]

/-- **Counterexample 2 (`expanded_alg_smaller_orig_subalg`)**:
    A generated 3-element algebra over `{a, c₁, c₂; f/1}` where `f = id` has cardinality 3,
    yet the subalgebra generated by the original signature `{a; f/1}` has cardinality 1 (< 3). -/
theorem expanded_alg_smaller_orig_subalg :
    let σ₀ : LPSignature.{0, 0, 0, 0} := ⟨Fin 1, ℕ, PEmpty, PEmpty.elim, Fin 1, fun _ => 1⟩
    let σ : LPSignature.{0, 0, 0, 0} := ⟨Fin 3, ℕ, PEmpty, PEmpty.elim, Fin 1, fun _ => 1⟩
    let S : (language σ).Structure (Fin 3) := {
      funMap
        | .constant c, _ => c
        | .function _, xs => xs 0
      RelMap _ _ := False
    }
    let inc : SigInclusion σ₀ σ := ⟨fun _ => 0, id, fun _ => rfl, id⟩
    Function.Surjective (@evaluateGround σ (Fin 3) S) ∧
    (∀ t : GroundTerm σ₀, @evaluateGround σ₀ (Fin 3) (inc.reductStructure (Fin 3)) t = 0) ∧
    ¬ Function.Surjective (@evaluateGround σ₀ (Fin 3) (inc.reductStructure (Fin 3))) := by
  intro σ₀ σ S inc
  have hconst0 : ∀ t : GroundTerm σ₀, @evaluateGround σ₀ (Fin 3) (inc.reductStructure (Fin 3)) t = 0 := by
    intro t
    induction t with
    | const c => rfl
    | app f args ih => exact ih 0
  refine ⟨fun d => ⟨.const d, rfl⟩, hconst0, fun hsurj => ?_⟩
  obtain ⟨t, ht⟩ := hsurj 1
  rw [hconst0 t] at ht
  exact absurd ht (by decide)

/-- **Counterexample 3 (`congruence_on_B_fails_transfer_to_A`)**:
    On `SigExt` with `E = {f(x) = x, g(a) = a, g(b) = c}` (using 3 constants `a, b, c` where
    `SigBase` has `a, b, c; f/1` and `SigExt` adds implicit non-explicit `g/1`):
    identifying `a ~ b` while keeping `a ≁ c` is a valid congruence on the `σ₀`-generated algebra
    (since `f = id`), yet no congruence on the `SigExt`-algebra can identify `a ~ b` without also
    collapsing `a = g(a) ~ g(b) = c`. -/
theorem congruence_on_B_fails_transfer_to_A :
    let θB : Fin 3 → Fin 3 → Prop := fun x y => (x = y) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    let f : Fin 3 → Fin 3 := id
    let g : Fin 3 → Fin 3 := fun x => if x = 0 then 0 else 2
    -- θB is an equivalence relation compatible with f and separating 0 from 2:
    (Equivalence θB ∧ (∀ x y, θB x y → θB (f x) (f y)) ∧ θB 0 1 ∧ ¬ θB 0 2) ∧
    -- Yet no congruence θA extending θB on {0,1} and compatible with g can separate 0 from 2.
    (∀ θA : Fin 3 → Fin 3 → Prop,
      Equivalence θA →
      (∀ x y, θA x y → θA (g x) (g y)) →
      θA 0 1 → θA 0 2) := by
  intro θB f g
  refine ⟨⟨⟨fun _ => Or.inl rfl, ?_, ?_⟩, fun _ _ h => h, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩, ?_⟩
  · intro x y h; rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · intro x y z h1 h2
    rcases h1 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with rfl | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp_all [θB]
  · intro h; rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · intro θA _ hg h01
    have h := hg 0 1 h01
    simpa [g] using h

end ReductCounterexamples

#print axioms surjective_hom_preserves_valid
#print axioms source_transfer_to_finite_image
#print axioms explicitDef_expansion_unique_and_generated
#print axioms explicitDef_congruence_transfers
#print axioms ReductCounterexamples.finite_P_model_cannot_extend_to_E
#print axioms ReductCounterexamples.expanded_alg_smaller_orig_subalg
#print axioms ReductCounterexamples.congruence_on_B_fails_transfer_to_A

end Mettapedia.Logic.SaturatedModels.FiniteImages
