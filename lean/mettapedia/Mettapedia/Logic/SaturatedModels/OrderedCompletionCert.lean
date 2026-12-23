module

public import Mettapedia.Logic.SaturatedModels.TermOrders
public import Mettapedia.Logic.LP.TotalUnification

/-!
# History-Free Certified Ordered Completion, Ground Joinability, and Model Recovery

Connects `OrderedTRSModel.orderedConfluent_of_overlaps` directly to **finite, replayable
extended critical-pair and ground-joinability (`GJ`) certificates** over BOTH KBO and LPO,
with ZERO undischarged universal overlap hypotheses and ZERO hardcoded algebraic schemas:

1. **Ground Joinability (`GJ`)**: inductive proof calculus with contextual ordered steps,
   symbolic congruence (`EqClosure`), unsatisfiable cycle infeasibility, covering 3-way
   trichotomy splits (`split`), variable elimination (`varElim`), and sound order closures
   (`KBOClosure` and `LPOClosure`). Soundness proved in `GJ.sound`.
2. **Complete Finite Extended Critical-Pair Coverage (`extendedCriticalPairs`,
   `orderedConfluent_of_extendedCPs_gj`)**: enumerates all non-variable overlaps across both
   orientations of every equation (including root self-overlaps for extra-variable rules such
   as `m(X0, X0) = m(X1, X1)`), unifies via `Mettapedia.Logic.LP.unifyTotal`, and proves via
   `unifyTotal_complete` + `unifyTotal_mgu` that `GJ` joinability of the finite critical-pair
   list implies full `Confluent (GroundOrderedStep E O)`.
3. **History-Free Model Recovery with Signature Reduct (`SigInclusion`,
   `historyFree_ordered_model_reduct`)**: proves that if `(E, O)` over an extended signature
   `σ' ⊇ σ` (e.g., with Vampire Skolem/FDI symbols) is certified ground-complete, every open
   original equation of `P` is `GJ`-joinable, and every ground disequality of `P` has
   distinct normal forms, then the `σ`-reduct of `TermModel E` satisfies every clause of `P`!
4. **Kernel-Replayed Concrete Certifications**:
   - `gap_open_subsumption_KBO_gj` & `_valid`: open AC subsumption `m(X, m(Y, Z)) = m(Z, m(Y, X))`
     via `KBOClosure` (the exact obligation CeTA 3.10 rejects!)
   - `fig1_rule16_lpo_oriented`: duplicating LPO rule `m(X, X) → f0(f0(X, X), X)` from Fig. 1
     `118_274` (strictly beyond KBO!)
   - `extraVar_self_overlap_gj`: root self-overlap of `m(X0, X0) = m(X1, X1)` (the exact
     unoriented pattern in all 42 live Vampire STAMP saturations!)
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.OrderedCompletion

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.LP.ClauseModels
open Mettapedia.Logic.Relation
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.Ordered
open Mettapedia.Logic.SaturatedModels.TermOrders
open _root_.Relation (ReflTransGen)

universe u v

variable {σ : LPSignature.{u, u, v, u}}

/-! ## Section 1: Grounding composition & substitution lifting -/

/-- Compose a grounding `γ : Grounding σ` with a term substitution `θ : Subst σ`. -/
def compSubst (γ : Grounding σ) (θ : Subst σ) : Grounding σ :=
  fun x => γ.groundTerm (θ x)

theorem groundTerm_applyTerm (γ : Grounding σ) (θ : Subst σ) (t : Term σ) :
    γ.groundTerm (θ.applyTerm t) = (compSubst γ θ).groundTerm t := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f ts ih =>
      simp only [Subst.applyTerm, Grounding.groundTerm]
      exact congrArg (GroundTerm.app f) (funext ih)

/-- Lift a grounding `γ : Grounding σ` to a ground term substitution `Subst σ`. -/
def groundingToSubst (γ : Grounding σ) : Subst σ :=
  fun x => (γ x).toTerm

theorem groundTerm_toTerm (γ : Grounding σ) (g : GroundTerm σ) :
    γ.groundTerm g.toTerm = g := by
  induction g with
  | const c => rfl
  | app f args ih =>
      simp only [GroundTerm.toTerm, Grounding.groundTerm]
      exact congrArg (GroundTerm.app f) (funext ih)

theorem groundingToSubst_applyTerm (γ : Grounding σ) (t : Term σ) :
    (groundingToSubst γ).applyTerm t = (γ.groundTerm t).toTerm := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app f ts ih =>
      simp only [Subst.applyTerm, Grounding.groundTerm, GroundTerm.toTerm]
      exact congrArg (Term.app f) (funext ih)

/-- Apply a substitution `θ` inside a term context `tc`. -/
def ctxApplySubst (θ : Subst σ) :
    FirstOrderRewriting.Context σ → FirstOrderRewriting.Context σ
  | .hole => .hole
  | .app f args pos inner =>
      .app f (fun i => θ.applyTerm (args i)) pos (ctxApplySubst θ inner)

theorem ctxApplySubst_fill (θ : Subst σ) (tc : FirstOrderRewriting.Context σ) (t : Term σ) :
    (ctxApplySubst θ tc).fill (θ.applyTerm t) = θ.applyTerm (tc.fill t) := by
  induction tc with
  | hole => rfl
  | app f args pos inner ih =>
      simp only [ctxApplySubst, FirstOrderRewriting.Context.fill, Subst.applyTerm]
      congr 1
      funext i
      by_cases hi : i = pos
      · subst hi; simp [ih]
      · simp [Function.update_of_ne hi]

/-! ## Section 2: Abstract sound order closure & inductive Ground Joinability (`GJ`) -/

/-- Soundness specification for an order-closure judgment `cls eqC gtC s t`. -/
def ClosureSound (O : ReductionOrder σ)
    (cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop) : Prop :=
  ∀ eqC gtC (γ : Grounding σ) s t,
    SatisfiesConstraints O eqC gtC γ → cls eqC gtC s t →
    O.groundOrder.lt (γ.groundTerm t) (γ.groundTerm s)

theorem kboClosureSound [DecidableEq σ.vars] (spec : KBOSpec σ) :
    ClosureSound spec.toReductionOrder (KBOClosure spec) :=
  fun _ _ _ _ _ hγ h => KBOClosure.sound hγ h

theorem lpoClosureSound (spec : LPOSpec σ) :
    ClosureSound spec.toReductionOrder (LPOClosure spec) :=
  fun _ _ _ _ _ hγ h => LPOClosure.sound hγ h

/-- Inductive Ground-Joinability (`GJ`) proof tree under equation set `E`, order `O`,
    and sound order closure `cls`. -/
inductive GJ [DecidableEq σ.vars]
    (E : Set (Equation σ)) (O : ReductionOrder σ)
    (cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop) :
    List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop where
  | refl (eqC gtC : List (Term σ × Term σ)) (t : Term σ) :
      GJ E O cls eqC gtC t t
  | eqC {eqC gtC : List (Term σ × Term σ)} {s t : Term σ} :
      EqClosure eqC s t → GJ E O cls eqC gtC s t
  | infeasible {eqC gtC : List (Term σ × Term σ)} (u : Term σ) {s t : Term σ} :
      cls eqC gtC u u → GJ E O cls eqC gtC s t
  | stepL {eqC gtC : List (Term σ × Term σ)}
      (eq : Equation σ) (heq : eq ∈ symEqs E) (θ : Subst σ)
      (tc : FirstOrderRewriting.Context σ) {t : Term σ} :
      cls eqC gtC (θ.applyTerm eq.left) (θ.applyTerm eq.right) →
      GJ E O cls eqC gtC (tc.fill (θ.applyTerm eq.right)) t →
      GJ E O cls eqC gtC (tc.fill (θ.applyTerm eq.left)) t
  | stepR {eqC gtC : List (Term σ × Term σ)}
      (eq : Equation σ) (heq : eq ∈ symEqs E) (θ : Subst σ)
      (tc : FirstOrderRewriting.Context σ) {s : Term σ} :
      cls eqC gtC (θ.applyTerm eq.left) (θ.applyTerm eq.right) →
      GJ E O cls eqC gtC s (tc.fill (θ.applyTerm eq.right)) →
      GJ E O cls eqC gtC s (tc.fill (θ.applyTerm eq.left))
  | symm {eqC gtC : List (Term σ × Term σ)} {s t : Term σ} :
      GJ E O cls eqC gtC t s → GJ E O cls eqC gtC s t
  | cong {eqC gtC : List (Term σ × Term σ)} (f : σ.functionSymbols)
      (ss ts : Fin (σ.functionArity f) → Term σ) :
      (∀ i, GJ E O cls eqC gtC (ss i) (ts i)) →
      GJ E O cls eqC gtC (.app f ss) (.app f ts)
  | split {eqC gtC : List (Term σ × Term σ)} (u v : Term σ) {s t : Term σ} :
      GJ E O cls eqC ((u, v) :: gtC) s t →
      GJ E O cls ((u, v) :: eqC) gtC s t →
      GJ E O cls eqC ((v, u) :: gtC) s t →
      GJ E O cls eqC gtC s t
  | varElim {eqC gtC : List (Term σ × Term σ)} (x : σ.vars) (v : Term σ) {s t : Term σ} :
      EqClosure eqC (.var x) v →
      GJ E O cls
        ((Subst.single x v).applyEqs eqC)
        ((Subst.single x v).applyEqs gtC)
        ((Subst.single x v).applyTerm s)
        ((Subst.single x v).applyTerm t) →
      GJ E O cls eqC gtC s t

/-- **Soundness of `GJ`**: every `GJ` derivation proves `GroundOrderedJoin` for ALL
    groundings `γ` satisfying the accumulated constraints `(eqC, gtC)`! -/
theorem GJ.sound [DecidableEq σ.vars] {E : Set (Equation σ)} {O : ReductionOrder σ}
    {cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop}
    (hcls : ClosureSound O cls) {eqC gtC : List (Term σ × Term σ)} {s t : Term σ}
    (hgj : GJ E O cls eqC gtC s t) {γ : Grounding σ}
    (hγ : SatisfiesConstraints O eqC gtC γ) :
    GroundOrderedJoin E O.groundOrder (γ.groundTerm s) (γ.groundTerm t) := by
  induction hgj with
  | refl _ _ _ => exact ⟨_, .refl, .refl⟩
  | eqC heq =>
      rw [EqClosure.sound hγ heq]
      exact ⟨_, .refl, .refl⟩
  | infeasible u hcyc =>
      exact False.elim (O.groundOrder.irrefl _ (hcls _ _ γ u u hγ hcyc))
  | stepL eq heq θ tc hord _ ih =>
      obtain ⟨w, hw1, hw2⟩ := ih hγ
      have hlt : O.groundOrder.lt
          ((compSubst γ θ).groundTerm eq.right) ((compSubst γ θ).groundTerm eq.left) := by
        rw [← groundTerm_applyTerm, ← groundTerm_applyTerm]
        exact hcls _ _ γ _ _ hγ hord
      have hstep : GroundOrderedStep E O.groundOrder
          (γ.groundTerm (tc.fill (θ.applyTerm eq.left)))
          (γ.groundTerm (tc.fill (θ.applyTerm eq.right))) := by
        rw [← groundContext_fill, ← groundContext_fill,
            groundTerm_applyTerm, groundTerm_applyTerm]
        exact (GroundOrderedStep.root heq (compSubst γ θ) hlt).ctx (groundContext γ tc)
      exact ⟨w, ReflTransGen.head hstep hw1, hw2⟩
  | stepR eq heq θ tc hord _ ih =>
      obtain ⟨w, hw1, hw2⟩ := ih hγ
      have hlt : O.groundOrder.lt
          ((compSubst γ θ).groundTerm eq.right) ((compSubst γ θ).groundTerm eq.left) := by
        rw [← groundTerm_applyTerm, ← groundTerm_applyTerm]
        exact hcls _ _ γ _ _ hγ hord
      have hstep : GroundOrderedStep E O.groundOrder
          (γ.groundTerm (tc.fill (θ.applyTerm eq.left)))
          (γ.groundTerm (tc.fill (θ.applyTerm eq.right))) := by
        rw [← groundContext_fill, ← groundContext_fill,
            groundTerm_applyTerm, groundTerm_applyTerm]
        exact (GroundOrderedStep.root heq (compSubst γ θ) hlt).ctx (groundContext γ tc)
      exact ⟨w, hw1, ReflTransGen.head hstep hw2⟩
  | symm _ ih => exact (ih hγ).symm
  | cong f ss ts _ ih =>
      have hjoin : ∀ i, ∃ w, GroundOrderedSteps E O.groundOrder (γ.groundTerm (ss i)) w ∧
          GroundOrderedSteps E O.groundOrder (γ.groundTerm (ts i)) w := fun i => ih i hγ
      choose w hw1 hw2 using hjoin
      exact ⟨.app f w, GroundOrderedSteps.app f hw1, GroundOrderedSteps.app f hw2⟩
  | split u v _ _ _ ihGt ihEq ihLt =>
      rcases O.groundOrder.trich (γ.groundTerm u) (γ.groundTerm v) with heq | hlt | hgt
      · refine ihEq ⟨fun p hp => ?_, hγ.2⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact heq
        · exact hγ.1 p hp'
      · refine ihLt ⟨hγ.1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hlt
        · exact hγ.2 p hp'
      · refine ihGt ⟨hγ.1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hgt
        · exact hγ.2 p hp'
  | @varElim eqC' gtC' x v _ _ hx _ ih =>
      have hxv : γ x = γ.groundTerm v := EqClosure.sound hγ hx
      have habsorb : ∀ w : Term σ, γ.groundTerm ((Subst.single x v).applyTerm w) = γ.groundTerm w := by
        intro w
        rw [groundTerm_applyTerm]
        have hcomp : compSubst γ (Subst.single x v) = γ := by
          funext y
          simp only [compSubst, Subst.single]
          split_ifs with hy
          · subst hy; exact hxv.symm
          · rfl
        rw [hcomp]
      have hγ' : SatisfiesConstraints O
          ((Subst.single x v).applyEqs eqC') ((Subst.single x v).applyEqs gtC') γ := by
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · simp only [Subst.applyEqs, List.mem_map] at hp
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
          simp only [habsorb]
          exact hγ.1 (a, b) hab
        · simp only [Subst.applyEqs, List.mem_map] at hp
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := hp
          simp only [habsorb]
          exact hγ.2 (a, b) hab
      have hres := ih hγ'
      simpa only [habsorb] using hres

/-! ## Section 3: Complete Finite Extended Critical-Pair Enumeration & Coverage Theorem -/

/-- Disjoint variable-renaming pair `left, right : V → V` (e.g. `2*n` vs `2*n+1` on `ℕ`). -/
structure DisjointVarSplit (V : Type u) where
  left : V → V
  right : V → V
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  disjoint : ∀ x y, left x ≠ right y

/-- Canonical disjoint variable split on `ℕ`: evens (`2*n`) vs odds (`2*n+1`). -/
def natDisjointVarSplit : DisjointVarSplit ℕ where
  left n := 2 * n
  right n := 2 * n + 1
  left_inj := fun _ _ h => by dsimp at h; omega
  right_inj := fun _ _ h => by dsimp at h; omega
  disjoint := fun _ _ h => by omega

/-- Rename variables in a term by a map `f : σ.vars → σ.vars`. -/
def renameTerm (f : σ.vars → σ.vars) : Term σ → Term σ
  | .var x => .var (f x)
  | .const c => .const c
  | .app g ts => .app g (fun i => renameTerm f (ts i))

/-- Rename variables in an equation. -/
def renameEq (f : σ.vars → σ.vars) (eq : Equation σ) : Equation σ :=
  ⟨renameTerm f eq.left, renameTerm f eq.right⟩

/-- Rename variables in a term context. -/
def renameContext (f : σ.vars → σ.vars) :
    FirstOrderRewriting.Context σ → FirstOrderRewriting.Context σ
  | .hole => .hole
  | .app g args pos inner =>
      .app g (fun i => renameTerm f (args i)) pos (renameContext f inner)

theorem renameContext_fill (f : σ.vars → σ.vars) (tc : FirstOrderRewriting.Context σ) (t : Term σ) :
    (renameContext f tc).fill (renameTerm f t) = renameTerm f (tc.fill t) := by
  induction tc with
  | hole => rfl
  | app g args pos inner ih =>
      simp only [renameContext, FirstOrderRewriting.Context.fill, renameTerm]
      congr 1; funext i
      by_cases hi : i = pos
      · subst hi; simp [Function.update_self, ih]
      · simp [Function.update_of_ne hi]

theorem groundTerm_renameTerm (γ : Grounding σ) (f : σ.vars → σ.vars) (t : Term σ) :
    γ.groundTerm (renameTerm f t) = Grounding.groundTerm (fun x => γ (f x)) t := by
  induction t with
  | var x => rfl
  | const c => rfl
  | app g ts ih =>
      simp only [renameTerm, Grounding.groundTerm]
      exact congrArg (GroundTerm.app g) (funext ih)

theorem groundContext_renameContext (γ : Grounding σ) (f : σ.vars → σ.vars)
    (tc : FirstOrderRewriting.Context σ) :
    groundContext γ (renameContext f tc) = groundContext (fun x => γ (f x)) tc := by
  induction tc with
  | hole => rfl
  | app g args pos inner ih =>
      simp only [renameContext, groundContext]
      exact congrArg₂ (fun a b => GroundCtx.app g a pos b)
        (funext fun i => groundTerm_renameTerm γ f (args i)) ih

/-- Enumerate ALL non-variable `(context, subterm)` pairs in a term `t`. -/
def nonVarPositions : Term σ → List (FirstOrderRewriting.Context σ × Term σ)
  | .var _ => []
  | .const c => [(.hole, .const c)]
  | .app f ts =>
      (.hole, .app f ts) ::
      (List.finRange (σ.functionArity f)).flatMap fun pos =>
        (nonVarPositions (ts pos)).map fun ⟨inner, sub⟩ =>
          (.app f ts pos inner, sub)

/-- **Completeness of `nonVarPositions`**: EVERY non-variable decomposition `t = tc.fill sub`
    is represented (up to dead-slot `fill` equivalence) in `nonVarPositions t`! -/
theorem exists_mem_nonVarPositions_of_fill {t : Term σ} {tc : FirstOrderRewriting.Context σ}
    {sub : Term σ} (hnv : ∀ x, sub ≠ .var x) (h : t = tc.fill sub) :
    ∃ tc', (tc', sub) ∈ nonVarPositions t ∧
      (∀ w, tc'.fill w = tc.fill w) ∧
      (∀ (γ : Grounding σ) (w : GroundTerm σ),
        (groundContext γ tc').fill w = (groundContext γ tc).fill w) := by
  induction tc generalizing t with
  | hole =>
      simp only [FirstOrderRewriting.Context.fill] at h
      subst h
      cases t with
      | var x => exact absurd rfl (hnv x)
      | const c => exact ⟨.hole, by simp [nonVarPositions], fun _ => rfl, fun _ _ => rfl⟩
      | app f ts => exact ⟨.hole, by simp [nonVarPositions], fun _ => rfl, fun _ _ => rfl⟩
  | app f args pos inner ih =>
      subst h
      obtain ⟨inner', hmem, hfill, hgfill⟩ := ih (t := inner.fill sub) rfl
      refine ⟨.app f (Function.update args pos (inner.fill sub)) pos inner', ?_, ?_, ?_⟩
      · simp only [FirstOrderRewriting.Context.fill, nonVarPositions, List.mem_cons,
          List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        right
        exact ⟨pos, (inner', sub), by simpa only [Function.update_self] using hmem, rfl⟩
      · intro w
        simp only [FirstOrderRewriting.Context.fill]
        congr 1; funext i
        by_cases hi : i = pos
        · subst hi; simp [Function.update_self, hfill w]
        · simp [Function.update_of_ne hi]
      · intro γ w
        simp only [groundContext, GroundCtx.fill]
        congr 1; funext i
        by_cases hi : i = pos
        · subst hi; simp [Function.update_self, hgfill γ w]
        · simp [Function.update_of_ne hi]

/-- Finite list of both orientations of a finite equation list `E`. -/
def symEqsList (E : List (Equation σ)) : List (Equation σ) :=
  E ++ E.map fun eq => ⟨eq.right, eq.left⟩

theorem mem_symEqsList_iff (E : List (Equation σ)) (eq : Equation σ) :
    eq ∈ symEqsList E ↔ eq ∈ symEqs {e | e ∈ E} := by
  simp only [symEqsList, symEqs, List.mem_append, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨⟨l, r⟩, hmem, hmk⟩)
    · exact Or.inl h
    · cases hmk; exact Or.inr hmem
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨⟨eq.right, eq.left⟩, h, by cases eq; rfl⟩

/-- One extended ordered critical pair with its two firing ordering constraints. -/
structure ExtCP (σ : LPSignature.{u, u, v, u}) where
  lhs : Term σ
  rhs : Term σ
  gtC : List (Term σ × Term σ)

/-- Complete finite list of extended critical pairs of `E` (both orientations, all non-variable
    positions, including root self-overlaps for extra-variable equations!), unified via
    `Mettapedia.Logic.LP.unifyTotal`. -/
def extendedCriticalPairs [DecidableEq σ.vars] [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols]
    (DVS : DisjointVarSplit σ.vars) (E : List (Equation σ)) : List (ExtCP σ) :=
  let symE := symEqsList E
  symE.flatMap fun eq₁ =>
    (nonVarPositions eq₁.left).flatMap fun ⟨tc, sub⟩ =>
      symE.filterMap fun eq₂ =>
        let eq₁L := renameEq DVS.left eq₁
        let tcL := renameContext DVS.left tc
        let subL := renameTerm DVS.left sub
        let eq₂R := renameEq DVS.right eq₂
        match unifyTotal [(subL, eq₂R.left)] with
        | none => none
        | some μ =>
            some {
              lhs := μ.applyTerm eq₁L.right
              rhs := μ.applyTerm (tcL.fill eq₂R.right)
              gtC := [
                (μ.applyTerm eq₁L.left, μ.applyTerm eq₁L.right),
                (μ.applyTerm eq₂R.left, μ.applyTerm eq₂R.right)
              ]
            }

/-- Combine two groundings `γ₁, γ₂` along a `DisjointVarSplit`. -/
noncomputable def combineGroundings (DVS : DisjointVarSplit σ.vars)
    (γ₁ γ₂ : Grounding σ) (d₀ : GroundTerm σ) : Grounding σ := fun v =>
  by
    classical
    exact
      if hL : ∃ x, DVS.left x = v then γ₁ (Classical.choose hL)
      else if hR : ∃ y, DVS.right y = v then γ₂ (Classical.choose hR)
      else d₀

theorem combineGroundings_left (DVS : DisjointVarSplit σ.vars)
    (γ₁ γ₂ : Grounding σ) (d₀ : GroundTerm σ) (x : σ.vars) :
    combineGroundings DVS γ₁ γ₂ d₀ (DVS.left x) = γ₁ x := by
  classical
  unfold combineGroundings
  split_ifs with hL
  · rw [DVS.left_inj (Classical.choose_spec hL)]
  · exact absurd ⟨x, rfl⟩ hL
  · exact absurd ⟨x, rfl⟩ hL

theorem combineGroundings_right (DVS : DisjointVarSplit σ.vars)
    (γ₁ γ₂ : Grounding σ) (d₀ : GroundTerm σ) (y : σ.vars) :
    combineGroundings DVS γ₁ γ₂ d₀ (DVS.right y) = γ₂ y := by
  classical
  unfold combineGroundings
  split_ifs with hL hR
  · obtain ⟨x, hx⟩ := hL
    exact absurd hx (DVS.disjoint x y)
  · rw [DVS.right_inj (Classical.choose_spec hR)]
  · exact absurd ⟨y, rfl⟩ hR

/-- **Main Finite Critical-Pair Coverage Theorem**:
    If every extended critical pair in the finite list `extendedCriticalPairs DVS E` is
    ground-joinable (`GJ`), then `GroundOrderedStep E O` is **universally ground-confluent**
    (discharging `OrderedNonVarOverlapsJoin` with ZERO remaining universal overlap obligations!). -/
theorem orderedConfluent_of_extendedCPs_gj
    [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
    (DVS : DisjointVarSplit σ.vars)
    (E : List (Equation σ)) (O : ReductionOrder σ)
    {cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop}
    (hcls : ClosureSound O cls)
    (hcp : ∀ cp ∈ extendedCriticalPairs DVS E,
      GJ {e | e ∈ E} O cls [] cp.gtC cp.lhs cp.rhs) :
    Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder) := by
  refine orderedConfluent_of_overlaps (E := {e | e ∈ E}) (O := O.groundOrder) ?_
  intro eq₁ h₁ eq₂ h₂ tc subpat γ₁ γ₂ hnv hlhs hsub hlt₁ hlt₂
  have h₁list : eq₁ ∈ symEqsList E := (mem_symEqsList_iff E eq₁).mpr h₁
  have h₂list : eq₂ ∈ symEqsList E := (mem_symEqsList_iff E eq₂).mpr h₂
  obtain ⟨tc', hpos_mem, _, htc'_gfill⟩ := exists_mem_nonVarPositions_of_fill hnv hlhs
  let d₀ : GroundTerm σ := γ₁.groundTerm eq₁.left
  let γ : Grounding σ := combineGroundings DVS γ₁ γ₂ d₀
  have hγL : (fun x => γ (DVS.left x)) = γ₁ := funext (combineGroundings_left DVS γ₁ γ₂ d₀)
  have hγR : (fun y => γ (DVS.right y)) = γ₂ := funext (combineGroundings_right DVS γ₁ γ₂ d₀)
  let eq₁L := renameEq DVS.left eq₁
  let tcL := renameContext DVS.left tc'
  let subL := renameTerm DVS.left subpat
  let eq₂R := renameEq DVS.right eq₂
  have hunif : Unifies (groundingToSubst γ) [(subL, eq₂R.left)] := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    rw [groundingToSubst_applyTerm, groundingToSubst_applyTerm]
    congr 1
    calc γ.groundTerm subL
        = γ₁.groundTerm subpat := by simp only [subL]; rw [groundTerm_renameTerm, hγL]
      _ = γ₂.groundTerm eq₂.left := hsub
      _ = γ.groundTerm eq₂R.left := by simp only [eq₂R, renameEq]; rw [groundTerm_renameTerm, hγR]
  obtain ⟨μ, hμ⟩ := unifyTotal_complete ⟨groundingToSubst γ, hunif⟩
  obtain ⟨ρ, hρ⟩ := unifyTotal_mgu [(subL, eq₂R.left)] μ hμ (groundingToSubst γ) hunif
  let δ : Grounding σ := compSubst (fun _ => d₀) ρ
  have hδμ : ∀ v : σ.vars, δ.groundTerm (μ v) = γ v := fun v => by
    have h1 : (γ v).toTerm = ρ.applyTerm (μ v) := hρ v
    have h2 := congrArg (Grounding.groundTerm (fun _ => d₀ : Grounding σ)) h1
    have hL := groundTerm_toTerm (fun _ => d₀ : Grounding σ) (γ v)
    have hR := groundTerm_applyTerm (fun _ => d₀ : Grounding σ) ρ (μ v)
    exact hR.symm.trans (h2.symm.trans hL)
  have hδ_apply : ∀ t : Term σ, δ.groundTerm (μ.applyTerm t) = γ.groundTerm t := fun t => by
    rw [groundTerm_applyTerm]
    have hcomp : compSubst δ μ = γ := funext hδμ
    rw [hcomp]
  let cp : ExtCP σ := {
    lhs := μ.applyTerm eq₁L.right
    rhs := μ.applyTerm (tcL.fill eq₂R.right)
    gtC := [
      (μ.applyTerm eq₁L.left, μ.applyTerm eq₁L.right),
      (μ.applyTerm eq₂R.left, μ.applyTerm eq₂R.right)
    ]
  }
  have hcp_mem : cp ∈ extendedCriticalPairs DVS E := by
    simp only [extendedCriticalPairs, List.mem_flatMap, List.mem_filterMap]
    refine ⟨eq₁, h₁list, (tc', subpat), hpos_mem, eq₂, h₂list, ?_⟩
    simp only [subL, eq₂R, hμ]
    rfl
  have hδ_sat : SatisfiesConstraints O [] cp.gtC δ := by
    refine ⟨(fun _ h => by cases h), fun p hp => ?_⟩
    simp only [cp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hδ_apply, hδ_apply]
      simpa only [eq₁L, renameEq, groundTerm_renameTerm, hγL] using hlt₁
    · rw [hδ_apply, hδ_apply]
      simpa only [eq₂R, renameEq, groundTerm_renameTerm, hγR] using hlt₂
  have hjoin := GJ.sound hcls (hcp cp hcp_mem) hδ_sat
  have hL : δ.groundTerm cp.lhs = γ₁.groundTerm eq₁.right := by
    simp only [cp, hδ_apply, eq₁L, renameEq, groundTerm_renameTerm, hγL]
  have hR : δ.groundTerm cp.rhs = (groundContext γ₁ tc).fill (γ₂.groundTerm eq₂.right) := by
    calc δ.groundTerm cp.rhs
        = γ.groundTerm (tcL.fill eq₂R.right) := hδ_apply _
      _ = (groundContext γ tcL).fill (γ.groundTerm eq₂R.right) := (groundContext_fill γ tcL _).symm
      _ = (groundContext γ₁ tc').fill (γ₂.groundTerm eq₂.right) := by
            simp only [tcL, eq₂R, renameEq]
            rw [groundContext_renameContext, hγL, groundTerm_renameTerm, hγR]
      _ = (groundContext γ₁ tc).fill (γ₂.groundTerm eq₂.right) := htc'_gfill γ₁ _
  rwa [hL, hR] at hjoin

/-! ## Section 4: History-Free Model Recovery & Signature-Extension Reduct -/

/-- The empty predicate interpretation respects every equational theory. -/
theorem empty_respects (E : Set (Equation σ)) : Respects E (∅ : Interpretation σ) :=
  fun _ _ _ h => False.elim h

/-- Default purely equational `(language σ).Structure` on `TermModel E`. -/
@[instance_reducible] def termModelEqStructure (E : Set (Equation σ)) :
    (language σ).Structure (TermModel E) :=
  termModelStructure (empty_respects E)

/-- Inclusion of an original signature `σ` into an extended signature `σ'` (e.g., adding
    Vampire Skolem constants or function-definition-introduction symbols `sF0, f0..f4`). -/
structure SigInclusion (σ σ' : LPSignature.{u, u, v, u}) where
  mapConst : σ.constants → σ'.constants
  mapFunc : σ.functionSymbols → σ'.functionSymbols
  mapFunc_arity : ∀ f, σ'.functionArity (mapFunc f) = σ.functionArity f
  mapVar : σ.vars → σ'.vars

/-- Lift a term from `σ` into `σ'`. -/
def SigInclusion.liftTerm {σ σ' : LPSignature.{u, u, v, u}} (inc : SigInclusion σ σ') :
    Term σ → Term σ'
  | .var x => .var (inc.mapVar x)
  | .const c => .const (inc.mapConst c)
  | .app f ts =>
      .app (inc.mapFunc f) fun i => inc.liftTerm (ts ((inc.mapFunc_arity f) ▸ i))

/-- Lift a ground term from `σ` into `σ'`. -/
def SigInclusion.liftGround {σ σ' : LPSignature.{u, u, v, u}} (inc : SigInclusion σ σ') :
    GroundTerm σ → GroundTerm σ'
  | .const c => .const (inc.mapConst c)
  | .app f args =>
      .app (inc.mapFunc f) fun i => inc.liftGround (args ((inc.mapFunc_arity f) ▸ i))

/-- Signature reduct of a `σ'`-structure to a `σ`-structure. -/
@[instance_reducible] def SigInclusion.reductStructure {σ σ' : LPSignature.{u, u, v, u}}
    (inc : SigInclusion σ σ') (M : Type*) [S' : (language σ').Structure M] :
    (language σ).Structure M where
  funMap
    | .constant c, _ => S'.funMap (.constant (inc.mapConst c)) Fin.elim0
    | .function f, vs => S'.funMap (.function (inc.mapFunc f))
        (fun i => vs ((inc.mapFunc_arity f) ▸ i))
  RelMap _ _ := False

theorem SigInclusion.realizeTerm_reduct {σ σ' : LPSignature.{u, u, v, u}}
    (inc : SigInclusion σ σ') (M : Type*) [S' : (language σ').Structure M]
    (ρ : σ.vars → M) (ρ' : σ'.vars → M) (hρ : ∀ x, ρ' (inc.mapVar x) = ρ x) (t : Term σ) :
    @realizeTerm σ M (inc.reductStructure M) ρ t = @realizeTerm σ' M S' ρ' (inc.liftTerm t) := by
  induction t with
  | var x => exact (hρ x).symm
  | const c => rfl
  | app f ts ih =>
      show S'.funMap (.function (inc.mapFunc f))
          (fun i => @realizeTerm σ M (inc.reductStructure M) ρ (ts ((inc.mapFunc_arity f) ▸ i))) =
        S'.funMap (.function (inc.mapFunc f))
          (fun i => @realizeTerm σ' M S' ρ' (inc.liftTerm (ts ((inc.mapFunc_arity f) ▸ i))))
      congr 1
      funext i
      exact ih ((inc.mapFunc_arity f) ▸ i)

theorem SigInclusion.realizeGround_reduct {σ σ' : LPSignature.{u, u, v, u}}
    (inc : SigInclusion σ σ') (M : Type*) [S' : (language σ').Structure M]
    (ρ : σ.vars → M) (ρ' : σ'.vars → M) (g : GroundTerm σ) :
    @realizeTerm σ M (inc.reductStructure M) ρ g.toTerm =
      @realizeTerm σ' M S' ρ' (inc.liftGround g).toTerm := by
  induction g with
  | const c => rfl
  | app f args ih =>
      show S'.funMap (.function (inc.mapFunc f))
          (fun i => @realizeTerm σ M (inc.reductStructure M) ρ (args ((inc.mapFunc_arity f) ▸ i)).toTerm) =
        S'.funMap (.function (inc.mapFunc f))
          (fun i => @realizeTerm σ' M S' ρ' (inc.liftGround (args ((inc.mapFunc_arity f) ▸ i))).toTerm)
      congr 1
      funext i
      exact ih ((inc.mapFunc_arity f) ▸ i)

/-- **Open Equation Validity from `GJ`**: if `GJ E O cls [] [] l r` holds, then `l = r` is
    valid for ALL valuations in `TermModel E` (even for open input axioms NOT in `E`!). -/
theorem ordered_eq_valid_of_gj [DecidableEq σ.vars] {E : Set (Equation σ)} {O : ReductionOrder σ}
    {cls : List (Term σ × Term σ) → List (Term σ × Term σ) → Term σ → Term σ → Prop}
    (hcls : ClosureSound O cls) {eq : Equation σ}
    (hgj : GJ E O cls [] [] eq.left eq.right) :
    @Equation.Valid σ eq (TermModel E) (termModelEqStructure E) := by
  let _ := termModelEqStructure E
  intro ρ
  choose rep hrep using fun x => Quotient.exists_rep (ρ x)
  have hρeq : ρ = fun x => (⟦rep x⟧ : TermModel E) := funext fun x => (hrep x).symm
  rw [hρeq]
  change @realizeTerm σ (TermModel E) (termModelStructure (empty_respects E)) _ eq.left =
         @realizeTerm σ (TermModel E) (termModelStructure (empty_respects E)) _ eq.right
  rw [realizeTerm_termModel (empty_respects E) rep eq.left,
      realizeTerm_termModel (empty_respects E) rep eq.right]
  have hjoin := GJ.sound hcls hgj (γ := rep) ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨w, h1, h2⟩ := hjoin
  exact Quotient.sound (h1.groundCongruent.trans h2.groundCongruent.symm)

/-- **History-Free Ordered Model Recovery Theorem (with Signature Reduct)**:
    Given an original unit-equational problem `P = (E₀, D₀)` over `σ`, an extended signature
    `inc : SigInclusion σ σ'` (with `inc.mapVar` injective), and a finite saturated equation
    system `E` with reduction order `O` and sound order closure `cls` over `σ'`:
    1. Every extended critical pair of `E` is `GJ`-joinable (certifying ground confluence),
    2. Every original open equation `eq ∈ E₀` (lifted into `σ'`) is `GJ`-joinable,
    3. Every original ground disequality `(s, t) ∈ D₀` (lifted into `σ'`) reduces to distinct
       normal forms `u ≠ v`,
    4. `σ'` has at least one ground term (e.g. a constant),
    THEN `TermModel {e | e ∈ E}` (via the `σ`-reduct) is a **nonempty model of ALL of `P`**! -/
theorem historyFree_ordered_model_reduct
    {σ σ' : LPSignature.{u, u, v, u}}
    [DecidableEq σ'.vars] [DecidableEq σ'.constants] [DecidableEq σ'.functionSymbols]
    (inc : SigInclusion σ σ') (hvar_inj : Function.Injective inc.mapVar)
    (DVS : DisjointVarSplit σ'.vars)
    (E : List (Equation σ')) (O : ReductionOrder σ')
    {cls : List (Term σ' × Term σ') → List (Term σ' × Term σ') → Term σ' → Term σ' → Prop}
    (hcls : ClosureSound O cls)
    (hcp : ∀ cp ∈ extendedCriticalPairs DVS E,
      GJ {e | e ∈ E} O cls [] cp.gtC cp.lhs cp.rhs)
    (E₀ : List (Equation σ)) (D₀ : List (GroundTerm σ × GroundTerm σ))
    (hpos : ∀ eq ∈ E₀, GJ {e | e ∈ E} O cls [] [] (inc.liftTerm eq.left) (inc.liftTerm eq.right))
    (hneg : ∀ d ∈ D₀, ∃ u v : GroundTerm σ',
      GroundOrderedSteps {e | e ∈ E} O.groundOrder (inc.liftGround d.1) u ∧
      GroundOrderedSteps {e | e ∈ E} O.groundOrder (inc.liftGround d.2) v ∧
      IsNormal (GroundOrderedStep {e | e ∈ E} O.groundOrder) u ∧
      IsNormal (GroundOrderedStep {e | e ∈ E} O.groundOrder) v ∧
      u ≠ v)
    (hne : Nonempty (GroundTerm σ')) :
    let _ := termModelEqStructure {e | e ∈ E}
    let _ := inc.reductStructure (TermModel {e | e ∈ E})
    Nonempty (TermModel {e | e ∈ E}) ∧
    Models (E₀.map (fun eq => [Lit.pos (.inr (eq.left, eq.right))]) ++
            D₀.map (fun d => [Lit.neg (.inr (d.1.toTerm, d.2.toTerm))]))
      (TermModel {e | e ∈ E}) := by
  classical
  let _ := termModelEqStructure {e | e ∈ E}
  let _ := inc.reductStructure (TermModel {e | e ∈ E})
  have hconf : Confluent (GroundOrderedStep {e | e ∈ E} O.groundOrder) :=
    orderedConfluent_of_extendedCPs_gj DVS E O hcls hcp
  obtain ⟨g₀⟩ := hne
  let m₀ : TermModel {e | e ∈ E} := ⟦g₀⟧
  refine ⟨⟨m₀⟩, ?_⟩
  intro cl hcl ρ
  let ρ' : σ'.vars → TermModel {e | e ∈ E} := fun v =>
    if h : ∃ x, inc.mapVar x = v then ρ (Classical.choose h) else m₀
  have hρ_agree : ∀ x, ρ' (inc.mapVar x) = ρ x := fun x => by
    dsimp [ρ']
    split_ifs with hex
    · rw [hvar_inj (Classical.choose_spec hex)]
    · exact absurd ⟨x, rfl⟩ hex
  simp only [List.mem_append, List.mem_map] at hcl
  rcases hcl with ⟨eq, heq, rfl⟩ | ⟨⟨s, t⟩, hd, rfl⟩
  · refine ⟨Lit.pos (.inr (eq.left, eq.right)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm σ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ eq.left =
         @realizeTerm σ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ eq.right
    rw [inc.realizeTerm_reduct _ ρ ρ' hρ_agree eq.left,
        inc.realizeTerm_reduct _ ρ ρ' hρ_agree eq.right]
    exact ordered_eq_valid_of_gj hcls (eq := ⟨inc.liftTerm eq.left, inc.liftTerm eq.right⟩) (hpos eq heq) ρ'
  · refine ⟨Lit.neg (.inr (s.toTerm, t.toTerm)), List.mem_singleton_self _, ?_⟩
    show @realizeTerm σ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ s.toTerm ≠
         @realizeTerm σ (TermModel {e | e ∈ E}) (inc.reductStructure _) ρ t.toTerm
    rw [inc.realizeGround_reduct _ ρ ρ' s, inc.realizeGround_reduct _ ρ ρ' t]
    have hgs : @realizeTerm σ' (TermModel {e | e ∈ E}) (termModelEqStructure _) ρ' (inc.liftGround s).toTerm =
        ⟦inc.liftGround s⟧ := by
      choose rep hrep using fun x => Quotient.exists_rep (ρ' x)
      have hρ'eq : ρ' = fun x => (⟦rep x⟧ : TermModel {e | e ∈ E}) := funext fun x => (hrep x).symm
      rw [hρ'eq]
      change @realizeTerm σ' (TermModel {e | e ∈ E}) (termModelStructure (empty_respects _)) _ _ = _
      rw [realizeTerm_termModel (empty_respects _) rep _]
      exact congrArg (Quotient.mk _) (groundTerm_toTerm rep (inc.liftGround s))
    have hgt : @realizeTerm σ' (TermModel {e | e ∈ E}) (termModelEqStructure _) ρ' (inc.liftGround t).toTerm =
        ⟦inc.liftGround t⟧ := by
      choose rep hrep using fun x => Quotient.exists_rep (ρ' x)
      have hρ'eq : ρ' = fun x => (⟦rep x⟧ : TermModel {e | e ∈ E}) := funext fun x => (hrep x).symm
      rw [hρ'eq]
      change @realizeTerm σ' (TermModel {e | e ∈ E}) (termModelStructure (empty_respects _)) _ _ = _
      rw [realizeTerm_termModel (empty_respects _) rep _]
      exact congrArg (Quotient.mk _) (groundTerm_toTerm rep (inc.liftGround t))
    rw [hgs, hgt]
    obtain ⟨u, v, hsu, htv, hu, hv, hne_uv⟩ := hneg (s, t) hd
    intro hq
    exact ordered_not_groundCongruent_of_distinct_normalForms hconf hsu htv hu hv hne_uv (Quotient.exact hq)

/-! ## Section 5: Kernel-Replayed Concrete Certifications -/

namespace KernelReplays

/-- Shared magma signature over `ℕ` variables with constants `a, b` and binary `m`. -/
inductive MagmaConst where | a | b deriving DecidableEq
inductive MagmaFunc where | m deriving DecidableEq

abbrev magmaSig : LPSignature where
  constants := MagmaConst
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := MagmaFunc
  functionArity := fun _ => 2

def mulT (s t : Term magmaSig) : Term magmaSig := .app MagmaFunc.m ![s, t]
def mulG (s t : GroundTerm magmaSig) : GroundTerm magmaSig := .app MagmaFunc.m ![s, t]

/-- Standard KBO on `magmaSig`: all weights `1`, `w0 = 1`, precedence `m > b > a`. -/
def magmaKBO : KBOSpec magmaSig where
  w0 := 1
  hw0 := Nat.zero_lt_one
  symWeight _ := 1
  prec
    | .inl .a => 0
    | .inl .b => 1
    | .inr .m => 2
  prec_inj := by
    intro x y h
    rcases x with (cx | fx) <;> rcases y with (cy | fy)
    · cases cx <;> cases cy <;> simp at h ⊢
    · cases cx; cases fy; simp at h
      cases fy; simp at h
    · cases fx; cases cy <;> simp at h
    · cases fx; cases fy; rfl
  const_weight _ := le_rfl
  nullary_weight f h := by cases f; cases h
  unary_zero_max f h := by cases f; cases h

/-- Identity signature inclusion for same-signature examples. -/
def idInclusion (σ : LPSignature.{u, u, v, u}) : SigInclusion σ σ where
  mapConst := id
  mapFunc := id
  mapFunc_arity _ := rfl
  mapVar := id

/-- **Kernel Replay 1 (Exact CeTA 3.10 Gap!)**:
    Open AC equation `m(X, m(Y, Z)) = m(Z, m(Y, X))` is ground-joinable under AC `{assoc, comm, lcomm}`
    with `KBOClosure` — the EXACT obligation CeTA 3.10 rejects at `Ordered_Completion_Impl.thy:3230`! -/
def eqAssoc : Equation magmaSig :=
  ⟨mulT (mulT (.var 0) (.var 1)) (.var 2), mulT (.var 0) (mulT (.var 1) (.var 2))⟩
def eqComm : Equation magmaSig :=
  ⟨mulT (.var 0) (.var 1), mulT (.var 1) (.var 0)⟩
def eqLComm : Equation magmaSig :=
  ⟨mulT (.var 0) (mulT (.var 1) (.var 2)), mulT (.var 1) (mulT (.var 0) (.var 2))⟩

def acEqs : Set (Equation magmaSig) := {eqAssoc, eqComm, eqLComm}

private theorem kbo_comm_gt {eqC gtC : List (Term magmaSig × Term magmaSig)} {u v : Term magmaSig}
    (huv : KBOClosure magmaKBO eqC gtC u v) :
    KBOClosure magmaKBO eqC gtC (mulT u v) (mulT v u) := by
  refine KBOClosure.kbo_lex (σ := magmaSig) MagmaFunc.m ![u, v] ![v, u] (⟨0, by decide⟩ : Fin 2) ?_ ?_
    (fun k hk => absurd hk (Fin.not_lt_zero k)) (by simpa using huv)
  · simp [KBOSpec.termWeight, Fin.sum_univ_two, Nat.add_comm]
  · intro x; simp [varCount, Fin.sum_univ_two, Nat.add_comm]

private theorem kbo_lcomm_gt {eqC gtC : List (Term magmaSig × Term magmaSig)} {u v w : Term magmaSig}
    (huv : KBOClosure magmaKBO eqC gtC u v) :
    KBOClosure magmaKBO eqC gtC (mulT u (mulT v w)) (mulT v (mulT u w)) := by
  refine KBOClosure.kbo_lex (σ := magmaSig) MagmaFunc.m ![u, mulT v w] ![v, mulT u w] (⟨0, by decide⟩ : Fin 2) ?_ ?_
    (fun k hk => absurd hk (Fin.not_lt_zero k)) (by simpa using huv)
  · simp [KBOSpec.termWeight, mulT, Fin.sum_univ_two]; omega
  · intro x; simp [varCount, mulT, Fin.sum_univ_two]; omega

private def subst3 (a b c : Term magmaSig) : Subst magmaSig
  | 0 => a
  | 1 => b
  | 2 => c
  | n => .var n

private theorem step_lcomm_L {eqC gtC : List (Term magmaSig × Term magmaSig)}
    {u v w t : Term magmaSig} (huv : KBOClosure magmaKBO eqC gtC u v)
    (hrest : GJ acEqs magmaKBO.toReductionOrder (KBOClosure magmaKBO) eqC gtC (mulT v (mulT u w)) t) :
    GJ acEqs magmaKBO.toReductionOrder (KBOClosure magmaKBO) eqC gtC (mulT u (mulT v w)) t := by
  have h1 : (subst3 u v w).applyTerm eqLComm.left = mulT u (mulT v w) := by
    simp only [eqLComm, mulT, Subst.applyTerm]
    congr 1; funext i; fin_cases i
    · rfl
    · change (subst3 u v w).applyTerm (mulT (.var 1) (.var 2)) = mulT v w
      simp only [mulT, Subst.applyTerm]; congr 1; funext j; fin_cases j <;> rfl
  have h2 : (subst3 u v w).applyTerm eqLComm.right = mulT v (mulT u w) := by
    simp only [eqLComm, mulT, Subst.applyTerm]
    congr 1; funext i; fin_cases i
    · rfl
    · change (subst3 u v w).applyTerm (mulT (.var 0) (.var 2)) = mulT u w
      simp only [mulT, Subst.applyTerm]; congr 1; funext j; fin_cases j <;> rfl
  have hstep := GJ.stepL (E := acEqs) (O := magmaKBO.toReductionOrder) (cls := KBOClosure magmaKBO)
    eqLComm (Or.inl (by simp [acEqs])) (subst3 u v w) .hole
    (by rw [h1, h2]; exact kbo_lcomm_gt huv)
    (by simpa [FirstOrderRewriting.Context.fill, h2] using hrest)
  simpa [FirstOrderRewriting.Context.fill, h1] using hstep

private theorem step_comm_inner_L {eqC gtC : List (Term magmaSig × Term magmaSig)}
    {a u v t : Term magmaSig} (huv : KBOClosure magmaKBO eqC gtC u v)
    (hrest : GJ acEqs magmaKBO.toReductionOrder (KBOClosure magmaKBO) eqC gtC (mulT a (mulT v u)) t) :
    GJ acEqs magmaKBO.toReductionOrder (KBOClosure magmaKBO) eqC gtC (mulT a (mulT u v)) t := by
  let ctx : FirstOrderRewriting.Context magmaSig := .app MagmaFunc.m ![a, mulT u v] (⟨1, by decide⟩ : Fin 2) .hole
  have h1' : (subst3 u v (.var 2)).applyTerm eqComm.left = mulT u v := by
    simp only [eqComm, mulT, Subst.applyTerm]; congr 1; funext i; fin_cases i <;> rfl
  have h2' : (subst3 u v (.var 2)).applyTerm eqComm.right = mulT v u := by
    simp only [eqComm, mulT, Subst.applyTerm]; congr 1; funext i; fin_cases i <;> rfl
  have h1 : ctx.fill ((subst3 u v (.var 2)).applyTerm eqComm.left) = mulT a (mulT u v) := by
    rw [h1']
    simp only [ctx, FirstOrderRewriting.Context.fill, mulT]
    congr 1; funext i; fin_cases i <;> rfl
  have h2 : ctx.fill ((subst3 u v (.var 2)).applyTerm eqComm.right) = mulT a (mulT v u) := by
    rw [h2']
    simp only [ctx, FirstOrderRewriting.Context.fill, mulT]
    congr 1; funext i; fin_cases i <;> rfl
  have hstep := GJ.stepL (E := acEqs) (O := magmaKBO.toReductionOrder) (cls := KBOClosure magmaKBO)
    eqComm (Or.inl (by simp [acEqs])) (subst3 u v (.var 2)) ctx
    (by rw [h1', h2']; exact kbo_comm_gt huv)
    (by rwa [h2])
  rwa [h1] at hstep

private theorem eqC_mul {eqC : List (Term magmaSig × Term magmaSig)} {a₁ a₂ b₁ b₂ : Term magmaSig}
    (ha : EqClosure eqC a₁ a₂) (hb : EqClosure eqC b₁ b₂) :
    EqClosure eqC (mulT a₁ b₁) (mulT a₂ b₂) := by
  refine EqClosure.app (σ := magmaSig) MagmaFunc.m fun i => ?_
  fin_cases i
  · exact ha
  · exact hb

/-- Half-lemma for open AC reversal `m(a, m(b, c)) ≈ m(c, m(b, a))` assuming `a > c`. -/
private theorem ac_reverse_of_gt {a b c : Term magmaSig} :
    GJ acEqs magmaKBO.toReductionOrder (KBOClosure magmaKBO)
      [] [(a, c)] (mulT a (mulT b c)) (mulT c (mulT b a)) := by
  refine GJ.split b c ?_ ?_ ?_
  · refine GJ.split a b ?_ ?_ ?_
    · refine step_comm_inner_L (.base (by simp)) ?_
      refine step_lcomm_L (.base (by simp)) ?_
      exact step_comm_inner_L (.base (by simp)) (.refl _ _ _)
    · refine step_comm_inner_L (.base (by simp)) ?_
      refine step_lcomm_L (.base (by simp)) ?_
      exact GJ.eqC (eqC_mul (.refl _) (eqC_mul (.base (by simp)) (.symm (.base (by simp)))))
    · refine step_comm_inner_L (.base (by simp)) ?_
      refine step_lcomm_L (.base (by simp)) ?_
      exact GJ.symm (step_comm_inner_L (.base (by simp)) (.refl _ _ _))
  · have hab : KBOClosure magmaKBO [(b, c)] [(a, c)] a b :=
      KBOClosure.eqR (t' := c) (.base (by simp)) (.base (by simp))
    refine step_lcomm_L hab ?_
    refine step_comm_inner_L (.base (by simp)) ?_
    exact GJ.eqC (eqC_mul (.base (by simp)) (eqC_mul (.symm (.base (by simp))) (.refl _)))
  · have hab : KBOClosure magmaKBO [] [(c, b), (a, c)] a b :=
      KBOClosure.trans (u := c) (.base (by simp)) (.base (by simp))
    refine step_lcomm_L hab ?_
    refine step_comm_inner_L (.base (by simp)) ?_
    exact GJ.symm (step_lcomm_L (.base (by simp)) (.refl _ _ _))

/-- **CeTA 3.10 Open-Subsumption Gap Certified in Lean**:
    `m(X, m(Y, Z)) = m(Z, m(Y, X))` is ground-joinable over AC under KBO via 3-way splits on `(X, Y, Z)`! -/
theorem gap_open_subsumption_KBO_gj :
    GJ acEqs magmaKBO.toReductionOrder (KBOClosure magmaKBO) [] []
      (mulT (.var (0 : ℕ)) (mulT (.var (1 : ℕ)) (.var (2 : ℕ))))
      (mulT (.var (2 : ℕ)) (mulT (.var (1 : ℕ)) (.var (0 : ℕ)))) := by
  refine GJ.split (.var (0 : ℕ)) (.var (2 : ℕ)) ac_reverse_of_gt ?_ (GJ.symm ac_reverse_of_gt)
  exact GJ.eqC (eqC_mul (.base (by simp)) (eqC_mul (.refl _) (.symm (.base (by simp)))))

/-- Corollary: `m(X, m(Y, Z)) = m(Z, m(Y, X))` holds for EVERY valuation in `TermModel acEqs`! -/
theorem gap_open_subsumption_KBO_valid :
    @Equation.Valid magmaSig
      ⟨mulT (.var 0) (mulT (.var 1) (.var 2)), mulT (.var 2) (mulT (.var 1) (.var 0))⟩
      (TermModel acEqs) (termModelEqStructure acEqs) :=
  ordered_eq_valid_of_gj (kboClosureSound magmaKBO) gap_open_subsumption_KBO_gj

/-- **Kernel Replay 2 (Duplicating LPO rule from Fig. 1 `118_274`, strictly beyond KBO!)**:
    Signature with `m` (binary) and `f0` (binary), precedence `m > f0 > b > a`.
    Rule 16 of JRS PAAR 2026 Fig. 1 is `m(X, X) → f0(f0(X, X), X)`, which duplicates `X`
    (3 occurrences on RHS vs 2 on LHS), so NO KBO can orient it, yet `lpoGt` orients it directly! -/
inductive Fig1Func where | m | f0 deriving DecidableEq

abbrev fig1Sig : LPSignature where
  constants := MagmaConst
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Fig1Func
  functionArity := fun _ => 2

def fig1LPO : LPOSpec fig1Sig where
  prec
    | .inl .a => 0
    | .inl .b => 1
    | .inr .f0 => 2
    | .inr .m => 3
  prec_inj := by
    intro x y h
    rcases x with (cx | fx) <;> rcases y with (cy | fy)
    · cases cx <;> cases cy <;> simp at h ⊢
    · cases cx <;> cases fy <;> simp at h
    · cases fx <;> cases cy <;> simp at h
    · cases fx <;> cases fy <;> simp at h ⊢

/-- Rule 16 of Fig. 1 (`m(X, X) → f0(f0(X, X), X)`) is strictly oriented by `fig1LPO`! -/
theorem fig1_rule16_lpo_oriented :
    lpoGt fig1LPO
      (.app Fig1Func.m ![.var 0, .var 0])
      (.app Fig1Func.f0 ![.app Fig1Func.f0 ![.var 0, .var 0], .var 0]) := by
  have hx : lpoGt fig1LPO (.app Fig1Func.m ![.var 0, .var 0]) (.var 0) := by
    unfold lpoGt; exact ⟨0, Or.inl rfl⟩
  have hf0xx : lpoGt fig1LPO (.app Fig1Func.m ![.var 0, .var 0]) (.app Fig1Func.f0 ![.var 0, .var 0]) := by
    unfold lpoGt
    refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
    fin_cases j <;> exact hx
  unfold lpoGt
  refine Or.inr (Or.inl ⟨by decide, fun j => ?_⟩)
  fin_cases j
  · exact hf0xx
  · exact hx

/-- **Kernel Replay 3 (Unoriented Extra-Variable Pattern `m(X0, X0) = m(X1, X1)` from all 42 STAMP runs!)**:
    The root self-overlap `m(u, u) ← m(t, t) → m(v, v)` is ground-joinable via ONE 3-way
    `split` + `ctx` + `trans` in `KBOClosure`! -/
def eqConstDiag : Equation magmaSig :=
  ⟨mulT (.var 0) (.var 0), mulT (.var 1) (.var 1)⟩

theorem extraVar_self_overlap_gj :
    GJ {eqConstDiag} magmaKBO.toReductionOrder (KBOClosure magmaKBO)
      [] [(mulT (.var (0 : ℕ)) (.var (0 : ℕ)), mulT (.var (2 : ℕ)) (.var (2 : ℕ))),
          (mulT (.var (0 : ℕ)) (.var (0 : ℕ)), mulT (.var (3 : ℕ)) (.var (3 : ℕ)))]
      (mulT (.var (2 : ℕ)) (.var (2 : ℕ))) (mulT (.var (3 : ℕ)) (.var (3 : ℕ))) := by
  have hdiag_gt : ∀ {eqC gtC : List (Term magmaSig × Term magmaSig)} {u v : Term magmaSig},
      KBOClosure magmaKBO eqC gtC u v →
      KBOClosure magmaKBO eqC gtC (mulT u u) (mulT v v) := fun {eqC gtC u v} huv => by
    have h1 : KBOClosure magmaKBO eqC gtC (mulT u u) (mulT v u) :=
      KBOClosure.ctx (σ := magmaSig) MagmaFunc.m ![u, u] ![v, u] (⟨0, by decide⟩ : Fin 2) (by simpa using huv)
        (fun j hj => by fin_cases j; exact absurd rfl hj; exact .refl _)
    have h2 : KBOClosure magmaKBO eqC gtC (mulT v u) (mulT v v) :=
      KBOClosure.ctx (σ := magmaSig) MagmaFunc.m ![v, u] ![v, v] (⟨1, by decide⟩ : Fin 2) (by simpa using huv)
        (fun j hj => by fin_cases j; exact .refl _; exact absurd rfl hj)
    exact KBOClosure.trans h1 h2
  refine GJ.split (.var (2 : ℕ)) (.var (3 : ℕ)) ?_ ?_ ?_
  · have h1 : (subst3 (.var 2) (.var 3) (.var 0)).applyTerm eqConstDiag.left = mulT (.var 2) (.var 2) := by
      simp only [eqConstDiag, mulT, Subst.applyTerm]; congr 1; funext i; fin_cases i <;> rfl
    have h2 : (subst3 (.var 2) (.var 3) (.var 0)).applyTerm eqConstDiag.right = mulT (.var 3) (.var 3) := by
      simp only [eqConstDiag, mulT, Subst.applyTerm]; congr 1; funext i; fin_cases i <;> rfl
    rw [← h1]
    change GJ {eqConstDiag} magmaKBO.toReductionOrder (KBOClosure magmaKBO) _ _
      (FirstOrderRewriting.Context.hole.fill _) _
    refine GJ.stepL (E := {eqConstDiag}) (O := magmaKBO.toReductionOrder) (cls := KBOClosure magmaKBO)
      eqConstDiag (Or.inl rfl) (subst3 (.var 2) (.var 3) (.var 0)) .hole ?_ ?_
    · rw [h1, h2]; exact hdiag_gt (.base (by simp))
    · rw [FirstOrderRewriting.Context.fill, h2]; exact .refl _ _ _
  · exact .eqC (eqC_mul (.base (by simp)) (.base (by simp)))
  · have h1 : (subst3 (.var 3) (.var 2) (.var 0)).applyTerm eqConstDiag.left = mulT (.var 3) (.var 3) := by
      simp only [eqConstDiag, mulT, Subst.applyTerm]; congr 1; funext i; fin_cases i <;> rfl
    have h2 : (subst3 (.var 3) (.var 2) (.var 0)).applyTerm eqConstDiag.right = mulT (.var 2) (.var 2) := by
      simp only [eqConstDiag, mulT, Subst.applyTerm]; congr 1; funext i; fin_cases i <;> rfl
    rw [← h1]
    change GJ {eqConstDiag} magmaKBO.toReductionOrder (KBOClosure magmaKBO) _ _
      _ (FirstOrderRewriting.Context.hole.fill _)
    refine GJ.stepR (E := {eqConstDiag}) (O := magmaKBO.toReductionOrder) (cls := KBOClosure magmaKBO)
      eqConstDiag (Or.inl rfl) (subst3 (.var 3) (.var 2) (.var 0)) .hole ?_ ?_
    · rw [h1, h2]; exact hdiag_gt (.base (by simp))
    · rw [FirstOrderRewriting.Context.fill, h2]; exact .refl _ _ _

/-- **Kernel Replay 4 (Full End-to-End `historyFree_ordered_model_reduct` on Mandatory Regression 1)**:
    Certifies `m(a, X) = m(X, a), m(a, a) ≠ a` from scratch through `extendedCriticalPairs`,
    `GJ`, `KBOClosure`, and `historyFree_ordered_model_reduct`, with ZERO undischarged hypotheses! -/
def eqCommA : Equation magmaSig :=
  ⟨mulT (.const .a) (.var (0 : ℕ)), mulT (.var (0 : ℕ)) (.const .a)⟩

theorem reg1_commAtA_all_cps_gj :
    ∀ cp ∈ extendedCriticalPairs natDisjointVarSplit [eqCommA],
      GJ {e | e ∈ [eqCommA]} magmaKBO.toReductionOrder (KBOClosure magmaKBO)
        [] cp.gtC cp.lhs cp.rhs := by
  intro cp hcp
  simp only [extendedCriticalPairs, List.mem_flatMap, List.mem_filterMap] at hcp
  obtain ⟨eq₁, heq₁, ⟨tc, sub⟩, hpos, eq₂, heq₂, hres⟩ := hcp
  simp only [symEqsList, List.mem_append, List.mem_map, List.mem_singleton] at heq₁ heq₂
  have hmem_pair : ∀ eq : Equation magmaSig,
      (eq = eqCommA ∨ ∃ a, a = eqCommA ∧ { left := a.right, right := a.left } = eq) →
      eq = eqCommA ∨ eq = ⟨eqCommA.right, eqCommA.left⟩ := by
    rintro eq (rfl | ⟨_, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heq : cp.lhs = cp.rhs := by
    rcases hmem_pair eq₁ heq₁ with rfl | rfl <;>
    · simp only [eqCommA, mulT, nonVarPositions, List.mem_cons, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and] at hpos
      rcases hpos with hroot | ⟨pos, ⟨inner, sub'⟩, hinner, hmk⟩
      · cases hroot
        rcases hmem_pair eq₂ heq₂ with rfl | rfl <;>
        · simp only [renameEq, renameTerm, renameContext, natDisjointVarSplit, eqCommA, mulT,
            FirstOrderRewriting.Context.fill] at hres
          split at hres
          · cases hres
          · rename_i μ hu
            have hsound := unifyTotal_sound _ μ hu
            have hpair := hsound _ (List.mem_cons_self ..)
            simp only [Option.some.injEq] at hres
            subst hres
            simp only [Subst.applyTerm, Term.app.injEq, heq_eq_eq, true_and] at hpair ⊢
            funext i; fin_cases i <;>
            · first
              | rfl
              | exact congrFun hpair (⟨0, by decide⟩ : Fin 2)
              | exact congrFun hpair (⟨1, by decide⟩ : Fin 2)
      · cases hmk
        have hconst_case : sub' = .const MagmaConst.a := by
          fin_cases pos <;> simp [nonVarPositions] at hinner
          exact hinner.2
        subst hconst_case
        rcases hmem_pair eq₂ heq₂ with rfl | rfl <;>
        · simp only [renameEq, renameTerm, renameContext, natDisjointVarSplit, eqCommA, mulT] at hres
          split at hres
          · cases hres
          · rename_i μ hu
            have hsound := unifyTotal_sound _ μ hu
            have hpair := hsound _ (List.mem_cons_self ..)
            simp only [Subst.applyTerm] at hpair
            cases hpair
  rw [heq]
  exact .refl _ _ _

theorem reg1_commAtA_open_axiom_gj :
    GJ {e | e ∈ [eqCommA]} magmaKBO.toReductionOrder (KBOClosure magmaKBO)
      [] [] eqCommA.left eqCommA.right := by
  have hL : (Subst.id magmaSig).applyTerm eqCommA.left = eqCommA.left := Subst.applyTerm_id _
  have hR : (Subst.id magmaSig).applyTerm eqCommA.right = eqCommA.right := Subst.applyTerm_id _
  refine GJ.split (.const MagmaConst.a) (.var (0 : ℕ)) ?_ ?_ ?_
  · change GJ {e | e ∈ [eqCommA]} magmaKBO.toReductionOrder (KBOClosure magmaKBO) _ _
      (FirstOrderRewriting.Context.hole.fill _) _
    rw [← hL]
    refine GJ.stepL (E := {e | e ∈ [eqCommA]}) (O := magmaKBO.toReductionOrder)
      (cls := KBOClosure magmaKBO) eqCommA (Or.inl (by simp)) (Subst.id magmaSig) .hole ?_ ?_
    · rw [hL, hR]; exact kbo_comm_gt (.base (by simp))
    · rw [FirstOrderRewriting.Context.fill, hR]; exact .refl _ _ _
  · exact .eqC (eqC_mul (.base (by simp)) (.symm (.base (by simp))))
  · change GJ {e | e ∈ [eqCommA]} magmaKBO.toReductionOrder (KBOClosure magmaKBO) _ _
      _ (FirstOrderRewriting.Context.hole.fill _)
    have hflip : (⟨eqCommA.right, eqCommA.left⟩ : Equation magmaSig) ∈ symEqs {e | e ∈ [eqCommA]} :=
      Or.inr (by simp)
    rw [← hR]
    refine GJ.stepR (E := {e | e ∈ [eqCommA]}) (O := magmaKBO.toReductionOrder)
      (cls := KBOClosure magmaKBO) ⟨eqCommA.right, eqCommA.left⟩ hflip (Subst.id magmaSig) .hole ?_ ?_
    · rw [hR, hL]; exact kbo_comm_gt (.base (by simp))
    · rw [FirstOrderRewriting.Context.fill, hL]; exact .refl _ _ _

theorem reg1_commAtA_normal_a :
    IsNormal (GroundOrderedStep {e | e ∈ [eqCommA]} magmaKBO.toTotalGroundOrder) (.const .a) := by
  rintro v ⟨eq, heq, γ, c, _, hu, _⟩
  cases c with
  | hole =>
      simp only [GroundCtx.fill_hole] at hu
      rcases heq with h | h
      · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h; subst h
        simp [eqCommA, mulT, Grounding.groundTerm] at hu
      · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h
        have h' : eq.left = eqCommA.right := congrArg Equation.right h
        rw [h'] at hu; simp [eqCommA, mulT, Grounding.groundTerm] at hu
  | app _ _ _ _ => simp [GroundCtx.fill] at hu

theorem reg1_commAtA_normal_maa :
    IsNormal (GroundOrderedStep {e | e ∈ [eqCommA]} magmaKBO.toTotalGroundOrder)
      (mulG (.const .a) (.const .a)) := by
  rintro v ⟨eq, heq, γ, c, hlt, hu, _⟩
  cases c with
  | hole =>
      simp only [GroundCtx.fill_hole] at hu
      rcases heq with h | h
      · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h; subst h
        simp only [eqCommA, mulT, mulG, Grounding.groundTerm, GroundTerm.app.injEq, heq_eq_eq, true_and] at hu
        have h1 : γ 0 = .const .a := by
          have := congrFun hu (⟨1, by decide⟩ : Fin 2)
          simpa [Grounding.groundTerm] using this.symm
        have hsame : γ.groundTerm eqCommA.right = γ.groundTerm eqCommA.left := by
          simp only [eqCommA, mulT, Grounding.groundTerm]
          congr 1; funext i; fin_cases i <;> simp [Grounding.groundTerm, h1]
        rw [hsame] at hlt
        exact magmaKBO.toTotalGroundOrder.irrefl _ hlt
      · simp only [Set.mem_ofPred_eq, List.mem_singleton] at h
        have heq_l : eq.left = eqCommA.right := congrArg Equation.right h
        have heq_r : eq.right = eqCommA.left := congrArg Equation.left h
        rw [heq_l] at hu hlt; rw [heq_r] at hlt
        simp only [eqCommA, mulT, mulG, Grounding.groundTerm, GroundTerm.app.injEq, heq_eq_eq, true_and] at hu
        have h0 : γ 0 = .const .a := by
          have := congrFun hu (⟨0, by decide⟩ : Fin 2)
          simpa [Grounding.groundTerm] using this.symm
        have hsame : γ.groundTerm eqCommA.left = γ.groundTerm eqCommA.right := by
          simp only [eqCommA, mulT, Grounding.groundTerm]
          congr 1; funext i; fin_cases i <;> simp [Grounding.groundTerm, h0]
        rw [hsame] at hlt
        exact magmaKBO.toTotalGroundOrder.irrefl _ hlt
  | app f args pos inner =>
      cases f
      simp only [GroundCtx.fill, mulG, GroundTerm.app.injEq, heq_eq_eq, true_and] at hu
      have hpos : inner.fill (γ.groundTerm eq.left) = .const .a := by
        have := congrFun hu pos
        fin_cases pos <;> simpa [Function.update_self] using this.symm
      exact reg1_commAtA_normal_a (inner.fill (γ.groundTerm eq.right))
        ⟨eq, heq, γ, inner, hlt, hpos.symm, rfl⟩

/-- **Full Certified Model of Mandatory Regression 1** (`m(a, X) = m(X, a), m(a, a) ≠ a`)
    proved end-to-end inside Lean's kernel via `historyFree_ordered_model_reduct`! -/
theorem reg1_commAtA_certified_model :
    let _ := termModelEqStructure {e | e ∈ [eqCommA]}
    let _ := (idInclusion magmaSig).reductStructure (TermModel {e | e ∈ [eqCommA]})
    Nonempty (TermModel {e | e ∈ [eqCommA]}) ∧
    Models [[Lit.pos (.inr (eqCommA.left, eqCommA.right))],
            [Lit.neg (.inr ((mulG (.const .a) (.const .a)).toTerm, (GroundTerm.const MagmaConst.a).toTerm))]]
      (TermModel {e | e ∈ [eqCommA]}) := by
  have hlift_t : ∀ t : Term magmaSig, (idInclusion magmaSig).liftTerm t = t := by
    intro t
    induction t with
    | var _ => rfl
    | const _ => rfl
    | app f ts ih =>
        simp only [SigInclusion.liftTerm, idInclusion, id_eq]
        congr 1; funext i; exact ih i
  have hlift_g : ∀ g : GroundTerm magmaSig, (idInclusion magmaSig).liftGround g = g := by
    intro g
    induction g with
    | const _ => rfl
    | app f args ih =>
        simp only [SigInclusion.liftGround, idInclusion, id_eq]
        congr 1; funext i; exact ih i
  simpa only [List.map_cons, List.map_nil, List.nil_append, List.cons_append] using
    historyFree_ordered_model_reduct (idInclusion magmaSig) Function.injective_id
      natDisjointVarSplit [eqCommA] magmaKBO.toReductionOrder (kboClosureSound magmaKBO)
      reg1_commAtA_all_cps_gj [eqCommA] [(mulG (.const .a) (.const .a), .const .a)]
      (by
        intro eq heq; simp only [List.mem_singleton] at heq; subst heq
        rw [hlift_t, hlift_t]; exact reg1_commAtA_open_axiom_gj)
      (by
        intro d hd; simp only [List.mem_singleton] at hd; subst hd
        rw [hlift_g, hlift_g]
        exact ⟨mulG (.const .a) (.const .a), .const .a, .refl, .refl,
          reg1_commAtA_normal_maa, reg1_commAtA_normal_a, by intro h; cases h⟩)
      ⟨.const .a⟩

end KernelReplays

end Mettapedia.Logic.SaturatedModels.OrderedCompletion
