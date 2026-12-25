module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Unfolding
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.FinCases

/-!
# Cyclic inductive justifications, finite derivations, and proof inhabitation

This module establishes the first semantic correspondence for definite Horn programs
over first-order term signatures:

1. **Three-way inductive correspondence (`deriv_iff_mem_least`, `mem_least_iff_goalInhabited`)**:
   For an arbitrary definite Horn program `prog` under the actual immediate consequence
   operator `T_P_LP (kbOf prog)`:
   * existence of a finite derivation tree `HornDeriv prog a`,
   * membership `a ∈ leastHerbrandModel (kbOf prog)`, and
   * inhabitation `GoalInhabited prog [] a` of the corresponding inductive goal under the
     empty hypothesis context
   coincide, with an explicit proof-relevant equivalence `HornDeriv prog a ≃ GoalProof prog [] a`
   and an explicit witness-multiplicity control (`two_distinct_derivations`) separating
   proof-relevant witnesses from propositional inhabitation.

2. **Global cyclic descent over finite integer-weighted obligation graphs**:
   For any finite graph `G` with integer weight deltas `Δ : Int`, every nonempty directed
   cycle has strictly negative total weight (`NoNonNegCycle G`) if and only if there exists
   a natural-valued scaled node potential `pot : V → ℕ` such that
   `(pot w : ℤ) + (M : ℤ) * Δ < (pot v : ℤ)` along every edge (`M = Fintype.card V + 1`),
   decided by an executable Bellman-Ford fixed-point procedure (`bellmanFordValid_iff_noNonNegCycle`).
   Consequently, no infinite branch can remain inside a single rank stratum without violating
   well-foundedness.

3. **Symbolic cyclic justification certificates (`CyclicCert`)**:
   Each obligation vertex covers a symbolic class of ground atoms `(r, qs, ss)` cut at depth `d`,
   supplies a linear-head clause `c ∈ prog`, a state assignment `qρ`, variable-sharing check
   `subbag (occA b) (occA c.head)` on equal-rank premises, and explicit back-link targets.
   Soundness constructs an explicit finite derivation tree `CyclicCert.extractDeriv` for
   every accepted ground atom, proving `A.interp ⊆ leastHerbrandModel (kbOf prog)`.

4. **Strict enlargement beyond one-step rank/size justification**:
   * `justCheck_embeds_cyclic` embeds `SaturationReadout.JustCheck` (constant zero potential).
   * `oscFamily (k : ℕ)` (`p₀(z)`, `p₀(s^{k+1}(x)) ← p₁(s^{2k+1}(x))`, `p₁(s^{2k+1}(x)) ← p₀(x)`)
     increases term weight by `+k` on the first edge and decreases by `-(2k+1)` on the return edge
     (net cycle delta `-(k+1) < 0`). It is certified by `CyclicCert` for every `k ≥ 1`
     (`oscFamily_cyclic_exact`), while `RegularLayer.Justified` fails for every predicate ranking
     `rank : Rel → ℕ` and every `k ≥ 1` (`oscFamily_not_oneStep_justified`).

5. **Refutations and limits**:
   * A self-cycle `p(x) ← p(x)` without base case (`cycle_closed_but_empty`).
   * Nullary clauses: acyclic chain accepted (`nullary_acyclic_certified`), zero-delta loop
     refuted (`nullary_cycle_empty`).
   * Nonlinear heads (`diag(x, x)`) and nonlinear bodies (`p(s(x)) ← q(x, x)`): explicit
     counterexamples separating sound rank-drop reuse from unsound equal-rank duplication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.SaturatedModels.SaturationReadout

universe u v w

/-! ## Section 1: Finite Derivation Trees, `μT`, and Inductive Goal Inhabitation -/

section DerivationAndInhabitation

variable {σ : LPSignature.{u, u, v, u}}

/-- Proof-relevant finite derivation trees for a definite Horn program `prog`. -/
inductive HornDeriv (prog : Program σ) : GroundAtom σ → Type (max u v) where
  | rule (c : Clause σ) (hc : c ∈ prog) (g : Grounding σ)
      (kids : ∀ b ∈ c.body, HornDeriv prog (g.groundAtom b)) :
      HornDeriv prog (g.groundAtom c.head)

/-- Height (maximum leaf-to-root rule depth) of a finite derivation tree. -/
noncomputable def HornDeriv.height {prog : Program σ} :
    {a : GroundAtom σ} → HornDeriv prog a → ℕ
  | _, .rule c _ _ kids =>
      1 + (c.body.attach.map fun x => (kids x.1 x.2).height).foldr max 0

/-- Node count (total rule applications) of a finite derivation tree. -/
noncomputable def HornDeriv.nodes {prog : Program σ} :
    {a : GroundAtom σ} → HornDeriv prog a → ℕ
  | _, .rule c _ _ kids =>
      1 + (c.body.attach.map fun x => (kids x.1 x.2).nodes).sum

/-- Proof-relevant inductive goal inhabitation under a finite hypothesis context `Γ`.
    Under `Γ = []`, inhabitants correspond canonically to `HornDeriv prog a`. -/
inductive GoalProof (prog : Program σ) (Γ : List (GroundAtom σ)) :
    GroundAtom σ → Type (max u v) where
  | hyp {a : GroundAtom σ} (h : a ∈ Γ) : GoalProof prog Γ a
  | apply (c : Clause σ) (hc : c ∈ prog) (g : Grounding σ)
      (kids : ∀ b ∈ c.body, GoalProof prog Γ (g.groundAtom b)) :
      GoalProof prog Γ (g.groundAtom c.head)

/-- Propositional goal inhabitation (erasing proof-term identity, cf. CwF inhabitation). -/
def GoalInhabited (prog : Program σ) (Γ : List (GroundAtom σ)) (a : GroundAtom σ) : Prop :=
  Nonempty (GoalProof prog Γ a)

/-- Embed a finite derivation tree into an empty-context goal proof. -/
def HornDeriv.toGoalProof {prog : Program σ} :
    {a : GroundAtom σ} → HornDeriv prog a → GoalProof prog [] a
  | _, .rule c hc g kids =>
      .apply c hc g (fun b hb => (kids b hb).toGoalProof)

/-- Extract a finite derivation tree from an empty-context goal proof. -/
def GoalProof.toHornDeriv {prog : Program σ} :
    {a : GroundAtom σ} → GoalProof prog [] a → HornDeriv prog a
  | _, .hyp h => False.elim (List.not_mem_nil h)
  | _, .apply c hc g kids =>
      .rule c hc g (fun b hb => (kids b hb).toHornDeriv)

theorem HornDeriv.toGoalProof_toHornDeriv {prog : Program σ} :
    ∀ {a : GroundAtom σ} (d : HornDeriv prog a), d.toGoalProof.toHornDeriv = d
  | _, .rule c hc g kids => by
      simp only [HornDeriv.toGoalProof, GoalProof.toHornDeriv]
      congr 1
      funext b hb
      exact HornDeriv.toGoalProof_toHornDeriv (kids b hb)

theorem GoalProof.toHornDeriv_toGoalProof {prog : Program σ} :
    ∀ {a : GroundAtom σ} (p : GoalProof prog [] a), p.toHornDeriv.toGoalProof = p
  | _, .hyp h => by cases h
  | _, .apply c hc g kids => by
      simp only [GoalProof.toHornDeriv, HornDeriv.toGoalProof]
      congr 1
      funext b hb
      exact GoalProof.toHornDeriv_toGoalProof (kids b hb)

/-- Proof-relevant equivalence between finite Horn derivation trees and empty-context
    goal inhabitants. -/
def hornDerivEquivGoalProof (prog : Program σ) (a : GroundAtom σ) :
    HornDeriv prog a ≃ GoalProof prog [] a where
  toFun := HornDeriv.toGoalProof
  invFun := GoalProof.toHornDeriv
  left_inv := HornDeriv.toGoalProof_toHornDeriv
  right_inv := GoalProof.toHornDeriv_toGoalProof

/-- Every finite derivation tree witnesses membership in `μ T_P`. -/
theorem mem_least_of_hornDeriv {prog : Program σ} {a : GroundAtom σ}
    (d : HornDeriv prog a) : a ∈ leastHerbrandModel (kbOf prog) := by
  induction d with
  | rule c hc g _ ih =>
      exact leastHerbrandModel_clause (kbOf prog) c hc g ih

/-- Conversely, every member of `μ T_P` admits a finite derivation tree. -/
theorem nonempty_hornDeriv_of_mem_least {prog : Program σ} {a : GroundAtom σ}
    (h : a ∈ leastHerbrandModel (kbOf prog)) : Nonempty (HornDeriv prog a) := by
  let I : Interpretation σ := { x | Nonempty (HornDeriv prog x) }
  have hmodel : isModel (kbOf prog) I := by
    rw [isModel, T_P_LP_le_iff]
    refine ⟨Set.empty_subset _, ?_⟩
    intro c g hc hbody
    have hk : ∀ b ∈ c.body, Nonempty (HornDeriv prog (g.groundAtom b)) := hbody
    classical
    exact ⟨HornDeriv.rule c hc g (fun b hb => Classical.choice (hk b hb))⟩
  exact leastHerbrandModel_is_least (kbOf prog) I hmodel h

/-- **Theorem (Inductive correspondence: `HornDeriv ↔ μT`)**:
    Finite derivability coincides with membership in the least Herbrand model. -/
theorem nonempty_hornDeriv_iff_mem_least (prog : Program σ) (a : GroundAtom σ) :
    Nonempty (HornDeriv prog a) ↔ a ∈ leastHerbrandModel (kbOf prog) :=
  ⟨fun ⟨d⟩ => mem_least_of_hornDeriv d, nonempty_hornDeriv_of_mem_least⟩

/-- **Theorem (Inductive correspondence: `μT ↔ GoalInhabited`)**:
    Membership in the least Herbrand model coincides with empty-context goal inhabitation. -/
theorem mem_least_iff_goalInhabited (prog : Program σ) (a : GroundAtom σ) :
    a ∈ leastHerbrandModel (kbOf prog) ↔ GoalInhabited prog [] a := by
  rw [← nonempty_hornDeriv_iff_mem_least]
  exact ⟨fun ⟨d⟩ => ⟨d.toGoalProof⟩, fun ⟨p⟩ => ⟨p.toHornDeriv⟩⟩

/-- Context weakening for goal proofs: adding assumptions preserves inhabitation. -/
def GoalProof.weaken {prog : Program σ} {Γ Γ' : List (GroundAtom σ)}
    (hsub : ∀ x ∈ Γ, x ∈ Γ') :
    {a : GroundAtom σ} → GoalProof prog Γ a → GoalProof prog Γ' a
  | _, .hyp h => .hyp (hsub _ h)
  | _, .apply c hc g kids => .apply c hc g (fun b hb => (kids b hb).weaken hsub)

/-- Cut elimination for goal proofs: discharging every hypothesis in `Γ` by a proof
    under `Δ` yields a proof under `Δ`. -/
def GoalProof.cut {prog : Program σ} {Γ Δ : List (GroundAtom σ)}
    (discharge : ∀ x ∈ Γ, GoalProof prog Δ x) :
    {a : GroundAtom σ} → GoalProof prog Γ a → GoalProof prog Δ a
  | _, .hyp h => discharge _ h
  | _, .apply c hc g kids => .apply c hc g (fun b hb => (kids b hb).cut discharge)

/-- Any ground atom in the `n`-th iterate of `T_P_LP` has a finite derivation of height ≤ `n`. -/
theorem exists_hornDeriv_height_of_iter {prog : Program σ} :
    ∀ (n : ℕ) {a : GroundAtom σ},
      a ∈ T_P_LP_iter (kbOf prog) n → ∃ d : HornDeriv prog a, d.height ≤ n
  | 0, _, ha => by cases ha
  | n + 1, a, ha => by
      simp only [T_P_LP_iter, T_P_LP, kbOf, Set.empty_union, Set.mem_ofPred_eq] at ha
      obtain ⟨c, g, hc, rfl, hbody⟩ := ha
      classical
      have hk : ∀ b ∈ c.body, ∃ d : HornDeriv prog (g.groundAtom b), d.height ≤ n :=
        fun b hb => exists_hornDeriv_height_of_iter n (hbody b hb)
      let kids : ∀ b ∈ c.body, HornDeriv prog (g.groundAtom b) :=
        fun b hb => Classical.choose (hk b hb)
      refine ⟨HornDeriv.rule c hc g kids, ?_⟩
      simp only [HornDeriv.height]
      suffices hfold : ∀ (bs : List (Atom σ)) (f : {b // b ∈ bs} → ℕ),
          (∀ x, f x ≤ n) → (bs.attach.map f).foldr max 0 ≤ n by
        have := hfold c.body (fun x => (kids x.1 x.2).height)
          (fun x => Classical.choose_spec (hk x.1 x.2))
        omega
      intro bs f hf
      induction bs with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.attach_cons, List.map_cons, List.foldr_cons, max_le_iff]
          refine ⟨hf ⟨hd, List.mem_cons_self⟩, ?_⟩
          have hmap : (tl.attach.map fun x => ⟨x.1, List.mem_cons_of_mem hd x.2⟩).map f =
              tl.attach.map (fun x => f ⟨x.1, List.mem_cons_of_mem hd x.2⟩) := by
            simp [List.map_map, Function.comp_def]
          rw [hmap]
          exact ih (fun x => f ⟨x.1, List.mem_cons_of_mem hd x.2⟩)
            (fun x => hf ⟨x.1, List.mem_cons_of_mem hd x.2⟩)

/-- Conversely, every finite derivation of height `h` lands in `T_P_LP_iter (kbOf prog) h`. -/
theorem mem_iter_of_hornDeriv {prog : Program σ} :
    ∀ {a : GroundAtom σ} (d : HornDeriv prog a),
      a ∈ T_P_LP_iter (kbOf prog) d.height
  | _, .rule c hc g kids => by
      simp only [HornDeriv.height]
      rw [Nat.add_comm 1]
      simp only [T_P_LP_iter, T_P_LP, kbOf, Set.empty_union, Set.mem_ofPred_eq]
      refine ⟨c, g, hc, rfl, fun b hb => ?_⟩
      have hkid := mem_iter_of_hornDeriv (kids b hb)
      have hle : (kids b hb).height ≤
          (c.body.attach.map fun x => (kids x.1 x.2).height).foldr max 0 := by
        have hmem : (kids b hb).height ∈
            c.body.attach.map (fun x => (kids x.1 x.2).height) :=
          List.mem_map.mpr ⟨⟨b, hb⟩, List.mem_attach _ _, rfl⟩
        clear hkid
        generalize c.body.attach.map (fun x => (kids x.1 x.2).height) = xs at hmem ⊢
        induction xs with
        | nil => cases hmem
        | cons x xs ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact le_max_left _ _
            · exact le_trans (ih hmem') (le_max_right _ _)
      exact T_P_LP_iter_mono (kbOf prog) _ _ hle hkid

/-- Proof-relevance control: two distinct clauses deriving the same ground atom yield
    two distinct `HornDeriv` inhabitants, whereas `GoalInhabited` collapses them. -/
theorem two_distinct_derivations :
    let sig0 : LPSignature.{0, 0, 0, 0} :=
      { constants := Bool, vars := Unit, relationSymbols := Unit, relationArity := fun _ => 0,
        functionSymbols := Empty, functionArity := Empty.elim }
    let a0 : Atom sig0 := ⟨(), Fin.elim0⟩
    let c1 : Clause sig0 := ⟨a0, []⟩
    let c2 : Clause sig0 := ⟨a0, [a0]⟩
    let prog : Program sig0 := [c1, c2]
    let g0 : Grounding sig0 := fun _ => .const true
    let d1 : HornDeriv prog (g0.groundAtom a0) :=
      HornDeriv.rule c1 (by simp [prog]) g0 (fun _ h => False.elim (List.not_mem_nil h))
    let d2 : HornDeriv prog (g0.groundAtom a0) :=
      HornDeriv.rule c2 (by simp [prog]) g0 (fun b hb => by
        simp only [c2, List.mem_singleton] at hb
        subst hb
        exact d1)
    d1 ≠ d2 ∧ d1.height = 1 ∧ d2.height = 2 := by
  intro sig0 a0 c1 c2 prog g0 d1 d2
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h1 : d1.height = 1 := by simp [d1, HornDeriv.height, c1]
    have h2 : d2.height = 2 := by simp [d2, d1, HornDeriv.height, c2, c1]
    rw [heq] at h1
    omega
  · simp [d1, HornDeriv.height, c1]
  · simp [d2, d1, HornDeriv.height, c2, c1]

end DerivationAndInhabitation

/-! ## Section 2: Finite Integer-Weighted Graphs, Negative Cycles, and Scaled Potentials -/

section WeightedGraph

/-- A finite directed graph whose edges carry signed integer weight changes `Δ : ℤ`. -/
structure WeightedGraph (V : Type*) where
  edges : List (V × V × ℤ)

namespace WeightedGraph

variable {V : Type*}

/-- Membership of a directed weighted edge `(u, v, Δ)` in `G`. -/
def HasEdge (G : WeightedGraph V) (u v : V) (Δ : ℤ) : Prop :=
  (u, v, Δ) ∈ G.edges

/-- A directed walk of length `n` from `u` to `v` with accumulated integer weight `w`. -/
inductive Walk (G : WeightedGraph V) : V → V → ℕ → ℤ → Prop where
  | nil (u : V) : Walk G u u 0 0
  | cons {u v z : V} {Δ w : ℤ} {n : ℕ}
      (he : G.HasEdge u v Δ) (hw : Walk G v z n w) :
      Walk G u z (n + 1) (Δ + w)

theorem Walk.append {G : WeightedGraph V} {u v z : V} {m n : ℕ} {w₁ w₂ : ℤ}
    (p : Walk G u v m w₁) (q : Walk G v z n w₂) :
    Walk G u z (m + n) (w₁ + w₂) := by
  induction p with
  | nil _ => simpa using q
  | cons he _ ih =>
      have := ih q
      simpa [Nat.succ_add, Int.add_assoc] using Walk.cons he this

/-- Global trace condition on a weighted graph: every nonempty directed cycle has
    strictly negative total weight (`w < 0`). -/
def NoNonNegCycle (G : WeightedGraph V) : Prop :=
  ∀ u n w, 0 < n → Walk G u u n w → w < 0

/-- Scaled natural-valued node potential: along every edge `(u, v, Δ)`,
    `pot v + M * Δ < pot u` (with positive scale `M`). -/
def ScaledPotentialValid (G : WeightedGraph V) (M : ℕ) (pot : V → ℕ) : Prop :=
  ∀ u v Δ, G.HasEdge u v Δ → (pot v : ℤ) + (M : ℤ) * Δ < (pot u : ℤ)

/-- Executable boolean check for a scaled node potential. -/
def checkPotential (G : WeightedGraph V) (M : ℕ) (pot : V → ℕ) : Bool :=
  G.edges.all fun e => decide ((pot e.2.1 : ℤ) + (M : ℤ) * e.2.2 < (pot e.1 : ℤ))

theorem checkPotential_iff (G : WeightedGraph V) (M : ℕ) (pot : V → ℕ) :
    G.checkPotential M pot = true ↔ G.ScaledPotentialValid M pot := by
  simp only [checkPotential, ScaledPotentialValid, HasEdge, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h u v Δ hm
    exact h (u, v, Δ) hm
  · rintro h ⟨u, v, Δ⟩ hm
    exact h u v Δ hm

/-- Telescoping bound along any walk under a valid scaled potential. -/
theorem ScaledPotentialValid.walk_bound {G : WeightedGraph V} {M : ℕ} {pot : V → ℕ}
    (hp : G.ScaledPotentialValid M pot) {u v : V} {n : ℕ} {w : ℤ}
    (hw : Walk G u v n w) :
    (pot v : ℤ) + (M : ℤ) * w + (n : ℤ) ≤ (pot u : ℤ) := by
  induction hw with
  | nil _ => omega
  | @cons u v z Δ w n he _ ih =>
      have h1 := hp u v Δ he
      have hmul : (M : ℤ) * (Δ + w) = (M : ℤ) * Δ + (M : ℤ) * w := Int.mul_add _ _ _
      omega

/-- Soundness of scaled potentials: any valid scaled potential (with `M > 0`) rules out
    every nonnegative cycle. -/
theorem noNonNegCycle_of_scaledPotential {G : WeightedGraph V} {M : ℕ} (_hM : 0 < M)
    {pot : V → ℕ} (hp : G.ScaledPotentialValid M pot) : G.NoNonNegCycle := by
  intro u n w hn hw
  have hb := hp.walk_bound hw
  have hmw : (M : ℤ) * w < 0 := by omega
  by_contra hge
  push Not at hge
  have hnn : 0 ≤ (M : ℤ) * w := Int.mul_nonneg (Int.natCast_nonneg M) hge
  omega

/-! ### Completeness via Bellman-Ford Relaxation (`NoNonNegCycle → ∃ pot`) -/

/-- One Bellman-Ford relaxation step maximizing outgoing scaled weights `M * Δ + 1 + dist v`. -/
def relaxStep [DecidableEq V] (G : WeightedGraph V) (M : ℕ) (d : V → ℕ) (u : V) : ℕ :=
  G.edges.foldl
    (fun acc e =>
      if e.1 = u then
        let cand : ℤ := (d e.2.1 : ℤ) + (M : ℤ) * e.2.2 + 1
        max acc cand.toNat
      else acc)
    (d u)

/-- `k`-step iterated Bellman-Ford potential starting from `0`. -/
def bfPotential [DecidableEq V] (G : WeightedGraph V) (M : ℕ) : ℕ → (V → ℕ)
  | 0 => fun _ => 0
  | k + 1 => relaxStep G M (bfPotential G M k)

theorem foldl_max_ge {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a tl ih =>
      exact le_trans (le_max_left _ _) (ih _)

theorem foldl_max_mem {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) {a : α} (ha : a ∈ l) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_trans (le_max_right _ _) (foldl_max_ge tl f _)
      · exact ih _ ha'

theorem foldl_max_le {α : Type*} (l : List α) (f : α → ℕ) (init bound : ℕ)
    (hinit : init ≤ bound) (hmem : ∀ a ∈ l, f a ≤ bound) :
    l.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact max_le hinit (hmem hd List.mem_cons_self)
      · intro a ha; exact hmem a (List.mem_cons_of_mem hd ha)

theorem relaxStep_ge [DecidableEq V] (G : WeightedGraph V) (M : ℕ) (d : V → ℕ) (u : V) :
    d u ≤ relaxStep G M d u := by
  unfold relaxStep
  have h := foldl_max_ge G.edges
    (fun e => if e.1 = u then ((d e.2.1 : ℤ) + (M : ℤ) * e.2.2 + 1).toNat else 0) (d u)
  -- Directly verify by list induction
  clear h
  suffices ∀ (es : List (V × V × ℤ)) (init : ℕ),
      init ≤ es.foldl (fun acc e =>
        if e.1 = u then max acc ((d e.2.1 : ℤ) + (M : ℤ) * e.2.2 + 1).toNat else acc) init by
    exact this G.edges (d u)
  intro es init
  induction es generalizing init with
  | nil => exact le_rfl
  | cons e tl ih =>
      simp only [List.foldl_cons]
      split
      · exact le_trans (le_max_left _ _) (ih _)
      · exact ih _

theorem relaxStep_edge_le [DecidableEq V] (G : WeightedGraph V) (M : ℕ) (d : V → ℕ)
    {u v : V} {Δ : ℤ} (he : G.HasEdge u v Δ) :
    ((d v : ℤ) + (M : ℤ) * Δ + 1).toNat ≤ relaxStep G M d u := by
  unfold relaxStep
  have haux : ∀ (es : List (V × V × ℤ)) (init : ℕ),
      (u, v, Δ) ∈ es →
      ((d v : ℤ) + (M : ℤ) * Δ + 1).toNat ≤
        es.foldl (fun acc e =>
          if e.1 = u then max acc ((d e.2.1 : ℤ) + (M : ℤ) * e.2.2 + 1).toNat else acc) init := by
    intro es init hm
    induction es generalizing init with
    | nil => cases hm
    | cons e tl ih =>
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp only [↓reduceIte]
          have hge : ∀ (es' : List (V × V × ℤ)) (acc : ℕ),
              acc ≤ es'.foldl (fun acc e =>
                if e.1 = u then max acc ((d e.2.1 : ℤ) + (M : ℤ) * e.2.2 + 1).toNat else acc) acc := by
            intro es' acc
            induction es' generalizing acc with
            | nil => exact le_rfl
            | cons e' tl' ih' =>
                simp only [List.foldl_cons]
                split
                · exact le_trans (le_max_left _ _) (ih' _)
                · exact ih' _
          exact le_trans (le_max_right _ _) (hge tl _)
        · exact ih _ hm'
  exact haux G.edges (d u) he

theorem relaxStep_witness [DecidableEq V] (G : WeightedGraph V) (M : ℕ) (d : V → ℕ) (u : V) :
    relaxStep G M d u = d u ∨
      ∃ v Δ, G.HasEdge u v Δ ∧
        relaxStep G M d u = ((d v : ℤ) + (M : ℤ) * Δ + 1).toNat := by
  unfold relaxStep
  suffices ∀ (es : List (V × V × ℤ)) (init : ℕ),
      (init = d u ∨ ∃ v Δ, G.HasEdge u v Δ ∧ init = ((d v : ℤ) + (M : ℤ) * Δ + 1).toNat) →
      (∀ e ∈ es, e ∈ G.edges) →
      let res := es.foldl (fun acc e =>
        if e.1 = u then max acc ((d e.2.1 : ℤ) + (M : ℤ) * e.2.2 + 1).toNat else acc) init
      res = d u ∨ ∃ v Δ, G.HasEdge u v Δ ∧ res = ((d v : ℤ) + (M : ℤ) * Δ + 1).toNat by
    exact this G.edges (d u) (Or.inl rfl) (fun _ h => h)
  intro es init hinit hsub
  induction es generalizing init with
  | nil => exact hinit
  | cons e tl ih =>
      simp only [List.foldl_cons]
      apply ih
      · split
        · rename_i heq
          by_cases hle : init ≤ ((d e.2.1 : ℤ) + (M : ℤ) * e.2.2 + 1).toNat
          · right
            refine ⟨e.2.1, e.2.2, ?_, max_eq_right hle⟩
            have hm := hsub e List.mem_cons_self
            rcases e with ⟨u', v', Δ'⟩
            simp only at heq hm ⊢
            subst heq
            exact hm
          · rw [max_eq_left (Nat.le_of_not_ge hle)]
            exact hinit
        · exact hinit
      · intro x hx; exact hsub x (List.mem_cons_of_mem e hx)

/-- Every value `bfPotential G M k u` is witnessed either by `0` (empty walk) or by a
    real walk of length `m ≤ k` with scaled weight `M * w + m = bfPotential G M k u`. -/
theorem bfPotential_has_walk [DecidableEq V] (G : WeightedGraph V) (M : ℕ) :
    ∀ (k : ℕ) (u : V),
      bfPotential G M k u = 0 ∨
        ∃ v m w, m ≤ k ∧ Walk G u v m w ∧
          (bfPotential G M k u : ℤ) = (M : ℤ) * w + (m : ℤ)
  | 0, _ => Or.inl rfl
  | k + 1, u => by
      simp only [bfPotential]
      rcases relaxStep_witness G M (bfPotential G M k) u with heq | ⟨v, Δ, he, heq⟩
      · rw [heq]
        rcases bfPotential_has_walk G M k u with h0 | ⟨v, m, w, hmk, hw, hval⟩
        · exact Or.inl h0
        · exact Or.inr ⟨v, m, w, Nat.le_succ_of_le hmk, hw, hval⟩
      · rw [heq]
        by_cases hpos : (bfPotential G M k v : ℤ) + (M : ℤ) * Δ + 1 ≤ 0
        · left
          exact Int.toNat_of_nonpos hpos
        · push Not at hpos
          have htoNat : (((bfPotential G M k v : ℤ) + (M : ℤ) * Δ + 1).toNat : ℤ) =
              (bfPotential G M k v : ℤ) + (M : ℤ) * Δ + 1 :=
            Int.toNat_of_nonneg (by omega)
          rcases bfPotential_has_walk G M k v with h0 | ⟨z, m, w, hmk, hw, hval⟩
          · right
            refine ⟨v, 1, Δ, by omega, by simpa using Walk.cons he (Walk.nil v), ?_⟩
            rw [htoNat, h0]
            omega
          · right
            refine ⟨z, m + 1, Δ + w, by omega, Walk.cons he hw, ?_⟩
            rw [htoNat, hval]
            have hmul : (M : ℤ) * (Δ + w) = (M : ℤ) * Δ + (M : ℤ) * w := Int.mul_add _ _ _
            omega

/-- Any walk of length `n` has a vertex sequence of `n + 1` vertices. -/
private theorem walk_exists_list {G : WeightedGraph V} {u v : V} {n : ℕ} {w : ℤ}
    (hw : Walk G u v n w) :
    ∃ (vs : List V) (ws : List ℤ) (hvl : vs.length = n + 1) (hwl : ws.length = n),
      vs.head? = some u ∧ vs.getLast? = some v ∧
      ws.sum = w ∧
      ∀ (i : ℕ) (hi : i < n),
        G.HasEdge (vs[i]'(by omega)) (vs[i + 1]'(by omega)) (ws[i]'(by omega)) := by
  induction hw with
  | nil u =>
      exact ⟨[u], [], rfl, rfl, rfl, rfl, rfl, fun i hi => by omega⟩
  | @cons u v z Δ w n he _ ih =>
      obtain ⟨vs, ws, hvl, hwl, hhd, hlast, hsum, hedges⟩ := ih
      refine ⟨u :: vs, Δ :: ws, by simp [hvl], by simp [hwl], rfl, ?_, by simp [hsum], ?_⟩
      · cases vs with
        | nil => simp at hvl
        | cons a tl => simpa using hlast
      · intro i hi
        cases i with
        | zero =>
            cases vs with
            | nil => simp at hvl
            | cons a tl =>
                simp only [List.head?_cons, Option.some.injEq] at hhd
                subst hhd
                simpa using he
        | succ j =>
            simpa using hedges j (by omega)

/-- Reassemble a sub-slice `[i, j]` of a walk's vertex/weight lists into a `Walk`. -/
private theorem walk_of_slice {G : WeightedGraph V} {vs : List V} {ws : List ℤ}
    (hvl : vs.length = ws.length + 1)
    (hedges : ∀ (k : ℕ) (hk : k < ws.length),
      G.HasEdge (vs[k]'(by omega)) (vs[k + 1]'(by omega)) (ws[k]'hk)) :
    ∀ (d i : ℕ) (h : i + d ≤ ws.length),
      Walk G (vs[i]'(by omega)) (vs[i + d]'(by omega)) d
        ((ws.drop i).take d).sum
  | 0, i, h => by simp; exact Walk.nil _
  | d + 1, i, h => by
      have hi : i < ws.length := by omega
      have htail := walk_of_slice hvl hedges d (i + 1) (by omega)
      have hdrop : (ws.drop i).take (d + 1) = ws[i]'hi :: (ws.drop (i + 1)).take d := by
        rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]
      rw [hdrop, List.sum_cons]
      have he := hedges i hi
      have hidx : i + 1 + d = i + (d + 1) := by omega
      simpa [hidx] using Walk.cons he htail

/-- Under `NoNonNegCycle` with `M = Fintype.card V + 1`, every walk of length `> |V|` can be
    shortened by excising a repeated-vertex cycle without decreasing `M * w + len`. -/
theorem shorten_walk [Fintype V] [DecidableEq V] {G : WeightedGraph V}
    (hnc : G.NoNonNegCycle) :
    ∀ (m : ℕ) {u v : V} {w : ℤ}, Walk G u v m w →
      ∃ m' w', m' ≤ Fintype.card V ∧ Walk G u v m' w' ∧
        (Fintype.card V + 1 : ℤ) * w + (m : ℤ) ≤
          (Fintype.card V + 1 : ℤ) * w' + (m' : ℤ) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro u v w hw
      by_cases hle : m ≤ Fintype.card V
      · exact ⟨m, w, hle, hw, le_rfl⟩
      · push Not at hle
        obtain ⟨vs, ws, hvl, hwl, hhd, hlast, hsum, hedges⟩ := walk_exists_list hw
        -- Look at the first `|V| + 1` vertices (indices `0 . |V|`). By pigeonhole, two coincide.
        let f : Fin (Fintype.card V + 1) → V := fun i => vs[i.val]'(by omega)
        have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
          simp
        obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        -- Order `a < b ≤ |V|` with `vs[a] = vs[b]`
        have hab : ∃ (a b : ℕ) (hlt : a < b) (hbCard : b ≤ Fintype.card V),
            vs[a]'(by omega) = vs[b]'(by omega) := by
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ⟨i.val, j.val, hlt, by omega, hij⟩
          · exact ⟨j.val, i.val, hgt, by omega, hij.symm⟩
        obtain ⟨a, b, hlt, hbCard, hveq⟩ := hab
        have hhedges' : ∀ (k : ℕ) (hk : k < ws.length),
            G.HasEdge (vs[k]'(by omega)) (vs[k + 1]'(by omega)) (ws[k]'hk) := by
          intro k hk; exact hedges k (by omega)
        have hw_pref := walk_of_slice (by omega : vs.length = ws.length + 1) hhedges' a 0 (by omega)
        have hw_cyc := walk_of_slice (by omega : vs.length = ws.length + 1) hhedges' (b - a) a (by omega)
        have hw_suff := walk_of_slice (by omega : vs.length = ws.length + 1) hhedges' (ws.length - b) b (by omega)
        -- Normalize endpoints
        have hu0 : vs[0]'(by omega) = u := by
          cases vs with
          | nil => simp at hvl
          | cons x tl => simp only [List.head?_cons, Option.some.injEq] at hhd; exact hhd
        have hvEnd : vs[ws.length]'(by omega) = v := by
          have hne_vs : vs ≠ [] := by intro h; simp [h] at hvl
          have hgl := List.getLast?_eq_some_getLast hne_vs
          rw [hlast] at hgl
          have hlast_eq : vs.getLast hne_vs = v := Option.some.inj hgl.symm
          rw [List.getLast_eq_getElem] at hlast_eq
          have hlen_sub : vs.length - 1 = ws.length := by omega
          simpa [hlen_sub] using hlast_eq
        have hab_eq : a + (b - a) = b := by omega
        have hbend : b + (ws.length - b) = ws.length := by omega
        -- The middle slice is a nonempty cycle of length `b - a ≤ |V|`.
        have hcyc_walk : Walk G (vs[a]'(by omega)) (vs[a]'(by omega)) (b - a)
            ((ws.drop a).take (b - a)).sum := by
          have h1 : vs[a + (b - a)]'(by omega) = vs[a]'(by omega) := by
            simpa [hab_eq] using hveq.symm
          exact h1 ▸ hw_cyc
        have hcyc_neg : ((ws.drop a).take (b - a)).sum < 0 :=
          hnc _ (b - a) _ (by omega) hcyc_walk
        -- Concatenate prefix and suffix into a strictly shorter walk of length `m - (b - a)`
        have hpref' : Walk G u (vs[a]'(by omega)) a (ws.take a).sum := by
          simpa [hu0] using hw_pref
        have hsuff' : Walk G (vs[a]'(by omega)) v (ws.length - b) (ws.drop b).sum := by
          have htake_all : (ws.drop b).take (ws.length - b) = ws.drop b :=
            List.take_of_length_le (by simp)
          have h1 : vs[b + (ws.length - b)]'(by omega) = v := by simpa [hbend] using hvEnd
          rw [htake_all] at hw_suff
          rw [← hveq] at hw_suff
          exact h1 ▸ hw_suff
        have hshort : Walk G u v (a + (ws.length - b)) ((ws.take a).sum + (ws.drop b).sum) :=
          hpref'.append hsuff'
        -- Weight partition: `ws.sum = (ws.take a).sum + ((ws.drop a).take (b - a)).sum + (ws.drop b).sum`
        have hws_split : ws = ws.take a ++ (ws.drop a).take (b - a) ++ ws.drop b := by
          have h1 : ws.take a ++ ws.drop a = ws := List.take_append_drop a ws
          have h2 : (ws.drop a).take (b - a) ++ (ws.drop a).drop (b - a) = ws.drop a :=
            List.take_append_drop (b - a) (ws.drop a)
          have h3 : (ws.drop a).drop (b - a) = ws.drop b := by
            rw [List.drop_drop, hab_eq]
          rw [h3] at h2
          rw [List.append_assoc, h2, h1]
        have hsum_eq : w = (ws.take a).sum + ((ws.drop a).take (b - a)).sum + (ws.drop b).sum := by
          rw [← hsum]
          conv_lhs => rw [hws_split]
          simp [List.sum_append, Int.add_assoc]
        -- Since cycle length `b - a ≤ |V| < |V| + 1` and cycle weight `≤ -1`,
        -- `(card V + 1) * cyc_w + (b - a) ≤ -(card V + 1) + card V = -1 < 0`.
        have hlen_lt : a + (ws.length - b) < m := by omega
        obtain ⟨m', w', hm'le, hw', hbound'⟩ := ih (a + (ws.length - b)) hlen_lt hshort
        refine ⟨m', w', hm'le, hw', ?_⟩
        have hM : (Fintype.card V + 1 : ℤ) * ((ws.drop a).take (b - a)).sum + ((b - a : ℕ) : ℤ) ≤ 0 := by
          have h1 : ((ws.drop a).take (b - a)).sum ≤ -1 := by omega
          have h2 : (Fintype.card V + 1 : ℤ) * ((ws.drop a).take (b - a)).sum ≤ -(Fintype.card V + 1 : ℤ) := by
            nlinarith
          have h3 : ((b - a : ℕ) : ℤ) ≤ (Fintype.card V : ℤ) := by omega
          omega
        have hstep_le :
            (Fintype.card V + 1 : ℤ) * w + (m : ℤ) ≤
              (Fintype.card V + 1 : ℤ) * ((ws.take a).sum + (ws.drop b).sum) +
                ((a + (ws.length - b) : ℕ) : ℤ) := by
          have hm_eq : (m : ℤ) = ((a + (ws.length - b) : ℕ) : ℤ) + ((b - a : ℕ) : ℤ) := by omega
          rw [hsum_eq, hm_eq]
          nlinarith
        exact le_trans hstep_le hbound'

/-- Every walk of length `≤ k` is bounded above by `bfPotential G M k`. -/
theorem walk_le_bfPotential [DecidableEq V] (G : WeightedGraph V) (M : ℕ) :
    ∀ (k : ℕ) {u v : V} {m : ℕ} {w : ℤ},
      m ≤ k → Walk G u v m w →
      (M : ℤ) * w + (m : ℤ) ≤ (bfPotential G M k u : ℤ)
  | 0, u, v, m, w, hm, hw => by
      have hm0 : m = 0 := by omega
      subst hm0
      cases hw
      simp [bfPotential]
  | k + 1, u, v, m, w, hm, hw => by
      cases hw with
      | nil _ => simp
      | @cons u v z Δ w' m' he hw' =>
          have hih := walk_le_bfPotential G M k (by omega : m' ≤ k) hw'
          have hrel := relaxStep_edge_le G M (bfPotential G M k) he
          have hmul : (M : ℤ) * (Δ + w') = (M : ℤ) * Δ + (M : ℤ) * w' := Int.mul_add _ _ _
          have hcast : (bfPotential G M k v : ℤ) + (M : ℤ) * Δ + 1 ≤
              (((bfPotential G M k v : ℤ) + (M : ℤ) * Δ + 1).toNat : ℤ) :=
            Int.self_le_toNat _
          have hrel_int : (((bfPotential G M k v : ℤ) + (M : ℤ) * Δ + 1).toNat : ℤ) ≤
              (bfPotential G M (k + 1) u : ℤ) := by
            exact Int.ofNat_le.mpr hrel
          omega

/-- **Completeness of Bellman-Ford scaled potentials**:
    Under `NoNonNegCycle`, the `|V|`-step Bellman-Ford potential `bfPotential G (|V| + 1) |V|`
    is a valid scaled potential. -/
theorem bfPotential_valid_of_noNonNegCycle [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (hnc : G.NoNonNegCycle) :
    G.ScaledPotentialValid (Fintype.card V + 1)
      (bfPotential G (Fintype.card V + 1) (Fintype.card V)) := by
  let M := Fintype.card V + 1
  let N := Fintype.card V
  let pot := bfPotential G M N
  -- First show `relaxStep G M pot u ≤ pot u` for every `u`.
  have hfix : ∀ u, relaxStep G M pot u ≤ pot u := by
    intro u
    have hsucc : relaxStep G M pot u = bfPotential G M (N + 1) u := rfl
    rw [hsucc]
    rcases bfPotential_has_walk G M (N + 1) u with h0 | ⟨v, m, w, _, hw, hval⟩
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨m', w', hm'le, hw', hbound⟩ := shorten_walk hnc m hw
      have hle := walk_le_bfPotential G M N hm'le hw'
      have hint : (bfPotential G M (N + 1) u : ℤ) ≤ (pot u : ℤ) := by
        rw [hval]
        exact le_trans hbound hle
      exact Int.ofNat_le.mp hint
  intro u v Δ he
  have hrel := relaxStep_edge_le G M pot he
  have hle := le_trans hrel (hfix u)
  have hcast : (pot v : ℤ) + (M : ℤ) * Δ + 1 ≤ (((pot v : ℤ) + (M : ℤ) * Δ + 1).toNat : ℤ) :=
    Int.self_le_toNat _
  have hle_int : (((pot v : ℤ) + (M : ℤ) * Δ + 1).toNat : ℤ) ≤ (pot u : ℤ) :=
    Int.ofNat_le.mpr hle
  change (pot v : ℤ) + (M : ℤ) * Δ < (pot u : ℤ)
  omega

/-- Executable finite decision procedure for `NoNonNegCycle` via Bellman-Ford scaled potentials. -/
def decideNoNonNegCycle [Fintype V] [DecidableEq V] (G : WeightedGraph V) : Bool :=
  G.checkPotential (Fintype.card V + 1)
    (bfPotential G (Fintype.card V + 1) (Fintype.card V))

/-- **Theorem (Global cycle-descent characterization & executable decision)**:
    On any finite integer-weighted graph `G`, all three coincide:
    1. `decideNoNonNegCycle G = true` (executable Bellman-Ford check),
    2. existence of a scaled potential `pot : V → ℕ`,
    3. `G.NoNonNegCycle` (every nonempty directed cycle has strictly negative weight). -/
theorem decideNoNonNegCycle_iff [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.decideNoNonNegCycle = true ↔ G.NoNonNegCycle := by
  rw [decideNoNonNegCycle, checkPotential_iff]
  constructor
  · exact noNonNegCycle_of_scaledPotential (Nat.succ_pos _)
  · exact bfPotential_valid_of_noNonNegCycle

theorem exists_scaledPotential_iff_noNonNegCycle [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) :
    (∃ pot : V → ℕ, G.ScaledPotentialValid (Fintype.card V + 1) pot) ↔ G.NoNonNegCycle := by
  constructor
  · rintro ⟨pot, hp⟩
    exact noNonNegCycle_of_scaledPotential (Nat.succ_pos _) hp
  · intro hnc
    exact ⟨bfPotential G (Fintype.card V + 1) (Fintype.card V),
      bfPotential_valid_of_noNonNegCycle hnc⟩

/-- Global trace theorem on infinite branches: under `NoNonNegCycle` (or a valid scaled
    potential), no infinite path `(v₀, a₀) → (v₁, a₁) → ...` of nonnegative ground weights
    can satisfy `a_{k+1} ≤ a_k + Δ_k` along edges of `G`. -/
theorem no_infinite_branch_of_scaledPotential {G : WeightedGraph V} {M : ℕ} (_hM : 0 < M)
    {pot : V → ℕ} (hp : G.ScaledPotentialValid M pot)
    (path : ℕ → V) (weights : ℕ → ℕ)
    (hstep : ∀ i, ∃ Δ, G.HasEdge (path i) (path (i + 1)) Δ ∧
      (weights (i + 1) : ℤ) ≤ (weights i : ℤ) + Δ) : False := by
  let measure : ℕ → ℕ := fun i => M * weights i + pot (path i)
  have hdec : ∀ i, measure (i + 1) < measure i := by
    intro i
    obtain ⟨Δ, he, hw⟩ := hstep i
    have hpot := hp (path i) (path (i + 1)) Δ he
    have hmul : (M : ℤ) * (weights (i + 1) : ℤ) ≤ (M : ℤ) * ((weights i : ℤ) + Δ) :=
      Int.mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg M)
    have hdist : (M : ℤ) * ((weights i : ℤ) + Δ) = (M : ℤ) * (weights i : ℤ) + (M : ℤ) * Δ :=
      Int.mul_add _ _ _
    have hlt : (measure (i + 1) : ℤ) < (measure i : ℤ) := by
      simp only [measure]
      push_cast
      omega
    exact Int.ofNat_lt.mp hlt
  have hbound : ∀ i, measure i + i ≤ measure 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
        have := hdec i
        omega
  have := hbound (measure 0 + 1)
  omega

end WeightedGraph
end WeightedGraph

/-! ## Section 3: Symbolic Cyclic Justification Certificates for Horn Programs -/

section SymbolicCyclicJustification

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w}
variable [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable [DecidableEq σ.vars] [DecidableEq σ.relationSymbols]

/-- A symbolic obligation vertex in a finite cyclic justification graph:
    predicate `rel`, accepted state tuple `qs`, and cut-term shapes `ss` at depth `depth`. -/
structure SymOblig (σ : LPSignature.{u, u, v, u}) (Q : Type w) where
  rel : σ.relationSymbols
  qs : Fin (σ.relationArity rel) → Q
  depth : ℕ
  ss : Fin (σ.relationArity rel) → Shape σ Q

/-- A ground atom `a` is matched by symbolic obligation `u` when its predicate, bottom-up
    argument states, and depth-`u.depth` cut shapes coincide with `u`. -/
def SymOblig.Matches (A : DTA σ Q) (u : SymOblig σ Q) (a : GroundAtom σ) : Prop :=
  ∃ h : a.symbol = u.rel,
    (∀ i, A.evalGround (a.args i) = u.qs (Fin.cast (congrArg σ.relationArity h) i)) ∧
    (∀ i, trunc A u.depth (a.args i) = u.ss (Fin.cast (congrArg σ.relationArity h) i))

/-- Local symbolic clause check at one obligation `u`:
    * linear head matching `u.rel` and `u.ss` under `qρ`,
    * every body atom `b` is accepted by `A` under `qρ` with inhabited variables,
    * every equal-rank body atom satisfies variable-sharing `subbag (occA b) (occA c.head)`,
    * no body atom increases predicate rank (`rank b.symbol ≤ rank c.head.symbol`). -/
def cyclicPremiseOK (A : DTA σ Q) (R : Reps A) (rank : σ.relationSymbols → ℕ)
    (c : Clause σ) (qρ : σ.vars → Q) (b : Atom σ) : Bool :=
  acceptsAt A qρ b &&
  (occA b).all (fun x => decide (R.Inh (qρ x))) &&
  (decide (rank b.symbol < rank c.head.symbol) ||
    (decide (rank b.symbol = rank c.head.symbol) && subbag (occA b) (occA c.head)))

def cyclicCaseOK (A : DTA σ Q) (R : Reps A) (rank : σ.relationSymbols → ℕ)
    (c : Clause σ) (u : SymOblig σ Q) (qρ : σ.vars → Q) : Bool :=
  decide (occA c.head).Nodup &&
  (if h : c.head.symbol = u.rel then
    (List.finRange _).all fun i =>
      agrees A qρ (c.head.args i) (u.ss (Fin.cast (congrArg σ.relationArity h) i))
  else false) &&
  c.body.all (cyclicPremiseOK A R rank c qρ)

/-- A finite symbolic cyclic justification certificate over vertices `V`:
    * `oblig v` assigns each vertex a symbolic obligation,
    * `cover` ensures every accepted ground atom matches some vertex `v : V`,
    * `clause v`, `qρ v` give a locally checked linear clause instance for `oblig v`,
    * `backLinks v b` lists the equal-rank target vertices that cover every ground realization
      of premise `b` from `v`,
    * `pot : V → ℕ` (with scale `M = Fintype.card V + 1`) certifies global cyclic descent across
      every equal-rank back-link edge `(v, w, (nsymA b : ℤ) - (nsymA (clause v).head : ℤ))`. -/
structure CyclicCert (A : DTA σ Q) (R : Reps A) (F : Finite σ Q)
    (prog : Program σ) (rank : σ.relationSymbols → ℕ) (V : Type*) [Fintype V] where
  oblig : V → SymOblig σ Q
  clause : V → Clause σ
  qρ : V → (σ.vars → Q)
  clause_mem : ∀ v, clause v ∈ prog
  local_ok : ∀ v, cyclicCaseOK A R rank (clause v) (oblig v) (qρ v) = true
  cover : ∀ a ∈ A.interp, ∃ v : V, (oblig v).Matches A a
  /-- Equal-rank back-link edge relation `edge v b w`: `w` may be entered from `v` via
      equal-rank premise `b ∈ (clause v).body`. -/
  backLink : V → Atom σ → V → Prop
  backLink_cover : ∀ (v : V) (g : Grounding σ),
    (oblig v).Matches A (g.groundAtom (clause v).head) →
    (∀ x ∈ occA (clause v).head, A.evalGround (g x) = qρ v x) →
    (∀ b ∈ (clause v).body, ∀ x ∈ occA b, A.evalGround (g x) = qρ v x) →
    ∀ b ∈ (clause v).body, rank b.symbol = rank (clause v).head.symbol →
      ∃ w : V, backLink v b w ∧ (oblig w).Matches A (g.groundAtom b)
  /-- Positive scale `M` and node potential `pot : V → ℕ` enforcing strict composite descent
      on every equal-rank back-link edge. -/
  scale : ℕ
  scale_pos : 0 < scale
  pot : V → ℕ
  pot_valid : ∀ (v : V) (b : Atom σ), b ∈ (clause v).body →
    rank b.symbol = rank (clause v).head.symbol →
    ∀ (w : V), backLink v b w →
      (pot w : ℤ) + (scale : ℤ) * ((nsymA b : ℤ) - (nsymA (clause v).head : ℤ)) < (pot v : ℤ)

namespace CyclicCert

/-- Ground well-founded measure `(rank a.symbol, scale * aweight a + pot v)` on pairs `(v, a)`. -/
def gmeasure {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ} {V : Type*} [Fintype V]
    (C : CyclicCert A R F prog rank V) (p : V × GroundAtom σ) : ℕ ×ₗ ℕ :=
  toLex (rank p.2.symbol, C.scale * aweight p.2 + C.pot p.1)

/-- **Constructive derivation extraction from a cyclic justification certificate**:
    For every vertex `v` and every accepted ground atom `a` matching `C.oblig v`,
    constructs an explicit finite derivation tree `HornDeriv prog a`. -/
noncomputable def extractDerivAt {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ} {V : Type*} [Fintype V]
    (C : CyclicCert A R F prog rank V) :
    (p : V × GroundAtom σ) → p.2 ∈ A.interp → (C.oblig p.1).Matches A p.2 →
      HornDeriv prog p.2 := by
  let wf : WellFounded (fun x y : V × GroundAtom σ => C.gmeasure x < C.gmeasure y) :=
    InvImage.wf C.gmeasure wellFounded_lt
  refine wf.fix (C := fun p => p.2 ∈ A.interp → (C.oblig p.1).Matches A p.2 → HornDeriv prog p.2) ?_
  intro ⟨v, a⟩ ih ha hmatch
  have hok := C.local_ok v
  simp only [cyclicCaseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlin, hhead⟩, hbody⟩ := hok
  have hsym_a : a.symbol = (C.oblig v).rel := by
    obtain ⟨h, _, _⟩ := hmatch; exact h
  have hqs_a : ∀ i, A.evalGround (a.args i) =
      (C.oblig v).qs (Fin.cast (congrArg σ.relationArity hsym_a) i) := by
    obtain ⟨_, h, _⟩ := hmatch; exact h
  have hss_a : ∀ i, trunc A (C.oblig v).depth (a.args i) =
      (C.oblig v).ss (Fin.cast (congrArg σ.relationArity hsym_a) i) := by
    obtain ⟨_, _, h⟩ := hmatch; exact h
  split at hhead
  · rename_i hsym_c
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hhead
    -- Unify `a.symbol` and `(C.clause v).head.symbol` via `u.rel`
    have hsym_eq : (C.clause v).head.symbol = a.symbol := hsym_c.trans hsym_a.symm
    rcases a with ⟨r_a, args_a⟩
    dsimp only at hsym_a hsym_eq hqs_a hss_a
    subst hsym_eq
    have hhead_agrees : ∀ i,
        agrees A (C.qρ v) ((C.clause v).head.args i) (trunc A (C.oblig v).depth (args_a i)) = true := by
      intro i
      have hi1 := hhead i
      have hi2 := hss_a i
      have hcast : Fin.cast (congrArg σ.relationArity hsym_c) i =
          Fin.cast (congrArg σ.relationArity hsym_a) i := by
        ext; rfl
      rw [hcast] at hi1
      rwa [hi2]
    have parts : ∀ i, ∃ g : Grounding σ,
        g.groundTerm ((C.clause v).head.args i) = args_a i ∧
        ∀ x ∈ occ ((C.clause v).head.args i), A.evalGround (g x) = C.qρ v x :=
      fun i => agrees_trunc A (C.qρ v) F.ground ((C.clause v).head.args i) (C.oblig v).depth
        (args_a i) (nodup_part hlin i) (hhead_agrees i)
    classical
    let gs : Fin (σ.relationArity (C.clause v).head.symbol) → Grounding σ :=
      fun i => Classical.choose (parts i)
    have hgs : ∀ i, (gs i).groundTerm ((C.clause v).head.args i) = args_a i ∧
        ∀ x ∈ occ ((C.clause v).head.args i), A.evalGround (gs i x) = C.qρ v x :=
      fun i => Classical.choose_spec (parts i)
    have hglue := glue (C.clause v).head.args hlin gs F.ground
    let gh : Grounding σ := Classical.choose hglue
    have hgh : ∀ i, ∀ x ∈ occ ((C.clause v).head.args i), gh x = gs i x :=
      Classical.choose_spec hglue
    let g : Grounding σ :=
      fun x => if x ∈ occA (C.clause v).head then gh x else (R.rep (C.qρ v x)).getD F.ground
    have hg_head : ∀ i, ∀ x ∈ occ ((C.clause v).head.args i), g x = gs i x := by
      intro i x hx
      simp only [g, mem_occA i hx, ↓reduceIte]
      exact hgh i x hx
    have hg_head_state : ∀ x ∈ occA (C.clause v).head, A.evalGround (g x) = C.qρ v x := by
      intro x hx
      simp only [occA, List.mem_flatMap] at hx
      obtain ⟨i, _, hxi⟩ := hx
      rw [hg_head i x hxi]
      exact (hgs i).2 x hxi
    have hg_body_state : ∀ b ∈ (C.clause v).body, ∀ x ∈ occA b, A.evalGround (g x) = C.qρ v x := by
      intro b hb x hx
      by_cases hxh : x ∈ occA (C.clause v).head
      · exact hg_head_state x hxh
      · have hcond := List.all_eq_true.mp hbody b hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
        have hinh : R.Inh (C.qρ v x) := hcond.1.2 x hx
        unfold Reps.Inh at hinh
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hinh
        simp only [g, hxh, ↓reduceIte, ht, Option.getD_some]
        exact R.rep_state _ t ht
    have hconcl : g.groundAtom (C.clause v).head = ⟨(C.clause v).head.symbol, args_a⟩ := by
      simp only [Grounding.groundAtom]
      congr 1
      funext i
      rw [groundTerm_congr ((C.clause v).head.args i) (hg_head i)]
      exact (hgs i).1
    have hmatch_g : (C.oblig v).Matches A (g.groundAtom (C.clause v).head) := by
      rw [hconcl]
      exact ⟨hsym_a, hqs_a, hss_a⟩
    -- Build recursive derivations for every premise `b ∈ (C.clause v).body`
    let kids : ∀ b ∈ (C.clause v).body, HornDeriv prog (g.groundAtom b) := fun b hb => by
      have hcond := List.all_eq_true.mp hbody b hb
      simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      have hb_mem : g.groundAtom b ∈ A.interp := by
        rw [groundAtom_mem_interp, acceptsAt_congr A b (hg_body_state b hb)]
        exact hcond.1.1
      if hrank_lt : rank b.symbol < rank (C.clause v).head.symbol then
        -- Rank strictly drops: jump to any covering vertex `w`
        let hcov := C.cover (g.groundAtom b) hb_mem
        let w : V := Classical.choose hcov
        have hw : (C.oblig w).Matches A (g.groundAtom b) := Classical.choose_spec hcov
        have hlt : C.gmeasure (w, g.groundAtom b) < C.gmeasure (v, ⟨(C.clause v).head.symbol, args_a⟩) := by
          apply Prod.Lex.toLex_lt_toLex.mpr
          left
          exact hrank_lt
        exact ih (w, g.groundAtom b) hlt hb_mem hw
      else
        -- Equal rank: follow back-link `w` and apply the scaled potential strict decrease.
        have heq_sub : rank b.symbol = rank (C.clause v).head.symbol ∧ subbag (occA b) (occA (C.clause v).head) = true := by
          rcases hcond.2 with hlt | hpair
          · exact absurd hlt hrank_lt
          · exact hpair
        have hrank_eq : rank b.symbol = rank (C.clause v).head.symbol := heq_sub.1
        have hsub : subbag (occA b) (occA (C.clause v).head) = true := heq_sub.2
        let hbl := C.backLink_cover v g hmatch_g hg_head_state hg_body_state b hb hrank_eq
        let w : V := Classical.choose hbl
        have hw_spec : C.backLink v b w ∧ (C.oblig w).Matches A (g.groundAtom b) :=
          Classical.choose_spec hbl
        have hpot := C.pot_valid v b hb hrank_eq w hw_spec.1
        have hsub_sum := sum_le_of_subbag (fun x => gsize (g x)) _ _ hsub
        have haw_b : aweight (g.groundAtom b) = nsymA b + ((occA b).map fun x => gsize (g x)).sum :=
          aweight_groundAtom g b
        have haw_h : aweight (g.groundAtom (C.clause v).head) =
            nsymA (C.clause v).head + ((occA (C.clause v).head).map fun x => gsize (g x)).sum :=
          aweight_groundAtom g (C.clause v).head
        have hdiff : (aweight (g.groundAtom b) : ℤ) - (aweight (g.groundAtom (C.clause v).head) : ℤ) ≤
            (nsymA b : ℤ) - (nsymA (C.clause v).head : ℤ) := by
          omega
        have hscale_diff :
            (C.scale : ℤ) * ((aweight (g.groundAtom b) : ℤ) - (aweight (g.groundAtom (C.clause v).head) : ℤ)) ≤
              (C.scale : ℤ) * ((nsymA b : ℤ) - (nsymA (C.clause v).head : ℤ)) :=
          Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg C.scale)
        have hmeas_lt_int :
            (C.scale * aweight (g.groundAtom b) + C.pot w : ℤ) <
              (C.scale * aweight (g.groundAtom (C.clause v).head) + C.pot v : ℤ) := by
          have h1 : (C.scale : ℤ) * ((aweight (g.groundAtom b) : ℤ) -
              (aweight (g.groundAtom (C.clause v).head) : ℤ)) =
              (C.scale : ℤ) * (aweight (g.groundAtom b) : ℤ) -
              (C.scale : ℤ) * (aweight (g.groundAtom (C.clause v).head) : ℤ) :=
            Int.mul_sub _ _ _
          omega
        have hmeas_lt : C.scale * aweight (g.groundAtom b) + C.pot w <
            C.scale * aweight ⟨(C.clause v).head.symbol, args_a⟩ + C.pot v := by
          rw [← hconcl]
          exact Int.ofNat_lt.mp (by push_cast; exact hmeas_lt_int)
        have hlt : C.gmeasure (w, g.groundAtom b) <
            C.gmeasure (v, ⟨(C.clause v).head.symbol, args_a⟩) := by
          apply Prod.Lex.toLex_lt_toLex.mpr
          right
          exact ⟨hrank_eq, hmeas_lt⟩
        exact ih (w, g.groundAtom b) hlt hb_mem hw_spec.2
    exact hconcl ▸ HornDeriv.rule (C.clause v) (C.clause_mem v) g kids
  · cases hhead

/-- Extract a finite derivation tree for any accepted ground atom `a ∈ A.interp`. -/
noncomputable def extractDeriv {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ} {V : Type*} [Fintype V]
    (C : CyclicCert A R F prog rank V) (a : GroundAtom σ) (ha : a ∈ A.interp) :
    HornDeriv prog a := by
  classical
  let hcov := C.cover a ha
  exact C.extractDerivAt (Classical.choose hcov, a) ha (Classical.choose_spec hcov)

/-- **Soundness of Symbolic Cyclic Justification**:
    Any accepted ground atom has a finite derivation tree, hence lies in `μ T_P`. -/
theorem interp_subset_least {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ} {V : Type*} [Fintype V]
    (C : CyclicCert A R F prog rank V) :
    A.interp ⊆ leastHerbrandModel (kbOf prog) :=
  fun a ha => mem_least_of_hornDeriv (C.extractDeriv a ha)

/-- Combined exactness: `ClosedUnder` (`μT ⊆ A`) plus `CyclicCert` (`A ⊆ μT`) gives
    `leastHerbrandModel (kbOf prog) = A.interp`. -/
theorem exact_of_closed_cyclic {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ} {V : Type*} [Fintype V]
    (hclosed : ClosedUnder A R prog) (C : CyclicCert A R F prog rank V) :
    leastHerbrandModel (kbOf prog) = A.interp :=
  Set.Subset.antisymm (least_subset_interp hclosed) C.interp_subset_least

end CyclicCert

/-! ## Section 4: Embedding `SaturationReadout.JustCheck` into `CyclicCert` -/

/-- Every one-step finite justification `Unfolding.JustCheck A R F prog rank d` embeds
    canonically into a `CyclicCert` with constant zero potential (`pot ≡ 0`, `scale = 1`). -/
theorem justCheck_embeds_cyclic {A : DTA σ Q} {R : Reps A} {F : Finite σ Q}
    {prog : Program σ} {rank : σ.relationSymbols → ℕ} {d : ℕ}
    (hchk : JustCheck A R F prog rank d) :
    ∃ (n : ℕ), Nonempty (CyclicCert A R F prog rank (Fin n)) := by
  classical
  -- Enumerate all triples `(r, qs, ss)` checked by `JustCheck` as a finite list of `SymOblig`
  let obligList : List (SymOblig σ Q) :=
    F.rels.flatMap fun r =>
      (piList (σ.relationArity r) (fun _ => F.states)).flatMap fun qs =>
        if A.relState r qs = true then
          (piList (σ.relationArity r) (fun i => unfold A R F d (qs i))).map fun ss =>
            ⟨r, qs, d, ss⟩
        else []
  have hmem_oblig : ∀ a ∈ A.interp, ∃ u ∈ obligList, u.Matches A a := by
    rintro ⟨r, args⟩ ha
    change A.relState r (fun i => A.evalGround (args i)) = true at ha
    let u : SymOblig σ Q :=
      ⟨r, fun i => A.evalGround (args i), d, fun i => trunc A d (args i)⟩
    refine ⟨u, ?_, rfl, fun _ => rfl, fun _ => rfl⟩
    simp only [obligList, List.mem_flatMap]
    refine ⟨r, F.rels_complete r, fun i => A.evalGround (args i),
      mem_piList (fun i => F.states_complete _), ?_⟩
    simp only [ha, ↓reduceIte, List.mem_map]
    exact ⟨fun i => trunc A d (args i), mem_piList (fun i => trunc_mem_unfold A R F d (args i)), rfl⟩
  have hvalid_u : ∀ u ∈ obligList,
      ∃ c ∈ prog, ∃ qρ : σ.vars → Q, caseOK A R rank c u.rel u.ss qρ = true := by
    intro u hu
    simp only [obligList, List.mem_flatMap] at hu
    obtain ⟨r, hr, qs, hqs, hu'⟩ := hu
    split at hu'
    · rename_i hacc
      simp only [List.mem_map] at hu'
      obtain ⟨ss, hss, rfl⟩ := hu'
      exact hchk r hr qs hqs hacc ss hss
    · cases hu'
  let n := obligList.length
  let obligFn : Fin n → SymOblig σ Q := fun i => obligList[i.val]
  have hchoice : ∀ i : Fin n,
      ∃ c ∈ prog, ∃ qρ : σ.vars → Q, caseOK A R rank c (obligFn i).rel (obligFn i).ss qρ = true :=
    fun i => hvalid_u (obligFn i) (List.getElem_mem i.isLt)
  let clauseFn : Fin n → Clause σ := fun i => Classical.choose (hchoice i)
  let qρFn : Fin n → (σ.vars → Q) := fun i => Classical.choose (Classical.choose_spec (hchoice i)).2
  have hcaseOK : ∀ i : Fin n,
      caseOK A R rank (clauseFn i) (obligFn i).rel (obligFn i).ss (qρFn i) = true :=
    fun i => Classical.choose_spec (Classical.choose_spec (hchoice i)).2
  refine ⟨n, ⟨{
    oblig := obligFn
    clause := clauseFn
    qρ := qρFn
    clause_mem := fun i => (Classical.choose_spec (hchoice i)).1
    local_ok := fun i => by
      have hok := hcaseOK i
      simp only [caseOK, Bool.and_eq_true, List.all_eq_true] at hok
      simp only [cyclicCaseOK, Bool.and_eq_true, List.all_eq_true]
      refine ⟨hok.1, fun b hb => ?_⟩
      have hcb := hok.2 b hb
      simp only [condOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcb
      simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨hcb.1, ?_⟩
      rcases hcb.2 with hlt | ⟨⟨heq, hsub⟩, _⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, hsub⟩
    cover := fun a ha => by
      obtain ⟨u, hu, hm⟩ := hmem_oblig a ha
      obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨idx, hlt⟩, hm⟩
    backLink := fun _ _ _ => True
    backLink_cover := fun v g _ _ hg_b b hb _ => by
      have hok := hcaseOK v
      simp only [caseOK, Bool.and_eq_true, List.all_eq_true] at hok
      have hcb := hok.2 b hb
      simp only [condOK, Bool.and_eq_true] at hcb
      have hb_mem : g.groundAtom b ∈ A.interp := by
        rw [groundAtom_mem_interp, acceptsAt_congr A b (hg_b b hb)]
        exact hcb.1.1
      obtain ⟨u, hu, hm⟩ := hmem_oblig (g.groundAtom b) hb_mem
      obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨idx, hlt⟩, trivial, hm⟩
    scale := 1
    scale_pos := Nat.one_pos
    pot := fun _ => 0
    pot_valid := fun v b hb hrank_eq _ _ => by
      have hok := hcaseOK v
      simp only [caseOK, Bool.and_eq_true, List.all_eq_true] at hok
      have hcb := hok.2 b hb
      simp only [condOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcb
      rcases hcb.2 with hlt | ⟨⟨_, _⟩, hns⟩
      · omega
      · omega
  }⟩⟩

end SymbolicCyclicJustification

/-! ## Section 5: Strictly Enlarged Parametric Family (`oscFamily k`)

For every `k ≥ 1`, consider the definite Horn program `oscFamily k` over unary numerals `z, s`
with two unary predicates `p0, p1`:

  1. `p0(z).`
  2. `p0(s^{k+1}(x)) ← p1(s^{2k+1}(x)).`   (weight INCREASES by `+k`)
  3. `p1(s^{2k+1}(x)) ← p0(x).`            (weight DECREASES by `-(2k+1)`)

Net cycle delta across `p0 → p1 → p0` is `(+k) + (-(2k+1)) = -(k+1) < 0`.
- **Impossibility for one-step rank/size justification**: No predicate ranking `rank` satisfies
  `RegularLayer.Justified A (oscFamily k) rank` for any `k ≥ 1` (`oscFamily_not_oneStep_justified`).
- **Exact cyclic certification**: Certified for every `k ≥ 1` by a finite `(2k + 3)`-state DTA
  and a `CyclicCert` with node potential `pot(p0) = k + 1, pot(p1) = 0` (`oscFamily_exact`).
- **Exact least Herbrand model**: `p0(s^m(z)) ↔ (k + 1) ∣ m` and
  `p1(s^m(z)) ↔ 2*k + 1 ≤ m ∧ (k + 1) ∣ (m - (2*k + 1))`.
-/

namespace OscFamily

inductive Rel where
  | p0
  | p1
  deriving DecidableEq, Repr

instance : Fintype Rel :=
  ⟨⟨{.p0, .p1}, by decide⟩, fun r => by cases r <;> decide⟩

abbrev sig : LPSignature.{0, 0, 0, 0} where
  constants := Unit
  vars := Unit
  relationSymbols := Rel
  relationArity := fun _ => 1
  functionSymbols := Unit
  functionArity := fun _ => 1

abbrev T := Term sig
abbrev G := GroundTerm sig

def zt : T := .const ()
def st (t : T) : T := .app () ![t]
def xt : T := .var ()

/-- Iterated `s^n(t)` as an open term. -/
def iterS : ℕ → T → T
  | 0, t => t
  | n + 1, t => st (iterS n t)

/-- Iterated `s^n(z)` as a ground term. -/
def gnum : ℕ → G
  | 0 => .const ()
  | n + 1 => .app () ![gnum n]

def p0A (t : T) : Atom sig := ⟨.p0, ![t]⟩
def p1A (t : T) : Atom sig := ⟨.p1, ![t]⟩
def p0G (t : G) : GroundAtom sig := ⟨.p0, ![t]⟩
def p1G (t : G) : GroundAtom sig := ⟨.p1, ![t]⟩

/-- The alternating increase/decrease Horn program `oscFamily k` (intended for `k ≥ 1`). -/
def prog (k : ℕ) : Program sig :=
  [ ⟨p0A zt, []⟩,
    ⟨p0A (iterS (k + 1) xt), [p1A (iterS (2 * k + 1) xt)]⟩,
    ⟨p1A (iterS (2 * k + 1) xt), [p0A xt]⟩ ]

theorem gsize_gnum (n : ℕ) : gsize (gnum n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [gnum, gsize, Fin.sum_univ_one, Matrix.cons_val_zero]
      omega

theorem groundTerm_iterS (g : Grounding sig) (n : ℕ) (t : T) :
    g.groundTerm (iterS n t) = Nat.rec (g.groundTerm t) (fun _ acc => .app () ![acc]) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iterS, st, Grounding.groundTerm]
      congr 1
      funext i; fin_cases i
      exact ih

theorem groundTerm_iterS_gnum (g : Grounding sig) (n m : ℕ) (hg : g () = gnum m) :
    g.groundTerm (iterS n xt) = gnum (n + m) := by
  induction n with
  | zero => simpa [iterS, xt, Grounding.groundTerm] using hg
  | succ n ih =>
      simp only [iterS, st, Grounding.groundTerm, Nat.succ_add, gnum]
      congr 1
      funext i; fin_cases i
      exact ih

theorem gnum_inj {m n : ℕ} (h : gnum m = gnum n) : m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | succ m ih =>
      cases n with
      | zero => cases h
      | succ n =>
          have harg := congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0
          simp only [Matrix.cons_val_zero] at harg
          exact congrArg Nat.succ (ih harg)

/-- Every ground term over `sig` is `gnum n` for a unique `n`. -/
def gval : G → ℕ
  | .const _ => 0
  | .app _ ts => gval (ts 0) + 1

theorem gnum_gval : ∀ t : G, gnum (gval t) = t
  | .const () => rfl
  | .app () ts => by
      simp only [gval, gnum]
      congr 1
      funext i; fin_cases i
      exact gnum_gval (ts 0)

theorem gval_gnum (n : ℕ) : gval (gnum n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gnum, gval, ih]

theorem gsize_eq_gval_succ (t : G) : gsize t = gval t + 1 := by
  conv_lhs => rw [← gnum_gval t]
  exact gsize_gnum (gval t)

theorem nsym_iterS_xt (n : ℕ) : nsym (iterS n xt) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iterS, st, nsym, Fin.sum_univ_one, Matrix.cons_val_zero]
      omega

theorem occ_iterS_xt (n : ℕ) : occ (iterS n xt) = [()] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [iterS, st, occ, ih, List.finRange_succ]

theorem occA_p0_iterS (n : ℕ) : occA (p0A (iterS n xt)) = [()] := by
  simp [p0A, occA, occ_iterS_xt, List.finRange_succ]

theorem occA_p1_iterS (n : ℕ) : occA (p1A (iterS n xt)) = [()] := by
  simp [p1A, occA, occ_iterS_xt, List.finRange_succ]

theorem nsymA_p0_iterS (n : ℕ) : nsymA (p0A (iterS n xt)) = n := by
  simp [p0A, nsymA, nsym_iterS_xt]

theorem nsymA_p1_iterS (n : ℕ) : nsymA (p1A (iterS n xt)) = n := by
  simp [p1A, nsymA, nsym_iterS_xt]

/-- Exact finite-state DTA for `oscFamily k` with `Q = Fin (3 * k + 2)` states:
    states `0 . 2k` represent exact values `0 . 2k`;
    states `(2k + 1) + r` (`0 ≤ r < k + 1`) represent all `m ≥ 2k + 1` with `(m - (2k + 1)) % (k + 1) = r`. -/
def stateOf (k m : ℕ) : Fin (3 * k + 2) :=
  if h : m < 2 * k + 1 then ⟨m, by omega⟩
  else ⟨(2 * k + 1) + (m - (2 * k + 1)) % (k + 1), by
    have hlt : (m - (2 * k + 1)) % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    omega⟩

def stepState (k : ℕ) (q : Fin (3 * k + 2)) : Fin (3 * k + 2) :=
  if h : q.val + 1 < 3 * k + 2 then ⟨q.val + 1, h⟩
  else ⟨2 * k + 1, by omega⟩

theorem stepState_stateOf_pos (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    stepState k (stateOf k m) = stateOf k (m + 1) := by
  unfold stepState stateOf
  by_cases h1 : m < 2 * k + 1
  · by_cases h2 : m + 1 < 2 * k + 1
    · simp only [h1, h2, ↓reduceDIte]
      have hlt : m + 1 < 3 * k + 2 := by omega
      simp [hlt]
    · have hm : m = 2 * k := by omega
      subst hm
      simp only [h1, h2, ↓reduceDIte]
      have hlt : 2 * k + 1 < 3 * k + 2 := by omega
      simp [hlt]
  · have h2 : ¬ (m + 1 < 2 * k + 1) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hsub : m + 1 - (2 * k + 1) = (m - (2 * k + 1)) + 1 := by omega
    have hmod : (m - (2 * k + 1)) % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    by_cases hwrap : (m - (2 * k + 1)) % (k + 1) + 1 < k + 1
    · have hlt : (2 * k + 1) + (m - (2 * k + 1)) % (k + 1) + 1 < 3 * k + 2 := by omega
      simp only [hlt, ↓reduceDIte, Fin.mk.injEq]
      rw [hsub]
      have hmod_succ : ((m - (2 * k + 1)) + 1) % (k + 1) = (m - (2 * k + 1)) % (k + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k + 1), Nat.mod_eq_of_lt hwrap]
      omega
    · have hlast : (m - (2 * k + 1)) % (k + 1) = k := by omega
      have hlt : ¬ ((2 * k + 1) + (m - (2 * k + 1)) % (k + 1) + 1 < 3 * k + 2) := by omega
      simp only [hlt, ↓reduceDIte, Fin.mk.injEq]
      rw [hsub]
      have hmod_zero : ((m - (2 * k + 1)) + 1) % (k + 1) = 0 := by
        have h1' : (m - (2 * k + 1)) + 1 =
            (k + 1) * ((m - (2 * k + 1)) / (k + 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          have := Nat.div_add_mod (m - (2 * k + 1)) (k + 1)
          omega
        rw [h1', Nat.mul_mod_right]
      omega

/-- Acceptance predicate on states of `oscDTA k`:
    - `p0` accepts state `q` iff `q.val % (k + 1) = 0` (when `q < 2k+1`, i.e., `q = 0` or `q = k+1`)
      or `q.val ≥ 2k + 1` and `(q.val - (2k + 1)) % (k + 1) = 1`...
      wait: check the congruence cleanly.
      Since `2k + 1 ≡ k (mod k + 1)`, for `m ≥ 2k + 1`:
      - `(k + 1) ∣ m` iff `(m - (2k + 1)) % (k + 1) = 1`.
      - `(k + 1) ∣ (m - (2k + 1))` iff `(m - (2k + 1)) % (k + 1) = 0`.
      Let's double check. For `k = 1`: `k + 1 = 2`, `2k + 1 = 3`:
      - `m = 0`: `state = 0` (`p0` true)
      - `m = 1`: `state = 1` (neither)
      - `m = 2`: `state = 2` (`p0` true. `2 = k + 1`)
      - `m = 3`: `state = 3 + 0 = 3` (`p1` true. `3 = 2k + 1`)
      - `m = 4`: `state = 3 + 1 = 4` (`p0` true. `4 = 2(k+1)`, `(4 - 3) % 2 = 1`)
      - `m = 5`: `state = 3 + 0 = 3` (`p1` true)
      YES. `q.val % (k + 1) = 0` holds for `q = 0`, `q = k + 1`, and `q = (2k + 1) + 1 = 2(k + 1)`.
      Wait: `(2k + 1) + 1 = 2k + 2 = 2 * (k + 1)`. So `q.val % (k + 1) = 0` is LITERALLY
      exact for `p0` on all STATES `0 . 3k + 1` (for `k ≥ 1`, because `2k + 2 ≤ 3k + 1`).
      Let's verify: for `k ≥ 1`, multiples of `k + 1` in `[0, 3k + 1]` are `0`, `k + 1`, and `2k + 2`.
      And `2k + 2 = (2k + 1) + 1`, which has residue `1` mod `k + 1` above `2k + 1`, matching `m ≡ 0 (mod k+1)`.
      And for `p1`: `q.val = 2 * k + 1` (unique state representing `m ≥ 2k + 1` with `(m - (2k + 1)) % (k + 1) = 0`). -/
def oscDTA (k : ℕ) : DTA sig (Fin (3 * k + 2)) where
  constState _ := ⟨0, by omega⟩
  funState _ qs := stepState k (qs 0)
  relState r qs :=
    match r with
    | .p0 => decide ((qs 0).val % (k + 1) = 0)
    | .p1 => decide ((qs 0).val = 2 * k + 1)

theorem oscDTA_evalGround (k : ℕ) (hk : 1 ≤ k) :
    ∀ t : G, (oscDTA k).evalGround t = stateOf k (gval t) := by
  intro t
  induction t with
  | const _ =>
      simp [oscDTA, DTA.evalGround, stateOf, gval]
  | app _ ts ih =>
      change stepState k ((oscDTA k).evalGround (ts 0)) = stateOf k (gval (ts 0) + 1)
      rw [ih 0]
      exact stepState_stateOf_pos k hk (gval (ts 0))

theorem oscDTA_p0_iff (k : ℕ) (hk : 1 ≤ k) (t : G) :
    p0G t ∈ (oscDTA k).interp ↔ gval t % (k + 1) = 0 := by
  change decide (((oscDTA k).evalGround t).val % (k + 1) = 0) = true ↔ _
  rw [decide_eq_true_eq, oscDTA_evalGround k hk]
  unfold stateOf
  by_cases h : gval t < 2 * k + 1
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have hmod : (gval t - (2 * k + 1)) % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    have hdecomp : gval t = (2 * k + 1) + (gval t - (2 * k + 1)) := by omega
    constructor
    · intro hq
      have hrem : (gval t - (2 * k + 1)) % (k + 1) = 1 := by
        have hdiv : (k + 1) ∣ (2 * k + 1 + (gval t - (2 * k + 1)) % (k + 1)) :=
          Nat.dvd_of_mod_eq_zero hq
        obtain ⟨c, hc⟩ := hdiv
        have hc2 : c = 2 := by
          rcases c with _ | _ | _ | c'
          · omega
          · omega
          · rfl
          · have hge3 : 3 * (k + 1) ≤ (k + 1) * (c' + 1 + 1 + 1) := by
              have : (k + 1) * (c' + 1 + 1 + 1) = (k + 1) * c' + 3 * (k + 1) := by ring
              omega
            omega
        subst hc2
        omega
      rw [hdecomp, Nat.add_mod, hrem]
      have h2k : (2 * k + 1) % (k + 1) = k := by
        have : 2 * k + 1 = (k + 1) * 1 + k := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [h2k]
      simp
    · intro hm
      have hrem : (gval t - (2 * k + 1)) % (k + 1) = 1 := by
        have hdiv : (k + 1) ∣ gval t := Nat.dvd_of_mod_eq_zero hm
        obtain ⟨c, hc⟩ := hdiv
        have hc2 : 2 ≤ c := by nlinarith
        have hsub : gval t - (2 * k + 1) = (k + 1) * (c - 2) + 1 := by
          have hmul : (k + 1) * c = (k + 1) * (c - 2) + 2 * (k + 1) := by
            have hcs : c = (c - 2) + 2 := by omega
            conv_lhs => rw [hcs]
            rw [Nat.mul_add]
            ring
          omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hrem]
      have : 2 * k + 1 + 1 = (k + 1) * 2 := by omega
      rw [this, Nat.mul_mod_right]

theorem oscDTA_p1_iff (k : ℕ) (hk : 1 ≤ k) (t : G) :
    p1G t ∈ (oscDTA k).interp ↔ 2 * k + 1 ≤ gval t ∧ (gval t - (2 * k + 1)) % (k + 1) = 0 := by
  change decide (((oscDTA k).evalGround t).val = 2 * k + 1) = true ↔ _
  rw [decide_eq_true_eq, oscDTA_evalGround k hk]
  unfold stateOf
  by_cases h : gval t < 2 * k + 1
  · simp only [h, ↓reduceDIte]
    constructor <;> intro h' <;> omega
  · simp only [h, ↓reduceDIte]
    constructor <;> intro h' <;> omega

/-- Representatives for all `3k + 2` states of `oscDTA k`: state `q` is represented by `gnum q.val`. -/
def oscReps (k : ℕ) (hk : 1 ≤ k) : Reps (oscDTA k) where
  rep q := some (gnum q.val)
  rep_state q t ht := by
    simp only [Option.some.injEq] at ht
    subst ht
    rw [oscDTA_evalGround k hk, gval_gnum]
    unfold stateOf
    by_cases h : q.val < 2 * k + 1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hlt : q.val - (2 * k + 1) < k + 1 := by omega
      ext
      simp only [Nat.mod_eq_of_lt hlt]
      omega
  const_closed _ := rfl
  fun_closed _ _ _ := rfl

/-- `oscDTA k` is closed under all three clauses of `oscFamily k`, so `μT ⊆ (oscDTA k).interp`. -/
theorem oscDTA_closed (k : ℕ) (hk : 1 ≤ k) :
    ClosedUnder (oscDTA k) (oscReps k hk) (prog k) := by
  intro c hc qρ _ hbody
  let g : Grounding sig := fun _ => gnum (qρ ()).val
  have hg_state : ∀ x, (oscDTA k).evalGround (g x) = qρ x := by
    intro x; cases x
    exact (oscReps k hk).rep_state (qρ ()) (gnum (qρ ()).val) (by rfl)
  have heq_acc : ∀ a : Atom sig, acceptsAt (oscDTA k) qρ a = true ↔ g.groundAtom a ∈ (oscDTA k).interp := by
    intro a
    rw [groundAtom_mem_interp, acceptsAt_congr (oscDTA k) a (fun x _ => (hg_state x).symm)]
  rw [heq_acc]
  have hbody' : ∀ b ∈ c.body, g.groundAtom b ∈ (oscDTA k).interp :=
    fun b hb => (heq_acc b).mp (hbody b hb)
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · -- Clause 1: `p0(z)`
    change p0G (gnum 0) ∈ (oscDTA k).interp
    rw [oscDTA_p0_iff k hk, gval_gnum]; simp
  · -- Clause 2: `p0(s^{k+1}(x)) ← p1(s^{2k+1}(x))`
    have hp1 := hbody' (p1A (iterS (2 * k + 1) xt)) List.mem_cons_self
    have hgt1 : g.groundAtom (p1A (iterS (2 * k + 1) xt)) = p1G (gnum ((2 * k + 1) + (qρ ()).val)) := by
      simp only [Grounding.groundAtom, p1A, p1G]
      congr 1; funext i; fin_cases i
      exact groundTerm_iterS_gnum g (2 * k + 1) (qρ ()).val rfl
    rw [hgt1, oscDTA_p1_iff k hk, gval_gnum] at hp1
    have hgt0 : g.groundAtom (p0A (iterS (k + 1) xt)) = p0G (gnum ((k + 1) + (qρ ()).val)) := by
      simp only [Grounding.groundAtom, p0A, p0G]
      congr 1; funext i; fin_cases i
      exact groundTerm_iterS_gnum g (k + 1) (qρ ()).val rfl
    rw [hgt0, oscDTA_p0_iff k hk, gval_gnum]
    have hsub : (2 * k + 1) + (qρ ()).val - (2 * k + 1) = (qρ ()).val := by omega
    rw [hsub] at hp1
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact hp1.2
  · -- Clause 3: `p1(s^{2k+1}(x)) ← p0(x)`
    have hp0 := hbody' (p0A xt) List.mem_cons_self
    have hgt0 : g.groundAtom (p0A xt) = p0G (gnum (qρ ()).val) := by
      simp only [Grounding.groundAtom, p0A, p0G, xt, g]
      congr 1; funext i; fin_cases i; rfl
    rw [hgt0, oscDTA_p0_iff k hk, gval_gnum] at hp0
    have hgt1 : g.groundAtom (p1A (iterS (2 * k + 1) xt)) = p1G (gnum ((2 * k + 1) + (qρ ()).val)) := by
      simp only [Grounding.groundAtom, p1A, p1G]
      congr 1; funext i; fin_cases i
      exact groundTerm_iterS_gnum g (2 * k + 1) (qρ ()).val rfl
    rw [hgt1, oscDTA_p1_iff k hk, gval_gnum]
    refine ⟨by omega, ?_⟩
    have hsub : (2 * k + 1) + (qρ ()).val - (2 * k + 1) = (qρ ()).val := by omega
    rw [hsub]
    exact hp0

/-- **Impossibility for one-step rank/size justification**:
    For every `k ≥ 1` and every predicate ranking `rank : Rel → ℕ`, `oscDTA k` fails
    `RegularLayer.Justified (oscDTA k) (prog k) rank`.
    Reason: `p0(s^{k+1}(z))` forces `rank p1 < rank p0` (body size increases by `+k`),
    while `p1(s^{2k+1}(z))` forces `rank p0 ≤ rank p1` — contradiction. -/
theorem oscFamily_not_oneStep_justified (k : ℕ) (hk : 1 ≤ k) (rank : Rel → ℕ) :
    ¬ Justified (oscDTA k) (prog k) rank := by
  intro hj
  -- Step 1: `p0(s^{k+1}(z))` is accepted by `oscDTA k`
  have ha0 : p0G (gnum (k + 1)) ∈ (oscDTA k).interp := by
    rw [oscDTA_p0_iff k hk, gval_gnum, Nat.mod_self]
  obtain ⟨c0, hc0, g0, hconcl0, hbody0⟩ := hj (p0G (gnum (k + 1))) ha0
  have hr1_lt_r0 : rank .p1 < rank .p0 := by
    simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hc0
    rcases hc0 with rfl | rfl | rfl
    · -- Clause 1 head is `p0(z)` ≠ `p0(s^{k+1}(z))`
      have harg := congrFun (eq_of_heq (GroundAtom.mk.inj hconcl0).2) 0
      simp only [p0A, zt, Grounding.groundTerm, Matrix.cons_val_zero] at harg
      have := gnum_inj (show gnum 0 = gnum (k + 1) from harg)
      omega
    · -- Clause 2: body `p1(s^{2k+1}(x))` has strictly LARGER weight than head `p0(s^{k+1}(x))`.
      have harg := congrFun (eq_of_heq (GroundAtom.mk.inj hconcl0).2) 0
      simp only [p0A, Matrix.cons_val_zero] at harg
      have hgx : g0 () = gnum 0 := by
        have h1 := groundTerm_iterS_gnum g0 (k + 1) (gval (g0 ())) (gnum_gval (g0 ())).symm
        rw [h1] at harg
        have hv : k + 1 + gval (g0 ()) = k + 1 := gnum_inj harg
        have hv0 : gval (g0 ()) = 0 := by omega
        rw [← gnum_gval (g0 ()), hv0]
      have hm := (hbody0 (p1A (iterS (2 * k + 1) xt)) List.mem_cons_self).2
      rw [SaturationReadout.measure, SaturationReadout.measure, Prod.Lex.toLex_lt_toLex] at hm
      rcases hm with hlt | ⟨_, hwt⟩
      · exact hlt
      · -- Compute weights explicitly: `2k + 2 < k + 2` is impossible for `k ≥ 1`.
        have hb_eq : g0.groundAtom (p1A (iterS (2 * k + 1) xt)) = p1G (gnum (2 * k + 1)) := by
          simp only [Grounding.groundAtom, p1A, p1G]
          congr 1; funext i; fin_cases i
          simpa using groundTerm_iterS_gnum g0 (2 * k + 1) 0 hgx
        rw [hb_eq] at hwt
        simp only [aweight, p1G, p0G, Fin.sum_univ_one, Matrix.cons_val_zero, gsize_gnum] at hwt
        omega
    · -- Clause 3 has head `p1`, not `p0`
      have hsym := congrArg GroundAtom.symbol hconcl0
      cases hsym
  -- Step 2: `p1(s^{2k+1}(z))` is accepted by `oscDTA k`
  have ha1 : p1G (gnum (2 * k + 1)) ∈ (oscDTA k).interp := by
    rw [oscDTA_p1_iff k hk, gval_gnum]
    exact ⟨le_rfl, by simp⟩
  obtain ⟨c1, hc1, g1, hconcl1, hbody1⟩ := hj (p1G (gnum (2 * k + 1))) ha1
  have hr0_le_r1 : rank .p0 ≤ rank .p1 := by
    simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hc1
    rcases hc1 with rfl | rfl | rfl
    · cases congrArg GroundAtom.symbol hconcl1
    · cases congrArg GroundAtom.symbol hconcl1
    · have hm := (hbody1 (p0A xt) List.mem_cons_self).2
      rw [SaturationReadout.measure, SaturationReadout.measure, Prod.Lex.toLex_lt_toLex] at hm
      rcases hm with hlt | ⟨heq, _⟩
      · exact Nat.le_of_lt hlt
      · exact le_of_eq heq
  omega

/-- Finite symbolic obligation vertices for `oscFamily k` (only 4 vertices for any `k ≥ 1`):
    - `0`: `p0` at `z` (base clause 1, depth 1)
    - `1`: `p0` at `s^{k+1}(hole q₀)` with `q₀ = 0` (clause 2, depth `k+1`, `p0(s^{k+1}(z))`)
    - `2`: `p0` at `s^{k+1}(hole q_hi)` where `q_hi = 2k+2` (clause 2, depth `k+1`)
      — wait: even cleaner. Split `p0` into just **3 vertices**:
      - `v0`: `p0` at `z` (state `0`, depth `1`, shape `.const ()`) — base clause.
      - `v1`: `p0` at `s^{k+1}(hole 0)` (state `k+1`, depth `k+1`) — clause 2, `qρ () = 0`.
      - `v2`: `p0` at `s^{k+1}(hole (k+1))` (state `2k+2`, depth `k+1`) — clause 2, `qρ () = k+1`.
      - `v3`: `p0` at `s^{k+1}(hole (2k+2))` (state `2k+2`, depth `k+1`) — clause 2, `qρ () = 2k+2`.
      - `v4`: `p1` at `s^{2k+1}(hole 0)` (state `2k+1`, depth `2k+1`) — clause 3, `qρ () = 0`.
      - `v5`: `p1` at `s^{2k+1}(hole (k+1))` (state `2k+1`, depth `2k+1`) — clause 3, `qρ () = k+1`.
      - `v6`: `p1` at `s^{2k+1}(hole (2k+2))` (state `2k+1`, depth `2k+1`) — clause 3, `qρ () = 2k+2`.
    wait A SECOND. Only **7** symbolic vertices independent of `k`.
    Let's verify that `7` vertices cover all of `(oscDTA k).interp` for every `k ≥ 1`:
    - Any `p0G (gnum m) ∈ interp` has `(k + 1) ∣ m`:
      - `m = 0`: `trunc 1 (gnum 0) = .const ()` → `v0`.
      - `m = k + 1`: `gnum (k + 1) = s^{k+1}(gnum 0)`, `evalGround (gnum 0) = 0` → `v1`.
      - `m = 2*(k + 1)`: `gnum (2k + 2) = s^{k+1}(gnum (k+1))`, `evalGround (gnum (k+1)) = k+1` → `v2`.
      - `m ≥ 3*(k + 1)`: `m - (k + 1) ≥ 2k + 2 ≥ 2k + 1` with `(k + 1) ∣ (m - (k + 1))`, so `evalGround (gnum (m - (k + 1))) = 2k + 2` → `v3`.
    - Any `p1G (gnum m) ∈ interp` has `m = (2k + 1) + r` with `(k + 1) ∣ r`:
      - `r = 0`: `evalGround (gnum 0) = 0` → `v4`.
      - `r = k + 1`: `evalGround (gnum (k+1)) = k+1` → `v5`.
      - `r ≥ 2*(k + 1)`: `evalGround (gnum r) = 2k + 2` → `v6`.
    **Constant 7-node cyclic proof graph for every `k ≥ 1` and infinitely many ground queries.** -/
def iterShape (k : ℕ) : ℕ → Shape sig (Fin (3 * k + 2)) → Shape sig (Fin (3 * k + 2))
  | 0, s => s
  | n + 1, s => .app () ![iterShape k n s]

theorem trunc_gnum_add (k : ℕ) (hk : 1 ≤ k) (d m : ℕ) :
    trunc (oscDTA k) d (gnum (d + m)) = iterShape k d (.hole (stateOf k m)) := by
  induction d with
  | zero =>
      simp only [trunc, Nat.zero_add, iterShape, oscDTA_evalGround k hk, gval_gnum]
  | succ d ih =>
      simp only [Nat.succ_add, gnum, trunc, iterShape]
      congr 1; funext i; fin_cases i
      exact ih

theorem agrees_iterS_iterShape (k : ℕ) (q : Fin (3 * k + 2)) (d : ℕ) :
    agrees (oscDTA k) (fun _ => q) (iterS d xt) (iterShape k d (.hole q)) = true := by
  induction d with
  | zero => simp [iterS, xt, iterShape, agrees, Shape.state]
  | succ d ih =>
      simp only [iterS, st, iterShape, agrees, ↓reduceDIte, Fin.cast_refl, id,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro i; fin_cases i
      exact ih

def qZero (k : ℕ) : Fin (3 * k + 2) := ⟨0, by omega⟩
def qMid (k : ℕ) : Fin (3 * k + 2) := ⟨k + 1, by omega⟩
def qP1 (k : ℕ) : Fin (3 * k + 2) := ⟨2 * k + 1, by omega⟩
def qHi (k : ℕ) (hk : 1 ≤ k) : Fin (3 * k + 2) := ⟨2 * k + 2, by omega⟩

inductive OscV where
  | p0Zero | p0One | p0Two | p0Hi
  | p1Zero | p1One | p1Hi
  deriving DecidableEq, Repr

instance : Fintype OscV :=
  ⟨⟨{.p0Zero, .p0One, .p0Two, .p0Hi, .p1Zero, .p1One, .p1Hi}, by decide⟩,
    fun v => by cases v <;> decide⟩

def oscFinite (k : ℕ) : Finite sig (Fin (3 * k + 2)) where
  states := List.finRange (3 * k + 2)
  states_complete q := List.mem_finRange q
  consts := [()]
  consts_complete _ := List.mem_singleton.mpr rfl
  funs := [()]
  funs_complete _ := List.mem_singleton.mpr rfl
  rels := [.p0, .p1]
  rels_complete r := by cases r <;> simp
  ground := .const ()

def oscOblig (k : ℕ) (hk : 1 ≤ k) : OscV → SymOblig sig (Fin (3 * k + 2))
  | .p0Zero => ⟨.p0, ![qZero k], 1, ![.const ()]⟩
  | .p0One  => ⟨.p0, ![qMid k], k + 1, ![iterShape k (k + 1) (.hole (qZero k))]⟩
  | .p0Two  => ⟨.p0, ![qHi k hk], k + 1, ![iterShape k (k + 1) (.hole (qMid k))]⟩
  | .p0Hi   => ⟨.p0, ![qHi k hk], k + 1, ![iterShape k (k + 1) (.hole (qHi k hk))]⟩
  | .p1Zero => ⟨.p1, ![qP1 k], 2 * k + 1, ![iterShape k (2 * k + 1) (.hole (qZero k))]⟩
  | .p1One  => ⟨.p1, ![qP1 k], 2 * k + 1, ![iterShape k (2 * k + 1) (.hole (qMid k))]⟩
  | .p1Hi   => ⟨.p1, ![qP1 k], 2 * k + 1, ![iterShape k (2 * k + 1) (.hole (qHi k hk))]⟩

def oscClause (k : ℕ) : OscV → Clause sig
  | .p0Zero => ⟨p0A zt, []⟩
  | .p0One | .p0Two | .p0Hi => ⟨p0A (iterS (k + 1) xt), [p1A (iterS (2 * k + 1) xt)]⟩
  | .p1Zero | .p1One | .p1Hi => ⟨p1A (iterS (2 * k + 1) xt), [p0A xt]⟩

def oscQρ (k : ℕ) (hk : 1 ≤ k) : OscV → (Unit → Fin (3 * k + 2))
  | .p0Zero => fun _ => qZero k
  | .p0One  => fun _ => qZero k
  | .p0Two  => fun _ => qMid k
  | .p0Hi   => fun _ => qHi k hk
  | .p1Zero => fun _ => qZero k
  | .p1One  => fun _ => qMid k
  | .p1Hi   => fun _ => qHi k hk

def oscBackLink : OscV → Atom sig → OscV → Prop
  | .p0One,  _, w => w = .p1Zero
  | .p0Two,  _, w => w = .p1One
  | .p0Hi,   _, w => w = .p1Hi
  | .p1Zero, _, w => w = .p0Zero
  | .p1One,  _, w => w = .p0One
  | .p1Hi,   _, w => w = .p0Two ∨ w = .p0Hi
  | .p0Zero, _, _ => False

/-- Uniform potential `pot` with `scale = 1` for every `k ≥ 1`:
    `pot(p0*) = k + 1`, `pot(p1*) = 0`.
    Check:
    * `p0* → p1*` (`Δ = (2k + 1) - (k + 1) = +k`): `0 + 1 * k = k < k + 1`.
    * `p1* → p0*` (`Δ = 0 - (2k + 1) = -(2k + 1)`): `(k + 1) + 1 * (-(2k + 1)) = -k < 0`. -/
def oscPot (k : ℕ) : OscV → ℕ
  | .p0Zero | .p0One | .p0Two | .p0Hi => k + 1
  | .p1Zero | .p1One | .p1Hi => 0

private theorem oscDTA_evalTerm_iterS (k : ℕ) (hk : 1 ≤ k) (q : Fin (3 * k + 2)) (n : ℕ) :
    (oscDTA k).evalTerm (fun _ => q) (iterS n xt) = stateOf k (n + q.val) := by
  have hrep := (oscReps k hk).rep_state q (gnum q.val) (by rfl)
  have h1 : (oscDTA k).evalGround (Grounding.groundTerm (fun _ : Unit => gnum q.val) (iterS n xt)) =
      (oscDTA k).evalTerm (fun x => (oscDTA k).evalGround ((fun _ : Unit => gnum q.val) x)) (iterS n xt) :=
    DTA.evalGround_groundTerm (oscDTA k) (fun _ => gnum q.val) _
  have h2 : (fun _ : Unit => (oscDTA k).evalGround (gnum q.val)) = (fun _ => q) := by
    funext _; exact hrep
  rw [h2] at h1
  rw [← h1, groundTerm_iterS_gnum (fun _ => gnum q.val) n q.val rfl, oscDTA_evalGround k hk, gval_gnum]

private theorem stateOf_p1_val (k : ℕ) (_hk : 1 ≤ k) (q : Fin (3 * k + 2))
    (hq : q.val % (k + 1) = 0) :
    stateOf k (2 * k + 1 + q.val) = qP1 k := by
  unfold stateOf qP1
  have hge : ¬ (2 * k + 1 + q.val < 2 * k + 1) := by omega
  simp only [hge, ↓reduceDIte, Fin.mk.injEq]
  have hsub : 2 * k + 1 + q.val - (2 * k + 1) = q.val := by omega
  rw [hsub, hq]

private theorem p0A_symbol (t : T) : (p0A t).symbol = .p0 := rfl
private theorem p1A_symbol (t : T) : (p1A t).symbol = .p1 := rfl

/-- **Main Enlargement Certificate**: for every `k ≥ 1`, `oscFamily k` has a 7-vertex
    `CyclicCert` with constant rank `fun _ => 0`. -/
def oscCyclicCert (k : ℕ) (hk : 1 ≤ k) :
    CyclicCert (oscDTA k) (oscReps k hk) (oscFinite k) (prog k) (fun _ => 0) OscV where
  oblig := oscOblig k hk
  clause := oscClause k
  qρ := oscQρ k hk
  clause_mem v := by cases v <;> simp [oscClause, prog]
  local_ok v := by
    cases v with
    | p0Zero =>
        simp [oscClause, oscOblig, oscQρ, cyclicCaseOK, p0A, zt, occA, occ, agrees, List.finRange_succ]
    | p0One =>
        simp only [oscClause, oscOblig, oscQρ, cyclicCaseOK, p0A_symbol,
          Bool.and_eq_true, ↓reduceDIte, Fin.cast_refl,
          List.all_eq_true, List.mem_finRange, true_implies, List.mem_singleton]
        refine ⟨⟨by simp [occA_p0_iterS], fun i => by
            fin_cases i; exact agrees_iterS_iterShape k (qZero k) (k + 1)⟩, ?_⟩
        intro b hb; subst hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        refine ⟨⟨?_, fun _ _ => by simp [Reps.Inh, oscReps]⟩, ?_⟩
        · have hev := oscDTA_evalTerm_iterS k hk (qZero k) (2 * k + 1)
          have hst := stateOf_p1_val k hk (qZero k) (by simp [qZero])
          change decide (((oscDTA k).evalTerm (fun _ => qZero k) (iterS (2 * k + 1) xt)).val = 2 * k + 1) = true
          rw [hev, hst]; simp [qP1]
        · right; refine ⟨trivial, ?_⟩; simp [occA_p1_iterS, occA_p0_iterS, subbag]
    | p0Two =>
        simp only [oscClause, oscOblig, oscQρ, cyclicCaseOK, p0A_symbol,
          Bool.and_eq_true, ↓reduceDIte, Fin.cast_refl,
          List.all_eq_true, List.mem_finRange, true_implies, List.mem_singleton]
        refine ⟨⟨by simp [occA_p0_iterS], fun i => by
            fin_cases i; exact agrees_iterS_iterShape k (qMid k) (k + 1)⟩, ?_⟩
        intro b hb; subst hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        refine ⟨⟨?_, fun _ _ => by simp [Reps.Inh, oscReps]⟩, ?_⟩
        · have hev := oscDTA_evalTerm_iterS k hk (qMid k) (2 * k + 1)
          have hst := stateOf_p1_val k hk (qMid k) (by simp [qMid])
          change decide (((oscDTA k).evalTerm (fun _ => qMid k) (iterS (2 * k + 1) xt)).val = 2 * k + 1) = true
          rw [hev, hst]; simp [qP1]
        · right; refine ⟨trivial, ?_⟩; simp [occA_p1_iterS, occA_p0_iterS, subbag]
    | p0Hi =>
        simp only [oscClause, oscOblig, oscQρ, cyclicCaseOK, p0A_symbol,
          Bool.and_eq_true, ↓reduceDIte, Fin.cast_refl,
          List.all_eq_true, List.mem_finRange, true_implies, List.mem_singleton]
        refine ⟨⟨by simp [occA_p0_iterS], fun i => by
            fin_cases i; exact agrees_iterS_iterShape k (qHi k hk) (k + 1)⟩, ?_⟩
        intro b hb; subst hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        refine ⟨⟨?_, fun _ _ => by simp [Reps.Inh, oscReps]⟩, ?_⟩
        · have hev := oscDTA_evalTerm_iterS k hk (qHi k hk) (2 * k + 1)
          have hst := stateOf_p1_val k hk (qHi k hk) (by
            simp only [qHi]
            have : 2 * k + 2 = (k + 1) * 2 := by omega
            rw [this, Nat.mul_mod_right])
          change decide (((oscDTA k).evalTerm (fun _ => qHi k hk) (iterS (2 * k + 1) xt)).val = 2 * k + 1) = true
          rw [hev, hst]; simp [qP1]
        · right; refine ⟨trivial, ?_⟩; simp [occA_p1_iterS, occA_p0_iterS, subbag]
    | p1Zero =>
        simp only [oscClause, oscOblig, oscQρ, cyclicCaseOK, p1A_symbol,
          Bool.and_eq_true, ↓reduceDIte, Fin.cast_refl,
          List.all_eq_true, List.mem_finRange, true_implies, List.mem_singleton]
        refine ⟨⟨by simp [occA_p1_iterS], fun i => by
            fin_cases i; exact agrees_iterS_iterShape k (qZero k) (2 * k + 1)⟩, ?_⟩
        intro b hb; subst hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        refine ⟨⟨by simp [acceptsAt, p0A, xt, DTA.evalTerm, oscDTA, qZero],
          fun _ _ => by simp [Reps.Inh, oscReps]⟩, ?_⟩
        right; refine ⟨trivial, ?_⟩
        have hocc0 : occA (p0A xt) = [()] := by simp [occA, p0A, xt, occ, List.finRange_succ]
        rw [hocc0, occA_p1_iterS]; rfl
    | p1One =>
        simp only [oscClause, oscOblig, oscQρ, cyclicCaseOK, p1A_symbol,
          Bool.and_eq_true, ↓reduceDIte, Fin.cast_refl,
          List.all_eq_true, List.mem_finRange, true_implies, List.mem_singleton]
        refine ⟨⟨by simp [occA_p1_iterS], fun i => by
            fin_cases i; exact agrees_iterS_iterShape k (qMid k) (2 * k + 1)⟩, ?_⟩
        intro b hb; subst hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        refine ⟨⟨by simp [acceptsAt, p0A, xt, DTA.evalTerm, oscDTA, qMid],
          fun _ _ => by simp [Reps.Inh, oscReps]⟩, ?_⟩
        right; refine ⟨trivial, ?_⟩
        have hocc0 : occA (p0A xt) = [()] := by simp [occA, p0A, xt, occ, List.finRange_succ]
        rw [hocc0, occA_p1_iterS]; rfl
    | p1Hi =>
        simp only [oscClause, oscOblig, oscQρ, cyclicCaseOK, p1A_symbol,
          Bool.and_eq_true, ↓reduceDIte, Fin.cast_refl,
          List.all_eq_true, List.mem_finRange, true_implies, List.mem_singleton]
        refine ⟨⟨by simp [occA_p1_iterS], fun i => by
            fin_cases i; exact agrees_iterS_iterShape k (qHi k hk) (2 * k + 1)⟩, ?_⟩
        intro b hb; subst hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
          decide_eq_true_eq]
        refine ⟨⟨by
          change decide ((2 * k + 2) % (k + 1) = 0) = true
          rw [decide_eq_true_eq]
          have h2 : 2 * k + 2 = (k + 1) * 2 := by omega
          rw [h2, Nat.mul_mod_right],
          fun _ _ => by simp [Reps.Inh, oscReps]⟩, ?_⟩
        right; refine ⟨trivial, ?_⟩
        have hocc0 : occA (p0A xt) = [()] := by simp [occA, p0A, xt, occ, List.finRange_succ]
        rw [hocc0, occA_p1_iterS]; rfl
  cover a ha := by
    rcases a with ⟨r, args⟩
    have hargs : args = ![args 0] := by funext i; fin_cases i; rfl
    rw [hargs] at ha ⊢
    let m := gval (args 0)
    have hm : args 0 = gnum m := (gnum_gval (args 0)).symm
    have hstate_mid : stateOf k (k + 1) = qMid k := by
      unfold stateOf qMid
      have hlt : k + 1 < 2 * k + 1 := by omega
      simp [hlt]
    cases r with
    | p0 =>
        have hp0 : m % (k + 1) = 0 := (oscDTA_p0_iff k hk (args 0)).mp ha
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hp0
        rcases c with _ | _ | _ | c'
        · -- `m = 0` → `p0Zero`
          have hm0 : args 0 = gnum 0 := by rw [hm, hc]; rfl
          refine ⟨.p0Zero, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i; simp [hm0, oscOblig, oscDTA_evalGround k hk, gval_gnum, stateOf, qZero]
          · fin_cases i; simp [hm0, oscOblig, gnum, trunc]
        · -- `m = k + 1` → `p0One`
          have hm1 : args 0 = gnum (k + 1 + 0) := by rw [hm, hc]; simp
          refine ⟨.p0One, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (args 0) = qMid k
            rw [hm1, oscDTA_evalGround k hk, gval_gnum]
            simpa using hstate_mid
          · fin_cases i
            change trunc (oscDTA k) (k + 1) (args 0) = iterShape k (k + 1) (.hole (qZero k))
            rw [hm1]
            simpa [stateOf, qZero] using trunc_gnum_add k hk (k + 1) 0
        · -- `m = 2*(k + 1)` → `p0Two`
          have hm2 : args 0 = gnum ((k + 1) + (k + 1)) := by rw [hm, hc]; congr 1; omega
          refine ⟨.p0Two, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (args 0) = qHi k hk
            rw [hm2, oscDTA_evalGround k hk, gval_gnum]
            unfold stateOf qHi
            have hge : ¬ (k + 1 + (k + 1) < 2 * k + 1) := by omega
            simp only [hge, ↓reduceDIte]
            ext; simp only []
            have hsub : k + 1 + (k + 1) - (2 * k + 1) = 1 := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)]
          · fin_cases i
            change trunc (oscDTA k) (k + 1) (args 0) = iterShape k (k + 1) (.hole (qMid k))
            rw [hm2]
            simpa [hstate_mid] using trunc_gnum_add k hk (k + 1) (k + 1)
        · -- `m = (k + 1) * (c' + 3)` → `p0Hi`
          let r' := (k + 1) * (c' + 2)
          have hmr : args 0 = gnum ((k + 1) + r') := by rw [hm, hc]; congr 1; simp [r']; ring
          have hs_r' : stateOf k r' = qHi k hk := by
            unfold stateOf qHi
            have hge : ¬ (r' < 2 * k + 1) := by simp [r']; nlinarith
            simp only [hge, ↓reduceDIte]
            ext; simp only []
            have hsub : r' - (2 * k + 1) = (k + 1) * c' + 1 := by simp [r']; ring_nf; omega
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hs_m : stateOf k ((k + 1) + r') = qHi k hk := by
            unfold stateOf qHi
            have hge : ¬ ((k + 1) + r' < 2 * k + 1) := by simp [r']; nlinarith
            simp only [hge, ↓reduceDIte]
            ext; simp only []
            have hsub : (k + 1) + r' - (2 * k + 1) = (k + 1) * (c' + 1) + 1 := by simp [r']; ring_nf; omega
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          refine ⟨.p0Hi, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (args 0) = qHi k hk
            rw [hmr, oscDTA_evalGround k hk, gval_gnum]
            exact hs_m
          · fin_cases i
            change trunc (oscDTA k) (k + 1) (args 0) = iterShape k (k + 1) (.hole (qHi k hk))
            rw [hmr]
            simpa [hs_r'] using trunc_gnum_add k hk (k + 1) r'
    | p1 =>
        have ⟨hge, hp1⟩ := (oscDTA_p1_iff k hk (args 0)).mp ha
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hp1
        have hdecomp : m = (2 * k + 1) + (k + 1) * c := by omega
        rcases c with _ | _ | c'
        · -- `m = 2k + 1` → `p1Zero`
          have hm0 : args 0 = gnum ((2 * k + 1) + 0) := by rw [hm, hdecomp]; simp
          refine ⟨.p1Zero, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (args 0) = qP1 k
            rw [hm0, oscDTA_evalGround k hk, gval_gnum]
            exact stateOf_p1_val k hk (qZero k) (by simp [qZero])
          · fin_cases i
            change trunc (oscDTA k) (2 * k + 1) (args 0) = iterShape k (2 * k + 1) (.hole (qZero k))
            rw [hm0]
            simpa [stateOf, qZero] using trunc_gnum_add k hk (2 * k + 1) 0
        · -- `m = (2k + 1) + (k + 1)` → `p1One`
          have hm1 : args 0 = gnum ((2 * k + 1) + (k + 1)) := by rw [hm, hdecomp]; simp
          refine ⟨.p1One, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (args 0) = qP1 k
            rw [hm1, oscDTA_evalGround k hk, gval_gnum]
            exact stateOf_p1_val k hk (qMid k) (by simp [qMid])
          · fin_cases i
            change trunc (oscDTA k) (2 * k + 1) (args 0) = iterShape k (2 * k + 1) (.hole (qMid k))
            rw [hm1]
            simpa [hstate_mid] using trunc_gnum_add k hk (2 * k + 1) (k + 1)
        · -- `m = (2k + 1) + (k + 1) * (c' + 2)` → `p1Hi`
          let r' := (k + 1) * (c' + 2)
          have hmr : args 0 = gnum ((2 * k + 1) + r') := by rw [hm, hdecomp]
          have hs_r' : stateOf k r' = qHi k hk := by
            unfold stateOf qHi
            have hge' : ¬ (r' < 2 * k + 1) := by simp [r']; nlinarith
            simp only [hge', ↓reduceDIte]
            ext; simp only []
            have hsub : r' - (2 * k + 1) = (k + 1) * c' + 1 := by simp [r']; ring_nf; omega
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          refine ⟨.p1Hi, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (args 0) = qP1 k
            rw [hmr, oscDTA_evalGround k hk, gval_gnum]
            unfold stateOf qP1
            have hge' : ¬ (2 * k + 1 + r' < 2 * k + 1) := by omega
            simp only [hge', ↓reduceDIte]
            ext; simp only []
            have hsub : 2 * k + 1 + r' - (2 * k + 1) = r' := by omega
            rw [hsub]
            simp [r']
          · fin_cases i
            change trunc (oscDTA k) (2 * k + 1) (args 0) = iterShape k (2 * k + 1) (.hole (qHi k hk))
            rw [hmr]
            simpa [hs_r'] using trunc_gnum_add k hk (2 * k + 1) r'
  backLink := oscBackLink
  backLink_cover v g _ hg_head _ b hb _ := by
    let m := gval (g ())
    have hgm : g () = gnum m := (gnum_gval (g ())).symm
    have hstate_mid : stateOf k (k + 1) = qMid k := by
      unfold stateOf qMid
      have hlt : k + 1 < 2 * k + 1 := by omega
      simp [hlt]
    cases v with
    | p0Zero => simp [oscClause] at hb
    | p0One =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        have hst : stateOf k m = qZero k := by
          have := hg_head () (by simp [oscClause, occA_p0_iterS])
          rwa [oscDTA_evalGround k hk] at this
        have hm0 : m = 0 := by
          unfold stateOf qZero at hst
          by_cases h : m < 2 * k + 1
          · simp [h] at hst; exact hst
          · simp only [h, ↓reduceDIte, Fin.mk.injEq] at hst; omega
        refine ⟨.p1Zero, rfl, rfl, fun i => ?_, fun i => ?_⟩
        · fin_cases i
          change (oscDTA k).evalGround (g.groundTerm (iterS (2 * k + 1) xt)) = qP1 k
          rw [groundTerm_iterS_gnum g (2 * k + 1) 0 (hm0 ▸ hgm), oscDTA_evalGround k hk, gval_gnum]
          exact stateOf_p1_val k hk (qZero k) (by simp [qZero])
        · fin_cases i
          change trunc (oscDTA k) (2 * k + 1) (g.groundTerm (iterS (2 * k + 1) xt)) =
            iterShape k (2 * k + 1) (.hole (qZero k))
          rw [groundTerm_iterS_gnum g (2 * k + 1) 0 (hm0 ▸ hgm)]
          simpa [stateOf, qZero] using trunc_gnum_add k hk (2 * k + 1) 0
    | p0Two =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        have hst : stateOf k m = qMid k := by
          have := hg_head () (by simp [oscClause, occA_p0_iterS])
          rwa [oscDTA_evalGround k hk] at this
        have hm1 : m = k + 1 := by
          unfold stateOf qMid at hst
          by_cases h : m < 2 * k + 1
          · simp [h] at hst; exact hst
          · simp only [h, ↓reduceDIte, Fin.mk.injEq] at hst; omega
        refine ⟨.p1One, rfl, rfl, fun i => ?_, fun i => ?_⟩
        · fin_cases i
          change (oscDTA k).evalGround (g.groundTerm (iterS (2 * k + 1) xt)) = qP1 k
          rw [groundTerm_iterS_gnum g (2 * k + 1) (k + 1) (hm1 ▸ hgm), oscDTA_evalGround k hk, gval_gnum]
          exact stateOf_p1_val k hk (qMid k) (by simp [qMid])
        · fin_cases i
          change trunc (oscDTA k) (2 * k + 1) (g.groundTerm (iterS (2 * k + 1) xt)) =
            iterShape k (2 * k + 1) (.hole (qMid k))
          rw [groundTerm_iterS_gnum g (2 * k + 1) (k + 1) (hm1 ▸ hgm)]
          simpa [hstate_mid] using trunc_gnum_add k hk (2 * k + 1) (k + 1)
    | p0Hi =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        have hst : stateOf k m = qHi k hk := by
          have := hg_head () (by simp [oscClause, occA_p0_iterS])
          rwa [oscDTA_evalGround k hk] at this
        have hmod0 : m % (k + 1) = 0 := by
          have hmem : p0G (gnum m) ∈ (oscDTA k).interp := by
            change decide (((oscDTA k).evalGround (gnum m)).val % (k + 1) = 0) = true
            rw [decide_eq_true_eq, oscDTA_evalGround k hk, gval_gnum, hst]
            simp only [qHi]
            have : 2 * k + 2 = (k + 1) * 2 := by omega
            rw [this, Nat.mul_mod_right]
          have := (oscDTA_p0_iff k hk (gnum m)).mp hmem
          rwa [gval_gnum] at this
        refine ⟨.p1Hi, rfl, rfl, fun i => ?_, fun i => ?_⟩
        · fin_cases i
          change (oscDTA k).evalGround (g.groundTerm (iterS (2 * k + 1) xt)) = qP1 k
          rw [groundTerm_iterS_gnum g (2 * k + 1) m hgm, oscDTA_evalGround k hk, gval_gnum]
          unfold stateOf qP1
          have hge : ¬ (2 * k + 1 + m < 2 * k + 1) := by omega
          simp only [hge, ↓reduceDIte]
          ext; simp only []
          have hsub : 2 * k + 1 + m - (2 * k + 1) = m := by omega
          rw [hsub, hmod0]
        · fin_cases i
          change trunc (oscDTA k) (2 * k + 1) (g.groundTerm (iterS (2 * k + 1) xt)) =
            iterShape k (2 * k + 1) (.hole (qHi k hk))
          rw [groundTerm_iterS_gnum g (2 * k + 1) m hgm]
          simpa [hst] using trunc_gnum_add k hk (2 * k + 1) m
    | p1Zero =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        have hst : stateOf k m = qZero k := by
          have := hg_head () (by simp [oscClause, occA_p1_iterS])
          rwa [oscDTA_evalGround k hk] at this
        have hm0 : m = 0 := by
          unfold stateOf qZero at hst
          by_cases h : m < 2 * k + 1
          · simp [h] at hst; exact hst
          · simp only [h, ↓reduceDIte, Fin.mk.injEq] at hst; omega
        refine ⟨.p0Zero, rfl, rfl, fun i => ?_, fun i => ?_⟩
        · fin_cases i
          change (oscDTA k).evalGround (g ()) = qZero k
          rw [oscDTA_evalGround k hk]
          exact hst
        · fin_cases i
          change trunc (oscDTA k) 1 (g ()) = .const ()
          rw [hgm, hm0]; rfl
    | p1One =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        have hst : stateOf k m = qMid k := by
          have := hg_head () (by simp [oscClause, occA_p1_iterS])
          rwa [oscDTA_evalGround k hk] at this
        have hm1 : m = k + 1 := by
          unfold stateOf qMid at hst
          by_cases h : m < 2 * k + 1
          · simp [h] at hst; exact hst
          · simp only [h, ↓reduceDIte, Fin.mk.injEq] at hst; omega
        refine ⟨.p0One, rfl, rfl, fun i => ?_, fun i => ?_⟩
        · fin_cases i
          change (oscDTA k).evalGround (g ()) = qMid k
          rw [oscDTA_evalGround k hk]
          exact hst
        · fin_cases i
          change trunc (oscDTA k) (k + 1) (g ()) = iterShape k (k + 1) (.hole (qZero k))
          rw [hgm, hm1]
          simpa [stateOf, qZero] using trunc_gnum_add k hk (k + 1) 0
    | p1Hi =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        have hst : stateOf k m = qHi k hk := by
          have := hg_head () (by simp [oscClause, occA_p1_iterS])
          rwa [oscDTA_evalGround k hk] at this
        have hge : 2 * k + 1 ≤ m := by
          unfold stateOf qHi at hst
          by_cases h : m < 2 * k + 1
          · simp only [h, ↓reduceDIte, Fin.mk.injEq] at hst; omega
          · omega
        have hrem1 : (m - (2 * k + 1)) % (k + 1) = 1 := by
          unfold stateOf qHi at hst
          have hnlt : ¬ (m < 2 * k + 1) := by omega
          simp only [hnlt, ↓reduceDIte, Fin.mk.injEq] at hst; omega
        by_cases hm2 : m = 2 * (k + 1)
        · refine ⟨.p0Two, Or.inl rfl, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (g ()) = qHi k hk
            rw [oscDTA_evalGround k hk]
            exact hst
          · fin_cases i
            change trunc (oscDTA k) (k + 1) (g ()) = iterShape k (k + 1) (.hole (qMid k))
            have hm_eq : g () = gnum ((k + 1) + (k + 1)) := by rw [hgm, hm2]; congr 1; omega
            rw [hm_eq]
            simpa [hstate_mid] using trunc_gnum_add k hk (k + 1) (k + 1)
        · let r' := m - (k + 1)
          have hdiv_eq : (k + 1) * ((m - (2 * k + 1)) / (k + 1)) + 1 = m - (2 * k + 1) := by
            have := Nat.div_add_mod (m - (2 * k + 1)) (k + 1)
            omega
          have hr'_ge : 2 * k + 2 ≤ r' := by
            have hq_pos : 1 ≤ (m - (2 * k + 1)) / (k + 1) := by
              cases hq : (m - (2 * k + 1)) / (k + 1) with
              | zero => rw [hq] at hdiv_eq; omega
              | succ _ => omega
            have hmul : k + 1 ≤ (k + 1) * ((m - (2 * k + 1)) / (k + 1)) :=
              Nat.le_mul_of_pos_right (k + 1) (by omega)
            omega
          have hs_r' : stateOf k r' = qHi k hk := by
            unfold stateOf qHi
            have hnlt : ¬ (r' < 2 * k + 1) := by omega
            simp only [hnlt, ↓reduceDIte]
            ext; simp only []
            have hsub : m - (2 * k + 1) = (r' - (2 * k + 1)) + (k + 1) := by omega
            rw [hsub, Nat.add_mod_right] at hrem1
            omega
          refine ⟨.p0Hi, Or.inr rfl, rfl, fun i => ?_, fun i => ?_⟩
          · fin_cases i
            change (oscDTA k).evalGround (g ()) = qHi k hk
            rw [oscDTA_evalGround k hk]
            exact hst
          · fin_cases i
            change trunc (oscDTA k) (k + 1) (g ()) = iterShape k (k + 1) (.hole (qHi k hk))
            have hm_eq : g () = gnum ((k + 1) + r') := by rw [hgm]; congr 1; omega
            rw [hm_eq]
            simpa [hs_r'] using trunc_gnum_add k hk (k + 1) r'
  scale := 1
  scale_pos := Nat.one_pos
  pot := oscPot k
  pot_valid v b hb _ w hbl := by
    cases v with
    | p0Zero => simp [oscClause] at hb
    | p0One =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        simp only [oscBackLink] at hbl; subst hbl
        simp only [oscClause, oscPot, nsymA_p1_iterS, nsymA_p0_iterS]; omega
    | p0Two =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        simp only [oscBackLink] at hbl; subst hbl
        simp only [oscClause, oscPot, nsymA_p1_iterS, nsymA_p0_iterS]; omega
    | p0Hi =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        simp only [oscBackLink] at hbl; subst hbl
        simp only [oscClause, oscPot, nsymA_p1_iterS, nsymA_p0_iterS]; omega
    | p1Zero =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        simp only [oscBackLink] at hbl; subst hbl
        have h0 : nsymA (p0A xt) = 0 := by simp [nsymA, p0A, xt, nsym]
        simp only [oscClause, oscPot, nsymA_p1_iterS, h0]; omega
    | p1One =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        simp only [oscBackLink] at hbl; subst hbl
        have h0 : nsymA (p0A xt) = 0 := by simp [nsymA, p0A, xt, nsym]
        simp only [oscClause, oscPot, nsymA_p1_iterS, h0]; omega
    | p1Hi =>
        simp only [oscClause, List.mem_singleton] at hb; subst hb
        simp only [oscBackLink] at hbl
        have h0 : nsymA (p0A xt) = 0 := by simp [nsymA, p0A, xt, nsym]
        rcases hbl with rfl | rfl <;>
          (simp only [oscClause, oscPot, nsymA_p1_iterS, h0]; omega)

/-- **Exact least Herbrand model of `oscFamily k`** for every `k ≥ 1`:
    proved via `ClosedUnder` + 7-vertex `CyclicCert`, even though one-step `Justified` fails. -/
theorem oscFamily_exact (k : ℕ) (hk : 1 ≤ k) :
    leastHerbrandModel (kbOf (prog k)) = (oscDTA k).interp :=
  CyclicCert.exact_of_closed_cyclic (oscDTA_closed k hk) (oscCyclicCert k hk)

private theorem height_cast {p : Program sig} {a b : GroundAtom sig} (h : a = b) (d : HornDeriv p a) :
    (h ▸ d).height = d.height := by
  subst h; rfl

private theorem oscFamily_p1_height_step (k : ℕ) (n : ℕ)
    (hrec : ∀ d0 : HornDeriv (prog k) (p0G (gnum ((k + 1) * n))), 2 * n + 1 ≤ d0.height)
    (d1 : HornDeriv (prog k) (p1G (gnum (2 * k + 1 + (k + 1) * n)))) :
    2 * n + 2 ≤ d1.height := by
  generalize hb1 : p1G (gnum (2 * k + 1 + (k + 1) * n)) = b1 at d1
  cases d1 with
  | rule c1 hc1 g1 kids1 =>
      simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hc1
      rcases hc1 with rfl | rfl | rfl
      · cases congrArg GroundAtom.symbol hb1
      · cases congrArg GroundAtom.symbol hb1
      · have harg1 := congrFun (eq_of_heq (GroundAtom.mk.inj hb1).2) 0
        simp only [p1A, Matrix.cons_val_zero] at harg1
        have hg1x : g1 () = gnum ((k + 1) * n) := by
          have h2 := groundTerm_iterS_gnum g1 (2 * k + 1) (gval (g1 ())) (gnum_gval (g1 ())).symm
          rw [h2] at harg1
          have hv := gnum_inj harg1
          have hv' : gval (g1 ()) = (k + 1) * n := by omega
          rw [← gnum_gval (g1 ()), hv']
        let d0 : HornDeriv (prog k) (g1.groundAtom (p0A xt)) :=
          kids1 (p0A xt) List.mem_cons_self
        have h0_eq : g1.groundAtom (p0A xt) = p0G (gnum ((k + 1) * n)) := by
          simp only [Grounding.groundAtom, p0A, p0G, xt]
          congr 1; funext i; fin_cases i
          simp [Grounding.groundTerm, hg1x]
        have hih := hrec (h0_eq ▸ d0)
        rw [height_cast h0_eq d0] at hih
        simp only [HornDeriv.height, List.attach_cons, List.attach_nil,
          List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
        have hle := le_max_left (kids1 (p0A xt) List.mem_cons_self).height 0
        change 2 * n + 1 ≤ (kids1 (p0A xt) List.mem_cons_self).height at hih
        omega

/-- Ground derivation height grows linearly (`≥ 2 * n + 1`) on `p0(s^{(k+1)*n}(z))` while the
    cyclic certificate stays constant size (`7` vertices) for all `n` and all `k ≥ 1`. -/
theorem oscFamily_height_lower_bound (k : ℕ) (hk : 1 ≤ k) :
    ∀ n (d : HornDeriv (prog k) (p0G (gnum ((k + 1) * n)))),
      2 * n + 1 ≤ d.height
  | 0, d => by
      generalize ha : p0G (gnum ((k + 1) * 0)) = a at d
      cases d with
      | rule _ _ _ _ => simp [HornDeriv.height]
  | n + 1, d => by
      generalize ha : p0G (gnum ((k + 1) * (n + 1))) = a at d
      cases d with
      | rule c hc g kids =>
          simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · -- Clause 1 head is `p0(z)` ≠ `p0(s^{(k+1)*(n+1)}(z))`
            have harg := congrFun (eq_of_heq (GroundAtom.mk.inj ha).2) 0
            simp only [p0A, zt, Grounding.groundTerm, Matrix.cons_val_zero] at harg
            have h0 := gnum_inj (show gnum ((k + 1) * (n + 1)) = gnum 0 from harg)
            have hpos : 0 < (k + 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
            omega
          · -- Clause 2: body is `p1(s^{2k+1}(x))` where `x = gnum ((k+1)*n)`
            have harg := congrFun (eq_of_heq (GroundAtom.mk.inj ha).2) 0
            simp only [p0A, Matrix.cons_val_zero] at harg
            have hgx : g () = gnum ((k + 1) * n) := by
              have h1 := groundTerm_iterS_gnum g (k + 1) (gval (g ())) (gnum_gval (g ())).symm
              rw [h1] at harg
              have hv := gnum_inj harg
              have hv' : gval (g ()) = (k + 1) * n := by
                have : (k + 1) * (n + 1) = (k + 1) + (k + 1) * n := by ring
                omega
              rw [← gnum_gval (g ()), hv']
            let d1 : HornDeriv (prog k) (g.groundAtom (p1A (iterS (2 * k + 1) xt))) :=
              kids (p1A (iterS (2 * k + 1) xt)) List.mem_cons_self
            have h1_eq : g.groundAtom (p1A (iterS (2 * k + 1) xt)) =
                p1G (gnum ((2 * k + 1) + (k + 1) * n)) := by
              simp only [Grounding.groundAtom, p1A, p1G]
              congr 1; funext i; fin_cases i
              exact groundTerm_iterS_gnum g (2 * k + 1) ((k + 1) * n) hgx
            have hd1_ge' : 2 * n + 2 ≤ (h1_eq ▸ d1 : HornDeriv (prog k) (p1G (gnum (2 * k + 1 + (k + 1) * n)))).height :=
              oscFamily_p1_height_step k n (oscFamily_height_lower_bound k hk n) (h1_eq ▸ d1)
            rw [height_cast h1_eq d1] at hd1_ge'
            simp only [HornDeriv.height, List.attach_cons, List.attach_nil,
              List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
            have hle := le_max_left (kids (p1A (iterS (2 * k + 1) xt)) List.mem_cons_self).height 0
            change 2 * n + 2 ≤ (kids (p1A (iterS (2 * k + 1) xt)) List.mem_cons_self).height at hd1_ge'
            omega
          · cases congrArg GroundAtom.symbol ha

end OscFamily

/-! ## Section 6: Refutations and Boundary Classifications
    (Naive Cycle Rule, Nullary Clauses, and Nonlinear Head/Body Clauses) -/

namespace InductionControls

/-! ### 6.1 Refutation of the naive cycle rule `p(x) ← p(x)` without base case -/

abbrev unarySig : LPSignature.{0, 0, 0, 0} where
  constants := Unit
  vars := Unit
  relationSymbols := Unit
  relationArity := fun _ => 1
  functionSymbols := Unit
  functionArity := fun _ => 1

def cycleProg : Program unarySig :=
  [ ⟨⟨(), ![.var ()]⟩, [⟨(), ![.var ()]⟩]⟩ ]

def univDTA : DTA unarySig Unit where
  constState _ := ()
  funState _ _ := ()
  relState _ _ := true

def univReps : Reps univDTA where
  rep _ := some (.const ())
  rep_state _ _ _ := rfl
  const_closed _ := rfl
  fun_closed _ _ _ := rfl

/-- `univDTA` is closed under `p(x) ← p(x)` (so `μT ⊆ univDTA.interp` trivially),
    yet the least Herbrand model is empty and no ground atom has a finite derivation. -/
theorem cycle_closed_but_empty :
    ClosedUnder univDTA univReps cycleProg ∧
    leastHerbrandModel (kbOf cycleProg) = ∅ ∧
    (∀ a : GroundAtom unarySig, IsEmpty (HornDeriv cycleProg a)) ∧
    ¬ ∃ (V : Type) (_ : Fintype V) (rank : Unit → ℕ),
        Nonempty (CyclicCert univDTA univReps
          ⟨[()], fun _ => by simp, [()], fun _ => by simp, [()], fun _ => by simp,
           [()], fun _ => by simp, .const ()⟩ cycleProg rank V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc qρ _ _
    simp [acceptsAt, univDTA]
  · apply Set.Subset.antisymm _ (Set.empty_subset _)
    apply leastHerbrandModel_is_least
    rw [isModel, T_P_LP_le_iff]
    refine ⟨Set.Subset.rfl, ?_⟩
    intro c g hc hbody
    simp only [kbOf, cycleProg, List.mem_singleton] at hc
    subst hc
    exact hbody ⟨(), ![.var ()]⟩ List.mem_cons_self
  · intro a
    refine ⟨fun d => ?_⟩
    have hm := mem_least_of_hornDeriv d
    have hemp : leastHerbrandModel (kbOf cycleProg) = ∅ := by
      apply Set.Subset.antisymm _ (Set.empty_subset _)
      apply leastHerbrandModel_is_least
      rw [isModel, T_P_LP_le_iff]
      refine ⟨Set.Subset.rfl, ?_⟩
      intro c g hc hbody
      simp only [kbOf, cycleProg, List.mem_singleton] at hc
      subst hc
      exact hbody ⟨(), ![.var ()]⟩ List.mem_cons_self
    rw [hemp] at hm
    exact hm
  · rintro ⟨V, hfin, rank, ⟨C⟩⟩
    have hm := C.interp_subset_least (show (⟨(), ![.const ()]⟩ : GroundAtom unarySig) ∈ univDTA.interp from rfl)
    have hemp : leastHerbrandModel (kbOf cycleProg) = ∅ := by
      apply Set.Subset.antisymm _ (Set.empty_subset _)
      apply leastHerbrandModel_is_least
      rw [isModel, T_P_LP_le_iff]
      refine ⟨Set.Subset.rfl, ?_⟩
      intro c g hc hbody
      simp only [kbOf, cycleProg, List.mem_singleton] at hc
      subst hc
      exact hbody ⟨(), ![.var ()]⟩ List.mem_cons_self
    rw [hemp] at hm
    exact hm

/-! ### 6.2 Nullary Clauses: Acyclic Accepted vs. Zero-Delta Cycle Refuted -/

abbrev nullarySig : LPSignature.{0, 0, 0, 0} where
  constants := Unit
  vars := Unit
  relationSymbols := Bool
  relationArity := fun _ => 0
  functionSymbols := Empty
  functionArity := Empty.elim

def nullaryA : Atom nullarySig := ⟨true, Fin.elim0⟩
def nullaryB : Atom nullarySig := ⟨false, Fin.elim0⟩
def nullaryAG : GroundAtom nullarySig := ⟨true, Fin.elim0⟩
def nullaryBG : GroundAtom nullarySig := ⟨false, Fin.elim0⟩

/-- Acyclic nullary program: `a ← b`, `b.` -/
def nullaryAcyclicProg : Program nullarySig := [ ⟨nullaryA, [nullaryB]⟩, ⟨nullaryB, []⟩ ]

/-- Cyclic nullary program: `a ← b`, `b ← a` (zero weight delta on both edges). -/
def nullaryCycleProg : Program nullarySig := [ ⟨nullaryA, [nullaryB]⟩, ⟨nullaryB, [nullaryA]⟩ ]

def nullaryAllDTA : DTA nullarySig Unit where
  constState _ := ()
  funState f _ := f.elim
  relState _ _ := true

def nullaryReps : Reps nullaryAllDTA where
  rep _ := some (.const ())
  rep_state _ _ _ := rfl
  const_closed _ := rfl
  fun_closed f _ _ := f.elim

/-- Acyclic nullary program is certified with constant zero rank and potential `pot(a)=1, pot(b)=0`
    (edge weight `Δ = 0` with strictly decreasing potential — or rank drop `rank(b)=0 < rank(a)=1`). -/
theorem nullary_acyclic_exact :
    leastHerbrandModel (kbOf nullaryAcyclicProg) = nullaryAllDTA.interp := by
  let F : Finite nullarySig Unit :=
    ⟨[()], fun _ => by simp, [()], fun _ => by simp, [], fun f => f.elim,
     [true, false], fun r => by cases r <;> simp, .const ()⟩
  let C : CyclicCert nullaryAllDTA nullaryReps F nullaryAcyclicProg (fun _ => 0) Bool :=
    { oblig := fun b => ⟨b, Fin.elim0, 0, Fin.elim0⟩
      clause := fun b => if b then ⟨nullaryA, [nullaryB]⟩ else ⟨nullaryB, []⟩
      qρ := fun _ _ => ()
      clause_mem := fun b => by cases b <;> simp [nullaryAcyclicProg]
      local_ok := fun b => by
        cases b <;> simp [cyclicCaseOK, cyclicPremiseOK, nullaryA, nullaryB, occA,
          acceptsAt, nullaryAllDTA, subbag]
      cover := fun a _ => ⟨a.symbol, rfl, fun i => i.elim0, fun i => i.elim0⟩
      backLink := fun v _ w => v = true ∧ w = false
      backLink_cover := fun v g _ _ _ b hb _ => by
        cases v
        · simp at hb
        · simp only [↓reduceIte, List.mem_singleton] at hb; subst hb
          exact ⟨false, ⟨rfl, rfl⟩, rfl, fun i => i.elim0, fun i => i.elim0⟩
      scale := 1
      scale_pos := Nat.one_pos
      pot := fun b => if b then 1 else 0
      pot_valid := fun v b hb _ w hbl => by
        rcases hbl with ⟨rfl, rfl⟩
        simp only [↓reduceIte, List.mem_singleton] at hb; subst hb
        simp [nsymA, nullaryA, nullaryB] }
  have hcl : ClosedUnder nullaryAllDTA nullaryReps nullaryAcyclicProg := by
    intro _ _ _ _ _; simp [acceptsAt, nullaryAllDTA]
  exact CyclicCert.exact_of_closed_cyclic hcl C

/-- Cyclic nullary program `a ← b, b ← a` has empty least Herbrand model despite `nullaryAllDTA`
    being closed under it; its zero-delta cycle `a ↔ b` fails `NoNonNegCycle`. -/
theorem nullary_cycle_empty :
    ClosedUnder nullaryAllDTA nullaryReps nullaryCycleProg ∧
    leastHerbrandModel (kbOf nullaryCycleProg) = ∅ ∧
    ¬ WeightedGraph.NoNonNegCycle (⟨[(true, false, 0), (false, true, 0)]⟩ : WeightedGraph Bool) := by
  refine ⟨fun _ _ _ _ _ => by simp [acceptsAt, nullaryAllDTA], ?_, ?_⟩
  · apply Set.Subset.antisymm _ (Set.empty_subset _)
    apply leastHerbrandModel_is_least
    rw [isModel, T_P_LP_le_iff]
    refine ⟨Set.Subset.rfl, ?_⟩
    intro c g hc hbody
    simp only [kbOf, nullaryCycleProg, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hbody nullaryB List.mem_cons_self
    · exact hbody nullaryA List.mem_cons_self
  · intro hnc
    let G : WeightedGraph Bool := ⟨[(true, false, 0), (false, true, 0)]⟩
    have h1 : G.HasEdge true false 0 := by simp [G, WeightedGraph.HasEdge]
    have h2 : G.HasEdge false true 0 := by simp [G, WeightedGraph.HasEdge]
    have hw : G.Walk true true 2 0 :=
      WeightedGraph.Walk.cons h1 (WeightedGraph.Walk.cons h2 (WeightedGraph.Walk.nil true))
    have := hnc true 2 0 (by omega) hw
    omega

/-! ### 6.3 Nonlinear Head and Nonlinear Body Classifications -/

/-- **Nonlinear head boundary (`diag(x, x)`)**:
    Over numerals `z, s`, the clause `diag(x, x).` has a nonlinear head (`occA = [x, x]`, not `Nodup`),
    and no finite DTA recognizes its least Herbrand model (`diag(s^m(z), s^n(z)) ↔ m = n`).
    In particular, any finite DTA accepting all `diag(t, t)` must also accept some off-diagonal
    `diag(s^m(z), s^n(z))` with `m ≠ n`, which is not derivable. -/
abbrev diagSig : LPSignature.{0, 0, 0, 0} where
  constants := Unit
  vars := Unit
  relationSymbols := Unit
  relationArity := fun _ => 2
  functionSymbols := Unit
  functionArity := fun _ => 1

def diagProg : Program diagSig :=
  [ ⟨⟨(), ![.var (), .var ()]⟩, []⟩ ]

def diagNum : ℕ → GroundTerm diagSig
  | 0 => .const ()
  | n + 1 => .app () ![diagNum n]

theorem diagNum_inj {m n : ℕ} (h : diagNum m = diagNum n) : m = n := by
  induction m generalizing n with
  | zero => cases n with | zero => rfl | succ _ => cases h
  | succ m ih =>
      cases n with
      | zero => cases h
      | succ n =>
          have harg := congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0
          simp only [Matrix.cons_val_zero] at harg
          exact congrArg Nat.succ (ih harg)

theorem diag_nonlinear_head_no_finite_dta (Q : Type) [Fintype Q] (A : DTA diagSig Q) :
    A.interp ≠ leastHerbrandModel (kbOf diagProg) := by
  intro heq
  let f : Fin (Fintype.card Q + 1) → Q := fun i => A.evalGround (diagNum i.val)
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hdiag_mem : (⟨(), ![diagNum i.val, diagNum i.val]⟩ : GroundAtom diagSig) ∈
      leastHerbrandModel (kbOf diagProg) := by
    have hcl := leastHerbrandModel_clause (kbOf diagProg)
      ⟨⟨(), ![.var (), .var ()]⟩, []⟩ List.mem_cons_self (fun _ => diagNum i.val)
      (fun _ h => by cases h)
    have hat : Grounding.groundAtom (fun _ : Unit => diagNum i.val) ⟨(), ![.var (), .var ()]⟩ =
        ⟨(), ![diagNum i.val, diagNum i.val]⟩ := by
      simp only [Grounding.groundAtom]; congr 1; funext idx; fin_cases idx <;> rfl
    rwa [hat] at hcl
  rw [← heq] at hdiag_mem
  have hoff_mem : (⟨(), ![diagNum i.val, diagNum j.val]⟩ : GroundAtom diagSig) ∈ A.interp := by
    change A.relState () (fun idx => A.evalGround (![diagNum i.val, diagNum j.val] idx)) = true
    have hfun : (fun idx : Fin 2 => A.evalGround (![diagNum i.val, diagNum j.val] idx)) =
        (fun idx : Fin 2 => A.evalGround (![diagNum i.val, diagNum i.val] idx)) := by
      funext idx; fin_cases idx
      · rfl
      · exact hij.symm
    rw [hfun]
    exact hdiag_mem
  rw [heq] at hoff_mem
  -- Every member of `leastHerbrandModel (kbOf diagProg)` has equal arguments.
  have hdiag_only : leastHerbrandModel (kbOf diagProg) ⊆
      { a : GroundAtom diagSig | a.args 0 = a.args 1 } := by
    apply leastHerbrandModel_is_least
    rw [isModel, T_P_LP_le_iff]
    refine ⟨Set.empty_subset _, ?_⟩
    intro c g hc _
    simp only [kbOf, diagProg, List.mem_singleton] at hc
    subst hc
    rfl
  have hsame : diagNum i.val = diagNum j.val := hdiag_only hoff_mem
  exact hne (Fin.ext (diagNum_inj hsame))

/-- **Nonlinear body boundary**:
    1. On equal rank (`rank p = rank q`), `p(s(x)) ← q(x, x)` violates `subbag [x, x] [x]`,
       and indeed `aweight (q(s^2(z), s^2(z))) = 6 > 4 = aweight (p(s^3(z)))`, so variable
       duplication defeats additive `aweight` descent.
    2. On strict rank drop (`rank q < rank p`), the same nonlinear body clause is admitted by
       `cyclicPremiseOK` (`cyclicPremiseOK = true`). -/
theorem nonlinear_body_classification :
    let sigNB : LPSignature.{0, 0, 0, 0} :=
      { constants := Unit, vars := Unit, relationSymbols := Bool,
        relationArity := fun b => if b then 1 else 2,
        functionSymbols := Unit, functionArity := fun _ => 1 }
    let headP : Atom sigNB := ⟨true, ![.app () ![.var ()]]⟩
    let bodyQ : Atom sigNB := ⟨false, ![.var (), .var ()]⟩
    let c : Clause sigNB := ⟨headP, [bodyQ]⟩
    let A : DTA sigNB Unit := ⟨fun _ => (), fun _ _ => (), fun _ _ => true⟩
    let R : Reps A := ⟨fun _ => some (.const ()), fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    let g2 : Grounding sigNB := fun _ => .app () ![.app () ![.const ()]]
    subbag (occA bodyQ) (occA headP) = false ∧
    aweight (g2.groundAtom headP) < aweight (g2.groundAtom bodyQ) ∧
    cyclicPremiseOK A R (fun _ => 0) c (fun _ => ()) bodyQ = false ∧
    cyclicPremiseOK A R (fun b => if b then 1 else 0) c (fun _ => ()) bodyQ = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end InductionControls

end Mettapedia.Logic.SaturatedModels.CyclicReadout
