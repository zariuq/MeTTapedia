module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellFounded

/-!
# Demand, determination and refinement

A finite set of experiments distinguishes a finite-index quotient, but
there is no general test for stabilization at the initial stage using
only a finite observation of each stream. Here finite use is pointwise,
not a shared bound on all streams.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RoutesCDE

/-! ## Section 1: Route C — Demand-Driven Residual Models & Checked Progress -/

namespace DemandResidual

/-- A local demand-driven evaluation specification on query states `Q`:
    - `base q = some b`: immediately resolved local answer `b`,
    - `base q = none`: delegates via conjunction over finite dependency list `deps q`
      (representing residual proof obligations needed to confirm `q`). -/
structure DemandSpec (Q : Type*) where
  base : Q → Option Bool
  deps : Q → List Q

/-- Semantic consistency of a Boolean valuation `val : Q → Bool` with `spec`. -/
def DemandSpec.Consistent {Q : Type*} (spec : DemandSpec Q) (val : Q → Bool) : Prop :=
  ∀ q : Q,
    match spec.base q with
    | some b => val q = b
    | none => val q = (spec.deps q).all val

/-- A well-founded progress certificate: every dependency strictly decreases `rank`. -/
def DemandSpec.HasRank {Q : Type*} (spec : DemandSpec Q) (rank : Q → ℕ) : Prop :=
  ∀ q : Q, spec.base q = none → ∀ q' ∈ spec.deps q, rank q' < rank q

/-- Fuel-indexed demand evaluator (visits ONLY the reachable residual closure of `q`!). -/
def DemandSpec.evalFuel {Q : Type*} (spec : DemandSpec Q) : ℕ → Q → Option Bool
  | 0, _ => none
  | fuel + 1, q =>
      match spec.base q with
      | some b => some b
      | none =>
          let rec allFuel : List Q → Option Bool
            | [] => some true
            | hd :: tl =>
                match spec.evalFuel fuel hd with
                | none => none
                | some false => some false
                | some true => allFuel tl
          allFuel (spec.deps q)

/-- **Theorem C1 (Soundness & Completeness of Checked Well-Founded Demand Evaluation)**:
    If `rank` is a valid progress witness (`spec.HasRank rank`) and `val` is ANY consistent
    valuation (`spec.Consistent val`), then `spec.evalFuel (rank q + 1) q = some (val q)`!
    In particular, the consistent valuation is **uniquely determined** on the queried closure! -/
theorem demand_eval_sound_of_wf {Q : Type*} (spec : DemandSpec Q) (rank : Q → ℕ)
    (hrank : spec.HasRank rank) (val : Q → Bool) (hval : spec.Consistent val) :
    ∀ (k : ℕ) (q : Q), rank q < k → spec.evalFuel k q = some (val q) := by
  intro k
  induction k with
  | zero => intro q h; omega
  | succ m ih =>
      intro q hlt
      unfold DemandSpec.evalFuel
      have hq := hval q
      cases hb : spec.base q with
      | some b =>
          rw [hb] at hq
          simp [hq]
      | none =>
          rw [hb] at hq
          have hall : ∀ l : List Q, (∀ q' ∈ l, rank q' < m) →
              DemandSpec.evalFuel.allFuel spec m l = some (l.all val) := by
            intro l
            induction l with
            | nil => intro _; unfold DemandSpec.evalFuel.allFuel; rfl
            | cons hd tl ihtl =>
                intro hl
                have hhd : spec.evalFuel m hd = some (val hd) :=
                  ih hd (hl hd (List.mem_cons_self ..))
                unfold DemandSpec.evalFuel.allFuel
                rw [hhd]
                cases hv : val hd with
                | false => simp [List.all_cons, hv]
                | true =>
                    simp only [List.all_cons, hv, Bool.true_and]
                    exact ihtl fun q' hq' => hl q' (List.mem_cons_of_mem hd hq')
          have hdeps : ∀ q' ∈ spec.deps q, rank q' < m := fun q' hq' => by
            have := hrank q hb q' hq'
            omega
          rw [hall (spec.deps q) hdeps, hq]

/-- **Corollary**: Under a checked progress witness, consistent valuations are unique! -/
theorem demand_unique_of_wf {Q : Type*} (spec : DemandSpec Q) (rank : Q → ℕ)
    (hrank : spec.HasRank rank) {v₁ v₂ : Q → Bool}
    (h1 : spec.Consistent v₁) (h2 : spec.Consistent v₂) : v₁ = v₂ := by
  funext q
  have e1 := demand_eval_sound_of_wf spec rank hrank v₁ h1 (rank q + 1) q (Nat.lt_succ_self _)
  have e2 := demand_eval_sound_of_wf spec rank hrank v₂ h2 (rank q + 1) q (Nat.lt_succ_self _)
  exact Option.some.inj (e1.symm.trans e2)

/-- **Theorem C2 (Compulsory Negative Control — Unproductive Cycle Must NOT Certify Truth!)**:
    Consider the 1-state self-loop `specCycle` (`base () = none, deps () = [()]`).
    1. BOTH `valTrue := fun _ => true` AND `valFalse := fun _ => false` satisfy `specCycle.Consistent`!
    2. NO well-founded rank `rank : Unit → ℕ` can satisfy `specCycle.HasRank rank`!
    3. Therefore, any naive "cycle = proved" checker certifies `val () = true` even when the true
       least-fixed-point answer is `false` — proving why a checked progress condition is mandatory! -/
def specCycle : DemandSpec Unit where
  base _ := none
  deps _ := [()]

theorem unproductive_cycle_ambiguous_and_unrankable :
    specCycle.Consistent (fun _ => true) ∧
    specCycle.Consistent (fun _ => false) ∧
    (∀ rank : Unit → ℕ, ¬ specCycle.HasRank rank) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun rank hrank => ?_⟩
  have hlt := hrank () rfl () (List.mem_singleton_self ())
  exact Nat.lt_irrefl _ hlt

/-- A two-node dependency inside an exponentially larger ambient type.
This is a size and fuel example, not a time bound for a competing solver. -/
def sparseDemand (N : ℕ) (hN : 1 ≤ N) : DemandSpec (Fin (2 ^ N)) where
  base q := if q.val = 1 then some true else if q.val = 0 then none else some false
  deps q := if q.val = 0 then [⟨1, by have : 2 ≤ 2 ^ N := Nat.le_self_pow (by omega) 2; omega⟩] else []

theorem demand_avoids_exponential_ambient_blowup (N : ℕ) (hN : 1 ≤ N) :
    Fintype.card (Fin (2 ^ N)) = 2 ^ N ∧
    (sparseDemand N hN).evalFuel 2 ⟨0, Nat.two_pow_pos N⟩ = some true := by
  constructor
  · exact Fintype.card_fin (2 ^ N)
  · simp [sparseDemand, DemandSpec.evalFuel, DemandSpec.evalFuel.allFuel]

end DemandResidual

/-! ## Section 2: Route D — Proof-Directed vs Direct Model Queries -/

namespace ProofDirectedEquiv

/-- Abstract semantic consequence: every model in class `ModelsOf T` satisfies query `q`. -/
def Entails {World Query : Type*} (ModelsOf : Set World) (Sat : World → Query → Prop) (q : Query) : Prop :=
  ∀ w ∈ ModelsOf, Sat w q

/-- Theory `T` (via its model class `ModelsOf`) uniquely determines designated world `w₀` on
    query family `Q` iff every `q ∈ Q` has the same truth value in all models of `T` as in `w₀`. -/
def UniquelyDeterminesOn {World Query : Type*} (ModelsOf : Set World)
    (Sat : World → Query → Prop) (w₀ : World) (Q : Set Query) : Prop :=
  w₀ ∈ ModelsOf ∧ ∀ q ∈ Q, ∀ w ∈ ModelsOf, (Sat w q ↔ Sat w₀ q)

/-- **Theorem D1 (Exact Proof-Directed / Model-Query Equivalence)**:
    Whenever `T` uniquely determines `w₀` on `Q` (for instance, a ground-complete equational
    diagram + normal-form separation axioms on ground equalities), proof-directed entailment
    `Entails ModelsOf Sat q` is EXACTLY equivalent to direct model truth `Sat w₀ q`! -/
theorem proof_directed_iff_designated_model {World Query : Type*}
    {ModelsOf : Set World} {Sat : World → Query → Prop} {w₀ : World} {Q : Set Query}
    (hdet : UniquelyDeterminesOn ModelsOf Sat w₀ Q) {q : Query} (hq : q ∈ Q) :
    Entails ModelsOf Sat q ↔ Sat w₀ q := by
  constructor
  · intro hent; exact hent w₀ hdet.1
  · intro h0 w hw; exact (hdet.2 q hq w hw).mpr h0

/-- **Theorem D2 (Sharp Separation — Entailment From `P` Alone Does Not Characterize `M₀`)**:
    With `World = Bool`, `ModelsOf = {true, false}`, `w₀ = true`, `Sat w () = (w = true)`:
    `w₀` satisfies `q`, yet `P` entails NEITHER `q` NOR `¬q`! -/
theorem entailment_strictly_weaker_without_characterization :
    let ModelsOf : Set Bool := Set.univ
    let Sat : Bool → Unit → Prop := fun w _ => w = true
    Sat true () ∧
    ¬ Entails ModelsOf Sat () ∧
    ¬ Entails ModelsOf (fun w q => ¬ Sat w q) () := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h; exact Bool.noConfusion (h false trivial)
  · intro h; exact h true trivial rfl

end ProofDirectedEquiv

/-! ## Section 3: Route E — Oracle-Free Refinement Synthesis & Stabilization Undecidability -/

namespace RefinementSynthesis

/-- Exact observational indistinguishability wrt an infinite stream of Boolean experiments `exp`. -/
def Indist {S : Type*} (exp : ℕ → S → Bool) (s₁ s₂ : S) : Prop :=
  ∀ k : ℕ, exp k s₁ = exp k s₂

/-- Finite-prefix equivalence after inspecting only the first `n` experiments `0, ..., n - 1`
    (this is the exact partition maintained by witness-splitting refinement at step `n`!). -/
def PrefixEquiv {S : Type*} (exp : ℕ → S → Bool) (n : ℕ) (s₁ s₂ : S) : Prop :=
  ∀ k : ℕ, k < n → exp k s₁ = exp k s₂

def indistSetoid {S : Type*} (exp : ℕ → S → Bool) : Setoid S where
  r := Indist exp
  iseqv := ⟨fun _ _ => rfl, fun h k => (h k).symm, fun h1 h2 k => (h1 k).trans (h2 k)⟩

/-- Monotonicity of witness-splitting refinement: `PrefixEquiv exp (n + 1)` refines `PrefixEquiv exp n`,
    and every `PrefixEquiv exp n` is coarser than `Indist exp`. -/
theorem indist_implies_prefixEquiv {S : Type*} (exp : ℕ → S → Bool) (n : ℕ) {s₁ s₂ : S}
    (h : Indist exp s₁ s₂) : PrefixEquiv exp n s₁ s₂ :=
  fun k _ => h k

theorem prefixEquiv_antitone {S : Type*} (exp : ℕ → S → Bool) {m n : ℕ} (hmn : m ≤ n) {s₁ s₂ : S}
    (h : PrefixEquiv exp n s₁ s₂) : PrefixEquiv exp m s₁ s₂ :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hmn)

/-- **Theorem E1 (Oracle-Free Convergence in the Limit Under Finite Residual Index)**:
    If the exact minimal adequate quotient `Quotient (indistSetoid exp)` is FINITE
    (`Finite (Quotient (indistSetoid exp))`), then there exists a finite stabilization step `N : ℕ`
    such that for ALL `n ≥ N`, the oracle-free prefix partition `PrefixEquiv exp n` equals the
    EXACT minimal quotient `Indist exp` on ALL pairs of states `(s₁, s₂)`!

    Notice: this requires ZERO equivalence oracle and works even when `S` itself is INFINITE! -/
theorem refinement_converges_in_limit_of_finite_index {S : Type*} (exp : ℕ → S → Bool)
    [Fintype (Quotient (indistSetoid exp))] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s₁ s₂ : S, PrefixEquiv exp n s₁ s₂ ↔ Indist exp s₁ s₂ := by
  classical
  let Q := Quotient (indistSetoid exp)
  -- Choose a concrete representative for each equivalence class in the finite quotient `Q`
  choose rep hrep using fun q : Q => Quotient.exists_rep q
  -- For any two distinct classes `q₁ ≠ q₂`, their representatives are distinguishable by some `k`!
  have hsep : ∀ p : Q × Q, p.1 ≠ p.2 → ∃ k : ℕ, exp k (rep p.1) ≠ exp k (rep p.2) := by
    rintro ⟨q₁, q₂⟩ hne
    by_contra hall
    push Not at hall
    apply hne
    rw [← hrep q₁, ← hrep q₂]
    exact Quotient.sound hall
  -- Collect a separating experiment index for every distinct pair in `Q × Q`
  let sepIdx : Q × Q → ℕ := fun p =>
    if h : p.1 ≠ p.2 then Classical.choose (hsep p h) + 1 else 0
  let N : ℕ := (Finset.univ : Finset (Q × Q)).sup sepIdx
  refine ⟨N, fun n hn s₁ s₂ => ⟨fun hpre => ?_, indist_implies_prefixEquiv exp n⟩⟩
  let q₁ : Q := Quotient.mk (indistSetoid exp) s₁
  let q₂ : Q := Quotient.mk (indistSetoid exp) s₂
  have hqeq : q₁ = q₂ := by
    by_contra hne
    let k := Classical.choose (hsep (q₁, q₂) hne)
    have hk_ne : exp k (rep q₁) ≠ exp k (rep q₂) := Classical.choose_spec (hsep (q₁, q₂) hne)
    have hk_lt_N : k + 1 ≤ N := by
      have hle : sepIdx (q₁, q₂) ≤ N := Finset.le_sup (f := sepIdx) (Finset.mem_univ (q₁, q₂))
      simpa [sepIdx, hne, k] using hle
    have hk_lt_n : k < n := by omega
    have hs1 : Indist exp (rep q₁) s₁ := Quotient.exact (hrep q₁)
    have hs2 : Indist exp (rep q₂) s₂ := Quotient.exact (hrep q₂)
    have heq_k : exp k (rep q₁) = exp k (rep q₂) :=
      (hs1 k).trans ((hpre k hk_lt_n).trans (hs2 k).symm)
    exact hk_ne heq_k
  exact Quotient.exact hqeq

/-- A first difference can be postponed past any proposed finite prefix. -/
def expConstFalse : ℕ → Bool → Bool := fun _ _ => false

def expSplitAt (M : ℕ) : ℕ → Bool → Bool := fun j b => if j = M then b else false

theorem stabilization_undecidable_by_finite_prefix
    (decideStab : (ℕ → Bool → Bool) → Bool)
    (hFinUse : ∀ e₁ : ℕ → Bool → Bool, ∃ M : ℕ, ∀ e₂ : ℕ → Bool → Bool,
      (∀ j < M, e₁ j = e₂ j) → decideStab e₁ = decideStab e₂) :
    ¬ (∀ exp : ℕ → Bool → Bool,
        decideStab exp = true ↔ (∀ s₁ s₂ : Bool, PrefixEquiv exp 0 s₁ s₂ ↔ Indist exp s₁ s₂)) := by
  intro hCorrect
  obtain ⟨M, hM⟩ := hFinUse expConstFalse
  have hAgree : decideStab expConstFalse = decideStab (expSplitAt M) := by
    apply hM
    intro j hj
    funext b
    simp [expConstFalse, expSplitAt, Nat.ne_of_lt hj]
  have hStab0 : ∀ s₁ s₂ : Bool, PrefixEquiv expConstFalse 0 s₁ s₂ ↔ Indist expConstFalse s₁ s₂ := by
    intro s₁ s₂
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hTrue0 : decideStab expConstFalse = true := (hCorrect expConstFalse).mpr hStab0
  have hTrueDiag : decideStab (expSplitAt M) = true := hAgree.symm.trans hTrue0
  have hStabDiag := (hCorrect (expSplitAt M)).mp hTrueDiag
  have hIndistFT : Indist (expSplitAt M) false true :=
    (hStabDiag false true).mp (fun k hk => absurd hk (Nat.not_lt_zero k))
  have hAtM := hIndistFT M
  simp [expSplitAt] at hAtM

end RefinementSynthesis

end Mettapedia.Logic.SaturatedModels.RoutesCDE
