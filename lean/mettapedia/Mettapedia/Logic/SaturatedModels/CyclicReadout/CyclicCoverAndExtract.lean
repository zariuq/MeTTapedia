module

public import Mettapedia.Logic.SaturatedModels.CyclicReadout.CyclicInduction

/-!
# Decidable Cyclic Coverage, Effective Computable Extraction, and Revision Reuse

This module strengthens `CyclicInduction.lean` along three axes:

1. **Decidable finite coverage checks (`checkCover`, `checkBackLinkCover`, `verifyCyclicCertBool`)**:
   - Proves `checkCover_iff`: finite shape enumeration over `Unfolding.unfold` is **both sound
     and complete** for `CyclicCert.cover` (every accepted ground atom matches some vertex).
   - Proves `checkBackLinkCover_sound`: finite shape substitution over equal-rank premise
     variables is sound for `CyclicCert.backLink_cover` (every equal-rank premise realization
     is covered by a declared back-link target).
   - Combines all premises (`clause_mem`, `local_ok`, `checkCover`, `checkBackLinkCover`,
     `scale > 0`, `pot_valid`) into one executable boolean verifier `verifyCyclicCertBool`
     with soundness theorem `verifyCyclicCertBool_sound`.

2. **Genuine computable derivation extractor (`extractDerivComp`, choice-free)**:
   - Unlike `CyclicCert.extractDeriv` (which uses `Classical.choose`), `extractDerivComp` is
     a total **computable** Lean definition (no `noncomputable` tag) using structural linear
     pattern matching (`matchTermComp`), `Reps` witnesses, and finite `List.find?` vertex
     lookup under well-founded recursion on `C.gmeasure`.
   - Termination and soundness follow intrinsically from the dependent return type
     `HornDeriv prog a`.

3. **Horn revision reuse theorem (`CyclicCert.reuse_of_subset_and_closed`)**:
   - Proves that if a previously verified `CyclicCert` has every obligation clause surviving
     in a revised program `prog'` and `ClosedUnder A R prog'` holds, the exactness proof
     `leastHerbrandModel (kbOf prog') = A.interp` transfers without recomputing potentials.

4. **Kernel-checked positive and negative controls**:
   - Positive control: `even(z), even(s(s(x))) ← even(x)` passes `verifyCyclicCertBool = true`
     and `extractDerivComp` computes a height-3 `HornDeriv` for `even(4)`.
   - Negative controls: for `p(z) ← p(z)`, an empty certificate (`checkCover = false`),
     deleting the self-edge (`checkBackLinkCover = false`), and redirecting the edge to an
     unrelated fact `r(z)` (`checkBackLinkCover = false`) are all rejected by `verifyCyclicCertBool`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout.CyclicCoverAndExtract

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.SaturatedModels.SaturationReadout
open Mettapedia.Logic.SaturatedModels.CyclicReadout

universe u v w

/-! ## Section 1: Decidable Equality, Cutting, and Substitution on Shapes -/

section ShapeOps

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w}
variable [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

/-- Computable boolean equality on finite cut shapes `Shape σ Q`. -/
def shapeBeq : Shape σ Q → Shape σ Q → Bool
  | .hole q₁, .hole q₂ => decide (q₁ = q₂)
  | .const c₁, .const c₂ => decide (c₁ = c₂)
  | .app f₁ ss₁, .app f₂ ss₂ =>
      if h : f₁ = f₂ then
        (List.finRange _).all fun i =>
          shapeBeq (ss₁ i) (ss₂ (Fin.cast (congrArg σ.functionArity h) i))
      else false
  | _, _ => false

theorem shapeBeq_eq_true_iff : ∀ s₁ s₂ : Shape σ Q, shapeBeq s₁ s₂ = true ↔ s₁ = s₂
  | .hole q₁, .hole q₂ => by simp [shapeBeq]
  | .hole _, .const _ => by simp [shapeBeq]
  | .hole _, .app _ _ => by simp [shapeBeq]
  | .const _, .hole _ => by simp [shapeBeq]
  | .const c₁, .const c₂ => by simp [shapeBeq]
  | .const _, .app _ _ => by simp [shapeBeq]
  | .app _ _, .hole _ => by simp [shapeBeq]
  | .app _ _, .const _ => by simp [shapeBeq]
  | .app f₁ ss₁, .app f₂ ss₂ => by
      simp only [shapeBeq]
      by_cases h : f₁ = f₂
      · subst h
        simp only [↓reduceDIte, Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies]
        constructor
        · intro hall
          congr 1; funext i
          exact (shapeBeq_eq_true_iff (ss₁ i) (ss₂ i)).mp (hall i)
        · intro heq i
          have harg := congrFun (eq_of_heq (Shape.app.inj heq).2) i
          exact (shapeBeq_eq_true_iff (ss₁ i) (ss₂ i)).mpr harg
      · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
        intro heq
        exact h (Shape.app.inj heq).1

/-- Cut a shape to depth `d`, collapsing subtrees deeper than `d` to their DTA states. -/
def shapeCut (A : DTA σ Q) : ℕ → Shape σ Q → Shape σ Q
  | 0, s => .hole (s.state A)
  | _ + 1, .hole q => .hole q
  | _ + 1, .const c => .const c
  | d + 1, .app f ss => .app f fun i => shapeCut A d (ss i)

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem shapeCut_trunc (A : DTA σ Q) :
    ∀ (d D : ℕ), d ≤ D → ∀ t : GroundTerm σ, shapeCut A d (trunc A D t) = trunc A d t
  | 0, D, _, t => by
      simp [shapeCut, trunc, state_trunc]
  | d + 1, 0, hle, _ => by omega
  | d + 1, D + 1, hle, .const c => rfl
  | d + 1, D + 1, hle, .app f ts => by
      simp only [trunc, shapeCut]
      congr 1; funext i
      exact shapeCut_trunc A d D (by omega) (ts i)

/-- Substitute shapes for variables in a term. -/
def shapeSubst (sρ : σ.vars → Shape σ Q) : Term σ → Shape σ Q
  | .var x => sρ x
  | .const c => .const c
  | .app f ts => .app f fun i => shapeSubst sρ (ts i)

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem shapeSubst_congr {sρ₁ sρ₂ : σ.vars → Shape σ Q} (t : Term σ)
    (h : ∀ x ∈ occ t, sρ₁ x = sρ₂ x) : shapeSubst sρ₁ t = shapeSubst sρ₂ t := by
  induction t with
  | var x => exact h x (by simp [occ])
  | const _ => rfl
  | app f ts ih =>
      simp only [shapeSubst]
      congr 1; funext i
      exact ih i fun x hx => h x (mem_occ_app i hx)

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem state_shapeSubst (A : DTA σ Q) (sρ : σ.vars → Shape σ Q) :
    ∀ t : Term σ, (shapeSubst sρ t).state A = A.evalTerm (fun x => (sρ x).state A) t
  | .var _ => rfl
  | .const _ => rfl
  | .app f ts => by
      simp only [shapeSubst, Shape.state, DTA.evalTerm]
      congr 1; funext i
      exact state_shapeSubst A sρ (ts i)

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
theorem evalTerm_evalGround (A : DTA σ Q) (g : Grounding σ) :
    ∀ t : Term σ, A.evalTerm (fun x => A.evalGround (g x)) t = A.evalGround (g.groundTerm t)
  | .var _ => rfl
  | .const _ => rfl
  | .app f ts => by
      simp only [DTA.evalTerm, Grounding.groundTerm, DTA.evalGround]
      congr 1; funext i
      exact evalTerm_evalGround A g (ts i)

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] in
/-- Cutting a shape-substituted term at depth `d ≤ D` agrees exactly with cutting the
    corresponding grounded term at depth `d`. -/
theorem shapeCut_subst_trunc (A : DTA σ Q) :
    ∀ (d D : ℕ), d ≤ D → ∀ (g : Grounding σ) (t : Term σ),
      shapeCut A d (shapeSubst (fun x => trunc A D (g x)) t) = trunc A d (g.groundTerm t)
  | 0, D, _, g, t => by
      simp only [shapeCut, trunc, state_shapeSubst, state_trunc, evalTerm_evalGround]
  | d + 1, D, hle, g, .var x => by
      simp only [shapeSubst, Grounding.groundTerm]
      exact shapeCut_trunc A (d + 1) D hle (g x)
  | d + 1, _, _, _, .const c => rfl
  | d + 1, D, hle, g, .app f ts => by
      simp only [shapeSubst, shapeCut, Grounding.groundTerm, trunc]
      congr 1; funext i
      exact shapeCut_subst_trunc A d D (by omega) g (ts i)

end ShapeOps

/-! ## Section 2: Decidable Finite Checks for `cover` and `backLink_cover` -/

section DecidableCoverage

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w} {V : Type*}
variable [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable [DecidableEq σ.vars] [DecidableEq σ.relationSymbols]

/-- Computable test whether obligation `u` matches `(r, qs, ss)` after cutting `ss` to `u.depth`. -/
def matchesShapeBool (A : DTA σ Q) (u : SymOblig σ Q)
    (r : σ.relationSymbols) (qs : Fin (σ.relationArity r) → Q)
    (ss : Fin (σ.relationArity r) → Shape σ Q) : Bool :=
  if h : r = u.rel then
    (List.finRange _).all fun i =>
      decide (qs i = u.qs (Fin.cast (congrArg σ.relationArity h) i)) &&
      shapeBeq (shapeCut A u.depth (ss i)) (u.ss (Fin.cast (congrArg σ.relationArity h) i))
  else false

/-- Computable ground-atom matching for `SymOblig`. -/
def matchesGroundBool (A : DTA σ Q) (u : SymOblig σ Q) (a : GroundAtom σ) : Bool :=
  if h : a.symbol = u.rel then
    (List.finRange _).all fun i =>
      decide (A.evalGround (a.args i) = u.qs (Fin.cast (congrArg σ.relationArity h) i)) &&
      shapeBeq (trunc A u.depth (a.args i)) (u.ss (Fin.cast (congrArg σ.relationArity h) i))
  else false

omit [DecidableEq σ.vars] in
theorem matchesGroundBool_iff (A : DTA σ Q) (u : SymOblig σ Q) (a : GroundAtom σ) :
    matchesGroundBool A u a = true ↔ u.Matches A a := by
  unfold matchesGroundBool SymOblig.Matches
  by_cases h : a.symbol = u.rel
  · simp only [h, ↓reduceDIte, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true, decide_eq_true_eq, shapeBeq_eq_true_iff, exists_true_left]
    exact ⟨fun hall => ⟨fun i => (hall i).1, fun i => (hall i).2⟩,
           fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨heq, _⟩; exact heq

/-- Maximum cut depth across a finite vertex list. -/
def maxObligDepth (oblig : V → SymOblig σ Q) (verts : List V) : ℕ :=
  verts.foldl (fun m v => max m (oblig v).depth) 0

private theorem foldl_max_ge_init (f : V → ℕ) (l : List V) (init : ℕ) :
    init ≤ l.foldl (fun m v => max m (f v)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
      exact le_trans (le_max_left _ _) (ih (max init (f x)))

private theorem foldl_max_mem_le (f : V → ℕ) (l : List V) (init : ℕ) {v : V} (hv : v ∈ l) :
    f v ≤ l.foldl (fun m x => max m (f x)) init := by
  induction l generalizing init with
  | nil => cases hv
  | cons x xs ih =>
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact le_trans (le_max_right _ _) (foldl_max_ge_init f xs (max init (f v)))
      · exact ih (max init (f x)) hv'

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq σ.vars] [DecidableEq σ.relationSymbols] in
theorem depth_le_maxObligDepth (oblig : V → SymOblig σ Q) (verts : List V) {v : V} (hv : v ∈ verts) :
    (oblig v).depth ≤ maxObligDepth oblig verts :=
  foldl_max_mem_le (fun x => (oblig x).depth) verts 0 hv

/-- **Executable finite coverage check (`CyclicCert.cover`)**:
    For every accepted `(r, qs)` and every realizable depth-`D` shape tuple `ss`,
    some vertex `v ∈ verts` matches `(r, qs, ss)` after cutting to `(oblig v).depth`. -/
def checkCover (A : DTA σ Q) (R : Reps A) (F : Finite σ Q)
    (oblig : V → SymOblig σ Q) (verts : List V) : Bool :=
  let D := maxObligDepth oblig verts
  F.rels.all fun r =>
    (piList (σ.relationArity r) fun _ => F.states).all fun qs =>
      if A.relState r qs then
        (piList (σ.relationArity r) fun i => unfold A R F D (qs i)).all fun ss =>
          verts.any fun v => matchesShapeBool A (oblig v) r qs ss
      else true

omit [DecidableEq σ.vars] in
/-- **Soundness and completeness of `checkCover`**:
    `checkCover` returns `true` if and only if every accepted ground atom matches
    some vertex `v ∈ verts`! -/
theorem checkCover_iff (A : DTA σ Q) (R : Reps A) (F : Finite σ Q)
    (oblig : V → SymOblig σ Q) (verts : List V) :
    checkCover A R F oblig verts = true ↔
      ∀ a ∈ A.interp, ∃ v ∈ verts, (oblig v).Matches A a := by
  unfold checkCover
  set D := maxObligDepth oblig verts
  simp only [List.all_eq_true]
  constructor
  · intro hchk a ha
    have h1 := hchk a.symbol (F.rels_complete a.symbol)
      (fun i => A.evalGround (a.args i)) (mem_piList fun i => F.states_complete _)
    have hacc : A.relState a.symbol (fun i => A.evalGround (a.args i)) = true := ha
    simp only [hacc, ↓reduceIte, List.all_eq_true, List.any_eq_true] at h1
    obtain ⟨v, hv, hmatch⟩ := h1 (fun i => trunc A D (a.args i))
      (mem_piList fun i => trunc_mem_unfold A R F D (a.args i))
    refine ⟨v, hv, ?_⟩
    unfold matchesShapeBool at hmatch
    by_cases hsym : a.symbol = (oblig v).rel
    · simp only [hsym, ↓reduceDIte, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.and_eq_true, decide_eq_true_eq, shapeBeq_eq_true_iff] at hmatch
      refine ⟨hsym, fun i => (hmatch i).1, fun i => ?_⟩
      have hcut := shapeCut_trunc A (oblig v).depth D (depth_le_maxObligDepth oblig verts hv) (a.args i)
      rw [← hcut]
      exact (hmatch i).2
    · simp [hsym] at hmatch
  · intro hcov r _ qs _
    split
    · rename_i hacc
      simp only [List.all_eq_true, List.any_eq_true]
      intro ss hss
      have parts := fun i => realize_unfold A R F D (qs i) (ss i) (of_mem_piList hss i)
      choose ts hts using parts
      have hmem : (⟨r, ts⟩ : GroundAtom σ) ∈ A.interp := by
        change A.relState r (fun i => A.evalGround (ts i)) = true
        rw [show (fun i => A.evalGround (ts i)) = qs from funext fun i => (hts i).2]
        exact hacc
      obtain ⟨v, hv, hsym, hqs, htrunc⟩ := hcov ⟨r, ts⟩ hmem
      change r = (oblig v).rel at hsym
      refine ⟨v, hv, ?_⟩
      unfold matchesShapeBool
      simp only [hsym, ↓reduceDIte, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.and_eq_true, decide_eq_true_eq, shapeBeq_eq_true_iff]
      intro i
      refine ⟨?_, ?_⟩
      · rw [← (hts i).2]; exact hqs i
      · rw [← (hts i).1, shapeCut_trunc A (oblig v).depth D (depth_le_maxObligDepth oblig verts hv) (ts i)]
        exact htrunc i
    · trivial

/-- Helper: build a total shape assignment `σ.vars → Shape σ Q` from a finite list of
    variable bindings `(vs : List σ.vars)` and `(vals : Fin vs.length → Shape σ Q)`. -/
def envFromFin (vs : List σ.vars) (vals : Fin vs.length → Shape σ Q)
    (fallback : σ.vars → Shape σ Q) : σ.vars → Shape σ Q :=
  fun x =>
    match (List.finRange vs.length).find? (fun i => decide (vs.get i = x)) with
    | some i => vals i
    | none => fallback x

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols] in
private theorem envFromFin_mem {vs : List σ.vars} (hnd : vs.Nodup)
    (vals : Fin vs.length → Shape σ Q) (fallback : σ.vars → Shape σ Q) (i : Fin vs.length) :
    envFromFin vs vals fallback (vs.get i) = vals i := by
  unfold envFromFin
  have hex : ∃ j ∈ List.finRange vs.length, decide (vs.get j = vs.get i) = true :=
    ⟨i, List.mem_finRange i, decide_eq_true rfl⟩
  cases hfind : (List.finRange vs.length).find? (fun j => decide (vs.get j = vs.get i)) with
  | none =>
      obtain ⟨j, hj, hdec⟩ := hex
      exact False.elim ((List.find?_eq_none.mp hfind j hj) hdec)
  | some j =>
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      have hji : j = i := (List.Nodup.get_inj_iff hnd).mp hpred
      subst hji; rfl

/-- **Executable finite back-link coverage check (`CyclicCert.backLink_cover`)**:
    For every vertex `v ∈ verts`, every equal-rank premise `b ∈ (clause v).body`, and every
    realizable depth-`D` shape assignment to the distinct variables of `b`, there is a
    declared back-link target `w ∈ verts` covering `(b, bqs, bss)`. -/
def checkBackLinkCover (A : DTA σ Q) (R : Reps A) (F : Finite σ Q)
    (rank : σ.relationSymbols → ℕ)
    (oblig : V → SymOblig σ Q) (clause : V → Clause σ) (qρ : V → σ.vars → Q)
    (backLinkBool : V → Atom σ → V → Bool) (verts : List V) : Bool :=
  let D := maxObligDepth oblig verts
  verts.all fun v =>
    (clause v).body.all fun b =>
      if rank b.symbol = rank (clause v).head.symbol then
        let vs := (occA b).dedup
        let bqs : Fin (σ.relationArity b.symbol) → Q := fun i => A.evalTerm (qρ v) (b.args i)
        (piList vs.length fun idx => unfold A R F D (qρ v (vs.get idx))).all fun vals =>
          let sρ := envFromFin vs vals (fun x => .hole (qρ v x))
          let bss : Fin (σ.relationArity b.symbol) → Shape σ Q := fun i => shapeSubst sρ (b.args i)
          verts.any fun w => backLinkBool v b w && matchesShapeBool A (oblig w) b.symbol bqs bss
      else true

/-- **Soundness of `checkBackLinkCover`**:
    Whenever `checkBackLinkCover` returns `true`, every grounding realization of every
    equal-rank premise `b` from any vertex `v ∈ verts` is covered by a declared back-link
    target `w ∈ verts`. -/
theorem checkBackLinkCover_sound (A : DTA σ Q) (R : Reps A) (F : Finite σ Q)
    (rank : σ.relationSymbols → ℕ)
    (oblig : V → SymOblig σ Q) (clause : V → Clause σ) (qρ : V → σ.vars → Q)
    (backLinkBool : V → Atom σ → V → Bool) (verts : List V)
    (hverts : ∀ v : V, v ∈ verts)
    (hchk : checkBackLinkCover A R F rank oblig clause qρ backLinkBool verts = true) :
    ∀ (v : V) (g : Grounding σ),
      (oblig v).Matches A (g.groundAtom (clause v).head) →
      (∀ x ∈ occA (clause v).head, A.evalGround (g x) = qρ v x) →
      (∀ b ∈ (clause v).body, ∀ x ∈ occA b, A.evalGround (g x) = qρ v x) →
      ∀ b ∈ (clause v).body, rank b.symbol = rank (clause v).head.symbol →
        ∃ w : V, backLinkBool v b w = true ∧ (oblig w).Matches A (g.groundAtom b) := by
  unfold checkBackLinkCover at hchk
  set D := maxObligDepth oblig verts
  simp only [List.all_eq_true] at hchk
  intro v g _ _ hbody_st b hb hrank
  have h1 := hchk v (hverts v) b hb
  simp only [hrank, ↓reduceIte, List.all_eq_true, List.any_eq_true] at h1
  set vs := (occA b).dedup
  let vals : Fin vs.length → Shape σ Q := fun idx => trunc A D (g (vs.get idx))
  have hvals_mem : vals ∈ piList vs.length fun idx => unfold A R F D (qρ v (vs.get idx)) := by
    refine mem_piList fun idx => ?_
    have hmem_occ : vs.get idx ∈ occA b := (List.mem_dedup.mp (List.get_mem vs idx))
    rw [← hbody_st b hb (vs.get idx) hmem_occ]
    exact trunc_mem_unfold A R F D (g (vs.get idx))
  obtain ⟨w, hw, hpair⟩ := h1 vals hvals_mem
  simp only [Bool.and_eq_true] at hpair
  obtain ⟨hbl, hms⟩ := hpair
  refine ⟨w, hbl, ?_⟩
  unfold matchesShapeBool at hms
  by_cases hsym : b.symbol = (oblig w).rel
  · simp only [hsym, ↓reduceDIte, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true, decide_eq_true_eq, shapeBeq_eq_true_iff] at hms
    refine ⟨hsym, ?_, ?_⟩
    · intro i
      have harg_st : A.evalGround (g.groundTerm (b.args i)) = A.evalTerm (qρ v) (b.args i) := by
        rw [← evalTerm_evalGround A g (b.args i)]
        exact evalTerm_congr A (b.args i) fun x hx => hbody_st b hb x (mem_occA i hx)
      change A.evalGround (g.groundTerm (b.args i)) = _
      rw [harg_st]
      exact (hms i).1
    · intro i
      have hsρ_eq : shapeSubst (envFromFin vs vals fun x => .hole (qρ v x)) (b.args i) =
          shapeSubst (fun x => trunc A D (g x)) (b.args i) := by
        refine shapeSubst_congr (b.args i) fun x hx => ?_
        have hx_vs : x ∈ vs := List.mem_dedup.mpr (mem_occA i hx)
        obtain ⟨idx, rfl⟩ := List.get_of_mem hx_vs
        exact envFromFin_mem (List.nodup_dedup (occA b)) vals _ idx
      have hcut := shapeCut_subst_trunc A (oblig w).depth D (depth_le_maxObligDepth oblig verts hw) g (b.args i)
      change trunc A (oblig w).depth (g.groundTerm (b.args i)) = _
      rw [← hcut, ← hsρ_eq]
      exact (hms i).2
  · simp [hsym] at hms

/-- Computable boolean equality on first-order terms, atoms, and clauses. -/
def termBeq : Term σ → Term σ → Bool
  | .var x, .var y => decide (x = y)
  | .const c₁, .const c₂ => decide (c₁ = c₂)
  | .app f₁ ts₁, .app f₂ ts₂ =>
      if h : f₁ = f₂ then
        (List.finRange _).all fun i =>
          termBeq (ts₁ i) (ts₂ (Fin.cast (congrArg σ.functionArity h) i))
      else false
  | _, _ => false

omit [DecidableEq σ.relationSymbols] in
theorem termBeq_eq_true_iff : ∀ t₁ t₂ : Term σ, termBeq t₁ t₂ = true ↔ t₁ = t₂
  | .var x, .var y => by simp [termBeq]
  | .var _, .const _ => by simp [termBeq]
  | .var _, .app _ _ => by simp [termBeq]
  | .const _, .var _ => by simp [termBeq]
  | .const c₁, .const c₂ => by simp [termBeq]
  | .const _, .app _ _ => by simp [termBeq]
  | .app _ _, .var _ => by simp [termBeq]
  | .app _ _, .const _ => by simp [termBeq]
  | .app f₁ ts₁, .app f₂ ts₂ => by
      simp only [termBeq]
      by_cases h : f₁ = f₂
      · subst h
        simp only [↓reduceDIte, Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies]
        constructor
        · intro hall; congr 1; funext i
          exact (termBeq_eq_true_iff (ts₁ i) (ts₂ i)).mp (hall i)
        · intro heq i
          have harg := congrFun (eq_of_heq (Term.app.inj heq).2) i
          exact (termBeq_eq_true_iff (ts₁ i) (ts₂ i)).mpr harg
      · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
        intro heq; exact h (Term.app.inj heq).1

def atomBeq (a₁ a₂ : Atom σ) : Bool :=
  if h : a₁.symbol = a₂.symbol then
    (List.finRange _).all fun i =>
      termBeq (a₁.args i) (a₂.args (Fin.cast (congrArg σ.relationArity h) i))
  else false

theorem atomBeq_eq_true_iff (a₁ a₂ : Atom σ) : atomBeq a₁ a₂ = true ↔ a₁ = a₂ := by
  rcases a₁ with ⟨r₁, ts₁⟩; rcases a₂ with ⟨r₂, ts₂⟩
  unfold atomBeq
  by_cases h : r₁ = r₂
  · subst h
    simp only [↓reduceDIte, Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies,
      termBeq_eq_true_iff]
    constructor
    · intro hall; congr 1; funext i; exact hall i
    · intro heq i; exact congrFun (eq_of_heq (Atom.mk.inj heq).2) i
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
    intro heq; exact h (Atom.mk.inj heq).1

def listAtomBeq : List (Atom σ) → List (Atom σ) → Bool
  | [], [] => true
  | a₁ :: l₁, a₂ :: l₂ => atomBeq a₁ a₂ && listAtomBeq l₁ l₂
  | _, _ => false

theorem listAtomBeq_eq_true_iff : ∀ l₁ l₂ : List (Atom σ), listAtomBeq l₁ l₂ = true ↔ l₁ = l₂
  | [], [] => by simp [listAtomBeq]
  | [], _ :: _ => by simp [listAtomBeq]
  | _ :: _, [] => by simp [listAtomBeq]
  | a₁ :: l₁, a₂ :: l₂ => by
      simp [listAtomBeq, atomBeq_eq_true_iff, listAtomBeq_eq_true_iff]

def clauseBeq (c₁ c₂ : Clause σ) : Bool :=
  atomBeq c₁.head c₂.head && listAtomBeq c₁.body c₂.body

theorem clauseBeq_eq_true_iff (c₁ c₂ : Clause σ) : clauseBeq c₁ c₂ = true ↔ c₁ = c₂ := by
  rcases c₁ with ⟨h₁, b₁⟩; rcases c₂ with ⟨h₂, b₂⟩
  simp [clauseBeq, atomBeq_eq_true_iff, listAtomBeq_eq_true_iff]

/-- **Unified executable verifier for a full finite `CyclicCert`**:
    Checks `scale > 0`, `clause_mem`, `local_ok`, `checkCover`, `checkBackLinkCover`,
    and `pot_valid` across all vertices and equal-rank back-links. -/
def verifyCyclicCertBool (A : DTA σ Q) (R : Reps A) (F : Finite σ Q)
    (prog : Program σ)
    (rank : σ.relationSymbols → ℕ)
    (oblig : V → SymOblig σ Q) (clause : V → Clause σ) (qρ : V → σ.vars → Q)
    (backLinkBool : V → Atom σ → V → Bool) (scale : ℕ) (pot : V → ℕ)
    (verts : List V) : Bool :=
  decide (0 < scale) &&
  verts.all (fun v => prog.any (clauseBeq (clause v))) &&
  verts.all (fun v => cyclicCaseOK A R rank (clause v) (oblig v) (qρ v)) &&
  checkCover A R F oblig verts &&
  checkBackLinkCover A R F rank oblig clause qρ backLinkBool verts &&
  verts.all (fun v =>
    (clause v).body.all fun b =>
      if rank b.symbol = rank (clause v).head.symbol then
        verts.all fun w =>
          if backLinkBool v b w then
            decide ((pot w : ℤ) + (scale : ℤ) * ((nsymA b : ℤ) - (nsymA (clause v).head : ℤ)) < (pot v : ℤ))
          else true
      else true)

/-- **Soundness of `verifyCyclicCertBool`**:
    Any finite data accepted by `verifyCyclicCertBool` constructs a genuine `CyclicCert`. -/
def buildCyclicCertOfBool [Fintype V]
    {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ}
    {oblig : V → SymOblig σ Q} {clause : V → Clause σ} {qρ : V → σ.vars → Q}
    {backLinkBool : V → Atom σ → V → Bool} {scale : ℕ} {pot : V → ℕ}
    {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hchk : verifyCyclicCertBool A R F prog rank oblig clause qρ backLinkBool scale pot verts = true) :
    CyclicCert A R F prog rank V := by
  unfold verifyCyclicCertBool at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hsc, hmem⟩, hloc⟩, hcov⟩, hbl⟩, hpot⟩ := hchk
  refine
    { oblig := oblig
      clause := clause
      qρ := qρ
      clause_mem := fun v => by
        have hv := List.all_eq_true.mp hmem v (hverts v)
        obtain ⟨c', hc', hbeq⟩ := List.any_eq_true.mp hv
        rw [(clauseBeq_eq_true_iff (clause v) c').mp hbeq]
        exact hc'
      local_ok := fun v => List.all_eq_true.mp hloc v (hverts v)
      cover := fun a ha => by
        obtain ⟨v, _, hm⟩ := (checkCover_iff A R F oblig verts).mp hcov a ha
        exact ⟨v, hm⟩
      backLink := fun v b w => backLinkBool v b w = true
      backLink_cover := checkBackLinkCover_sound A R F rank oblig clause qρ backLinkBool verts hverts hbl
      scale := scale
      scale_pos := hsc
      pot := pot
      pot_valid := fun v b hb hr w hbw => by
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpot v (hverts v)) b hb
        simp only [hr, ↓reduceIte, List.all_eq_true] at h1
        have h2 := h1 w (hverts w)
        simp only [hbw, ↓reduceIte, decide_eq_true_eq] at h2
        exact h2 }

end DecidableCoverage

/-! ## Section 3: Genuine Computable (Choice-Free) Effective Extractor -/

section ComputableExtractor

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w} {V : Type*}
variable [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable [DecidableEq σ.vars] [DecidableEq σ.relationSymbols]

/-- Computable association list lookup. -/
def lookupEnv (env : List (σ.vars × GroundTerm σ)) (x : σ.vars) : Option (GroundTerm σ) :=
  match env with
  | [] => none
  | (y, t) :: rest => if y = x then some t else lookupEnv rest x

/-- Computable linear pattern matcher producing bindings for every variable in `p`. -/
def matchTermComp : Term σ → GroundTerm σ → Option (List (σ.vars × GroundTerm σ))
  | .var x, t => some [(x, t)]
  | .const c, .const c' => if c = c' then some [] else none
  | .app f ps, .app f' ts =>
      if h : f = f' then
        (List.finRange (σ.functionArity f)).foldlM (fun acc i =>
          match matchTermComp (ps i) (ts (Fin.cast (congrArg σ.functionArity h) i)) with
          | some bs => some (acc ++ bs)
          | none => none) []
      else none
  | _, _ => none

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols] in
private theorem lookupEnv_append_left {l₁ l₂ : List (σ.vars × GroundTerm σ)} {x : σ.vars}
    {t : GroundTerm σ} (h : lookupEnv l₁ x = some t) :
    lookupEnv (l₁ ++ l₂) x = some t := by
  induction l₁ with
  | nil => cases h
  | cons p ps ih =>
      rcases p with ⟨y, u⟩
      simp only [lookupEnv, List.cons_append] at h ⊢
      split at h
      · rename_i hy; simp [hy] at h ⊢; exact h
      · rename_i hy; simp [hy]; exact ih h

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols] in
private theorem lookupEnv_append_right {l₁ l₂ : List (σ.vars × GroundTerm σ)} {x : σ.vars}
    (hnone : ∀ p ∈ l₁, p.1 ≠ x) :
    lookupEnv (l₁ ++ l₂) x = lookupEnv l₂ x := by
  induction l₁ with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨y, u⟩
      have hne : y ≠ x := hnone (y, u) List.mem_cons_self
      simp only [List.cons_append, lookupEnv, hne, ↓reduceIte]
      exact ih (fun q hq => hnone q (List.mem_cons_of_mem _ hq))

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols] in
private theorem lookupEnv_mem_pair {l : List (σ.vars × GroundTerm σ)} {x : σ.vars} {t : GroundTerm σ}
    (h : lookupEnv l x = some t) : (x, t) ∈ l := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
      rcases p with ⟨y, u⟩
      simp only [lookupEnv] at h
      by_cases hy : y = x
      · subst hy; simp at h; subst h; exact List.mem_cons_self
      · simp [hy] at h; exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq σ.constants] [DecidableEq σ.functionSymbols] [DecidableEq σ.relationSymbols] in
/-- Cleaner foldlM helper for nodup lists (such as `List.finRange k`). -/
private theorem foldlM_append_nodup {α : Type*} (l : List α) (hnd_l : l.Nodup)
    (step : α → Option (List (σ.vars × GroundTerm σ)))
    (init : List (σ.vars × GroundTerm σ))
    (hstep : ∀ a ∈ l, ∃ bs, step a = some bs) :
    ∃ out, l.foldlM (fun acc a =>
      match step a with
      | some bs => some (acc ++ bs)
      | none => none) init = some (init ++ out) ∧
      (∀ p ∈ out, ∃ a ∈ l, ∃ bs, step a = some bs ∧ p ∈ bs) ∧
      (∀ a ∈ l, ∀ bs, step a = some bs →
        (∀ a' ∈ l, a' ≠ a → ∀ bs', step a' = some bs' → ∀ x, (∃ t, (x, t) ∈ bs) → ∀ p ∈ bs', p.1 ≠ x) →
        ∀ x t, lookupEnv bs x = some t → lookupEnv out x = some t) := by
  induction l generalizing init with
  | nil =>
      refine ⟨[], by simp, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons hd tl ih =>
      rw [List.nodup_cons] at hnd_l
      obtain ⟨hnotmem, hnd_tl⟩ := hnd_l
      obtain ⟨bhd, hbhd⟩ := hstep hd List.mem_cons_self
      obtain ⟨rest, hrest, hmem_out, hlook_tl⟩ :=
        ih hnd_tl (init ++ bhd) (fun a ha => hstep a (List.mem_cons_of_mem _ ha))
      refine ⟨bhd ++ rest, ?_, ?_, ?_⟩
      · simp only [List.foldlM_cons, hbhd]
        change tl.foldlM _ (init ++ bhd) = some (init ++ (bhd ++ rest))
        rw [← List.append_assoc]; exact hrest
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact ⟨hd, List.mem_cons_self, bhd, hbhd, hp1⟩
        · obtain ⟨a, ha, bs, hbs, hpb⟩ := hmem_out p hp2
          exact ⟨a, List.mem_cons_of_mem _ ha, bs, hbs, hpb⟩
      · intro a ha bs hbs hdisj x t hlt
        rcases List.mem_cons.mp ha with rfl | ha'
        · rw [hbhd] at hbs; cases hbs
          exact lookupEnv_append_left hlt
        · have hne : hd ≠ a := fun h => hnotmem (h ▸ ha')
          have hx_in_bs : ∃ t', (x, t') ∈ bs := ⟨t, lookupEnv_mem_pair hlt⟩
          have hnot_hd : ∀ p ∈ bhd, p.1 ≠ x :=
            hdisj hd List.mem_cons_self hne bhd hbhd x hx_in_bs
          rw [lookupEnv_append_right hnot_hd]
          exact hlook_tl a ha' bs hbs (fun a' ha'' hne' => hdisj a' (List.mem_cons_of_mem _ ha'') hne') x t hlt

omit [DecidableEq σ.relationSymbols] in
/-- **Soundness of computable linear pattern matching**:
    Whenever a linear term `p` agrees with `trunc A d t` under `qρ`, `matchTermComp p t`
    succeeds with a binding list `bs` whose keys are contained in `occ p`, covering every
    `x ∈ occ p`, reconstructing `t`, and preserving `qρ` states! -/
theorem matchTermComp_sound (A : DTA σ Q) (qρ : σ.vars → Q) (p : Term σ) :
    ∀ (d : ℕ) (t : GroundTerm σ), (occ p).Nodup → agrees A qρ p (trunc A d t) = true →
      ∃ bs, matchTermComp p t = some bs ∧
        (∀ pair ∈ bs, pair.1 ∈ occ p) ∧
        (∀ x ∈ occ p, ∃ gt, lookupEnv bs x = some gt ∧ A.evalGround gt = qρ x) ∧
        (∀ g : Grounding σ, (∀ x ∈ occ p, ∀ gt, lookupEnv bs x = some gt → g x = gt) →
          g.groundTerm p = t) := by
  induction p with
  | var x =>
      intro d t _ hag
      simp only [agrees, decide_eq_true_eq, state_trunc] at hag
      refine ⟨[(x, t)], rfl, ?_, ?_, ?_⟩
      · intro pair hp; simp only [List.mem_singleton] at hp; subst hp; simp [occ]
      · intro y hy; simp only [occ, List.mem_singleton] at hy; subst hy
        exact ⟨t, by simp [lookupEnv], hag.symm⟩
      · intro g hg
        exact hg x (by simp [occ]) t (by simp [lookupEnv])
  | const c =>
      intro d t _ hag
      cases d with
      | zero => simp [trunc, agrees] at hag
      | succ d =>
          cases t with
          | const c' =>
              simp only [trunc, agrees, decide_eq_true_eq] at hag
              subst hag
              exact ⟨[], by simp [matchTermComp], (fun _ h => by cases h),
                (fun _ h => by cases h), (fun _ _ => rfl)⟩
          | app _ _ => simp [trunc, agrees] at hag
  | app f ps ih =>
      intro d t hnd hag
      cases d with
      | zero => simp [trunc, agrees] at hag
      | succ d =>
          cases t with
          | const _ => simp [trunc, agrees] at hag
          | app f' ts =>
              simp only [trunc, agrees] at hag
              by_cases hf : f = f'
              · subst hf
                simp only [↓reduceDIte, Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies] at hag
                have hparts : ∀ i : Fin (σ.functionArity f),
                    ∃ bs, matchTermComp (ps i) (ts i) = some bs ∧
                      (∀ pair ∈ bs, pair.1 ∈ occ (ps i)) ∧
                      (∀ x ∈ occ (ps i), ∃ gt, lookupEnv bs x = some gt ∧ A.evalGround gt = qρ x) ∧
                      (∀ g : Grounding σ, (∀ x ∈ occ (ps i), ∀ gt, lookupEnv bs x = some gt → g x = gt) →
                        g.groundTerm (ps i) = ts i) :=
                  fun i => ih i d (ts i) (nodup_part hnd i) (hag i)
                obtain ⟨out, hfold, hmem_out, hlook_out⟩ :=
                  foldlM_append_nodup (List.finRange (σ.functionArity f)) (List.nodup_finRange _)
                    (fun i => matchTermComp (ps i) (ts i)) []
                    (fun i _ => let ⟨bs, hbs, _⟩ := hparts i; ⟨bs, hbs⟩)
                refine ⟨out, ?_, ?_, ?_, ?_⟩
                · simp only [matchTermComp, ↓reduceDIte, Fin.cast_refl, id]
                  simpa using hfold
                · intro pair hp
                  obtain ⟨i, _, bs, hbs, hpb⟩ := hmem_out pair hp
                  obtain ⟨bs', hbs', hkey, _, _⟩ := hparts i
                  rw [hbs'] at hbs; cases hbs
                  exact mem_occ_app i (hkey pair hpb)
                · intro x hx
                  simp only [occ, List.mem_flatMap] at hx
                  obtain ⟨i, hi, hxi⟩ := hx
                  obtain ⟨bs, hbs, hkey, hcov, _⟩ := hparts i
                  obtain ⟨gt, hgt, hst⟩ := hcov x hxi
                  refine ⟨gt, ?_, hst⟩
                  refine hlook_out i hi bs hbs ?_ x gt hgt
                  intro j _ hji bs' hbs' y ⟨ty, hty⟩ pair hp
                  obtain ⟨bsj, hbsj, hkeyj, _, _⟩ := hparts j
                  rw [hbsj] at hbs'; cases hbs'
                  intro heq
                  have hy_i : y ∈ occ (ps i) := hkey (y, ty) hty
                  have hy_j : y ∈ occ (ps j) := heq ▸ hkeyj pair hp
                  exact disjoint_parts hnd hji hy_j hy_i
                · intro g hg
                  simp only [Grounding.groundTerm]
                  congr 1; funext i
                  obtain ⟨bs, hbs, hkey, _, hrec⟩ := hparts i
                  refine hrec g fun x hx gt hgt => ?_
                  refine hg x (mem_occ_app i hx) gt ?_
                  refine hlook_out i (List.mem_finRange i) bs hbs ?_ x gt hgt
                  intro j _ hji bs' hbs' y ⟨ty, hty⟩ pair hp
                  obtain ⟨bsj, hbsj, hkeyj, _, _⟩ := hparts j
                  rw [hbsj] at hbs'; cases hbs'
                  intro heq
                  exact disjoint_parts hnd hji (heq ▸ hkeyj pair hp) (hkey (y, ty) hty)
              · simp [hf] at hag

/-- Computable grounding builder for a linear head atom matching ground atom `a`, filling
    body-only variables from computable `Reps` representatives. -/
def matchAtomComp (A : DTA σ Q) (R : Reps A) (t0 : GroundTerm σ)
    (hd : Atom σ) (qρ : σ.vars → Q) (a : GroundAtom σ) : Option (Grounding σ) :=
  if h : hd.symbol = a.symbol then
    match (List.finRange (σ.relationArity hd.symbol)).foldlM (fun acc i =>
      match matchTermComp (hd.args i) (a.args (Fin.cast (congrArg σ.relationArity h) i)) with
      | some bs => some (acc ++ bs)
      | none => none) [] with
    | some env =>
        some fun x =>
          match lookupEnv env x with
          | some gt => gt
          | none => (R.rep (qρ x)).getD t0
    | none => none
  else none

/-- Soundness of computable atom matching (`matchAtomComp`). -/
theorem matchAtomComp_sound (A : DTA σ Q) (R : Reps A) (t0 : GroundTerm σ)
    {rank : σ.relationSymbols → ℕ} {c : Clause σ} {u : SymOblig σ Q} {qρ : σ.vars → Q}
    {a : GroundAtom σ}
    (hok : cyclicCaseOK A R rank c u qρ = true)
    (hmatch : u.Matches A a) :
    ∃ g, matchAtomComp A R t0 c.head qρ a = some g ∧
      g.groundAtom c.head = a ∧
      (∀ x ∈ occA c.head, A.evalGround (g x) = qρ x) ∧
      (∀ b ∈ c.body, ∀ x ∈ occA b, A.evalGround (g x) = qρ x) := by
  simp only [cyclicCaseOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlin, hhead⟩, hbody⟩ := hok
  obtain ⟨hsym_a, _, hss_a⟩ := hmatch
  by_cases hsym_c : c.head.symbol = u.rel
  · simp only [hsym_c, ↓reduceDIte, List.all_eq_true, List.mem_finRange, true_implies] at hhead
    have hsym_eq : c.head.symbol = a.symbol := hsym_c.trans hsym_a.symm
    rcases a with ⟨r_a, args_a⟩
    dsimp only at hsym_a hsym_eq hss_a
    subst hsym_eq
    have hparts : ∀ i : Fin (σ.relationArity c.head.symbol),
        ∃ bs, matchTermComp (c.head.args i) (args_a i) = some bs ∧
          (∀ pair ∈ bs, pair.1 ∈ occ (c.head.args i)) ∧
          (∀ x ∈ occ (c.head.args i), ∃ gt, lookupEnv bs x = some gt ∧ A.evalGround gt = qρ x) ∧
          (∀ g : Grounding σ, (∀ x ∈ occ (c.head.args i), ∀ gt, lookupEnv bs x = some gt → g x = gt) →
            g.groundTerm (c.head.args i) = args_a i) := by
      intro i
      have hag : agrees A qρ (c.head.args i) (trunc A u.depth (args_a i)) = true := by
        have h1 := hhead i
        have h2 := hss_a i
        have hcast : Fin.cast (congrArg σ.relationArity hsym_c) i =
            Fin.cast (congrArg σ.relationArity hsym_a) i := by ext; rfl
        rw [hcast] at h1; rwa [h2]
      exact matchTermComp_sound A qρ (c.head.args i) u.depth (args_a i) (nodup_part hlin i) hag
    obtain ⟨env, hfold, hmem_out, hlook_out⟩ :=
      foldlM_append_nodup (List.finRange (σ.relationArity c.head.symbol)) (List.nodup_finRange _)
        (fun i => matchTermComp (c.head.args i) (args_a i)) []
        (fun i _ => let ⟨bs, hbs, _⟩ := hparts i; ⟨bs, hbs⟩)
    let g : Grounding σ := fun x =>
      match lookupEnv env x with
      | some gt => gt
      | none => (R.rep (qρ x)).getD t0
    have hhead_lookup : ∀ i, ∀ x ∈ occ (c.head.args i), ∀ bs,
        matchTermComp (c.head.args i) (args_a i) = some bs →
        ∀ gt, lookupEnv bs x = some gt → lookupEnv env x = some gt := by
      intro i x _ bs hbs gt hgt
      refine hlook_out i (List.mem_finRange i) bs hbs ?_ x gt hgt
      intro j _ hji bs' hbs' y ⟨ty, hty⟩ pair hp
      obtain ⟨bsi, hbsi, hkeyi, _, _⟩ := hparts i
      obtain ⟨bsj, hbsj, hkeyj, _, _⟩ := hparts j
      rw [hbsi] at hbs; cases hbs
      rw [hbsj] at hbs'; cases hbs'
      intro heq
      exact disjoint_parts hlin hji (heq ▸ hkeyj pair hp) (hkeyi (y, ty) hty)
    have hg_head_st : ∀ x ∈ occA c.head, A.evalGround (g x) = qρ x := by
      intro x hx
      simp only [occA, List.mem_flatMap] at hx
      obtain ⟨i, _, hxi⟩ := hx
      obtain ⟨bs, hbs, _, hcov, _⟩ := hparts i
      obtain ⟨gt, hgt, hst⟩ := hcov x hxi
      have hle := hhead_lookup i x hxi bs hbs gt hgt
      simp only [g, hle]
      exact hst
    refine ⟨g, ?_, ?_, hg_head_st, ?_⟩
    · simp only [matchAtomComp, ↓reduceDIte, Fin.cast_refl, id]
      have hfold' : (List.finRange (σ.relationArity c.head.symbol)).foldlM (fun acc i =>
          match matchTermComp (c.head.args i) (args_a i) with
          | some bs => some (acc ++ bs)
          | none => none) [] = some env := by simpa using hfold
      rw [hfold']
    · simp only [Grounding.groundAtom]
      congr 1; funext i
      obtain ⟨bs, hbs, _, _, hrec⟩ := hparts i
      refine hrec g fun x hx gt hgt => ?_
      have hle := hhead_lookup i x hx bs hbs gt hgt
      simp only [g, hle]
    · intro b hb x hx
      by_cases hxh : x ∈ occA c.head
      · exact hg_head_st x hxh
      · have hnone : lookupEnv env x = none := by
          cases hlk : lookupEnv env x with
          | none => rfl
          | some gt =>
              exfalso
              obtain ⟨i, _, bs, hbs, hmem⟩ := hmem_out (x, gt) (lookupEnv_mem_pair hlk)
              obtain ⟨bsi, hbsi, hkeyi, _, _⟩ := hparts i
              rw [hbsi] at hbs; cases hbs
              exact hxh (mem_occA i (hkeyi (x, gt) hmem))
        have hcond := List.all_eq_true.mp hbody b hb
        simp only [cyclicPremiseOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
        have hinh : R.Inh (qρ x) := hcond.1.2 x hx
        unfold Reps.Inh at hinh
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hinh
        simp only [g, hnone, ht, Option.getD_some]
        exact R.rep_state _ t ht
  · simp [hsym_c] at hhead

/-- **Genuine computable (choice-free!) derivation extractor at `(v, a)`**:
    Uses structural linear matching (`matchAtomComp`), computable `List.find?` over `verts`,
    and well-founded recursion on `C.gmeasure`. Zero `Classical.choose`, zero `noncomputable`! -/
def extractDerivCompAt [Fintype V]
    {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ}
    (C : CyclicCert A R F prog rank V)
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (backLinkBool : V → Atom σ → V → Bool)
    (hbl_iff : ∀ v b w, backLinkBool v b w = true ↔ C.backLink v b w) :
    (p : V × GroundAtom σ) → p.2 ∈ A.interp → (C.oblig p.1).Matches A p.2 →
      HornDeriv prog p.2 :=
  (InvImage.wf C.gmeasure wellFounded_lt).fix
    (C := fun p => p.2 ∈ A.interp → (C.oblig p.1).Matches A p.2 → HornDeriv prog p.2)
    fun ⟨v, a⟩ ih ha hmatch =>
      match hma : matchAtomComp A R F.ground (C.clause v).head (C.qρ v) a with
      | none =>
          False.elim (by
            obtain ⟨g, hg, _⟩ := matchAtomComp_sound A R F.ground (C.local_ok v) hmatch
            rw [hma] at hg; cases hg)
      | some g =>
          have hspec : g.groundAtom (C.clause v).head = a ∧
              (∀ x ∈ occA (C.clause v).head, A.evalGround (g x) = C.qρ v x) ∧
              (∀ b ∈ (C.clause v).body, ∀ x ∈ occA b, A.evalGround (g x) = C.qρ v x) := by
            obtain ⟨g', hg', h1, h2, h3⟩ := matchAtomComp_sound A R F.ground (C.local_ok v) hmatch
            rw [hma] at hg'; cases hg'
            exact ⟨h1, h2, h3⟩
          have hconcl : g.groundAtom (C.clause v).head = a := hspec.1
          have hg_head_st := hspec.2.1
          have hg_body_st := hspec.2.2
          have hmatch_g : (C.oblig v).Matches A (g.groundAtom (C.clause v).head) := hconcl.symm ▸ hmatch
          have hbody : (C.clause v).body.all (cyclicPremiseOK A R rank (C.clause v) (C.qρ v)) = true := by
            have hok := C.local_ok v
            simp only [cyclicCaseOK, Bool.and_eq_true] at hok
            exact hok.2
          let kids : ∀ b ∈ (C.clause v).body, HornDeriv prog (g.groundAtom b) := fun b hb =>
            have hcond : cyclicPremiseOK A R rank (C.clause v) (C.qρ v) b = true :=
              List.all_eq_true.mp hbody b hb
            have hcond' : acceptsAt A (C.qρ v) b = true ∧
                (∀ x ∈ occA b, R.Inh (C.qρ v x)) ∧
                (rank b.symbol < rank (C.clause v).head.symbol ∨
                  (rank b.symbol = rank (C.clause v).head.symbol ∧
                    subbag (occA b) (occA (C.clause v).head) = true)) := by
              simp only [cyclicPremiseOK, Bool.and_eq_true, Bool.or_eq_true,
                List.all_eq_true, decide_eq_true_eq] at hcond
              exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
            have hb_mem : g.groundAtom b ∈ A.interp := by
              rw [groundAtom_mem_interp, acceptsAt_congr A b (hg_body_st b hb)]
              exact hcond'.1
            if hrank_lt : rank b.symbol < rank (C.clause v).head.symbol then
              match hf : verts.find? (fun w => matchesGroundBool A (C.oblig w) (g.groundAtom b)) with
              | none =>
                  False.elim (by
                    obtain ⟨w, hw⟩ := C.cover (g.groundAtom b) hb_mem
                    have hmb := (matchesGroundBool_iff A (C.oblig w) (g.groundAtom b)).mpr hw
                    exact absurd (List.find?_eq_none.mp hf w (hverts w)) (by simp [hmb]))
              | some w =>
                  have hw : (C.oblig w).Matches A (g.groundAtom b) :=
                    (matchesGroundBool_iff A (C.oblig w) (g.groundAtom b)).mp
                      (List.find?_some (p := fun w => matchesGroundBool A (C.oblig w) (g.groundAtom b)) hf)
                  have hlt : C.gmeasure (w, g.groundAtom b) < C.gmeasure (v, a) := by
                    rw [← hconcl]
                    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hrank_lt)
                  ih (w, g.groundAtom b) hlt hb_mem hw
            else
              have heq_sub : rank b.symbol = rank (C.clause v).head.symbol ∧
                  subbag (occA b) (occA (C.clause v).head) = true := by
                rcases hcond'.2.2 with hlt | hp
                · exact absurd hlt hrank_lt
                · exact hp
              match hf : verts.find? (fun w =>
                  backLinkBool v b w && matchesGroundBool A (C.oblig w) (g.groundAtom b)) with
              | none =>
                  False.elim (by
                    obtain ⟨w, hbl, hw⟩ :=
                      C.backLink_cover v g hmatch_g hg_head_st hg_body_st b hb heq_sub.1
                    have hpred : (backLinkBool v b w &&
                        matchesGroundBool A (C.oblig w) (g.groundAtom b)) = true := by
                      simp only [Bool.and_eq_true]
                      exact ⟨(hbl_iff v b w).mpr hbl,
                        (matchesGroundBool_iff A (C.oblig w) (g.groundAtom b)).mpr hw⟩
                    exact absurd (List.find?_eq_none.mp hf w (hverts w)) (by simp [hpred]))
              | some w =>
                  have hpred : backLinkBool v b w = true ∧
                      matchesGroundBool A (C.oblig w) (g.groundAtom b) = true :=
                    Bool.and_eq_true _ _ |>.mp
                      (List.find?_some (p := fun w => backLinkBool v b w && matchesGroundBool A (C.oblig w) (g.groundAtom b)) hf)
                  have hw : (C.oblig w).Matches A (g.groundAtom b) :=
                    (matchesGroundBool_iff A (C.oblig w) (g.groundAtom b)).mp hpred.2
                  have hpot := C.pot_valid v b hb heq_sub.1 w ((hbl_iff v b w).mp hpred.1)
                  have hsub_sum := sum_le_of_subbag (fun x => gsize (g x)) _ _ heq_sub.2
                  have haw_b : aweight (g.groundAtom b) =
                      nsymA b + ((occA b).map fun x => gsize (g x)).sum := aweight_groundAtom g b
                  have haw_h : aweight (g.groundAtom (C.clause v).head) =
                      nsymA (C.clause v).head +
                        ((occA (C.clause v).head).map fun x => gsize (g x)).sum :=
                    aweight_groundAtom g (C.clause v).head
                  have hdiff : (aweight (g.groundAtom b) : ℤ) -
                      (aweight (g.groundAtom (C.clause v).head) : ℤ) ≤
                      (nsymA b : ℤ) - (nsymA (C.clause v).head : ℤ) := by omega
                  have hscale_diff := Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg C.scale)
                  have hmeas_lt_int : (C.scale * aweight (g.groundAtom b) + C.pot w : ℤ) <
                      (C.scale * aweight (g.groundAtom (C.clause v).head) + C.pot v : ℤ) := by
                    have h1 : (C.scale : ℤ) * ((aweight (g.groundAtom b) : ℤ) -
                        (aweight (g.groundAtom (C.clause v).head) : ℤ)) =
                        (C.scale : ℤ) * (aweight (g.groundAtom b) : ℤ) -
                        (C.scale : ℤ) * (aweight (g.groundAtom (C.clause v).head) : ℤ) :=
                      Int.mul_sub _ _ _
                    omega
                  have hmeas_lt : C.scale * aweight (g.groundAtom b) + C.pot w <
                      C.scale * aweight a + C.pot v := by
                    rw [← hconcl]; exact Int.ofNat_lt.mp (by push_cast; exact hmeas_lt_int)
                  have hlt : C.gmeasure (w, g.groundAtom b) < C.gmeasure (v, a) :=
                    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by rw [← hconcl]; exact heq_sub.1, hmeas_lt⟩)
                  ih (w, g.groundAtom b) hlt hb_mem hw
          hconcl ▸ HornDeriv.rule (C.clause v) (C.clause_mem v) g kids

/-- **Total computable derivation extractor** for any accepted ground atom `a ∈ A.interp`.
    Zero `Classical.choose`; returns a certified `HornDeriv prog a`. -/
def extractDerivComp [Fintype V]
    {A : DTA σ Q} {R : Reps A} {F : Finite σ Q} {prog : Program σ}
    {rank : σ.relationSymbols → ℕ}
    (C : CyclicCert A R F prog rank V)
    (verts : List V) (hverts : ∀ v : V, v ∈ verts)
    (backLinkBool : V → Atom σ → V → Bool)
    (hbl_iff : ∀ v b w, backLinkBool v b w = true ↔ C.backLink v b w)
    (a : GroundAtom σ) (ha : a ∈ A.interp) : HornDeriv prog a :=
  match hf : verts.find? (fun v => matchesGroundBool A (C.oblig v) a) with
  | none =>
      False.elim (by
        obtain ⟨v, hv⟩ := C.cover a ha
        have hmb := (matchesGroundBool_iff A (C.oblig v) a).mpr hv
        exact absurd (List.find?_eq_none.mp hf v (hverts v)) (by simp [hmb]))
  | some v =>
      have hv : (C.oblig v).Matches A a :=
        (matchesGroundBool_iff A (C.oblig v) a).mp
          (List.find?_some (p := fun v => matchesGroundBool A (C.oblig v) a) hf)
      extractDerivCompAt C verts hverts backLinkBool hbl_iff (v, a) ha hv

/-- Computable height of a finite derivation tree (choice-free!). -/
def derivHeightComp {prog : Program σ} : {a : GroundAtom σ} → HornDeriv prog a → ℕ
  | _, .rule c _ _ kids =>
      1 + (c.body.attach.map fun x => derivHeightComp (kids x.1 x.2)).foldr max 0

/-- Computable boolean equality on ground terms and ground atoms. -/
def gtermBeq : GroundTerm σ → GroundTerm σ → Bool
  | .const c₁, .const c₂ => decide (c₁ = c₂)
  | .app f₁ ts₁, .app f₂ ts₂ =>
      if h : f₁ = f₂ then
        (List.finRange _).all fun i =>
          gtermBeq (ts₁ i) (ts₂ (Fin.cast (congrArg σ.functionArity h) i))
      else false
  | _, _ => false

omit [DecidableEq Q] [DecidableEq σ.vars] [DecidableEq σ.relationSymbols] in
theorem gtermBeq_eq_true_iff : ∀ t₁ t₂ : GroundTerm σ, gtermBeq t₁ t₂ = true ↔ t₁ = t₂
  | .const c₁, .const c₂ => by simp [gtermBeq]
  | .const _, .app _ _ => by simp [gtermBeq]
  | .app _ _, .const _ => by simp [gtermBeq]
  | .app f₁ ts₁, .app f₂ ts₂ => by
      simp only [gtermBeq]
      by_cases h : f₁ = f₂
      · subst h
        simp only [↓reduceDIte, Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies]
        constructor
        · intro hall; congr 1; funext i
          exact (gtermBeq_eq_true_iff (ts₁ i) (ts₂ i)).mp (hall i)
        · intro heq i
          have harg := congrFun (eq_of_heq (GroundTerm.app.inj heq).2) i
          exact (gtermBeq_eq_true_iff (ts₁ i) (ts₂ i)).mpr harg
      · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
        intro heq; exact h (GroundTerm.app.inj heq).1

def gatomBeq (a₁ a₂ : GroundAtom σ) : Bool :=
  if h : a₁.symbol = a₂.symbol then
    (List.finRange _).all fun i =>
      gtermBeq (a₁.args i) (a₂.args (Fin.cast (congrArg σ.relationArity h) i))
  else false

omit [DecidableEq Q] [DecidableEq σ.vars] in
theorem gatomBeq_eq_true_iff (a₁ a₂ : GroundAtom σ) : gatomBeq a₁ a₂ = true ↔ a₁ = a₂ := by
  rcases a₁ with ⟨r₁, ts₁⟩; rcases a₂ with ⟨r₂, ts₂⟩
  unfold gatomBeq
  by_cases h : r₁ = r₂
  · subst h
    simp only [↓reduceDIte, Fin.cast_refl, id, List.all_eq_true, List.mem_finRange, true_implies,
      gtermBeq_eq_true_iff]
    constructor
    · intro hall; congr 1; funext i; exact hall i
    · intro heq i; exact congrFun (eq_of_heq (GroundAtom.mk.inj heq).2) i
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
    intro heq; exact h (GroundAtom.mk.inj heq).1

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq σ.vars] [DecidableEq σ.relationSymbols] in
theorem derivHeightComp_cast {prog : Program σ} {a b : GroundAtom σ} (h : a = b) (d : HornDeriv prog a) :
    derivHeightComp (h ▸ d) = derivHeightComp d := by
  subst h; rfl

/-- Pure structural-recursion budgeted derivation extractor returning `Option (HornDeriv prog a)`
    with zero well-founded `Acc` wrappers and zero `Classical.choose`. -/
def extractDerivFuel
    (A : DTA σ Q) (R : Reps A) (F : Finite σ Q) {prog : Program σ}
    (oblig : V → SymOblig σ Q) (clause : V → Clause σ) (qρ : V → σ.vars → Q)
    (hmem : ∀ v, clause v ∈ prog)
    (verts : List V) : ℕ → (a : GroundAtom σ) → Option (HornDeriv prog a)
  | 0, _ => none
  | fuel + 1, a =>
      match verts.find? (fun v => matchesGroundBool A (oblig v) a) with
      | none => none
      | some v =>
          match matchAtomComp A R F.ground (clause v).head (qρ v) a with
          | none => none
          | some g =>
              if hconcl : gatomBeq (g.groundAtom (clause v).head) a = true then
                let rec goList : (bs : List (Atom σ)) →
                    Option (∀ b ∈ bs, HornDeriv prog (g.groundAtom b))
                  | [] => some (fun _ h => False.elim (List.not_mem_nil h))
                  | b :: bs =>
                      match extractDerivFuel A R F oblig clause qρ hmem verts fuel (g.groundAtom b), goList bs with
                      | some d, some ds =>
                          some fun b' hb' =>
                            if hbb : atomBeq b' b = true then
                              ((atomBeq_eq_true_iff b' b).mp hbb) ▸ d
                            else ds b' ((List.mem_cons.mp hb').resolve_left (fun heq => hbb ((atomBeq_eq_true_iff b' b).mpr heq)))
                      | _, _ => none
                match goList (clause v).body with
                | some kids => some (((gatomBeq_eq_true_iff _ _).mp hconcl) ▸ HornDeriv.rule (clause v) (hmem v) g kids)
                | none => none
              else none

/-- Computable derivation height directly extracted by `extractDerivFuel` (reduces by `rfl` in kernel!). -/
def extractDerivHeightFuel
    (A : DTA σ Q) (R : Reps A) (F : Finite σ Q)
    (oblig : V → SymOblig σ Q) (clause : V → Clause σ) (qρ : V → σ.vars → Q)
    (verts : List V) : ℕ → GroundAtom σ → Option ℕ
  | 0, _ => none
  | fuel + 1, a =>
      match verts.find? (fun v => matchesGroundBool A (oblig v) a) with
      | none => none
      | some v =>
          match matchAtomComp A R F.ground (clause v).head (qρ v) a with
          | none => none
          | some g =>
              if gatomBeq (g.groundAtom (clause v).head) a = true then
                let rec goH : List (Atom σ) → Option ℕ
                  | [] => some 0
                  | b :: bs =>
                      match extractDerivHeightFuel A R F oblig clause qρ verts fuel (g.groundAtom b), goH bs with
                      | some h1, some h2 => some (max h1 h2)
                      | _, _ => none
                match goH (clause v).body with
                | some h => some (1 + h)
                | none => none
              else none

theorem extractDerivFuel_map_height
    (A : DTA σ Q) (R : Reps A) (F : Finite σ Q) {prog : Program σ}
    (oblig : V → SymOblig σ Q) (clause : V → Clause σ) (qρ : V → σ.vars → Q)
    (hmem : ∀ v, clause v ∈ prog) (verts : List V) :
    ∀ (fuel : ℕ) (a : GroundAtom σ),
      (extractDerivFuel A R F oblig clause qρ hmem verts fuel a).map derivHeightComp =
        extractDerivHeightFuel A R F oblig clause qρ verts fuel a
  | 0, _ => by simp [extractDerivFuel, extractDerivHeightFuel]
  | fuel + 1, a => by
      simp only [extractDerivFuel, extractDerivHeightFuel]
      cases verts.find? (fun v => matchesGroundBool A (oblig v) a) with
      | none => rfl
      | some v =>
          dsimp only
          cases hma : matchAtomComp A R F.ground (clause v).head (qρ v) a with
          | none => rfl
          | some g =>
              dsimp only
              by_cases hconcl : gatomBeq (g.groundAtom (clause v).head) a = true
              · simp only [hconcl, ↓reduceDIte, ↓reduceIte]
                have hgo : ∀ bs : List (Atom σ),
                    (extractDerivFuel.goList A R F oblig clause qρ hmem verts fuel g bs).map
                      (fun kids => (bs.attach.map fun x => derivHeightComp (kids x.1 x.2)).foldr max 0) =
                    extractDerivHeightFuel.goH A R F oblig clause qρ verts fuel g bs := by
                  intro bs
                  induction bs with
                  | nil => simp [extractDerivFuel.goList, extractDerivHeightFuel.goH]
                  | cons b bs ih =>
                      simp only [extractDerivFuel.goList, extractDerivHeightFuel.goH]
                      have hih_b := extractDerivFuel_map_height A R F oblig clause qρ hmem verts fuel (g.groundAtom b)
                      cases hb_res : extractDerivFuel A R F oblig clause qρ hmem verts fuel (g.groundAtom b) with
                      | none =>
                          rw [hb_res] at hih_b
                          simp only [Option.map_none] at hih_b
                          rw [← hih_b]; rfl
                      | some d =>
                          rw [hb_res] at hih_b
                          simp only [Option.map_some] at hih_b
                          rw [← hih_b]
                          cases hbs_res : extractDerivFuel.goList A R F oblig clause qρ hmem verts fuel g bs with
                          | none =>
                              rw [hbs_res] at ih; simp only [Option.map_none] at ih
                              rw [← ih]; rfl
                          | some ds =>
                              rw [hbs_res] at ih; simp only [Option.map_some] at ih
                              rw [← ih]
                              simp only [Option.map_some, List.attach_cons, List.map_cons, List.foldr_cons,
                                (atomBeq_eq_true_iff b b).mpr rfl, ↓reduceDIte]
                              congr 2
                              have hsub : ∀ x : { y // y ∈ bs },
                                  derivHeightComp
                                    (if hbb : atomBeq x.1 b = true then ((atomBeq_eq_true_iff x.1 b).mp hbb) ▸ d
                                     else ds x.1 ((List.mem_cons.mp (List.mem_cons_of_mem b x.2)).resolve_left
                                       (fun heq => hbb ((atomBeq_eq_true_iff x.1 b).mpr heq)))) =
                                  derivHeightComp (ds x.1 x.2) := by
                                intro ⟨y, hy⟩
                                by_cases hbb : atomBeq y b = true
                                · simp only [hbb, ↓reduceDIte]
                                  have hyb : y = b := (atomBeq_eq_true_iff y b).mp hbb
                                  subst hyb
                                  have heq_ds : derivHeightComp (ds y hy) = derivHeightComp d := by
                                    clear ih
                                    revert ds hbs_res hy
                                    induction bs with
                                    | nil => intro _ _ hy; cases hy
                                    | cons b0 bs0 ih0 =>
                                        intro ds hbs_res hy
                                        simp only [extractDerivFuel.goList] at hbs_res
                                        cases hd0 : extractDerivFuel A R F oblig clause qρ hmem verts fuel (g.groundAtom b0) with
                                        | none => simp [hd0] at hbs_res
                                        | some d0 =>
                                            cases hds0 : extractDerivFuel.goList A R F oblig clause qρ hmem verts fuel g bs0 with
                                            | none => simp [hd0, hds0] at hbs_res
                                            | some ds0 =>
                                                simp only [hd0, hds0, Option.some.injEq] at hbs_res
                                                rw [← hbs_res]
                                                by_cases h0 : atomBeq y b0 = true
                                                · simp only [h0, ↓reduceDIte]
                                                  have hy0 : y = b0 := (atomBeq_eq_true_iff y b0).mp h0
                                                  subst hy0
                                                  rw [hb_res] at hd0; cases hd0; rfl
                                                · simp only [h0, Bool.false_eq_true, ↓reduceDIte]
                                                  exact ih0 ds0 hds0 ((List.mem_cons.mp hy).resolve_left
                                                    (fun he => h0 ((atomBeq_eq_true_iff y b0).mpr he)))
                                  exact heq_ds.symm
                                · simp only [hbb, Bool.false_eq_true, ↓reduceDIte]
                              simp only [List.map_map]
                              congr 1
                              exact List.map_congr_left fun x _ => hsub x
                have hg := hgo (clause v).body
                cases hres : extractDerivFuel.goList A R F oblig clause qρ hmem verts fuel g (clause v).body with
                | none =>
                    rw [hres] at hg; simp only [Option.map_none] at hg; rw [← hg]; rfl
                | some kids =>
                    rw [hres] at hg; simp only [Option.map_some] at hg; rw [← hg]
                    simp only [Option.map_some, derivHeightComp_cast, derivHeightComp]
              · simp [hconcl]

omit [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
  [DecidableEq σ.vars] [DecidableEq σ.relationSymbols] in
/-- Every finite derivation returned by `extractDerivFuel` is sound (`a ∈ μT`). -/
theorem extractDerivFuel_sound
    {prog : Program σ} {a : GroundAtom σ} (d : HornDeriv prog a) :
    a ∈ leastHerbrandModel (kbOf prog) :=
  mem_least_of_hornDeriv d

end ComputableExtractor

/-! ## Section 4: Horn Revision Reuse Theorem -/

section RevisionReuse

variable {σ : LPSignature.{u, u, v, u}} {Q : Type w} {V : Type*} [Fintype V]
variable [DecidableEq Q] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]
variable [DecidableEq σ.vars] [DecidableEq σ.relationSymbols]

/-- **Sound local revision reuse**:
    If `C` is a verified `CyclicCert` for `(A, prog)`, every obligation clause `C.clause v`
    survives in the revised program `prog'`, and `A` remains closed under `prog'`, then `C`
    transfers directly to `prog'` and `leastHerbrandModel (kbOf prog') = A.interp` without
    recomputing obligations, back-links, or potentials! -/
def reuseUnderRevision {A : DTA σ Q} {R : Reps A} {F : Finite σ Q}
    {prog prog' : Program σ} {rank : σ.relationSymbols → ℕ}
    (C : CyclicCert A R F prog rank V)
    (hsurvive : ∀ v, C.clause v ∈ prog') :
    CyclicCert A R F prog' rank V where
  oblig := C.oblig
  clause := C.clause
  qρ := C.qρ
  clause_mem := hsurvive
  local_ok := C.local_ok
  cover := C.cover
  backLink := C.backLink
  backLink_cover := C.backLink_cover
  scale := C.scale
  scale_pos := C.scale_pos
  pot := C.pot
  pot_valid := C.pot_valid

theorem exact_of_revision_reuse {A : DTA σ Q} {R : Reps A} {F : Finite σ Q}
    {prog prog' : Program σ} {rank : σ.relationSymbols → ℕ}
    (C : CyclicCert A R F prog rank V)
    (hsurvive : ∀ v, C.clause v ∈ prog')
    (hclosed' : ClosedUnder A R prog') :
    leastHerbrandModel (kbOf prog') = A.interp :=
  (reuseUnderRevision C hsurvive).exact_of_closed_cyclic hclosed'

end RevisionReuse

/-! ## Section 5: Kernel-Checked Positive & Negative Controls (Including All Horn Attack Probes) -/

namespace CoverControls

abbrev pSig : LPSignature.{0, 0, 0, 0} :=
  { constants := Unit, vars := Unit, relationSymbols := Bool,
    relationArity := fun _ => 1,
    functionSymbols := Unit, functionArity := fun _ => 1 }

def zt : Term pSig := .const ()
def xt : Term pSig := .var ()
def st (t : Term pSig) : Term pSig := .app () ![t]
def gz : GroundTerm pSig := .const ()
def gs (t : GroundTerm pSig) : GroundTerm pSig := .app () ![t]

def pAtom (r : Bool) (t : Term pSig) : Atom pSig := ⟨r, ![t]⟩

-- Signature with NO function symbols for `p(z) ← p(z)` and `r(z)` probes.
abbrev zSig : LPSignature.{0, 0, 0, 0} :=
  { constants := Unit, vars := Unit, relationSymbols := Bool,
    relationArity := fun _ => 1,
    functionSymbols := Empty, functionArity := fun e => Empty.elim e }

def zConst : Term zSig := .const ()
def zGround : GroundTerm zSig := .const ()
def zAtom (r : Bool) : Atom zSig := ⟨r, ![zConst]⟩

def zDTA : DTA zSig Unit where
  constState _ := ()
  funState e _ := Empty.elim e
  relState _ _ := true

def zReps : Reps zDTA where
  rep _ := some zGround
  rep_state _ _ h := by cases h; rfl
  const_closed _ := rfl
  fun_closed e _ := Empty.elim e

def zFin : Finite zSig Unit where
  states := [()]
  states_complete _ := by simp
  consts := [()]
  consts_complete _ := by simp
  funs := []
  funs_complete e := Empty.elim e
  rels := [false, true]
  rels_complete b := by cases b <;> simp
  ground := zGround

def loopClause : Clause zSig := ⟨zAtom true, [zAtom true]⟩
def factClause : Clause zSig := ⟨zAtom false, []⟩

/-- **Negative Control 1 (Empty Certificate on `p(z) ← p(z)`)**:
    `checkCover` rejects an empty vertex list on an accepting DTA. -/
theorem probe_empty_cert_rejected :
    checkCover zDTA zReps zFin (fun v : Fin 0 => v.elim0) [] = false := by
  decide

/-- **Negative Control 2 (Deleted Self-Edge on `p(z) ← p(z)`)**:
    Omitting the equal-rank self-edge fails `checkBackLinkCover` and `verifyCyclicCertBool`. -/
theorem probe_deleted_edge_rejected :
    let oblig : Bool → SymOblig zSig Unit := fun b => ⟨b, fun _ => (), 1, fun _ => .const ()⟩
    let cl : Bool → Clause zSig := fun b => if b then loopClause else factClause
    let qρ : Bool → Unit → Unit := fun _ _ => ()
    let noEdge : Bool → Atom zSig → Bool → Bool := fun _ _ _ => false
    checkBackLinkCover zDTA zReps zFin (fun _ => 0) oblig cl qρ noEdge [false, true] = false ∧
    verifyCyclicCertBool zDTA zReps zFin [loopClause, factClause] (fun _ => 0)
      oblig cl qρ noEdge 1 (fun _ => 0) [false, true] = false := by
  constructor <;> decide

/-- **Negative Control 3 (Redirected Edge `p(z) → r(z)` on `p(z) ← p(z), r(z)`)**:
    Redirecting the equal-rank back-link from `p(z)` to unrelated fact `r(z)` fails
    `checkBackLinkCover` and `verifyCyclicCertBool` even when every vertex is present and
    potential strictly decreases (`pot(vp) = 1 > 0 = pot(vr)`). -/
theorem probe_redirected_edge_rejected :
    let oblig : Bool → SymOblig zSig Unit := fun b => ⟨b, fun _ => (), 1, fun _ => .const ()⟩
    let cl : Bool → Clause zSig := fun b => if b then loopClause else factClause
    let qρ : Bool → Unit → Unit := fun _ _ => ()
    let badEdge : Bool → Atom zSig → Bool → Bool := fun u _ w => u == true && w == false
    checkBackLinkCover zDTA zReps zFin (fun _ => 0) oblig cl qρ badEdge [false, true] = false ∧
    verifyCyclicCertBool zDTA zReps zFin [loopClause, factClause] (fun _ => 0)
      oblig cl qρ badEdge 1 (fun b => if b then 1 else 0) [false, true] = false := by
  constructor <;> decide

-- Positive control: `even(z), even(s(s(x))) ← even(x)` on 2-state DTA + computable extraction!
def evenDTA : DTA pSig Bool where
  constState _ := false
  funState _ qs := !(qs 0)
  relState r qs := if r then !(qs 0) else false

def evenReps : Reps evenDTA where
  rep b := some (if b then gs gz else gz)
  rep_state b t h := by cases b <;> cases h <;> rfl
  const_closed _ := rfl
  fun_closed _ qs _ := by cases (qs 0) <;> rfl

def evenFin : Finite pSig Bool where
  states := [false, true]
  states_complete b := by cases b <;> simp
  consts := [()]
  consts_complete _ := by simp
  funs := [()]
  funs_complete _ := by simp
  rels := [false, true]
  rels_complete b := by cases b <;> simp
  ground := gz

def evenProg : Program pSig :=
  [⟨pAtom true zt, []⟩, ⟨pAtom true (st (st xt)), [pAtom true xt]⟩]

def evenOblig : Bool → SymOblig pSig Bool
  | false => ⟨true, fun _ => false, 1, fun _ => .const ()⟩
  | true => ⟨true, fun _ => false, 2, fun _ => .app () ![.app () ![.hole false]]⟩

def evenClause : Bool → Clause pSig
  | false => ⟨pAtom true zt, []⟩
  | true => ⟨pAtom true (st (st xt)), [pAtom true xt]⟩

def evenQρ : Bool → Unit → Bool := fun _ _ => false
def evenBL : Bool → Atom pSig → Bool → Bool := fun u _ _ => u

theorem even_verifyCyclicCertBool_ok :
    verifyCyclicCertBool evenDTA evenReps evenFin evenProg (fun _ => 0)
      evenOblig evenClause evenQρ evenBL 1 (fun _ => 0) [false, true] = true := by
  decide

def evenCert : CyclicCert evenDTA evenReps evenFin evenProg (fun _ => 0) Bool :=
  buildCyclicCertOfBool (verts := [false, true]) (fun b => by cases b <;> simp)
    even_verifyCyclicCertBool_ok

/-- **Positive Computable Extraction Controls**:
    1. `extractDerivComp` produces a total choice-free `HornDeriv evenProg (even 4)` (terminating
       without fuel).
    2. `extractDerivFuel` reduces purely structurally inside the Lean kernel (`rfl`) on `even(4)`
       to produce a concrete finite derivation tree of exact height `3`! -/
def evenDerivComp4 :
    HornDeriv evenProg ⟨true, ![gs (gs (gs (gs gz)))]⟩ :=
  extractDerivComp evenCert [false, true] (fun b => by cases b <;> simp)
    evenBL (fun _ _ _ => Iff.rfl) ⟨true, ![gs (gs (gs (gs gz)))]⟩
    (show evenDTA.relState true (fun i => evenDTA.evalGround ((![gs (gs (gs (gs gz)))]) i)) = true from by decide)

private theorem even_eval_gs (t : GroundTerm pSig) :
    evenDTA.evalGround (gs t) = !(evenDTA.evalGround t) := by
  rw [gs, DTA.evalGround]
  rfl

private theorem even_extractHeight_zero (fuel : ℕ) :
    extractDerivHeightFuel evenDTA evenReps evenFin evenOblig evenClause evenQρ
      [false, true] (fuel + 1) ⟨true, ![gz]⟩ = some 1 := by
  let g0 : Grounding pSig := fun _ => gz
  have hm0 : matchesGroundBool evenDTA (evenOblig false) ⟨true, ![gz]⟩ = true := by
    simp [matchesGroundBool, evenOblig, evenDTA, gz, trunc, shapeBeq, List.finRange,
      DTA.evalGround]
  have hfind : ([false, true] : List Bool).find?
      (fun v => matchesGroundBool evenDTA (evenOblig v) ⟨true, ![gz]⟩) = some false := by
    simp [hm0]
  have hmt : matchTermComp zt gz = some [] := by
    simp [matchTermComp, zt, gz]
  have hma : matchAtomComp evenDTA evenReps evenFin.ground (evenClause false).head
      (evenQρ false) ⟨true, ![gz]⟩ = some g0 := by
    simp only [matchAtomComp, evenClause, pAtom, ↓reduceDIte, Fin.cast_refl, id,
      List.finRange_succ, List.finRange_zero, List.map_nil, List.foldlM_cons, List.foldlM_nil,
      Matrix.cons_val_zero, hmt, List.append_nil, Option.pure_def]
    rfl
  have hhead : Grounding.groundAtom g0 (evenClause false).head = ⟨true, ![gz]⟩ := by
    ext
    · rfl
    · refine heq_of_eq (funext fun i => ?_)
      have hi : i = 0 := Fin.eq_zero i
      subst hi; rfl
  have hbeq : gatomBeq (σ := pSig) (Grounding.groundAtom g0 (evenClause false).head) ⟨true, ![gz]⟩ = true :=
    (gatomBeq_eq_true_iff (σ := pSig) _ _).mpr hhead
  unfold extractDerivHeightFuel
  rw [hfind]
  dsimp only
  rw [hma]
  dsimp only
  rw [hbeq]
  simp [evenClause, extractDerivHeightFuel.goH]

private theorem even_extractHeight_step (fuel : ℕ) (t : GroundTerm pSig)
    (ht : evenDTA.evalGround t = false) :
    extractDerivHeightFuel evenDTA evenReps evenFin evenOblig evenClause evenQρ
      [false, true] (fuel + 1) ⟨true, ![gs (gs t)]⟩ =
    (extractDerivHeightFuel evenDTA evenReps evenFin evenOblig evenClause evenQρ
      [false, true] fuel ⟨true, ![t]⟩).map (1 + ·) := by
  let gt : Grounding pSig := fun _ => t
  have hev_ss : evenDTA.evalGround (gs (gs t)) = false := by
    rw [even_eval_gs, even_eval_gs, ht]; rfl
  have hm0 : matchesGroundBool evenDTA (evenOblig false) ⟨true, ![gs (gs t)]⟩ = false := by
    simp [matchesGroundBool, evenOblig, gs, trunc, shapeBeq, List.finRange]
  have hm1 : matchesGroundBool evenDTA (evenOblig true) ⟨true, ![gs (gs t)]⟩ = true := by
    simp only [matchesGroundBool, evenOblig, ↓reduceDIte, List.finRange_succ,
      List.finRange_zero, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
      Matrix.cons_val_zero, hev_ss]
    simp [gs, trunc, shapeBeq, List.finRange, ht]
  have hfind : ([false, true] : List Bool).find?
      (fun v => matchesGroundBool evenDTA (evenOblig v) ⟨true, ![gs (gs t)]⟩) = some true := by
    simp [hm0, hm1]
  have hmt_x : matchTermComp xt t = some [((), t)] := by
    simp [matchTermComp, xt]
  have hmt_ss : matchTermComp (st (st xt)) (gs (gs t)) = some [((), t)] := by
    simp [matchTermComp, st, gs, List.finRange_succ, List.finRange_zero, hmt_x]
  have hma : matchAtomComp evenDTA evenReps evenFin.ground (evenClause true).head
      (evenQρ true) ⟨true, ![gs (gs t)]⟩ = some gt := by
    simp only [matchAtomComp, evenClause, pAtom, ↓reduceDIte, Fin.cast_refl, id,
      List.finRange_succ, List.finRange_zero, List.map_nil, List.foldlM_cons, List.foldlM_nil,
      Matrix.cons_val_zero, hmt_ss, Option.pure_def]
    rfl
  have hhead : Grounding.groundAtom gt (evenClause true).head = ⟨true, ![gs (gs t)]⟩ := by
    have hgt_xt : Grounding.groundTerm gt xt = t := rfl
    have hgt_st : Grounding.groundTerm gt (st xt) = gs t := by
      simp only [st, gs, Grounding.groundTerm]
      congr 1; funext j; have hj : j = 0 := Fin.eq_zero j; subst hj; exact hgt_xt
    have hgt_sst : Grounding.groundTerm gt (st (st xt)) = gs (gs t) := by
      simp only [st, gs, Grounding.groundTerm]
      congr 1; funext j; have hj : j = 0 := Fin.eq_zero j; subst hj; exact hgt_st
    ext
    · rfl
    · refine heq_of_eq (funext fun i => ?_)
      have hi : i = 0 := Fin.eq_zero i
      subst hi; exact hgt_sst
  have hbody : Grounding.groundAtom gt (pAtom true xt) = ⟨true, ![t]⟩ := by
    ext
    · rfl
    · refine heq_of_eq (funext fun i => ?_)
      have hi : i = 0 := Fin.eq_zero i
      subst hi; rfl
  have hbeq : gatomBeq (σ := pSig) (Grounding.groundAtom gt (evenClause true).head) ⟨true, ![gs (gs t)]⟩ = true :=
    (gatomBeq_eq_true_iff (σ := pSig) _ _).mpr hhead
  conv_lhs => unfold extractDerivHeightFuel
  rw [hfind]
  dsimp only
  rw [hma]
  dsimp only
  rw [hbeq]
  simp only [↓reduceIte, evenClause, extractDerivHeightFuel.goH, hbody]
  cases extractDerivHeightFuel evenDTA evenReps evenFin evenOblig evenClause evenQρ
      [false, true] fuel ⟨true, ![t]⟩ with
  | none => rfl
  | some h => simp

theorem even_extractDerivFuel_height_4 :
    (extractDerivFuel evenDTA evenReps evenFin (prog := evenProg)
      evenOblig evenClause evenQρ evenCert.clause_mem [false, true] 5
      ⟨true, ![gs (gs (gs (gs gz)))]⟩).map derivHeightComp = some 3 := by
  rw [extractDerivFuel_map_height evenDTA evenReps evenFin evenOblig evenClause evenQρ evenCert.clause_mem [false, true] 5 _]
  have h0 : evenDTA.evalGround gz = false := rfl
  have h2 : evenDTA.evalGround (gs (gs gz)) = false := by
    rw [even_eval_gs, even_eval_gs, h0]; rfl
  rw [even_extractHeight_step 4 (gs (gs gz)) h2,
      even_extractHeight_step 3 gz h0,
      even_extractHeight_zero 2]
  rfl

end CoverControls

end Mettapedia.Logic.SaturatedModels.CyclicReadout.CyclicCoverAndExtract
