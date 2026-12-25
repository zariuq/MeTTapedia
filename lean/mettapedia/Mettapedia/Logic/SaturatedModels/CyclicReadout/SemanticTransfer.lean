module

public import Mettapedia.Logic.ModalMuCalculusSimulation
public import Mettapedia.Logic.ModalQuantaleSemantics
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTMuCalculusBoundary
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.ThreeTrees
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Branches
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# What bisimulations, simulations, automata and covers preserve

This module formalizes the exact boundary between:
1. **True behavioral quotients** (bisimulations and bounded morphisms / p-morphisms),
   which preserve and reflect the **full** modal μ-calculus (atoms, enabled labels,
   negation, conjunction, disjunction, diamond, box, and arbitrary alternating `μ`/`ν`)
   even over infinite transition systems;
2. **One-sided simulations**, which transfer only the existential fragment forward and the
   universal fragment backward (paired with separating counterexamples);
3. **Tree-automaton invariant separators** (`PartitionWitness` such as `blockedGateWitness`),
   which recognize a step-invariant predicate on an infinite tree carrier without being a
   transition quotient (`blockedGateMachine_stateEq_different_future`, `blockedGateWitness_not_boundedMorphism`);
4. **Infinite exact quotient obstructions** (`countdownSystem`), where no finite bounded
   morphism exists onto any finite LTS (`countdown_no_finite_boundedMorphism`), packaged via
   a typed residual `QuotientOutcome`;
5. **One-model readout vs. all-model cover entailment**, connecting `ThreeTrees.lean`
   (`three` vs. `plus = three ∪ {resetQuery}`, `blockedGateMachine_one_bit`, `openGateMachine_forces`) with
   `SaturationReadout.cover_entails`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer

open Mettapedia.Logic.ModalMuCalculus
open Mettapedia.Logic.ModalQuantaleSemantics.Boolean
open Mettapedia.GSLT.LanguageDef.CertificateGSLT.MuCalculusBoundary
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Mettapedia.Logic.SaturatedModels.SaturationReadout
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

universe u v w

/-! ## Section 1: Bisimulations and Bounded Morphisms Preserve & Reflect Full Modal μ-Calculus -/

section BisimulationTransfer

variable {S : Type u} {T : Type v} {Act : Type w}

/-- **Bisimulation**: a binary relation satisfying both forth (`source → target`) and
    back (`target → source`) transition matching, label for label. -/
def IsBisimulation (source : LTS S Act) (target : LTS T Act) (R : S → T → Prop) : Prop :=
  IsSimulation source target R ∧ IsSimulation target source (fun t s => R s t)

/-- Environment equivalence along a relation `R`: related states satisfy the exact same
    ambient predicates in both directions. -/
def EnvBisimRelated {n : ℕ} (R : S → T → Prop) (sourceEnv : Env S n) (targetEnv : Env T n) : Prop :=
  ∀ index state image, R state image → (state ∈ sourceEnv index ↔ image ∈ targetEnv index)

/-- **Bounded morphism (p-morphism / functional bisimulation)**:
    a map `f : S → T` that preserves transitions (forth) and reflects transitions from
    images back to actual successors of the source state (back). -/
structure IsBoundedMorphism (source : LTS S Act) (target : LTS T Act) (f : S → T) : Prop where
  forth : ∀ s a s', source.trans s a s' → target.trans (f s) a (f s')
  back : ∀ s a t', target.trans (f s) a t' → ∃ s', source.trans s a s' ∧ f s' = t'

/-- Every bounded morphism's graph is a bisimulation. -/
theorem IsBoundedMorphism.isBisimulation {source : LTS S Act} {target : LTS T Act} {f : S → T}
    (hf : IsBoundedMorphism source target f) :
    IsBisimulation source target (fun s t => f s = t) := by
  constructor
  · rintro s _ rfl a s' hstep
    exact ⟨f s', hf.forth s a s' hstep, rfl⟩
  · rintro _ s rfl a t' hstep
    obtain ⟨s', hs', hfeq⟩ := hf.back s a t' hstep
    exact ⟨s', hs', hfeq⟩

/-- Enabled action labels at a state. -/
def enabledLabels (lts : LTS S Act) (s : S) : Set Act :=
  { a | ∃ s', lts.trans s a s' }

/-- Bisimilar states have the exact same enabled action labels. -/
theorem enabledLabels_eq_of_bisimulation {source : LTS S Act} {target : LTS T Act}
    {R : S → T → Prop} (hR : IsBisimulation source target R) {s : S} {t : T} (hst : R s t) :
    enabledLabels source s = enabledLabels target t := by
  ext a
  constructor
  · rintro ⟨s', hs'⟩
    obtain ⟨t', ht', _⟩ := hR.1 s t hst a s' hs'
    exact ⟨t', ht'⟩
  · rintro ⟨t', ht'⟩
    obtain ⟨s', hs', _⟩ := hR.2 t s hst a t' ht'
    exact ⟨s', hs'⟩

/-- Bounded morphisms preserve and reflect enabled action labels exactly. -/
theorem enabledLabels_eq_of_boundedMorphism {source : LTS S Act} {target : LTS T Act}
    {f : S → T} (hf : IsBoundedMorphism source target f) (s : S) :
    enabledLabels source s = enabledLabels target (f s) :=
  enabledLabels_eq_of_bisimulation hf.isBisimulation rfl

/-- Environment pullback along a map `f : S → T`. -/
def pullbackEnv {n : ℕ} (f : S → T) (targetEnv : Env T n) : Env S n :=
  fun i => f ⁻¹' (targetEnv i)

theorem envBisimRelated_pullback {n : ℕ} (f : S → T) (targetEnv : Env T n) :
    EnvBisimRelated (fun s t => f s = t) (pullbackEnv f targetEnv) targetEnv := by
  rintro i s _ rfl
  rfl

/-! ### Disjoint-Sum Bisimulation Closure Technique (Infinite-State, Full μ/ν + Negation) -/

/-- Disjoint sum LTS on `S ⊕ T`: transitions stay strictly within each summand. -/
private def sumLTS (source : LTS S Act) (target : LTS T Act) : LTS (S ⊕ T) Act where
  trans x a y :=
    match x, y with
    | .inl s, .inl s' => source.trans s a s'
    | .inr t, .inr t' => target.trans t a t'
    | _, _ => False

private def sumEnv {n : ℕ} (sourceEnv : Env S n) (targetEnv : Env T n) : Env (S ⊕ T) n :=
  fun i => { x : S ⊕ T | match x with
    | .inl s => s ∈ sourceEnv i
    | .inr t => t ∈ targetEnv i }

private theorem sumEnv_extend {n : ℕ} (sourceEnv : Env S n) (targetEnv : Env T n)
    (A : Set S) (B : Set T) :
    (sumEnv sourceEnv targetEnv).extend { x | match x with | .inl s => s ∈ A | .inr t => t ∈ B } =
      sumEnv (sourceEnv.extend A) (targetEnv.extend B) := by
  funext i; ext x
  unfold sumEnv Env.extend
  by_cases h : i.val = 0
  · simp [h]
  · simp [h]

/-- Satisfaction on `sumLTS` restricts faithfully to each summand. -/
private theorem satisfies_sumLTS_iff (source : LTS S Act) (target : LTS T Act) :
    ∀ {n : ℕ} (φ : Formula Act n) (sourceEnv : Env S n) (targetEnv : Env T n),
      (∀ s, satisfies (sumLTS source target) (sumEnv sourceEnv targetEnv) φ (.inl s) ↔
        satisfies source sourceEnv φ s) ∧
      (∀ t, satisfies (sumLTS source target) (sumEnv sourceEnv targetEnv) φ (.inr t) ↔
        satisfies target targetEnv φ t)
  | _, .tt, _, _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | _, .ff, _, _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | _, .var _, _, _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | _, .neg c, sE, tE =>
      let ⟨ihL, ihR⟩ := satisfies_sumLTS_iff source target c sE tE
      ⟨fun s => not_congr (ihL s), fun t => not_congr (ihR t)⟩
  | _, .conj l r, sE, tE =>
      let ⟨ihlL, ihlR⟩ := satisfies_sumLTS_iff source target l sE tE
      let ⟨ihrL, ihrR⟩ := satisfies_sumLTS_iff source target r sE tE
      ⟨fun s => and_congr (ihlL s) (ihrL s), fun t => and_congr (ihlR t) (ihrR t)⟩
  | _, .disj l r, sE, tE =>
      let ⟨ihlL, ihlR⟩ := satisfies_sumLTS_iff source target l sE tE
      let ⟨ihrL, ihrR⟩ := satisfies_sumLTS_iff source target r sE tE
      ⟨fun s => or_congr (ihlL s) (ihrL s), fun t => or_congr (ihlR t) (ihrR t)⟩
  | _, .diamond a c, sE, tE =>
      let ⟨ihL, ihR⟩ := satisfies_sumLTS_iff source target c sE tE
      ⟨fun s => by
        constructor
        · rintro ⟨y, hstep, hsat⟩
          cases y with
          | inl s' => exact ⟨s', hstep, (ihL s').mp hsat⟩
          | inr _ => exact False.elim hstep
        · rintro ⟨s', hstep, hsat⟩
          exact ⟨.inl s', hstep, (ihL s').mpr hsat⟩,
       fun t => by
        constructor
        · rintro ⟨y, hstep, hsat⟩
          cases y with
          | inl _ => exact False.elim hstep
          | inr t' => exact ⟨t', hstep, (ihR t').mp hsat⟩
        · rintro ⟨t', hstep, hsat⟩
          exact ⟨.inr t', hstep, (ihR t').mpr hsat⟩⟩
  | _, .box a c, sE, tE =>
      let ⟨ihL, ihR⟩ := satisfies_sumLTS_iff source target c sE tE
      ⟨fun s => by
        constructor
        · intro h s' hstep; exact (ihL s').mp (h (.inl s') hstep)
        · intro h y hstep
          cases y with
          | inl s' => exact (ihL s').mpr (h s' hstep)
          | inr _ => exact False.elim hstep,
       fun t => by
        constructor
        · intro h t' hstep; exact (ihR t').mp (h (.inr t') hstep)
        · intro h y hstep
          cases y with
          | inl _ => exact False.elim hstep
          | inr t' => exact (ihR t').mpr (h t' hstep)⟩
  | _, .mu body, sE, tE =>
      ⟨fun s => by
        constructor
        · intro h A hA
          let Z : Set (S ⊕ T) := { x | match x with | .inl s' => s' ∈ A | .inr _ => True }
          have hZ : sat (sumLTS source target) ((sumEnv sE tE).extend Z) body ⊆ Z := by
            intro x hx
            cases x with
            | inr _ => trivial
            | inl s' =>
                have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend A) (tE.extend Set.univ) :=
                  sumEnv_extend sE tE A Set.univ
                rw [heq] at hx
                exact hA s' ((satisfies_sumLTS_iff source target body (sE.extend A) (tE.extend Set.univ)).1 s' |>.mp hx)
          exact h Z hZ
        · intro h Z hZ
          let A : Set S := { s' | Sum.inl s' ∈ Z }
          let B : Set T := { t' | Sum.inr t' ∈ Z }
          have hZeq : Z = { x | match x with | .inl s' => s' ∈ A | .inr t' => t' ∈ B } := by
            ext x; cases x <;> rfl
          have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend A) (tE.extend B) := by
            rw [hZeq]; exact sumEnv_extend sE tE A B
          have hA : sat source (sE.extend A) body ⊆ A := by
            intro s' hs'
            have hsum : satisfies (sumLTS source target) ((sumEnv sE tE).extend Z) body (.inl s') := by
              rw [heq]
              exact (satisfies_sumLTS_iff source target body (sE.extend A) (tE.extend B)).1 s' |>.mpr hs'
            exact hZ (.inl s') hsum
          exact h A hA,
       fun t => by
        constructor
        · intro h B hB
          let Z : Set (S ⊕ T) := { x | match x with | .inl _ => True | .inr t' => t' ∈ B }
          have hZ : sat (sumLTS source target) ((sumEnv sE tE).extend Z) body ⊆ Z := by
            intro x hx
            cases x with
            | inl _ => trivial
            | inr t' =>
                have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend Set.univ) (tE.extend B) :=
                  sumEnv_extend sE tE Set.univ B
                rw [heq] at hx
                exact hB t' ((satisfies_sumLTS_iff source target body (sE.extend Set.univ) (tE.extend B)).2 t' |>.mp hx)
          exact h Z hZ
        · intro h Z hZ
          let A : Set S := { s' | Sum.inl s' ∈ Z }
          let B : Set T := { t' | Sum.inr t' ∈ Z }
          have hZeq : Z = { x | match x with | .inl s' => s' ∈ A | .inr t' => t' ∈ B } := by
            ext x; cases x <;> rfl
          have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend A) (tE.extend B) := by
            rw [hZeq]; exact sumEnv_extend sE tE A B
          have hB : sat target (tE.extend B) body ⊆ B := by
            intro t' ht'
            have hsum : satisfies (sumLTS source target) ((sumEnv sE tE).extend Z) body (.inr t') := by
              rw [heq]
              exact (satisfies_sumLTS_iff source target body (sE.extend A) (tE.extend B)).2 t' |>.mpr ht'
            exact hZ (.inr t') hsum
          exact h B hB⟩
  | _, .nu body, sE, tE =>
      ⟨fun s => by
        constructor
        · rintro ⟨Z, hsZ, hZ⟩
          let A : Set S := { s' | Sum.inl s' ∈ Z }
          let B : Set T := { t' | Sum.inr t' ∈ Z }
          have hZeq : Z = { x | match x with | .inl s' => s' ∈ A | .inr t' => t' ∈ B } := by
            ext x; cases x <;> rfl
          have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend A) (tE.extend B) := by
            rw [hZeq]; exact sumEnv_extend sE tE A B
          refine ⟨A, hsZ, fun s' hs' => ?_⟩
          have hsum := hZ (.inl s') hs'
          rw [heq] at hsum
          exact (satisfies_sumLTS_iff source target body (sE.extend A) (tE.extend B)).1 s' |>.mp hsum
        · rintro ⟨A, hsA, hA⟩
          let Z : Set (S ⊕ T) := { x | match x with | .inl s' => s' ∈ A | .inr _ => False }
          have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend A) (tE.extend ∅) :=
            sumEnv_extend sE tE A ∅
          refine ⟨Z, hsA, fun x hx => ?_⟩
          cases x with
          | inr _ => exact False.elim hx
          | inl s' =>
              rw [heq]
              exact (satisfies_sumLTS_iff source target body (sE.extend A) (tE.extend ∅)).1 s' |>.mpr (hA s' hx),
       fun t => by
        constructor
        · rintro ⟨Z, htZ, hZ⟩
          let A : Set S := { s' | Sum.inl s' ∈ Z }
          let B : Set T := { t' | Sum.inr t' ∈ Z }
          have hZeq : Z = { x | match x with | .inl s' => s' ∈ A | .inr t' => t' ∈ B } := by
            ext x; cases x <;> rfl
          have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend A) (tE.extend B) := by
            rw [hZeq]; exact sumEnv_extend sE tE A B
          refine ⟨B, htZ, fun t' ht' => ?_⟩
          have hsum := hZ (.inr t') ht'
          rw [heq] at hsum
          exact (satisfies_sumLTS_iff source target body (sE.extend A) (tE.extend B)).2 t' |>.mp hsum
        · rintro ⟨B, htB, hB⟩
          let Z : Set (S ⊕ T) := { x | match x with | .inl _ => False | .inr t' => t' ∈ B }
          have heq : (sumEnv sE tE).extend Z = sumEnv (sE.extend ∅) (tE.extend B) :=
            sumEnv_extend sE tE ∅ B
          refine ⟨Z, htB, fun x hx => ?_⟩
          cases x with
          | inl _ => exact False.elim hx
          | inr t' =>
              rw [heq]
              exact (satisfies_sumLTS_iff source target body (sE.extend ∅) (tE.extend B)).2 t' |>.mpr (hB t' hx)⟩

/-- On any single LTS `lts` (finite or infinite) with a bisimulation equivalence relation `E`,
    every positive-binder modal μ-calculus formula is `E`-invariant. -/
theorem satisfies_invariant_of_bisimEqv {X : Type*} {lts : LTS X Act} {E : X → X → Prop}
    (hEquiv : Equivalence E) (hBisim : IsBisimulation lts lts E) :
    ∀ {n : ℕ} (φ : Formula Act n), fixedPointsPositive φ = true →
      ∀ (env : Env X n),
        (∀ i x y, E x y → (x ∈ env i ↔ y ∈ env i)) →
        ∀ x y, E x y → (satisfies lts env φ x ↔ satisfies lts env φ y)
  | _, .tt, _, _, _, _, _, _ => Iff.rfl
  | _, .ff, _, _, _, _, _, _ => Iff.rfl
  | _, .var i, _, env, henv, x, y, hxy => henv i x y hxy
  | _, .neg c, hpos, env, henv, x, y, hxy =>
      not_congr (satisfies_invariant_of_bisimEqv hEquiv hBisim c hpos env henv x y hxy)
  | _, .conj l r, hpos, env, henv, x, y, hxy => by
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      exact and_congr
        (satisfies_invariant_of_bisimEqv hEquiv hBisim l hpos.1 env henv x y hxy)
        (satisfies_invariant_of_bisimEqv hEquiv hBisim r hpos.2 env henv x y hxy)
  | _, .disj l r, hpos, env, henv, x, y, hxy => by
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      exact or_congr
        (satisfies_invariant_of_bisimEqv hEquiv hBisim l hpos.1 env henv x y hxy)
        (satisfies_invariant_of_bisimEqv hEquiv hBisim r hpos.2 env henv x y hxy)
  | _, .diamond a c, hpos, env, henv, x, y, hxy => by
      constructor
      · rintro ⟨x', hx', hsat⟩
        obtain ⟨y', hy', hx'y'⟩ := hBisim.1 x y hxy a x' hx'
        exact ⟨y', hy', (satisfies_invariant_of_bisimEqv hEquiv hBisim c hpos env henv x' y' hx'y').mp hsat⟩
      · rintro ⟨y', hy', hsat⟩
        obtain ⟨x', hx', hx'y'⟩ := hBisim.2 y x hxy a y' hy'
        exact ⟨x', hx', (satisfies_invariant_of_bisimEqv hEquiv hBisim c hpos env henv x' y' hx'y').mpr hsat⟩
  | _, .box a c, hpos, env, henv, x, y, hxy => by
      constructor
      · intro hx y' hy'
        obtain ⟨x', hx', hx'y'⟩ := hBisim.2 y x hxy a y' hy'
        exact (satisfies_invariant_of_bisimEqv hEquiv hBisim c hpos env henv x' y' hx'y').mp (hx x' hx')
      · intro hy x' hx'
        obtain ⟨y', hy', hx'y'⟩ := hBisim.1 x y hxy a x' hx'
        exact (satisfies_invariant_of_bisimEqv hEquiv hBisim c hpos env henv x' y' hx'y').mpr (hy y' hy')
  | _, .mu body, hpos, env, henv, x, y, hxy => by
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      -- `I` is the `E`-invariant core of `sat lts env (.mu body)`.
      let I : Set X := { z | ∀ w, E z w → w ∈ sat lts env (.mu body) }
      have hI_sub : I ⊆ sat lts env (.mu body) := fun z hz => hz z (hEquiv.refl z)
      have hI_inv : ∀ u v, E u v → (u ∈ I ↔ v ∈ I) := fun u v huv =>
        ⟨fun hu w hvw => hu w (hEquiv.trans huv hvw),
         fun hv w huw => hv w (hEquiv.trans (hEquiv.symm huv) huw)⟩
      have hext_inv : ∀ i u v, E u v → (u ∈ env.extend I i ↔ v ∈ env.extend I i) := by
        intro i u v huv; unfold Env.extend; split
        · exact hI_inv u v huv
        · exact henv _ u v huv
      have hI_closed : sat lts (env.extend I) body ⊆ I := by
        intro u hu v huv
        have hv : satisfies lts (env.extend I) body v :=
          (satisfies_invariant_of_bisimEqv hEquiv hBisim body hpos.2 (env.extend I) hext_inv u v huv).mp hu
        have hmono := (bodyOrderHom lts env body hpos.1).monotone hI_sub hv
        exact (satisfies_mu_unfold_iff lts env body hpos.1 v).mpr hmono
      have hmu_sub_I : sat lts env (.mu body) ⊆ I := fun z hz => hz I hI_closed
      exact ⟨fun hx => hmu_sub_I hx y hxy, fun hy => hmu_sub_I hy x (hEquiv.symm hxy)⟩
  | _, .nu body, hpos, env, henv, x, y, hxy => by
      simp only [fixedPointsPositive, Bool.and_eq_true] at hpos
      -- `J` is the `E`-invariant hull of `sat lts env (.nu body)`.
      let J : Set X := { z | ∃ w, E z w ∧ w ∈ sat lts env (.nu body) }
      have hnu_sub_J : sat lts env (.nu body) ⊆ J := fun z hz => ⟨z, hEquiv.refl z, hz⟩
      have hJ_inv : ∀ u v, E u v → (u ∈ J ↔ v ∈ J) := fun u v huv =>
        ⟨fun ⟨w, huw, hw⟩ => ⟨w, hEquiv.trans (hEquiv.symm huv) huw, hw⟩,
         fun ⟨w, hvw, hw⟩ => ⟨w, hEquiv.trans huv hvw, hw⟩⟩
      have hext_inv : ∀ i u v, E u v → (u ∈ env.extend J i ↔ v ∈ env.extend J i) := by
        intro i u v huv; unfold Env.extend; split
        · exact hJ_inv u v huv
        · exact henv _ u v huv
      have hJ_post : J ⊆ sat lts (env.extend J) body := by
        rintro u ⟨w, huw, hw⟩
        have hw_unf : satisfies lts (env.extend (sat lts env (.nu body))) body w :=
          (satisfies_nu_unfold_iff lts env body hpos.1 w).mp hw
        have hw_J : satisfies lts (env.extend J) body w :=
          (bodyOrderHom lts env body hpos.1).monotone hnu_sub_J hw_unf
        exact (satisfies_invariant_of_bisimEqv hEquiv hBisim body hpos.2 (env.extend J) hext_inv w u (hEquiv.symm huw)).mp hw_J
      have hJ_sub_nu : J ⊆ sat lts env (.nu body) := fun z hz => ⟨J, hz, hJ_post⟩
      exact ⟨fun hx => hJ_sub_nu ⟨x, hEquiv.symm hxy, hx⟩, fun hy => hJ_sub_nu ⟨y, hxy, hy⟩⟩

/-- **Main Exact Transfer Theorem (Bisimulation)**:
    A bisimulation between arbitrary (finite or infinite) labelled transition systems
    preserves and reflects the full modal μ-calculus (arbitrary negation, connectives,
    modalities, and nested alternating `μ`/`ν`). -/
theorem satisfies_iff_of_bisimulation {source : LTS S Act} {target : LTS T Act}
    {R : S → T → Prop} (hR : IsBisimulation source target R)
    {n : ℕ} (φ : Formula Act n) (hpos : fixedPointsPositive φ = true)
    {sourceEnv : Env S n} {targetEnv : Env T n}
    (henv : EnvBisimRelated R sourceEnv targetEnv)
    {s : S} {t : T} (hst : R s t) :
    satisfies source sourceEnv φ s ↔ satisfies target targetEnv φ t := by
  let gen : (S ⊕ T) → (S ⊕ T) → Prop := fun x y =>
    match x, y with
    | .inl s', .inr t' => R s' t'
    | .inr t', .inl s' => R s' t'
    | _, _ => False
  let E : (S ⊕ T) → (S ⊕ T) → Prop := Relation.ReflTransGen gen
  have hgen_symm : ∀ x y, gen x y → gen y x := by
    intro x y h; cases x <;> cases y <;> exact h
  have hEquiv : Equivalence E :=
    ⟨fun _ => Relation.ReflTransGen.refl,
     fun h => by
       induction h with
       | refl => exact Relation.ReflTransGen.refl
       | tail _ hstep ih => exact Relation.ReflTransGen.head (hgen_symm _ _ hstep) ih,
     Relation.ReflTransGen.trans⟩
  have hgen_sim : IsSimulation (sumLTS source target) (sumLTS source target) gen := by
    intro x y hxy a x' hx'
    cases x with
    | inl s' =>
        cases y with
        | inr t' =>
            cases x' with
            | inl s'' =>
                obtain ⟨t'', ht'', hrel⟩ := hR.1 s' t' hxy a s'' hx'
                exact ⟨.inr t'', ht'', hrel⟩
            | inr _ => exact False.elim hx'
        | inl _ => exact False.elim hxy
    | inr t' =>
        cases y with
        | inl s' =>
            cases x' with
            | inr t'' =>
                obtain ⟨s'', hs'', hrel⟩ := hR.2 t' s' hxy a t'' hx'
                exact ⟨.inl s'', hs'', hrel⟩
            | inl _ => exact False.elim hx'
        | inr _ => exact False.elim hxy
  have hBisimE : IsBisimulation (sumLTS source target) (sumLTS source target) E := by
    have hsim : IsSimulation (sumLTS source target) (sumLTS source target) E := by
      intro x y hxy
      induction hxy with
      | refl => intro a x' hx'; exact ⟨x', hx', Relation.ReflTransGen.refl⟩
      | tail _ hstep ih =>
          intro a x' hx'
          obtain ⟨y', hy', hxy'⟩ := ih a x' hx'
          obtain ⟨z', hz', hyz'⟩ := hgen_sim _ _ hstep a y' hy'
          exact ⟨z', hz', hxy'.tail hyz'⟩
    exact ⟨hsim, fun x y hxy a x' hx' => by
      obtain ⟨y', hy', hrel⟩ := hsim x y (hEquiv.symm hxy) a x' hx'
      exact ⟨y', hy', hEquiv.symm hrel⟩⟩
  have henvE : ∀ i x y, E x y → (x ∈ sumEnv sourceEnv targetEnv i ↔ y ∈ sumEnv sourceEnv targetEnv i) := by
    intro i x y hxy
    induction hxy with
    | refl => exact Iff.rfl
    | @tail y z _ hstep ih =>
        refine ih.trans ?_
        cases y with
        | inl s' =>
            cases z with
            | inr t' => exact henv i s' t' hstep
            | inl _ => exact False.elim hstep
        | inr t' =>
            cases z with
            | inl s' => exact (henv i s' t' hstep).symm
            | inr _ => exact False.elim hstep
  have hinv := satisfies_invariant_of_bisimEqv hEquiv hBisimE φ hpos (sumEnv sourceEnv targetEnv)
    henvE (.inl s) (.inr t) (Relation.ReflTransGen.single hst)
  have ⟨hL, hR_sum⟩ := satisfies_sumLTS_iff source target φ sourceEnv targetEnv
  exact (hL s).symm.trans (hinv.trans (hR_sum t))

/-- **Exact Transfer Theorem (Bounded Morphisms / Transition Quotients)**:
    Every bounded morphism `f : S → T` preserves and reflects the full modal μ-calculus
    under environment pullback `pullbackEnv f targetEnv`, including initial states. -/
theorem satisfies_iff_of_boundedMorphism {source : LTS S Act} {target : LTS T Act}
    {f : S → T} (hf : IsBoundedMorphism source target f)
    {n : ℕ} (φ : Formula Act n) (hpos : fixedPointsPositive φ = true)
    (targetEnv : Env T n) (s : S) :
    satisfies source (pullbackEnv f targetEnv) φ s ↔ satisfies target targetEnv φ (f s) :=
  satisfies_iff_of_bisimulation hf.isBisimulation φ hpos (envBisimRelated_pullback f targetEnv) rfl

end BisimulationTransfer

/-! ## Section 2: One-Sided Simulation Transfer + Recursive Separating Counterexamples -/

section SimulationBoundary

/-- Under the simulation `id : stuck → looping` (`stuck_preserved`),
    universal least fixed points (`μX. □X`) are not preserved forward, and
    existential greatest fixed points (`νX. ◇X`) are not reflected backward. -/
theorem simulation_recursive_separations :
    PreservesTransitions stuck looping id ∧
    (satisfies stuck Env.empty (.mu (.box () (.var 0))) () ∧
      ¬ satisfies looping Env.empty (.mu (.box () (.var 0))) ()) ∧
    (satisfies looping Env.empty (.nu (.diamond () (.var 0))) () ∧
      ¬ satisfies stuck Env.empty (.nu (.diamond () (.var 0))) ()) := by
  refine ⟨stuck_preserved, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro X hX; exact hX () fun _ step => step.elim
  · intro h
    have hmem : () ∈ (∅ : Set Unit) := h ∅ fun _ hall => hall () trivial
    exact hmem
  · exact ⟨Set.univ, trivial, fun _ _ => ⟨(), trivial, trivial⟩⟩
  · rintro ⟨X, hx, hinv⟩
    obtain ⟨_, step, _⟩ := hinv () hx
    exact step

end SimulationBoundary

/-! ## Section 3: Tree-Rewriting Steps — Automaton Separator (`blockedGateWitness`) ≠ Transition Quotient -/

section AutomatonVsQuotient

/-- Single-action transition system induced by root rewriting `S.Step` on `BTree`. -/
def ruleLTS (S : System) : LTS BTree Unit where
  trans x _ y := S.Step x y

/-- `blockedGateWitness` has 15 finite states, recognizes exactly 3 trees, yet acts on an
    infinite carrier (`BTree` contains infinitely many distinct binary numerals `bNum n`). -/
theorem blockedGateMachine_three_vs_fifteen_vs_infinite :
    blockedGateWitness.states = 15 ∧
    (∀ t : BTree, blockedGateWitness.sepBool t = true ↔
      t = bNum 8 ∨ t = box1 (bNum 1) openingTree ∨ t = box1 openingTree openingTree) ∧
    Function.Injective bNum := by
  refine ⟨rfl, blockedGateMachine_three_trees, ?_⟩
  intro m n h
  induction m generalizing n with
  | zero => cases n with | zero => rfl | succ _ => simp only [bNum] at h; cases h
  | succ m ih =>
      cases n with
      | zero => simp only [bNum] at h; cases h
      | succ n =>
          simp only [bNum] at h
          exact congrArg Nat.succ (ih (BTree.pair.inj h).2)

/-- **State-Equal Trees with Different Future Behavior in `blockedGateMachine`**:
    Both `resetQuery` (`reset1 openingTree`) and `blockedGateMachine.out1` (`bNum 9`) evaluate to the exact
    same automaton state `14` in `blockedGateWitness` (and both have `sepBool = false`),
    yet `resetQuery` steps in `blockedGateMachine` (`◇⊤` holds) while `blockedGateMachine.out1` is deadlocked (`□⊥` holds). -/
theorem blockedGateMachine_stateEq_different_future :
    blockedGateWitness.evalTree resetQuery = 14 ∧
    blockedGateWitness.evalTree blockedGateMachine.out1 = 14 ∧
    blockedGateWitness.sepBool resetQuery = false ∧
    blockedGateWitness.sepBool blockedGateMachine.out1 = false ∧
    satisfies (ruleLTS blockedGateMachine) Env.empty (.diamond () .tt) resetQuery ∧
    satisfies (ruleLTS blockedGateMachine) Env.empty (.box () .ff) blockedGateMachine.out1 ∧
    ¬ satisfies (ruleLTS blockedGateMachine) Env.empty (.diamond () .tt) blockedGateMachine.out1 := by
  have hd := System.deterministic_of_check blockedGateMachine_check
  have hstep_q : blockedGateMachine.Step resetQuery (blockedGateMachine.next resetQuery) := by
    rcases blockedGateMachine.step_or_stuck resetQuery with hstep | hstuck
    · exact hstep
    · exfalso
      have hfix := System.next_of_stuck hstuck
      have hne : blockedGateMachine.next resetQuery ≠ resetQuery := by decide +kernel
      exact hne hfix
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨blockedGateMachine.next resetQuery, hstep_q, trivial⟩,
    fun y hy => hd.final1 y hy,
    fun ⟨y, hy, _⟩ => hd.final1 y hy⟩

/-- **Invariant Separator ≠ Transition Quotient**:
    `blockedGateWitness` is a certified invariant separator for `blockedGateMachine`, yet its state map
    `blockedGateWitness.evalTree : BTree → ℕ` cannot be a bounded morphism onto any target LTS
    on `ℕ` (or `Fin 15`). -/
theorem blockedGateWitness_not_boundedMorphism (Q_lts : LTS ℕ Unit) :
    ¬ IsBoundedMorphism (ruleLTS blockedGateMachine) Q_lts blockedGateWitness.evalTree := by
  intro hbm
  obtain ⟨hq14, ho14, _, _, hq_dia, _, ho_ndia⟩ := blockedGateMachine_stateEq_different_future
  have hemp : pullbackEnv blockedGateWitness.evalTree (Env.empty : Env ℕ 0) = Env.empty :=
    funext fun i => i.elim0
  have h1 := (satisfies_iff_of_boundedMorphism hbm (.diamond () .tt) rfl Env.empty resetQuery).mp
    (by rw [hemp]; exact hq_dia)
  have h2 := (satisfies_iff_of_boundedMorphism hbm (.diamond () .tt) rfl Env.empty blockedGateMachine.out1).mpr
    (by rw [ho14, ← hq14]; exact h1)
  rw [hemp] at h2
  exact ho_ndia h2

end AutomatonVsQuotient

/-! ## Section 4: Infinite Exact Quotient Obstruction & Typed Residual (`QuotientOutcome`) -/

section InfiniteQuotientObstruction

/-- Minimal 1-rule binary-tree countdown system: `pair(leaf, x) → x`.
    On numerals `bNum n`, `bNum (n + 1)` steps deterministically to `bNum n`, and `bNum 0 = leaf` is stuck. -/
def countdownSystem : System where
  rules := [(.pair .leaf (.var 0), .var 0)]
  out0 := .leaf
  out1 := .pair (.pair .leaf .leaf) .leaf

theorem countdown_step_iff (x y : BTree) :
    countdownSystem.Step x y ↔ x = .pair .leaf y := by
  unfold System.Step countdownSystem
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨θ, hx, hy⟩
    simp only [BPat.subst] at hx hy
    rw [hx, hy]
  · intro hx
    exact ⟨fun _ => y, hx, rfl⟩

/-- Modal formula `exactDepthFormula n`: holds at a tree iff its unique countdown run has exact length `n`. -/
def exactDepthFormula : ℕ → Formula Unit 0
  | 0 => .box () .ff
  | n + 1 => .diamond () (exactDepthFormula n)

theorem exactDepthFormula_positive : ∀ n, fixedPointsPositive (exactDepthFormula n) = true
  | 0 => rfl
  | n + 1 => exactDepthFormula_positive n

theorem countdown_satisfies_exactDepth :
    ∀ n m : ℕ, satisfies (ruleLTS countdownSystem) Env.empty (exactDepthFormula n) (bNum m) ↔ m = n
  | 0, m => by
      cases m with
      | zero =>
          constructor
          · intro _; rfl
          · intro _ y hy
            have := (countdown_step_iff .leaf y).mp hy
            cases this
      | succ m =>
          constructor
          · intro h
            have hstep : countdownSystem.Step (bNum (m + 1)) (bNum m) :=
              (countdown_step_iff _ _).mpr rfl
            exact False.elim (h (bNum m) hstep)
          · intro h; omega
  | n + 1, m => by
      cases m with
      | zero =>
          constructor
          · rintro ⟨y, hy, _⟩
            have := (countdown_step_iff .leaf y).mp hy
            cases this
          · intro h; omega
      | succ m =>
          constructor
          · rintro ⟨y, hy, hsat⟩
            have hy_eq : y = bNum m := by
              have h := (countdown_step_iff (bNum (m + 1)) y).mp hy
              cases h; rfl
            subst hy_eq
            exact congrArg Nat.succ ((countdown_satisfies_exactDepth n m).mp hsat)
          · intro h
            have hm : m = n := by omega
            subst hm
            exact ⟨bNum m, (countdown_step_iff _ _).mpr rfl,
              (countdown_satisfies_exactDepth m m).mpr rfl⟩

/-- **Infinite Exact Quotient Obstruction Theorem**:
    `countdownSystem` admits no bounded morphism onto any finite transition system `(Q, target)`. -/
theorem countdown_no_finite_boundedMorphism
    (Q : Type*) [Fintype Q] (target : LTS Q Unit) (f : BTree → Q) :
    ¬ IsBoundedMorphism (ruleLTS countdownSystem) target f := by
  intro hbm
  let g : Fin (Fintype.card Q + 1) → Q := fun i => f (bNum i.val)
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hij' : f (bNum i.val) = f (bNum j.val) := hij
  have hemp : pullbackEnv f (Env.empty : Env Q 0) = Env.empty := funext fun i => i.elim0
  have hi_sat : satisfies (ruleLTS countdownSystem) Env.empty (exactDepthFormula i.val) (bNum i.val) :=
    (countdown_satisfies_exactDepth i.val i.val).mpr rfl
  have hq_sat := (satisfies_iff_of_boundedMorphism hbm (exactDepthFormula i.val)
    (exactDepthFormula_positive i.val) Env.empty (bNum i.val)).mp (by rw [hemp]; exact hi_sat)
  have hj_sat := (satisfies_iff_of_boundedMorphism hbm (exactDepthFormula i.val)
    (exactDepthFormula_positive i.val) Env.empty (bNum j.val)).mpr (by rw [← hij']; exact hq_sat)
  rw [hemp] at hj_sat
  have heq := (countdown_satisfies_exactDepth i.val j.val).mp hj_sat
  exact hne (Fin.ext heq.symm)

/-- Typed outcome for exact transition-quotient discovery: either a certified finite bounded
    morphism onto a finite LTS, or a proof-carrying infinite-quotient obstruction. -/
inductive QuotientOutcome {S : Type u} {Act : Type w} (source : LTS S Act) : Type (max u w + 1) where
  | exactFinite (Q : Type) [Fintype Q] (target : LTS Q Act) (proj : S → Q)
      (hbm : IsBoundedMorphism source target proj)
  | infiniteObstruction (reason : String)
      (hno : ∀ (Q : Type) [Fintype Q] (target : LTS Q Act) (proj : S → Q),
        ¬ IsBoundedMorphism source target proj)

/-- Certified typed obstruction for `countdownSystem`. -/
def countdownQuotientOutcome : QuotientOutcome (ruleLTS countdownSystem) :=
  .infiniteObstruction "unbounded deterministic countdown distinguishes all bNum n by ◇^n □⊥"
    (fun Q _ target proj => countdown_no_finite_boundedMorphism Q target proj)

end InfiniteQuotientObstruction

/-! ## Section 5: One-Model Readout vs. All-Model Cover Entailment (`ThreeTrees` + `Branches`) -/

section OneModelVsCoverEntailment

/-- **The converse fails for `blockedGateMachine` (`three` vs. `plus`)**:
    On the same tree carrier:
    1. Both `three` and `plus = three ∪ {resetQuery}` yield computable models of `Theory blockedGateMachine`.
    2. Only `three` is step-invariant (`∀ x y, blockedGateMachine.Step x y → (three x ↔ three y)`? In fact
       forward-invariant `three x → blockedGateMachine.Step x y → three y`, whereas `plus` fails forward
       invariance at `resetQuery → blockedGateMachine.next resetQuery`).
    3. At `resetQuery`, `three` and `plus` DISAGREE (`¬ three resetQuery ∧ plus resetQuery`).
    4. At its successor `blockedGateMachine.next resetQuery`, `three` and `plus` AGREE (both `false`).
    5. Consequently, `resetQuery` is neither entailed nor refuted across all models of `Theory blockedGateMachine`
       — refuting `resetQuery` in the one certified model `three` must not rule out `plus`.
    6. In contrast, `openGateMachine_forces` proves `I.sep (term I resetQuery)` holds in every model of `Theory openGateMachine`. -/
theorem blockedGateMachine_converse_trap_and_openGateMachine_contrast :
    let plus : BTree → Prop := fun x => three x ∨ x = resetQuery
    let nextQ : BTree := blockedGateMachine.next resetQuery
    -- (1) Both are computable models of `Theory blockedGateMachine`:
    Theory blockedGateMachine ⟨true, true, true⟩ (data blockedGateMachine three) ∧
    Theory blockedGateMachine ⟨true, true, true⟩ (data blockedGateMachine plus) ∧
    ComputableModel (data blockedGateMachine three) ∧
    ComputableModel (data blockedGateMachine plus) ∧
    -- (2) `three` is step-invariant while `plus` fails forward step-invariance at `resetQuery → nextQ`:
    (∀ x y, blockedGateMachine.Step x y → three x = three y) ∧
    (blockedGateMachine.Step resetQuery nextQ ∧ plus resetQuery ∧ ¬ plus nextQ) ∧
    -- (3) Disagree at `resetQuery`, agree at `nextQ`:
    (¬ three resetQuery ∧ plus resetQuery) ∧
    (¬ three nextQ ∧ ¬ plus nextQ) ∧
    -- (4) Neither valid nor refutable across all models of `blockedGateMachine`, vs. forced in all models of `openGateMachine`:
    (¬ ∀ I, Theory blockedGateMachine ⟨true, true, true⟩ I → I.sep (term I resetQuery)) ∧
    (¬ ∀ I, Theory blockedGateMachine ⟨true, true, true⟩ I → ¬ I.sep (term I resetQuery)) ∧
    (∀ I, Theory openGateMachine ⟨true, true, true⟩ I → I.sep (term I resetQuery)) := by
  intro plus nextQ
  obtain ⟨hm3, hmp, hc3, hcp, hnt3, hpp⟩ := blockedGateMachine_one_bit
  have hstep_q : blockedGateMachine.Step resetQuery nextQ := by
    rcases blockedGateMachine.step_or_stuck resetQuery with hstep | hstuck
    · exact hstep
    · exfalso
      have hne : blockedGateMachine.next resetQuery ≠ resetQuery := by decide +kernel
      exact hne (System.next_of_stuck hstuck)
  have hnt3_next : ¬ three nextQ := by
    unfold three nextQ; decide +kernel
  have hne_next : nextQ ≠ resetQuery := by
    unfold nextQ; decide +kernel
  have hnp_next : ¬ plus nextQ := by
    rintro (h | h)
    · exact hnt3_next h
    · exact hne_next h
  have hterm_data : ∀ (P : BTree → Prop) (t : BTree), term (data blockedGateMachine P) t = t := by
    intro P t
    induction t with
    | leaf => rfl
    | pair a b iha ihb =>
        change BTree.pair (term (data blockedGateMachine P) a) (term (data blockedGateMachine P) b) = BTree.pair a b
        rw [iha, ihb]
  refine ⟨hm3, hmp, hc3, hcp, ?_, ⟨hstep_q, hpp, hnp_next⟩, ⟨hnt3, hpp⟩, ⟨hnt3_next, hnp_next⟩,
    ?_, ?_, openGateMachine_forces⟩
  · -- `three` is step-invariant via `certifyPartition_step_invariant`
    intro x y hxy
    have hbool : blockedGateWitness.sepBool x = blockedGateWitness.sepBool y :=
      certifyPartition_step_invariant blockedGateMachine_certified hxy
    simp [three, hbool]
  · intro hall
    have h := hall (data blockedGateMachine three) hm3
    rw [hterm_data] at h
    exact hnt3 h
  · intro hall
    have h := hall (data blockedGateMachine plus) hmp
    rw [hterm_data] at h
    exact h hpp

/-- **All-Model Entailment via Checked Branch Cover** (direct connection to `Branches.cover_entails`):
    * A single branch model (`branch_model`) witnesses one model of the theory, which can disagree
      with other models (as `three` and `plus` disagree at `resetQuery`).
    * An all-model conclusion requires a checked branch cover (`cover_entails`) covering every
      model of the theory (or a direct universal proof such as `openGateMachine_forces`). -/
theorem cover_entails_query_all_models {M : Type*}
    (theory : M → Prop) (branches : List (M → Prop))
    (hcover : ∀ m, theory m → ∃ b ∈ branches, b m)
    (query : M → Prop)
    (hbranches : ∀ b ∈ branches, ∀ m, b m → query m) :
    ∀ m, theory m → query m :=
  cover_entails theory branches hcover query hbranches

end OneModelVsCoverEntailment

end Mettapedia.Logic.SaturatedModels.CyclicReadout.SemanticTransfer
