module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtComplete

/-!
# Lean's logic with its extensions as a tier-0 presentation: the kernel checks it

Every rule of the table `extTable ext pg E eqs U safety` is determined (`extTable_determined`):
walking its premises in order, the kernel's matching finds all its formals. For a projection rule
(`projRule_determined`), the premises typing the structure bind the context, the levels, the
parameters and indices, the structure's sort and the two structures; each step of the
constructor's telescope binds its domain, body and level, and its `is (open …)` reads the body and
a parameter or the projection of an earlier field, both bound before it; the last premises bind
the field's type and sort. So the logical framework's matching is a matcher for the presentation
(`matcherOf`), and the tier-0 kernel accepts a proof of the encoding of `Γ ⊢ e ≡ e' : A` from
cited terms exactly when the specification derives the judgment (`accepts_iff_typedDefEq`).

Negative examples (`LeanPresExt`, `Controls`): a `let` rule that asks its name fresh before the
premise binding the name, and a step whose dependence test reads the body before the premise
binding it, are not determined.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExt

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec hiding Env EnvClosed
open Lean4Lean

section Kernel

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero

/-! ## Variables of patterns -/

theorem mem_vars_appP {v : ℕ} {f a : Pat} : v ∈ (appP f a).vars ↔ v ∈ f.vars ∨ v ∈ a.vars := by
  simp [appP, mem_vars_pex, vars_psym]

theorem mem_vars_appsP {v : ℕ} : ∀ {ps : List Pat} {h : Pat},
    v ∈ (appsP h ps).vars ↔ v ∈ h.vars ∨ ∃ p ∈ ps, v ∈ p.vars
  | [], h => by simp [appsP]
  | p :: ps, h => by
      rw [show appsP h (p :: ps) = appsP (appP h p) ps from rfl, mem_vars_appsP, mem_vars_appP]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem mem_vars_constLP {v : ℕ} {c : Name} {l : Pat} :
    v ∈ (constLP (nameP c) l).vars ↔ v ∈ l.vars := by
  simp [constLP, mem_vars_pex, vars_psym, not_mem_vars_nameP]

theorem mem_vars_projP {v : ℕ} {c : Name} {i : ℕ} {s : Pat} :
    v ∈ (projP (nameP c) i s).vars ↔ v ∈ s.vars := by
  simp [projP, mem_vars_pex, vars_psym, vars_pnum, not_mem_vars_nameP]

theorem not_mem_vars_litP (v : ℕ) (l : _root_.Lean.Literal) : v ∉ (litP l).vars := by
  cases l <;> simp [litP, litValP, mem_vars_pex, vars_psym, vars_pnum, vars_pstr]

theorem mem_vars_pvs {v : ℕ} (off n : ℕ) :
    (∃ p ∈ (List.range n).map (fun j => pv (off + j)), v ∈ p.vars) ↔ off ≤ v ∧ v < off + n := by
  simp only [List.mem_map, List.mem_range, exists_exists_and_eq_and, vars_pv, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro h
    exact ⟨v - off, by omega, by omega⟩

/-- The variables of a term of a declaration are its level formals. -/
theorem mem_vars_patX {v off k : ℕ} : ∀ e, v ∈ (patX off k e).vars → off ≤ v ∧ v < off + k
  | .bvar i, h => by simp [patX, vars_idx] at h
  | .sort l, h => by
      simp only [patX, sortP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at h
      exact mem_vars_patL l h
  | .const c ls, h => by
      simp only [patX, mem_vars_constP, List.mem_map] at h
      obtain ⟨_, ⟨l, _, rfl⟩, h⟩ := h
      exact mem_vars_patL l h
  | .app f a, h => by
      simp only [patX, mem_vars_appP] at h
      rcases h with h | h
      · exact mem_vars_patX f h
      · exact mem_vars_patX a h
  | .lam a b, h => by
      simp only [patX, lamP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left, mem_vars_pbnd] at h
      rcases h with h | h
      · exact mem_vars_patX a h
      · exact mem_vars_patX b h
  | .forallE a b, h => by
      simp only [patX, piP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left, mem_vars_pbnd] at h
      rcases h with h | h
      · exact mem_vars_patX a h
      · exact mem_vars_patX b h
  | .letE a w b, h => by
      simp only [patX, letP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left, mem_vars_pbnd] at h
      rcases h with h | h | h
      · exact mem_vars_patX w h
      · exact mem_vars_patX a h
      · exact mem_vars_patX b h
  | .lit l, h => absurd h (not_mem_vars_litP v l)
  | .proj t i s, h => by
      simp only [patX, mem_vars_projP] at h
      exact mem_vars_patX s h

/-! ## Walks over premises -/

theorem detKinds_append (D : Finset ℕ) :
    ∀ (ks ks' : List Kind), detKinds (ks ++ ks') D = (detKinds ks D).bind fun D' => detKinds ks' D'
  | [], ks' => rfl
  | .consume q :: ks, ks' => by simp only [List.cons_append, detKinds]; exact detKinds_append _ ks ks'
  | .check ins ok :: ks, ks' => by
      simp only [List.cons_append, detKinds]
      split
      · exact detKinds_append _ ks ks'
      · rfl
  | .compute r ins f :: ks, ks' => by
      simp only [List.cons_append, detKinds]
      split
      · exact detKinds_append _ ks ks'
      · rfl
  | .each l x p :: ks, ks' => by
      simp only [List.cons_append, detKinds]
      split
      · exact detKinds_append _ ks ks'
      · rfl

theorem mem_kindsVars {v : ℕ} : ∀ {ks : List Kind}, v ∈ kindsVars ks ↔ ∃ kd ∈ ks, v ∈ kd.vars
  | [] => by simp [kindsVars]
  | kd :: ks => by
      rw [kindsVars_cons, Finset.mem_union, mem_kindsVars]
      simp

/-- A walk over judgments binds their variables. -/
theorem detKinds_judgs : ∀ (ps : List Premise) (D : Finset ℕ), (∀ p ∈ ps, ∃ q, p = .judg q) →
    ∃ D', detKinds (ps.map Premise.kind) D = some D' ∧ D ⊆ D' ∧
      ∀ q, Premise.judg q ∈ ps → q.vars ⊆ D'
  | [], D, _ => ⟨D, rfl, Finset.Subset.refl _, fun _ h => absurd h List.not_mem_nil⟩
  | p :: ps, D, h => by
      obtain ⟨q, rfl⟩ := h p List.mem_cons_self
      obtain ⟨D', hD', sub, hv⟩ :=
        detKinds_judgs ps (D ∪ q.vars) fun p' m => h p' (List.mem_cons_of_mem _ m)
      refine ⟨D', by simpa only [List.map_cons, Premise.kind, detKinds] using hD',
        fun v m => sub (Finset.mem_union_left _ m), fun q' m => ?_⟩
      rcases List.mem_cons.mp m with e | m
      · cases e
        exact fun v mv => sub (Finset.mem_union_right _ mv)
      · exact hv q' m

/-! ## The generated rules are determined -/

theorem constRuleX_determined (c : Name) (k : ℕ) (ty : Expr) : (constRuleX c k ty).determinedB = true := by
  apply determinedB_of_consumes (qs := givenPat (pv 0) ::
    (List.range k).map (fun i => levelJ (pv (1 + i)) (pv (1 + k + i))))
  · simp [constRuleX, Rule.kinds, Premise.kind, Function.comp_def]
  · intro v
    simp only [mem_patsVars, List.mem_cons, exists_eq_or_imp, mem_vars_givenPat_pv, List.mem_map,
      List.mem_range, exists_exists_and_eq_and, mem_vars_levelJ_pv, constRuleX]
    constructor
    · rintro (rfl | ⟨i, hi, rfl | rfl⟩) <;> omega
    · intro hv
      by_cases h0 : v = 0
      · exact Or.inl h0
      · by_cases h1 : v ≤ k
        · exact Or.inr ⟨v - 1, by omega, Or.inl (by omega)⟩
        · exact Or.inr ⟨v - 1 - k, by omega, Or.inr (by omega)⟩
  · intro v m
    show v < 2 * k + 1
    simp only [constRuleX, mem_vars_eqJ, mem_vars_constP, List.mem_map, List.mem_range,
      exists_exists_and_eq_and, vars_pv, Finset.mem_singleton] at m
    rcases m with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h
    · omega
    · omega
    · omega
    · have := mem_vars_patX ty h; omega

theorem eqnRule_determined (k : ℕ) (lhs rhs ty : Expr) : (eqnRule k lhs rhs ty).determinedB = true := by
  apply determinedB_of_consumes (qs := givenPat (pv 0) ::
    (List.range k).map (fun i => levelJ (pv (1 + i)) (pv (1 + i))))
  · simp [eqnRule, Rule.kinds, Premise.kind, Function.comp_def]
  · intro v
    simp only [mem_patsVars, List.mem_cons, exists_eq_or_imp, mem_vars_givenPat_pv, List.mem_map,
      List.mem_range, exists_exists_and_eq_and, mem_vars_levelJ_pv, or_self, eqnRule]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
    · intro hv
      by_cases h0 : v = 0
      · exact Or.inl h0
      · exact Or.inr ⟨v - 1, by omega, by omega⟩
  · intro v m
    show v < k + 1
    simp only [eqnRule, mem_vars_eqJ, vars_pv, Finset.mem_singleton] at m
    rcases m with rfl | h | h | h
    · omega
    · have := mem_vars_patX lhs h; omega
    · have := mem_vars_patX rhs h; omega
    · have := mem_vars_patX ty h; omega

/-- A literal's rule has one formal, the context, which its premise binds. -/
theorem litRule_determined {l : _root_.Lean.Literal} {C T : Expr} {ru : Rule}
    (hru : ru = ⟨1, [.judg (eqJ (pv 0) (patX 0 0 C) (patX 0 0 C) (patX 0 0 T))],
      eqJ (pv 0) (litP l) (patX 0 0 C) (patX 0 0 T)⟩) : ru.determinedB = true := by
  subst hru
  apply determinedB_of_consumes (qs := [eqJ (pv 0) (patX 0 0 C) (patX 0 0 C) (patX 0 0 T)])
  · rfl
  · intro v
    simp only [mem_patsVars, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left,
      mem_vars_eqJ, vars_pv, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      · show v < 1
        omega
      all_goals (have := mem_vars_patX _ h; omega)
    · intro hv
      exact Or.inl (by simp at hv; omega)
  · intro v m
    show v < 1
    simp only [mem_vars_eqJ, vars_pv, Finset.mem_singleton] at m
    rcases m with h | h | h | h
    · omega
    · exact absurd h (not_mem_vars_litP v l)
    all_goals (have := mem_vars_patX _ h; omega)

theorem natLitRule_determined (n : ℕ) : (natLitRule n).determinedB = true :=
  litRule_determined rfl

theorem strLitRule_determined (s : String) : (strLitRule s).determinedB = true :=
  litRule_determined rfl

theorem mem_vars_ctorAppP {v : ℕ} {c : Name} {n : ℕ} :
    v ∈ (ctorAppP c n).vars ↔ v = 1 ∨ (2 ≤ v ∧ v < 2 + n) := by
  rw [ctorAppP, mem_vars_appsP, mem_vars_constLP, vars_pv, Finset.mem_singleton, mem_vars_pvs]

theorem projBetaRule_determined (tn ctorNm : Name) (nP nF i : ℕ) (hi : i < nF) :
    (projBetaRule tn ctorNm nP nF i).determinedB = true := by
  apply determinedB_of_consumes (qs := [eqJ (pv 0) (projP (nameP tn) i (ctorAppP ctorNm (nP + nF)))
      (projP (nameP tn) i (ctorAppP ctorNm (nP + nF))) (pv (2 + (nP + nF))),
    eqJ (pv 0) (pv (2 + (nP + i))) (pv (2 + (nP + i))) (pv (2 + (nP + nF)))])
  · rfl
  · intro v
    show _ ↔ v < nP + nF + 3
    simp only [mem_patsVars, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, mem_vars_eqJ, mem_vars_projP, mem_vars_ctorAppP, vars_pv, Finset.mem_singleton]
    omega
  · intro v m
    show v < nP + nF + 3
    simp only [projBetaRule, mem_vars_eqJ, mem_vars_projP, mem_vars_ctorAppP, vars_pv,
      Finset.mem_singleton] at m
    omega

theorem mem_vars_etaTyP {v : ℕ} {tn : Name} {nP : ℕ} :
    v ∈ (etaTyP tn nP).vars ↔ v = 2 ∨ (3 ≤ v ∧ v < 3 + nP) := by
  rw [etaTyP, mem_vars_appsP, mem_vars_constLP, vars_pv, Finset.mem_singleton, mem_vars_pvs]

theorem mem_vars_etaCtorP {v : ℕ} {tn ctorNm : Name} {nP nF : ℕ} (h : v ∈ (etaCtorP tn ctorNm nP nF).vars) :
    v = 1 ∨ v = 2 ∨ (3 ≤ v ∧ v < 3 + nP) := by
  rw [etaCtorP, mem_vars_appsP, mem_vars_constLP, vars_pv, Finset.mem_singleton] at h
  rcases h with h | ⟨p, hp, hv⟩
  · exact Or.inr (Or.inl h)
  · rcases List.mem_append.mp hp with hp | hp
    · exact Or.inr (Or.inr ((mem_vars_pvs 3 nP).mp ⟨p, hp, hv⟩))
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      rw [mem_vars_projP, vars_pv, Finset.mem_singleton] at hv
      exact Or.inl hv

theorem structEtaRule_determined (tn ctorNm : Name) (nP nF : ℕ) :
    (structEtaRule tn ctorNm nP nF).determinedB = true := by
  apply determinedB_of_consumes (qs := [eqJ (pv 0) (pv 1) (pv 1) (etaTyP tn nP),
    eqJ (pv 0) (etaCtorP tn ctorNm nP nF) (etaCtorP tn ctorNm nP nF) (etaTyP tn nP)])
  · rfl
  · intro v
    show _ ↔ v < nP + 3
    simp only [mem_patsVars, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, mem_vars_eqJ, mem_vars_etaTyP, vars_pv, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h | h | h | h | h)
      all_goals first
        | omega
        | (have := mem_vars_etaCtorP h; omega)
    · intro h
      omega
  · intro v m
    show v < nP + 3
    simp only [structEtaRule, mem_vars_eqJ, mem_vars_etaTyP, vars_pv, Finset.mem_singleton] at m
    rcases m with h | h | h | h
    · omega
    · omega
    · have := mem_vars_etaCtorP h; omega
    · omega

theorem levelZeroRule_determined (l : VLevel) : (levelZeroRule l).determinedB = true := by
  apply determinedB_of_consumes (qs := [])
  · rfl
  · intro v
    simp [patsVars, levelZeroRule]
  · intro v m
    simp only [levelZeroRule, levelZeroJ, pjd, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at m
    exact absurd m (not_mem_vars_levelPat v l)

theorem neverPropRule_determined (l : VLevel) : (neverPropRule l).determinedB = true := by
  apply determinedB_of_consumes (qs := [])
  · rfl
  · intro v
    simp [patsVars, neverPropRule]
  · intro v m
    simp only [neverPropRule, neverPropJ, pjd, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at m
    exact absurd m (not_mem_vars_levelPat v l)

/-! ## Projection rules are determined -/

section ProjDet

variable {tn : Name} {nL nP nI : ℕ} {ctorTy : Expr} {i : ℕ} {guarded : Bool}

theorem mem_vars_projTyP {v : ℕ} :
    v ∈ (projTyP tn nL nP nI).vars ↔ 1 ≤ v ∧ v < projBase nL nP nI := by
  simp only [projTyP, mem_vars_appsP, mem_vars_constP, projLevelsP, projArgsP, mem_vars_pvs, projBase]
  constructor <;> intro h <;> omega

theorem mem_vars_stepJ {b t v : ℕ} :
    v ∈ (stepJ nL nP b ctorTy guarded t).vars ↔
      v = 0 ∨ v ∈ (stepRP nL b ctorTy t).vars ∨ v = stepD b t ∨ v = stepB b t ∨ v = stepL b t := by
  unfold stepJ
  split <;> simp [fstepJ, mem_vars_eqJ, pjd, piP, sortP, mem_vars_pex, mem_vars_pbnd, vars_psym,
    vars_pv, or_assoc]

theorem stepRP_vars_lt {b t v : ℕ} (hb : 1 + nL ≤ b) (h : v ∈ (stepRP nL b ctorTy t).vars) :
    v < b + 3 + 4 * t := by
  cases t with
  | zero =>
      simp only [stepRP] at h
      have := mem_vars_patX ctorTy h
      omega
  | succ t =>
      simp only [stepRP, vars_pv, Finset.mem_singleton, stepR] at h
      omega

theorem stepArgP_vars_lt {t v : ℕ} (h : v ∈ (stepArgP tn nL nP (projBase nL nP nI) t).vars) :
    v < projBase nL nP nI + 3 := by
  unfold stepArgP at h
  split at h
  · simp only [vars_pv, Finset.mem_singleton] at h
    simp only [projBase]
    omega
  · simp only [mem_vars_projP, vars_pv, Finset.mem_singleton] at h
    omega

/-- A step binds its domain, body and level, then its `is (open …)` reads the body and an argument
bound before the steps, and binds the type after the step. -/
theorem detKinds_stepPrems {D : Finset ℕ} (t : ℕ) (hD : Finset.range (projBase nL nP nI + 3) ⊆ D) :
    detKinds ((stepPrems tn nL nP (projBase nL nP nI) ctorTy guarded t).map Premise.kind) D =
      some (D ∪ (stepJ nL nP (projBase nL nP nI) ctorTy guarded t).vars ∪
        {stepR (projBase nL nP nI) t}) := by
  have hin : patsVars [pv (stepB (projBase nL nP nI) t), stepArgP tn nL nP (projBase nL nP nI) t] ⊆
      D ∪ (stepJ nL nP (projBase nL nP nI) ctorTy guarded t).vars := by
    intro v m
    simp only [mem_patsVars, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, vars_pv, Finset.mem_singleton] at m
    rcases m with rfl | m
    · exact Finset.mem_union_right _ (mem_vars_stepJ.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Finset.mem_union_left _ (hD (Finset.mem_range.mpr (stepArgP_vars_lt m)))
  simp only [stepPrems, List.map_cons, List.map_nil, Premise.kind, detKinds, hin, ↓reduceIte, vars_pv]

theorem detKinds_steps {D : Finset ℕ} (hD : Finset.range (projBase nL nP nI + 3) ⊆ D) : ∀ n : ℕ,
    ∃ D', detKinds (((List.range n).flatMap
        (stepPrems tn nL nP (projBase nL nP nI) ctorTy guarded)).map Premise.kind) D = some D' ∧
      D ⊆ D' ∧ Finset.range (stepD (projBase nL nP nI) n) ⊆ D'
  | 0 => ⟨D, by simp [detKinds], Finset.Subset.refl _, by simpa [stepD] using hD⟩
  | n + 1 => by
      obtain ⟨D', hD', sub, rng⟩ := detKinds_steps hD n
      refine ⟨D' ∪ (stepJ nL nP (projBase nL nP nI) ctorTy guarded n).vars ∪
          {stepR (projBase nL nP nI) n}, ?_,
        fun v m => Finset.mem_union_left _ (Finset.mem_union_left _ (sub m)), ?_⟩
      · rw [List.range_succ, List.flatMap_append, List.map_append, detKinds_append, hD', Option.bind_some,
          show [n].flatMap (stepPrems tn nL nP (projBase nL nP nI) ctorTy guarded) =
            stepPrems tn nL nP (projBase nL nP nI) ctorTy guarded n by simp]
        exact detKinds_stepPrems n (hD.trans sub)
      · intro v m
        rw [Finset.mem_range] at m
        by_cases h : v < stepD (projBase nL nP nI) n
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (rng (Finset.mem_range.mpr h)))
        · have hJ : ∀ w, w = stepD (projBase nL nP nI) n ∨ w = stepB (projBase nL nP nI) n ∨
              w = stepL (projBase nL nP nI) n →
              w ∈ (stepJ nL nP (projBase nL nP nI) ctorTy guarded n).vars :=
            fun w hw => mem_vars_stepJ.mpr (Or.inr (Or.inr hw))
          simp only [stepD, stepB, stepL, stepR] at h m hJ ⊢
          rcases (by omega : v = projBase nL nP nI + 3 + 4 * n ∨ v = projBase nL nP nI + 4 + 4 * n ∨
              v = projBase nL nP nI + 5 + 4 * n ∨ v = projBase nL nP nI + 6 + 4 * n) with hv | hv | hv | hv
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hJ v (Or.inl hv)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hJ v (Or.inr (Or.inl hv))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hJ v (Or.inr (Or.inr hv))))
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hv)

theorem detKinds_projHead :
    ∃ D, detKinds ((projHeadPrems tn nL nP nI).map Premise.kind) ∅ = some D ∧
      Finset.range (projBase nL nP nI + 3) ⊆ D := by
  obtain ⟨D, hD, -, hq⟩ := detKinds_judgs (projHeadPrems tn nL nP nI) ∅ (by simp [projHeadPrems])
  refine ⟨D, hD, fun v m => ?_⟩
  rw [Finset.mem_range] at m
  have h1 := hq _ (by simp [projHeadPrems] :
    Premise.judg (eqJ (pv 0) (projTyP tn nL nP nI) (projTyP tn nL nP nI)
      (sortP (pv (projBase nL nP nI)))) ∈ projHeadPrems tn nL nP nI)
  have h2 := hq _ (by simp [projHeadPrems] :
    Premise.judg (eqJ (pv 0) (pv (projBase nL nP nI + 1)) (pv (projBase nL nP nI + 2))
      (projTyP tn nL nP nI)) ∈ projHeadPrems tn nL nP nI)
  rcases (by omega : v = 0 ∨ (1 ≤ v ∧ v < projBase nL nP nI) ∨ v = projBase nL nP nI ∨
      v = projBase nL nP nI + 1 ∨ v = projBase nL nP nI + 2) with hv | hv | hv | hv | hv
  · exact h1 (mem_vars_eqJ.mpr (Or.inl (by simp [vars_pv, hv])))
  · exact h1 (mem_vars_eqJ.mpr (Or.inr (Or.inl (mem_vars_projTyP.mpr hv))))
  · exact h1 (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inr
      (by simp [sortP, mem_vars_pex, vars_psym, vars_pv, hv])))))
  · exact h2 (mem_vars_eqJ.mpr (Or.inr (Or.inl (by simp [vars_pv, hv]))))
  · exact h2 (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inl (by simp [vars_pv, hv])))))

theorem detKinds_projFinal (D : Finset ℕ) :
    ∃ D', detKinds ((projFinalPrems nL nP nI ctorTy i guarded).map Premise.kind) D = some D' ∧
      D ⊆ D' ∧ ∀ v, projFin (projBase nL nP nI) (nP + i) ≤ v →
        v < projFin (projBase nL nP nI) (nP + i) + 4 → v ∈ D' := by
  obtain ⟨D', hD', sub, hq⟩ := detKinds_judgs (projFinalPrems nL nP nI ctorTy i guarded) D
    (by cases guarded <;> simp [projFinalPrems])
  refine ⟨D', hD', sub, fun v h1 h2 => ?_⟩
  have m1 := hq _ (by cases guarded <;> simp [projFinalPrems] :
    Premise.judg (eqJ (pv 0) (stepRP nL (projBase nL nP nI) ctorTy (nP + i))
      (piP (pv (projFin (projBase nL nP nI) (nP + i))) (pv (projFin (projBase nL nP nI) (nP + i) + 1)))
      (sortP (pv (projFin (projBase nL nP nI) (nP + i) + 2)))) ∈
      projFinalPrems nL nP nI ctorTy i guarded)
  have m2 := hq _ (by cases guarded <;> simp [projFinalPrems] :
    Premise.judg (eqJ (pv 0) (pv (projFin (projBase nL nP nI) (nP + i)))
      (pv (projFin (projBase nL nP nI) (nP + i)))
      (sortP (pv (projFin (projBase nL nP nI) (nP + i) + 3)))) ∈
      projFinalPrems nL nP nI ctorTy i guarded)
  rcases (by omega : v = projFin (projBase nL nP nI) (nP + i) ∨
      v = projFin (projBase nL nP nI) (nP + i) + 1 ∨ v = projFin (projBase nL nP nI) (nP + i) + 2 ∨
      v = projFin (projBase nL nP nI) (nP + i) + 3) with hv | hv | hv | hv
  · exact m1 (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inl
      (by simp [piP, mem_vars_pex, mem_vars_pbnd, vars_psym, vars_pv, hv])))))
  · exact m1 (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inl
      (by simp [piP, mem_vars_pex, mem_vars_pbnd, vars_psym, vars_pv, hv])))))
  · exact m1 (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inr
      (by simp [sortP, mem_vars_pex, vars_psym, vars_pv, hv])))))
  · exact m2 (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inr
      (by simp [sortP, mem_vars_pex, vars_psym, vars_pv, hv])))))

/-- Every premise of a projection rule is a judgment on its formals or a step's `is (open …)`. -/
theorem projRule_prem_cases {p : Premise} (hp : p ∈ (projRule tn nL nP nI ctorTy i guarded).prems) :
    (∃ q, p = .judg q ∧ ∀ v ∈ q.vars, v < projFin (projBase nL nP nI) (nP + i) + 4) ∨
      ∃ t < nP + i, p = .isOpen (pv (stepR (projBase nL nP nI) t)) (pv (stepB (projBase nL nP nI) t))
        (stepArgP tn nL nP (projBase nL nP nI) t) := by
  have hb : 1 + nL ≤ projBase nL nP nI := by simp only [projBase]; omega
  simp only [projRule, List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · left
    simp only [projHeadPrems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨j, hj, rfl⟩
    · refine ⟨_, rfl, fun v m => ?_⟩
      simp only [mem_vars_eqJ, mem_vars_projTyP, sortP, mem_vars_pex, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left, vars_pv,
        Finset.mem_singleton] at m
      simp only [projFin]
      omega
    · refine ⟨_, rfl, fun v m => ?_⟩
      simp only [mem_vars_eqJ, mem_vars_projTyP, vars_pv, Finset.mem_singleton] at m
      simp only [projFin]
      omega
    · refine ⟨_, rfl, fun v m => ?_⟩
      rw [mem_vars_levelJ_pv] at m
      simp only [projFin]
      omega
  · obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
    rw [List.mem_range] at ht
    simp only [stepPrems, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · left
      refine ⟨_, rfl, fun v m => ?_⟩
      rcases mem_vars_stepJ.mp m with h | h | h | h | h
      · omega
      · have := stepRP_vars_lt hb h
        simp only [projFin]
        omega
      all_goals simp only [stepD, stepB, stepL, projFin] at h ⊢; omega
    · exact Or.inr ⟨t, ht, rfl⟩
  · left
    have hF : ∀ v, v ∈ (stepRP nL (projBase nL nP nI) ctorTy (nP + i)).vars ∨
        v = projFin (projBase nL nP nI) (nP + i) ∨ v = projFin (projBase nL nP nI) (nP + i) + 1 ∨
        v = projFin (projBase nL nP nI) (nP + i) + 2 ∨ v = projFin (projBase nL nP nI) (nP + i) + 3 ∨
        v = 0 ∨ v = projBase nL nP nI → v < projFin (projBase nL nP nI) (nP + i) + 4 := by
      intro v h
      rcases h with h | h
      · have := stepRP_vars_lt hb h
        simp only [projFin]
        omega
      · simp only [projFin] at h ⊢
        omega
    cases guarded <;>
      simp only [projFinalPrems, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hp <;>
      rcases hp with rfl | rfl | rfl <;>
      refine ⟨_, rfl, fun v m => hF v ?_⟩ <;>
      simp only [mem_vars_eqJ, neverPropJ, levelZeroJ, pjd, piP, sortP, mem_vars_pex, mem_vars_pbnd,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, vars_psym, Finset.notMem_empty,
        false_or, exists_eq_left, vars_pv, Finset.mem_singleton] at m <;>
      tauto

/-- **A projection rule is determined**: its premises bind the context, the levels, the parameters
and indices, the structure's sort and the two structures first; each step binds its domain, body
and level, and its `is (open …)` reads the body and a parameter or the projection of an earlier
field, all bound before it; the last premises bind the field's type and sort. -/
theorem projRule_determined (tn : Name) (nL nP nI : ℕ) (ctorTy : Expr) (i : ℕ) (guarded : Bool) :
    (projRule tn nL nP nI ctorTy i guarded).determinedB = true := by
  obtain ⟨Dh, hDh, rh⟩ := detKinds_projHead (tn := tn) (nL := nL) (nP := nP) (nI := nI)
  obtain ⟨Ds, hDs, -, rs⟩ :=
    detKinds_steps (tn := tn) (ctorTy := ctorTy) (guarded := guarded) rh (nP + i)
  obtain ⟨Df, hDf, subf, rf⟩ := detKinds_projFinal (nL := nL) (nP := nP) (nI := nI) (ctorTy := ctorTy)
    (i := i) (guarded := guarded) Ds
  have walk : detKinds (projRule tn nL nP nI ctorTy i guarded).kinds ∅ = some Df := by
    show detKinds ((projHeadPrems tn nL nP nI ++
      (List.range (nP + i)).flatMap (stepPrems tn nL nP (projBase nL nP nI) ctorTy guarded) ++
      projFinalPrems nL nP nI ctorTy i guarded).map Premise.kind) ∅ = some Df
    rw [List.map_append, List.map_append, detKinds_append, detKinds_append, hDh, Option.bind_some, hDs,
      Option.bind_some, hDf]
  unfold Rule.determinedB
  rw [walk]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun v m => ?_, fun v m => ?_⟩, ?_⟩, fun v m => ?_⟩
  · obtain ⟨kd, mk, mv⟩ := mem_kindsVars.mp m
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
    rw [Finset.mem_range]
    show v < projFin (projBase nL nP nI) (nP + i) + 4
    rcases projRule_prem_cases mp with ⟨q, rfl, hq⟩ | ⟨t, ht, rfl⟩
    · exact hq v mv
    · simp only [Premise.kind, Kind.vars, mem_patsVars, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, Finset.mem_union, vars_pv, Finset.mem_singleton] at mv
      rcases mv with h | h | h
      · simp only [stepR, projFin] at h ⊢; omega
      · simp only [stepB, projFin] at h ⊢; omega
      · have := stepArgP_vars_lt h
        simp only [projFin]
        omega
  · rw [Finset.mem_range]
    show v < projFin (projBase nL nP nI) (nP + i) + 4
    simp only [projRule, mem_vars_eqJ, mem_vars_projP, vars_pv, Finset.mem_singleton] at m
    simp only [projFin] at m ⊢
    omega
  · rw [List.all_eq_true]
    intro kd mk
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
    rcases projRule_prem_cases mp with ⟨q, rfl, -⟩ | ⟨t, -, rfl⟩ <;> rfl
  · rw [Finset.mem_range] at m
    change v < projFin (projBase nL nP nI) (nP + i) + 4 at m
    by_cases h : v < projFin (projBase nL nP nI) (nP + i)
    · exact subf (rs (Finset.mem_range.mpr h))
    · exact rf v (by omega) m

end ProjDet

/-! ## The table -/

/-- **Every rule of the table is determined.** -/
theorem extTable_determined (ext : Bool) (pg : ProjGuardPolicy) (E : Spec.Env) (eqs : Equation → Prop)
    [DecidablePred eqs] (U : ℕ) (safety : DefinitionSafety) :
    EnvDetermined (extTable ext pg E eqs U safety) := by
  intro r ru h
  cases r with
  | core s =>
      have hm : (s, ru) ∈ coreRulesX true := by
        have := lookup_mem h
        cases ext
        · simp only [coreRulesX, Bool.false_eq_true, ↓reduceIte, List.append_nil] at this
          simp only [coreRulesX, ↓reduceIte, List.mem_append] at this ⊢
          exact Or.inl this
        · exact this
      exact (List.all_eq_true.mp Controls.coreRulesX_determined) _ hm
  | const c =>
      obtain ⟨_, _, _, _, rfl⟩ := constRuleOf_eq_some h
      exact constRuleX_determined _ _ _
  | delta c =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := deltaRuleOf_eq_some h
      exact eqnRule_determined _ _ _ _
  | extra df =>
      simp only [extTable] at h
      split at h
      next => cases h; exact eqnRule_determined _ _ _ _
      next => cases h
  | natLit n =>
      simp only [extTable] at h
      split at h
      next => cases h; exact natLitRule_determined n
      next => cases h
  | strLit s =>
      simp only [extTable] at h
      split at h
      next => cases h; exact strLitRule_determined s
      next => cases h
  | proj tn i guarded =>
      simp only [extTable] at h
      split at h
      next =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := projRuleOf_eq_some h
        exact projRule_determined _ _ _ _ _ _ _
      next => cases h
  | projBeta tn i =>
      simp only [extTable] at h
      split at h
      next =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, rfl⟩ := projBetaRuleOf_eq_some h
        exact projBetaRule_determined _ _ _ _ _ hi
      next => cases h
  | structEta tn =>
      simp only [extTable] at h
      split at h
      next =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := structEtaRuleOf_eq_some h
        exact structEtaRule_determined _ _ _ _
      next => cases h
  | level l l' =>
      simp only [extTable] at h
      split at h
      next => cases h; exact levelRule_determined l l'
      next => cases h
  | levelZero l =>
      simp only [extTable] at h
      split at h
      next => cases h; exact levelZeroRule_determined l
      next => cases h
  | neverProp l =>
      simp only [extTable] at h
      split at h
      next => cases h; exact neverPropRule_determined l
      next => cases h

/-- **The kernel checks Lean's logic with its extensions**: the tier-0 kernel, matching each node's
rule against its children, accepts a proof of the encoding of `Γ ⊢ e ≡ e' : A` from cited terms
exactly when the specification derives the judgment. -/
theorem accepts_iff_typedDefEq {ext : Bool} {pg : ProjGuardPolicy} {E : Spec.Env}
    {eqs : Equation → Prop} [DecidablePred eqs] {U : ℕ}
    {safety : DefinitionSafety} (closed : Spec.EnvClosed E eqs) (fr : Frame) {ns : List ℕ}
    {Γ : List LocalDecl} (nodup : ns.Nodup) (len : ns.length = Γ.length) (e e' A : Expr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ChildBound.checkCB (matcherOf (extTable ext pg E eqs U safety) fr
        (extTable_determined ext pg E eqs U safety)) gs proof root (encEqX ns Γ e e' A) = true) ↔
      TypedDefEq ext pg E eqs U safety Γ e e' A := by
  rw [← derivable_iff_typedDefEq closed fr nodup len]
  constructor
  · rintro ⟨gs, g, h⟩
    exact ⟨gs, g, (accepts_iff_derivable _ fr _ gs _).mp h⟩
  · rintro ⟨gs, g, h⟩
    exact ⟨gs, g, (accepts_iff_derivable _ fr _ gs _).mpr h⟩

end Kernel

end Mettapedia.Logic.TierZero.Adequacy.LeanExt
