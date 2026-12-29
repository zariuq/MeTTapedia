module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresExtComplete

/-!
# Lean's logic with its extensions as a tier-0 presentation: the kernel checks it

Every rule of the table `extTable ext pg E eqs U safety` is determined (`extTable_determined`):
walking its premises in order, the kernel's matching finds all its formals. For a projection rule
(`projRule_determined`), the premises typing the structure bind the context, the levels, the
parameters and indices and the two structures; each step of the walk along the constructor's
telescope (`detKinds_walk`) reads, with its `is (open …)`, the body the step before bound (the
constructor's own at the first step) and a parameter or the projection of an earlier field, and
binds the next product's domain and body; the last premises bind the field's sort. A projection
reduction (`projBetaRule_determined`) binds the levels and the arguments by the projection's
typing, then walks the same way. So the logical framework's matching is a matcher for the
presentation (`matcherOf`), and the tier-0 kernel accepts a proof of the encoding of
`Γ ⊢ e ≡ e' : A` from cited terms exactly when the specification derives the judgment
(`accepts_iff_typedDefEq`).

Negative examples (`LeanPresExt`, `Controls`): a `let` rule that asks its name fresh before the
premise binding the name, and a walk whose step opens a body before the step that binds it, are
not determined.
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

theorem mem_vars_formalsP {v off n : ℕ} :
    (∃ p ∈ formalsP off n, v ∈ p.vars) ↔ off ≤ v ∧ v < off + n :=
  mem_vars_pvs off n

theorem mem_vars_piP {v : ℕ} {d b : Pat} : v ∈ (piP d b).vars ↔ v ∈ d.vars ∨ v ∈ b.vars := by
  simp [piP, mem_vars_pex, mem_vars_pbnd, vars_psym]

theorem mem_vars_sortP {v : ℕ} {l : Pat} : v ∈ (sortP l).vars ↔ v ∈ l.vars := by
  simp [sortP, mem_vars_pex, vars_psym]

theorem not_mem_vars_zeroP (v : ℕ) : v ∉ zeroP.vars := by
  simp [zeroP, mem_vars_pex, vars_psym]

/-- **A rule is determined** when walking its premises binds every formal, its premises and its
conclusion mention only formals, and no list premise has a variable among the formals. -/
theorem determinedB_of_walk {ru : Rule} {D : Finset ℕ} (hwalk : detKinds ru.kinds ∅ = some D)
    (hvars : ∀ p ∈ ru.prems, ∀ v ∈ p.kind.vars, v < ru.nformals)
    (hlocal : ∀ p ∈ ru.prems, p.kind.localPast ru.nformals = true)
    (hconcl : ∀ v ∈ ru.concl.vars, v < ru.nformals)
    (hbound : ∀ v, v < ru.nformals → v ∈ D) : ru.determinedB = true := by
  unfold Rule.determinedB
  rw [hwalk]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun v m => ?_, fun v m => Finset.mem_range.mpr (hconcl v m)⟩, ?_⟩,
    fun v m => hbound v (Finset.mem_range.mp m)⟩
  · obtain ⟨kd, mk, mv⟩ := mem_kindsVars.mp m
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
    exact Finset.mem_range.mpr (hvars p mp v mv)
  · rw [List.all_eq_true]
    intro kd mk
    obtain ⟨p, mp, rfl⟩ := List.mem_map.mp mk
    exact hlocal p mp

/-! ## Walks are determined -/

section WalkDet

variable {nL : ℕ} {ΔC : List Expr} {BC : Expr} {w : ℕ} {arg : ℕ → Pat}

theorem mem_vars_walkDomP {t v : ℕ} (h : v ∈ (walkDomP nL ΔC w t).vars) :
    (1 ≤ v ∧ v < 1 + nL) ∨ (0 < t ∧ v = w + 2 * (t - 1)) := by
  cases t with
  | zero => exact Or.inl (mem_vars_patX _ h)
  | succ t =>
      simp only [walkDomP, vars_pv, Finset.mem_singleton] at h
      exact Or.inr ⟨Nat.succ_pos t, by omega⟩

theorem mem_vars_walkBodyP {t v : ℕ} (h : v ∈ (walkBodyP nL ΔC BC w t).vars) :
    (1 ≤ v ∧ v < 1 + nL) ∨ (0 < t ∧ v = w + 2 * (t - 1) + 1) := by
  cases t with
  | zero => exact Or.inl (mem_vars_patX _ h)
  | succ t =>
      simp only [walkBodyP, vars_pv, Finset.mem_singleton] at h
      exact Or.inr ⟨Nat.succ_pos t, by omega⟩

theorem mem_vars_walkPrem {t v : ℕ} (h : v ∈ (walkPrem nL ΔC BC w arg t).kind.vars) :
    (1 ≤ v ∧ v < 1 + nL) ∨ v = w + 2 * t ∨ v = w + 2 * t + 1 ∨
      (0 < t ∧ v = w + 2 * (t - 1) + 1) ∨ v ∈ (arg t).vars := by
  simp only [walkPrem, Premise.kind, Kind.vars, Finset.mem_union, mem_vars_piP, mem_patsVars,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h
  rcases h with (h | h) | h | h
  · simp only [walkDomP, vars_pv, Finset.mem_singleton] at h
    exact Or.inr (Or.inl h)
  · simp only [walkBodyP, vars_pv, Finset.mem_singleton] at h
    exact Or.inr (Or.inr (Or.inl h))
  · rcases mem_vars_walkBodyP h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- **A walk is determined**: each step reads the body the step before bound, or the constructor's
own at step `0`, and its argument, bound before the walk, and binds the next product's domain and
body. -/
theorem detKinds_walk {D : Finset ℕ} (hw : 1 + nL ≤ w) (hD : Finset.range w ⊆ D) :
    ∀ m : ℕ, (∀ t, t < m → ∀ v ∈ (arg t).vars, v ∈ D) →
      ∃ D', detKinds (((List.range m).map (walkPrem nL ΔC BC w arg)).map Premise.kind) D =
        some D' ∧ D ⊆ D' ∧ Finset.range (w + 2 * m) ⊆ D'
  | 0, _ => ⟨D, by simp [detKinds], Finset.Subset.refl _, by simpa using hD⟩
  | m + 1, harg => by
      obtain ⟨D', hD', sub, rng⟩ := detKinds_walk hw hD m fun t ht => harg t (by omega)
      have hin : patsVars [walkBodyP nL ΔC BC w m, arg m] ⊆ D' := by
        intro v hv
        simp only [mem_patsVars, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left] at hv
        rcases hv with hv | hv
        · rcases mem_vars_walkBodyP hv with h | ⟨h0, h⟩
          · exact rng (Finset.mem_range.mpr (by omega))
          · exact rng (Finset.mem_range.mpr (by omega))
        · exact sub (harg m (by omega) v hv)
      refine ⟨D' ∪ (piP (walkDomP nL ΔC w (m + 1)) (walkBodyP nL ΔC BC w (m + 1))).vars, ?_,
        fun v hv => Finset.mem_union_left _ (sub hv), fun v hv => ?_⟩
      · rw [List.range_succ, List.map_append, List.map_append, detKinds_append, hD',
          Option.bind_some]
        simp only [List.map_cons, List.map_nil, walkPrem, Premise.kind, detKinds, hin, ↓reduceIte]
      · rw [Finset.mem_range] at hv
        by_cases h : v < w + 2 * m
        · exact Finset.mem_union_left _ (rng (Finset.mem_range.mpr h))
        · refine Finset.mem_union_right _ (mem_vars_piP.mpr ?_)
          simp only [walkDomP, walkBodyP, vars_pv, Finset.mem_singleton]
          omega

end WalkDet

theorem mem_vars_ctorAppP {v : ℕ} {c : Name} {nL n : ℕ} :
    v ∈ (ctorAppP c nL n).vars ↔ (1 ≤ v ∧ v < 1 + nL) ∨ (1 + nL ≤ v ∧ v < 1 + nL + n) := by
  rw [ctorAppP, mem_vars_appsP, mem_vars_constP, mem_vars_formalsP, mem_vars_formalsP]

theorem mem_vars_projAppP {v : ℕ} {tn c : Name} {nL n i : ℕ} :
    v ∈ (projAppP tn c nL n i).vars ↔ (1 ≤ v ∧ v < 1 + nL) ∨ (1 + nL ≤ v ∧ v < 1 + nL + n) := by
  rw [projAppP, mem_vars_projP, mem_vars_ctorAppP]

/-- **A projection reduction is determined**: the projection's typing binds the context, the
levels, the arguments and the field's type; the walk binds its products' domains and bodies. -/
theorem projBetaRule_determined (tn ctorNm : Name) (nL nP nF : ℕ) (ΔC : List Expr) (BC : Expr)
    (i : ℕ) (hi : i < nF) : (projBetaRule tn ctorNm nL nP nF ΔC BC i).determinedB = true := by
  have hw : 1 + nL ≤ 2 + nL + (nP + nF) := by omega
  obtain ⟨D1, hD1, -, hq1⟩ := detKinds_judgs [.judg (eqJ (pv 0)
      (projAppP tn ctorNm nL (nP + nF) i) (projAppP tn ctorNm nL (nP + nF) i)
      (pv (1 + nL + (nP + nF))))] ∅ (by simp)
  have r1 : Finset.range (2 + nL + (nP + nF)) ⊆ D1 := by
    intro v hv
    rw [Finset.mem_range] at hv
    apply hq1 _ List.mem_cons_self
    rw [mem_vars_eqJ, mem_vars_projAppP]
    rcases (by omega : v = 0 ∨ (1 ≤ v ∧ v < 1 + nL) ∨ (1 + nL ≤ v ∧ v < 1 + nL + (nP + nF)) ∨
        v = 1 + nL + (nP + nF)) with h | h | h | h
    · exact Or.inl (by simp [vars_pv, h])
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr (by simp [vars_pv, h])))
  obtain ⟨Dw, hDw, subw, rw⟩ := detKinds_walk (nL := nL) (ΔC := ΔC) (BC := BC)
    (arg := fun t => pv (1 + nL + t)) hw r1 (nP + nF - 1) (fun t ht v hv => by
      simp only [vars_pv, Finset.mem_singleton] at hv
      exact r1 (Finset.mem_range.mpr (by omega)))
  obtain ⟨Da, hDa, suba, -⟩ := detKinds_judgs ((List.range (nP + nF)).map fun t =>
      .judg (eqJ (pv 0) (pv (1 + nL + t)) (pv (1 + nL + t))
        (walkDomP nL ΔC (2 + nL + (nP + nF)) t))) Dw (by simp)
  obtain ⟨Df, hDf, subf, -⟩ := detKinds_judgs [.judg (eqJ (pv 0) (pv (1 + nL + (nP + i)))
      (pv (1 + nL + (nP + i))) (pv (1 + nL + (nP + nF))))] Da (by simp)
  have walk : detKinds (projBetaRule tn ctorNm nL nP nF ΔC BC i).kinds ∅ = some Df := by
    simp only [Rule.kinds, projBetaRule]
    rw [List.map_append, List.map_append, List.map_append, detKinds_append, detKinds_append,
      detKinds_append, hD1, Option.bind_some, hDw, Option.bind_some, hDa, Option.bind_some, hDf]
  refine determinedB_of_walk walk (fun p mp v mv => ?_) (fun p mp => ?_) (fun v mv => ?_)
    (fun v hv => subf (suba (rw (Finset.mem_range.mpr hv))))
  · show v < 2 + nL + (nP + nF) + 2 * (nP + nF - 1)
    simp only [projBetaRule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at mp
    rcases mp with ((rfl | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | rfl
    · simp only [Premise.kind, Kind.vars, mem_vars_eqJ, mem_vars_projAppP, vars_pv,
        Finset.mem_singleton] at mv
      omega
    · rcases mem_vars_walkPrem mv with h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · simp only [vars_pv, Finset.mem_singleton] at h
        omega
    · simp only [Premise.kind, Kind.vars, mem_vars_eqJ, vars_pv, Finset.mem_singleton] at mv
      rcases mv with h | h | h | h
      · omega
      · omega
      · omega
      · rcases mem_vars_walkDomP h with h | ⟨h0, h⟩ <;> omega
    · simp only [Premise.kind, Kind.vars, mem_vars_eqJ, vars_pv, Finset.mem_singleton] at mv
      omega
  · simp only [projBetaRule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at mp
    rcases mp with ((rfl | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | rfl <;> rfl
  · show v < 2 + nL + (nP + nF) + 2 * (nP + nF - 1)
    simp only [projBetaRule, mem_vars_eqJ, mem_vars_projAppP, vars_pv, Finset.mem_singleton] at mv
    omega

theorem mem_vars_etaTyP {v : ℕ} {tn : Name} {nL nP : ℕ} :
    v ∈ (etaTyP tn nL nP).vars ↔ (2 ≤ v ∧ v < 2 + nL) ∨ (2 + nL ≤ v ∧ v < 2 + nL + nP) := by
  rw [etaTyP, mem_vars_appsP, mem_vars_constP, mem_vars_formalsP, mem_vars_formalsP]

theorem mem_vars_etaCtorP {v : ℕ} {tn ctorNm : Name} {nL nP nF : ℕ}
    (h : v ∈ (etaCtorP tn ctorNm nL nP nF).vars) :
    v = 1 ∨ (2 ≤ v ∧ v < 2 + nL) ∨ (2 + nL ≤ v ∧ v < 2 + nL + nP) := by
  rw [etaCtorP, mem_vars_appsP, mem_vars_constP, mem_vars_formalsP] at h
  rcases h with h | ⟨p, hp, hv⟩
  · exact Or.inr (Or.inl h)
  · rcases List.mem_append.mp hp with hp | hp
    · exact Or.inr (Or.inr (mem_vars_formalsP.mp ⟨p, hp, hv⟩))
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      rw [mem_vars_projP, vars_pv, Finset.mem_singleton] at hv
      exact Or.inl hv

theorem structEtaRule_determined (tn ctorNm : Name) (nL nP nF : ℕ) :
    (structEtaRule tn ctorNm nL nP nF).determinedB = true := by
  apply determinedB_of_consumes (qs := [eqJ (pv 0) (pv 1) (pv 1) (etaTyP tn nL nP),
    eqJ (pv 0) (etaCtorP tn ctorNm nL nP nF) (etaCtorP tn ctorNm nL nP nF) (etaTyP tn nL nP)])
  · rfl
  · intro v
    show _ ↔ v < 2 + nL + nP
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
    show v < 2 + nL + nP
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

variable {tn : Name} {nL nP nI : ℕ} {lT : VLevel} {ΔC : List Expr} {BC : Expr} {i : ℕ}
  {guarded : Bool}

theorem mem_vars_projTyP {v : ℕ} :
    v ∈ (projTyP tn nL nP nI).vars ↔ 1 ≤ v ∧ v < projBase nL nP nI := by
  rw [projTyP, mem_vars_appsP, mem_vars_constP, mem_vars_formalsP, mem_vars_formalsP]
  simp only [projBase]
  omega

theorem stepArgP_vars_lt {t v : ℕ} (h : v ∈ (stepArgP tn nL nP (projBase nL nP nI) t).vars) :
    v < projBase nL nP nI + 2 := by
  unfold stepArgP at h
  split at h
  · simp only [vars_pv, Finset.mem_singleton] at h
    simp only [projBase]
    omega
  · simp only [mem_vars_projP, vars_pv, Finset.mem_singleton] at h
    omega

theorem detKinds_projHead :
    ∃ D, detKinds ((projHeadPrems tn nL nP nI lT).map Premise.kind) ∅ = some D ∧
      Finset.range (projBase nL nP nI + 2) ⊆ D := by
  obtain ⟨D, hD, -, hq⟩ := detKinds_judgs (projHeadPrems tn nL nP nI lT) ∅
    (by simp [projHeadPrems])
  refine ⟨D, hD, fun v m => ?_⟩
  rw [Finset.mem_range] at m
  have h1 := hq _ (List.mem_append_left _ List.mem_cons_self :
    Premise.judg (eqJ (pv 0) (projTyP tn nL nP nI) (projTyP tn nL nP nI)
      (sortP (patL 1 nL lT))) ∈ projHeadPrems tn nL nP nI lT)
  have h2 := hq _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self) :
    Premise.judg (eqJ (pv 0) (pv (projBase nL nP nI)) (pv (projBase nL nP nI + 1))
      (projTyP tn nL nP nI)) ∈ projHeadPrems tn nL nP nI lT)
  rcases (by omega : v = 0 ∨ (1 ≤ v ∧ v < projBase nL nP nI) ∨ v = projBase nL nP nI ∨
      v = projBase nL nP nI + 1) with hv | hv | hv | hv
  · exact h1 (mem_vars_eqJ.mpr (Or.inl (by simp [vars_pv, hv])))
  · exact h1 (mem_vars_eqJ.mpr (Or.inr (Or.inl (mem_vars_projTyP.mpr hv))))
  · exact h2 (mem_vars_eqJ.mpr (Or.inr (Or.inl (by simp [vars_pv, hv]))))
  · exact h2 (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inl (by simp [vars_pv, hv])))))

/-- **A projection rule is determined**: its premises bind the context, the levels, the parameters
and indices and the two structures first; each step of the walk reads the body the step before
bound and a parameter or the projection of an earlier field, and binds the next product's domain
and body; the last premises bind the field's sort and, for a type former declared at a definition,
the sort of its declared type. -/
theorem projRule_determined (tn : Name) (nL nP nI : ℕ) (lT : VLevel) (ΔC : List Expr) (BC : Expr)
    (i : ℕ) (guarded : Bool) (unfolding : Option (Expr × Expr)) :
    (projRule tn nL nP nI lT ΔC BC i guarded unfolding).determinedB = true := by
  have hb : projBase nL nP nI = 1 + nL + nP + nI := rfl
  have hfl : projFieldLvl (projBase nL nP nI) (nP + i) = projBase nL nP nI + 2 + 2 * (nP + i) :=
    rfl
  obtain ⟨Dh, hDh, rh⟩ := detKinds_projHead (tn := tn) (nL := nL) (nP := nP) (nI := nI) (lT := lT)
  obtain ⟨Dw, hDw, subw, rw⟩ := detKinds_walk (nL := nL) (ΔC := ΔC) (BC := BC)
    (arg := stepArgP tn nL nP (projBase nL nP nI)) (by omega) rh (nP + i)
    (fun t _ v hv => rh (Finset.mem_range.mpr (stepArgP_vars_lt hv)))
  obtain ⟨Dg, hDg, subg, -⟩ := detKinds_judgs (projGuardPrems nL nP nI ΔC BC i guarded) Dw
    (fun p hp => by
      simp only [projGuardPrems, List.mem_map] at hp
      obtain ⟨t, -, rfl⟩ := hp
      exact ⟨_, rfl⟩)
  obtain ⟨Df, hDf, subf, hqf⟩ := detKinds_judgs (projFinalPrems nL nP nI lT ΔC i guarded) Dg
    (by cases guarded <;> simp [projFinalPrems])
  obtain ⟨Du, hDu, subu, hqu⟩ := detKinds_judgs
    (projUnfoldPrems nL (projFieldLvl (projBase nL nP nI) (nP + i) + 1) unfolding) Df
    (by rcases unfolding with _ | ⟨T, D⟩ <;> simp [projUnfoldPrems])
  have walk : detKinds (projRule tn nL nP nI lT ΔC BC i guarded unfolding).kinds ∅ = some Du := by
    show detKinds ((projHeadPrems tn nL nP nI lT ++ (List.range (nP + i)).map
      (walkPrem nL ΔC BC (projBase nL nP nI + 2) (stepArgP tn nL nP (projBase nL nP nI))) ++
      projGuardPrems nL nP nI ΔC BC i guarded ++
      projFinalPrems nL nP nI lT ΔC i guarded ++
      projUnfoldPrems nL (projFieldLvl (projBase nL nP nI) (nP + i) + 1) unfolding).map
        Premise.kind) ∅ = some Du
    rw [List.map_append, List.map_append, List.map_append, List.map_append, detKinds_append,
      detKinds_append, detKinds_append, detKinds_append, hDh, Option.bind_some, hDw,
      Option.bind_some, hDg, Option.bind_some, hDf, Option.bind_some, hDu]
  have hdom : ∀ t v, t ≤ nP + i → v ∈ (walkDomP nL ΔC (projBase nL nP nI + 2) t).vars →
      v < projFieldLvl (projBase nL nP nI) (nP + i) := fun t v ht h => by
    rcases mem_vars_walkDomP h with h | ⟨h0, h⟩ <;> omega
  refine determinedB_of_walk walk (fun p mp v mv => ?_) (fun p mp => ?_) (fun v mv => ?_)
    (fun v hv => ?_)
  · show v < projFieldLvl (projBase nL nP nI) (nP + i) + 1 + unfolding.toList.length
    simp only [projRule, List.mem_append] at mp
    rcases mp with (((mh | mw) | mg) | mf) | mu
    · simp only [projHeadPrems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at mh
      rcases mh with (rfl | rfl) | ⟨j, hj, rfl⟩
      · simp only [Premise.kind, Kind.vars, mem_vars_eqJ, mem_vars_projTyP, mem_vars_sortP,
          vars_pv, Finset.mem_singleton] at mv
        rcases mv with h | h | h | h
        · omega
        · omega
        · omega
        · have := mem_vars_patL lT h
          omega
      · simp only [Premise.kind, Kind.vars, mem_vars_eqJ, mem_vars_projTyP, vars_pv,
          Finset.mem_singleton] at mv
        omega
      · simp only [Premise.kind, Kind.vars] at mv
        rw [mem_vars_levelJ_pv] at mv
        omega
    · simp only [projWalkPrems, List.mem_map, List.mem_range] at mw
      obtain ⟨t, ht, rfl⟩ := mw
      rcases mem_vars_walkPrem mv with h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · have := stepArgP_vars_lt h
        omega
    · simp only [projGuardPrems, List.mem_map] at mg
      obtain ⟨t, ht, rfl⟩ := mg
      have htN : t < nP + i := by
        cases guarded
        · simp at ht
        · exact List.mem_range.mp (List.mem_filter.mp ht).1
      simp only [Premise.kind, Kind.vars, mem_vars_eqJ, mem_vars_sortP, vars_pv,
        Finset.mem_singleton] at mv
      rcases mv with h | h | h | h
      · omega
      · have := hdom t v (by omega) h
        omega
      · have := hdom t v (by omega) h
        omega
      · exact absurd h (not_mem_vars_zeroP v)
    · cases guarded <;>
        simp only [projFinalPrems, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at mf <;>
        rcases mf with rfl | rfl <;>
        simp only [Premise.kind, Kind.vars, mem_vars_eqJ, mem_vars_sortP, neverPropJ, levelZeroJ,
          pjd, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          vars_psym, Finset.notMem_empty, false_or, exists_eq_left, vars_pv,
          Finset.mem_singleton] at mv
      · rcases mv with h | h | h | h
        · omega
        · have := hdom (nP + i) v le_rfl h
          omega
        · have := hdom (nP + i) v le_rfl h
          omega
        · omega
      · have := mem_vars_patL lT mv
        omega
      · rcases mv with h | h | h | h
        · omega
        · have := hdom (nP + i) v le_rfl h
          omega
        · have := hdom (nP + i) v le_rfl h
          omega
        · omega
      · omega
    · rcases unfolding with _ | ⟨T, D⟩
      · simp [projUnfoldPrems] at mu
      · simp only [projUnfoldPrems, List.mem_singleton] at mu
        subst mu
        simp only [Premise.kind, Kind.vars, mem_vars_eqJ, mem_vars_sortP, vars_pv,
          Finset.mem_singleton] at mv
        simp only [Option.toList_some, List.length_singleton]
        rcases mv with h | h | h | h
        · omega
        · have := mem_vars_patX T h
          omega
        · have := mem_vars_patX D h
          omega
        · omega
  · simp only [projRule, List.mem_append] at mp
    rcases mp with (((mh | mw) | mg) | mf) | mu
    · simp only [projHeadPrems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at mh
      rcases mh with (rfl | rfl) | ⟨j, hj, rfl⟩ <;> rfl
    · simp only [projWalkPrems, List.mem_map, List.mem_range] at mw
      obtain ⟨t, ht, rfl⟩ := mw
      rfl
    · simp only [projGuardPrems, List.mem_map] at mg
      obtain ⟨t, ht, rfl⟩ := mg
      rfl
    · cases guarded <;>
        simp only [projFinalPrems, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at mf <;>
        rcases mf with rfl | rfl <;> rfl
    · rcases unfolding with _ | ⟨T, D⟩
      · simp [projUnfoldPrems] at mu
      · simp only [projUnfoldPrems, List.mem_singleton] at mu
        subst mu
        rfl
  · show v < projFieldLvl (projBase nL nP nI) (nP + i) + 1 + unfolding.toList.length
    simp only [projRule, mem_vars_eqJ, mem_vars_projP, vars_pv, Finset.mem_singleton] at mv
    rcases mv with h | h | h | h
    · omega
    · omega
    · omega
    · have := hdom (nP + i) v le_rfl h
      omega
  · change v < projFieldLvl (projBase nL nP nI) (nP + i) + 1 + unfolding.toList.length at hv
    by_cases h : v < projFieldLvl (projBase nL nP nI) (nP + i)
    · exact subu (subf (subg (rw (Finset.mem_range.mpr (by omega)))))
    · by_cases hv' : v = projFieldLvl (projBase nL nP nI) (nP + i)
      · subst hv'
        refine subu (hqf _ List.mem_cons_self (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inr ?_)))))
        simp [sortP, mem_vars_pex, vars_psym, vars_pv]
      · rcases unfolding with _ | ⟨T, D⟩
        · simp only [Option.toList_none, List.length_nil] at hv
          omega
        · simp only [Option.toList_some, List.length_singleton] at hv
          obtain rfl : v = projFieldLvl (projBase nL nP nI) (nP + i) + 1 := by omega
          refine hqu _ List.mem_cons_self (mem_vars_eqJ.mpr (Or.inr (Or.inr (Or.inr ?_))))
          simp [sortP, mem_vars_pex, vars_psym, vars_pv]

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
        obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := projRuleOf_eq_some h
        exact projRule_determined _ _ _ _ _ _ _ _ _ _
      next => cases h
  | projAt tn i guarded Δ l =>
      simp only [extTable] at h
      split at h
      next =>
        obtain ⟨_, _, _, _, _, _, rfl⟩ := projAtRuleOf_eq_some h
        exact projRule_determined _ _ _ _ _ _ _ _ _ _
      next => cases h
  | projBeta tn i =>
      simp only [extTable] at h
      split at h
      next =>
        obtain ⟨_, _, hi, rfl⟩ := projBetaRuleOf_eq_some h
        exact projBetaRule_determined _ _ _ _ _ _ _ _ hi
      next => cases h
  | structEta tn =>
      simp only [extTable] at h
      split at h
      next =>
        obtain ⟨_, _, _, _, rfl⟩ := structEtaRuleOf_eq_some h
        exact structEtaRule_determined _ _ _ _ _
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
      ProofReconstruction.checkImplicit (matcherOf (extTable ext pg E eqs U safety) fr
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
