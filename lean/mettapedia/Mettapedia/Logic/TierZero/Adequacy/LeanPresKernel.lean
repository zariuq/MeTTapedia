module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresComplete

/-!
# Lean's logic as a tier-0 presentation: the kernel checks it

Every rule of the table `leanTable env U` is determined (`leanTable_determined`): walking its
premises in order, the kernel's matching finds all its formals, including the level formals of a
constant's or an equation's rule and the axioms of the level judgment. So the logical framework's
matching is a matcher for the presentation (`matcherOf`), and the tier-0 kernel accepts a proof of
the encoding of `Γ ⊢ e ≡ e' : A` from cited terms exactly when lean4lean derives the judgment
(`accepts_iff_isDefEq`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanCore

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Lean4Lean

/-! ## Variables of patterns -/

theorem mem_vars_pflds {v : ℕ} : ∀ {ps : List Pat}, v ∈ TreePatFields.vars (pflds ps) ↔ ∃ p ∈ ps, v ∈ p.vars
  | [] => by simp [pflds, TreePatFields.vars]
  | p :: ps => by simp [pflds, TreePatFields.vars, mem_vars_pflds]

theorem mem_vars_pex {v : ℕ} {ps : List Pat} : v ∈ (pex ps).vars ↔ ∃ p ∈ ps, v ∈ p.vars := by
  simp [pex, TreePat.vars, mem_vars_pflds]

theorem mem_vars_pbnd {v : ℕ} {a b : Pat} : v ∈ (pbnd a b).vars ↔ v ∈ a.vars ∨ v ∈ b.vars := by
  simp [pbnd, TreePat.vars, TreePatFields.vars]

theorem vars_psym (s : String) : (psym s).vars = ∅ := rfl

theorem vars_pnum (k : ℕ) : (pnum k).vars = ∅ := rfl

theorem vars_pstr (s : String) : (pstr s).vars = ∅ := rfl

theorem vars_pv (v : ℕ) : (pv v).vars = {v} := rfl

theorem vars_idx (k : ℕ) : (TreePat.idx k : Pat).vars = ∅ := rfl

theorem not_mem_vars_nameP (v : ℕ) : ∀ c, v ∉ (nameP c).vars
  | .anonymous => by simp [nameP, mem_vars_pex, vars_psym]
  | .str p s => by simp [nameP, mem_vars_pex, vars_psym, vars_pstr, not_mem_vars_nameP v p]
  | .num p k => by simp [nameP, mem_vars_pex, vars_psym, vars_pnum, not_mem_vars_nameP v p]

theorem not_mem_vars_levelPat (v : ℕ) : ∀ l, v ∉ (levelPat l).vars
  | .zero => by simp [levelPat, zeroP, mem_vars_pex, vars_psym]
  | .succ l => by simp [levelPat, succP, mem_vars_pex, vars_psym, not_mem_vars_levelPat v l]
  | .max l l' => by
      simp [levelPat, mem_vars_pex, vars_psym, not_mem_vars_levelPat v l, not_mem_vars_levelPat v l']
  | .imax l l' => by
      simp [levelPat, imaxP, mem_vars_pex, vars_psym, not_mem_vars_levelPat v l,
        not_mem_vars_levelPat v l']
  | .param i => by simp [levelPat, mem_vars_pex, vars_psym, vars_pnum]

theorem mem_vars_patL {v off k : ℕ} : ∀ l, v ∈ (patL off k l).vars → off ≤ v ∧ v < off + k
  | .zero, h => by simp [patL, zeroP, mem_vars_pex, vars_psym] at h
  | .succ l, h => by
      simp only [patL, succP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at h
      exact mem_vars_patL l h
  | .max l l', h => by
      simp only [patL, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at h
      rcases h with h | h
      · exact mem_vars_patL l h
      · exact mem_vars_patL l' h
  | .imax l l', h => by
      simp only [patL, imaxP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at h
      rcases h with h | h
      · exact mem_vars_patL l h
      · exact mem_vars_patL l' h
  | .param i, h => by
      simp only [patL] at h
      split_ifs at h with hi
      · simp only [vars_pv, Finset.mem_singleton] at h
        omega
      · simp [zeroP, mem_vars_pex, vars_psym] at h

theorem mem_vars_patE {v off k : ℕ} : ∀ e, v ∈ (patE off k e).vars → off ≤ v ∧ v < off + k
  | .bvar i, h => by simp [patE, vars_idx] at h
  | .sort l, h => by
      simp only [patE, sortP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at h
      exact mem_vars_patL l h
  | .const c ls, h => by
      simp only [patE, constP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left, List.mem_map] at h
      rcases h with h | ⟨_, ⟨l, _, rfl⟩, h⟩
      · exact absurd h (not_mem_vars_nameP v c)
      · exact mem_vars_patL l h
  | .app f a, h => by
      simp only [patE, appP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at h
      rcases h with h | h
      · exact mem_vars_patE f h
      · exact mem_vars_patE a h
  | .lam a b, h => by
      simp only [patE, lamP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left, mem_vars_pbnd] at h
      rcases h with h | h
      · exact mem_vars_patE a h
      · exact mem_vars_patE b h
  | .forallE a b, h => by
      simp only [patE, piP, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left, mem_vars_pbnd] at h
      rcases h with h | h
      · exact mem_vars_patE a h
      · exact mem_vars_patE b h

theorem mem_vars_levelJ_pv {v a b : ℕ} : v ∈ (levelJ (pv a) (pv b)).vars ↔ v = a ∨ v = b := by
  simp [levelJ, pjd, mem_vars_pex, vars_psym, vars_pv]

theorem mem_vars_eqJ {v : ℕ} {a b c d : Pat} :
    v ∈ (eqJ a b c d).vars ↔ v ∈ a.vars ∨ v ∈ b.vars ∨ v ∈ c.vars ∨ v ∈ d.vars := by
  simp [eqJ, pjd, mem_vars_pex, vars_psym]

theorem mem_vars_constP {v : ℕ} {c : Name} {ps : List Pat} :
    v ∈ (constP (nameP c) ps).vars ↔ ∃ p ∈ ps, v ∈ p.vars := by
  simp [constP, mem_vars_pex, vars_psym, not_mem_vars_nameP]

theorem mem_vars_givenPat_pv {v a : ℕ} : v ∈ (givenPat (pv a)).vars ↔ v = a := by
  simp [givenPat, pjd, mem_vars_pex, vars_psym, vars_pv]

/-! ## Rules whose premises are all judgments -/

theorem mem_patsVars {v : ℕ} : ∀ {qs : List Pat}, v ∈ patsVars qs ↔ ∃ q ∈ qs, v ∈ q.vars
  | [] => by simp [patsVars]
  | q :: qs => by
      rw [patsVars_cons, Finset.mem_union, mem_patsVars]
      simp

theorem kindsVars_consume : ∀ qs : List Pat, kindsVars (qs.map Kind.consume) = patsVars qs
  | [] => rfl
  | q :: qs => by
      rw [List.map_cons, kindsVars_cons, kindsVars_consume qs, patsVars_cons]
      rfl

theorem detKinds_consume : ∀ (qs : List Pat) (D : Finset ℕ),
    detKinds (qs.map Kind.consume) D = some (D ∪ patsVars qs)
  | [], D => by simp [detKinds, patsVars]
  | q :: qs, D => by
      rw [List.map_cons, detKinds, detKinds_consume qs, patsVars_cons, Finset.union_assoc]

/-- **A rule whose premises are judgments is determined** when they mention exactly its formals and
its conclusion mentions only formals. -/
theorem determinedB_of_consumes {ru : Rule} {qs : List Pat} (hk : ru.kinds = qs.map Kind.consume)
    (cover : ∀ v, v ∈ patsVars qs ↔ v < ru.nformals) (concl : ∀ v ∈ ru.concl.vars, v < ru.nformals) :
    ru.determinedB = true := by
  unfold Rule.determinedB
  rw [hk, kindsVars_consume, detKinds_consume]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true,
    Function.comp_apply, Kind.localPast, implies_true, and_true, Finset.empty_union]
  refine ⟨⟨fun v m => Finset.mem_range.mpr ((cover v).mp m), fun v m => Finset.mem_range.mpr (concl v m)⟩,
    fun v m => (cover v).mpr (Finset.mem_range.mp m)⟩

theorem constRule_determined (c : Name) (ci : VConstant) : (constRule c ci).determinedB = true := by
  apply determinedB_of_consumes (qs := givenPat (pv 0) ::
    (List.range ci.uvars).map (fun i => levelJ (pv (1 + i)) (pv (1 + ci.uvars + i))))
  · simp [constRule, Rule.kinds, Premise.kind, Function.comp_def]
  · intro v
    simp only [mem_patsVars, List.mem_cons, exists_eq_or_imp, mem_vars_givenPat_pv, List.mem_map,
      List.mem_range, exists_exists_and_eq_and, mem_vars_levelJ_pv, constRule]
    constructor
    · rintro (rfl | ⟨i, hi, rfl | rfl⟩) <;> omega
    · intro hv
      by_cases h0 : v = 0
      · exact Or.inl h0
      · by_cases h1 : v ≤ ci.uvars
        · exact Or.inr ⟨v - 1, by omega, Or.inl (by omega)⟩
        · exact Or.inr ⟨v - 1 - ci.uvars, by omega, Or.inr (by omega)⟩
  · intro v m
    show v < 2 * ci.uvars + 1
    simp only [constRule, mem_vars_eqJ, mem_vars_constP, List.mem_map, List.mem_range,
      exists_exists_and_eq_and, vars_pv, Finset.mem_singleton] at m
    rcases m with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | h
    · omega
    · omega
    · omega
    · have := mem_vars_patE ci.type h; omega

theorem extraRule_determined (df : VDefEq) : (extraRule df).determinedB = true := by
  apply determinedB_of_consumes (qs := givenPat (pv 0) ::
    (List.range df.uvars).map (fun i => levelJ (pv (1 + i)) (pv (1 + i))))
  · simp [extraRule, Rule.kinds, Premise.kind, Function.comp_def]
  · intro v
    simp only [mem_patsVars, List.mem_cons, exists_eq_or_imp, mem_vars_givenPat_pv, List.mem_map,
      List.mem_range, exists_exists_and_eq_and, mem_vars_levelJ_pv, or_self, extraRule]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
    · intro hv
      by_cases h0 : v = 0
      · exact Or.inl h0
      · exact Or.inr ⟨v - 1, by omega, by omega⟩
  · intro v m
    show v < df.uvars + 1
    simp only [extraRule, mem_vars_eqJ, vars_pv, Finset.mem_singleton] at m
    rcases m with rfl | h | h | h
    · omega
    · have := mem_vars_patE df.lhs h; omega
    · have := mem_vars_patE df.rhs h; omega
    · have := mem_vars_patE df.type h; omega

theorem levelRule_determined (l l' : VLevel) : (levelRule l l').determinedB = true := by
  apply determinedB_of_consumes (qs := [])
  · rfl
  · intro v
    simp [patsVars, levelRule]
  · intro v m
    simp only [levelRule, levelJ, pjd, mem_vars_pex, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, vars_psym, Finset.notMem_empty, false_or, exists_eq_left] at m
    rcases m with h | h
    · exact absurd h (not_mem_vars_levelPat v l)
    · exact absurd h (not_mem_vars_levelPat v l')

/-- **Every rule of the table is determined.** -/
theorem leanTable_determined (env : VEnv) [DecidablePred env.defeqs] (U : ℕ) :
    EnvDetermined (leanTable env U) := by
  intro r ru h
  cases r with
  | core s => exact (List.all_eq_true.mp Controls.leanRules_determined) _ (lookup_mem h)
  | const c =>
      simp only [leanTable, Option.map_eq_some_iff] at h
      obtain ⟨ci, _, rfl⟩ := h
      exact constRule_determined c ci
  | extra df =>
      simp only [leanTable] at h
      split_ifs at h
      cases h
      exact extraRule_determined df
  | level l l' =>
      simp only [leanTable] at h
      split_ifs at h
      cases h
      exact levelRule_determined l l'

/-- **The kernel checks Lean's logic**: the tier-0 kernel, matching each node's rule against its
children, accepts a proof of the encoding of `Γ ⊢ e ≡ e' : A` from cited terms exactly when
lean4lean derives the judgment. -/
theorem accepts_iff_isDefEq {env : VEnv} [DecidablePred env.defeqs] {U : ℕ} (closed : EnvClosed env)
    (fr : Frame) {ns : List ℕ} {Γ : List VExpr} (nodup : ns.Nodup) (len : ns.length = Γ.length)
    (e e' A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ ∃ proof root,
      ProofReconstruction.checkImplicit (matcherOf (leanTable env U) fr (leanTable_determined env U)) gs proof root
        (encEq ns Γ e e' A) = true) ↔ env.IsDefEq U Γ e e' A := by
  rw [← derivable_iff_isDefEq closed fr nodup len]
  constructor
  · rintro ⟨gs, g, h⟩
    exact ⟨gs, g, (accepts_iff_derivable _ fr _ gs _).mp h⟩
  · rintro ⟨gs, g, h⟩
    exact ⟨gs, g, (accepts_iff_derivable _ fr _ gs _).mpr h⟩

end Mettapedia.Logic.TierZero.Adequacy.LeanCore
