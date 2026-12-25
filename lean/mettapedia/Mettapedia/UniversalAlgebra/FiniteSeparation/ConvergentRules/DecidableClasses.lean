module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.SingleRuleUndecidable

/-!
# Convergent rules with decidable finite separation, and without

* `sqPowRule k`: `x^(2^k) ⋆ y → y`, where `x^(2^k)` is the full binary tree of depth `k`. The rule
  overlaps with itself and is convergent (`sqPow_convergent`). A finite model separates two terms
  exactly if their normal forms differ (`sqPow_finSep_iff`).
* `assocRule`: `(x ⋆ y) ⋆ z → x ⋆ (y ⋆ z)`. The same holds, with lists as normal forms
  (`assoc_convergent`, `assoc_finSep_iff`); the finite models are the words up to a given length
  with an overflow element.
* `nrfRule k` for `k ≥ 2`: convergent (`nrfFam_convergent`), but some pair of different normal forms
  is equal in all finite models (`nrfFam_not_residually_finite`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.DecidableClasses

open Relation Magma Magma.Variables Magma.Rewriting PresentationTransfer
open ConvergentRules.NoConvergentPresentation ConvergentRules.EnforcingRule
open ConvergentRules.SingleRuleUndecidable

/-! ## 0. General lemmas on rewriting -/

private theorem mrew_single_inv {r : MagmaTerm × MagmaTerm} {s t : MagmaTerm} (h : MRew [r] s t) :
    (∃ σ, s = r.1.subst σ ∧ t = r.2.subst σ) ∨
    (∃ a a' b, s = .ap a b ∧ t = .ap a' b ∧ MRew [r] a a') ∨
    (∃ a b b', s = .ap a b ∧ t = .ap a b' ∧ MRew [r] b b') := by
  cases h with
  | root hr σ => simp only [List.mem_singleton] at hr; subst hr; exact Or.inl ⟨σ, rfl, rfl⟩
  | apL hL => exact Or.inr (Or.inl ⟨_, _, _, rfl, rfl, hL⟩)
  | apR hR => exact Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hR⟩)

private theorem derives_of_mrew {R : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : MRew R s t) : Derives R s t := by
  induction h with
  | root hr σ => exact Derives.ax hr σ
  | apL _ ih => exact Derives.cong ih (Derives.refl _)
  | apR _ ih => exact Derives.cong (Derives.refl _) ih

private theorem derives_of_mrewStar {R : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : MRewStar R s t) :
    Derives R s t := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hs ih => exact Derives.trans ih (derives_of_mrew hs)

private theorem newman_of_local {R : List (MagmaTerm × MagmaTerm)}
    (hwf : WellFounded (fun b a => MRew R a b))
    (hloc : ∀ {a b c : MagmaTerm}, MRew R a b → MRew R a c → ∃ d, MRewStar R b d ∧ MRewStar R c d) :
    Confluent R := by
  intro a
  induction a using hwf.induction with
  | h a ih =>
      intro b c hab hac
      rcases ReflTransGen.cases_head hab with rfl | ⟨a1, ha1, h1b⟩
      · exact ⟨c, hac, .refl⟩
      · rcases ReflTransGen.cases_head hac with rfl | ⟨a2, ha2, h2c⟩
        · exact ⟨b, .refl, ReflTransGen.head ha1 h1b⟩
        · obtain ⟨m, h1m, h2m⟩ := hloc ha1 ha2
          obtain ⟨d1, hbd1, hmd1⟩ := ih a1 ha1 b m h1b h1m
          obtain ⟨d, hd1d, hcd⟩ := ih a2 ha2 d1 c (h2m.trans hmd1) h2c
          exact ⟨d, hbd1.trans hd1d, hcd⟩

/-! ## 1. The rules `x^(2^k) ⋆ y → y` -/

/-- `k`-fold balanced squaring: `sqPow 0 t = t`, `sqPow (k + 1) t = sqPow k t ⋆ sqPow k t`. -/
def sqPow : ℕ → MagmaTerm → MagmaTerm
  | 0, t => t
  | k + 1, t => .ap (sqPow k t) (sqPow k t)

def sqPowRule (k : ℕ) : MagmaTerm × MagmaTerm := (.ap (sqPow k (.var 0)) (.var 1), .var 1)

theorem sqPow_add (a b : ℕ) (t : MagmaTerm) : sqPow a (sqPow b t) = sqPow (a + b) t := by
  induction a with
  | zero => simp [sqPow]
  | succ a ih => simp [sqPow, ih, Nat.succ_add]

theorem sqPow_comm (a b : ℕ) (t : MagmaTerm) : sqPow a (sqPow b t) = sqPow b (sqPow a t) := by
  rw [sqPow_add, sqPow_add, Nat.add_comm]

theorem sqPow_subst (σ : ℕ → MagmaTerm) : ∀ k t, (sqPow k t).subst σ = sqPow k (t.subst σ)
  | 0, _ => rfl
  | k + 1, t => by simp [sqPow, MagmaTerm.subst, sqPow_subst σ k t]

theorem sqPow_rewStar {R : List (MagmaTerm × MagmaTerm)} {u v : MagmaTerm} (h : MRewStar R u v) :
    ∀ k, MRewStar R (sqPow k u) (sqPow k v)
  | 0 => h
  | k + 1 =>
      have ih := sqPow_rewStar h k
      (mRewStar_apL ih).trans (mRewStar_apR ih)

theorem sqPowRule_occurs_1 (k : ℕ) : (sqPowRule k).1.occurs 1 = true := by
  simp [sqPowRule, MagmaTerm.occurs]

/-- A step inside `sqPow j u` is a step inside one copy of `u`, or a root step at some height `1 ≤ i
≤ j`; in the second case it is joined by `sqPow_comm`. -/
theorem sqPow_inner_step_join (k : ℕ) :
    ∀ (j : ℕ) {u t : MagmaTerm}, MRew [sqPowRule k] (sqPow j u) t →
      (∃ u', MRew [sqPowRule k] u u' ∧ MRewStar [sqPowRule k] t (sqPow j u')) ∨
      (∃ w, j ≥ 1 ∧ sqPow (j - 1) u = sqPow k w ∧
        MRewStar [sqPowRule k] t (sqPow (j - 1) u))
  | 0, u, t, h => Or.inl ⟨t, h, .refl⟩
  | j + 1, u, t, h => by
      rcases mrew_single_inv h with ⟨σ, h1, h2⟩ | ⟨a, a', b, h1, h2, hL⟩ | ⟨a, b, b', h1, h2, hR⟩
      · simp only [sqPow, sqPowRule, MagmaTerm.subst, sqPow_subst, MagmaTerm.ap.injEq] at h1 h2
        refine Or.inr ⟨σ 0, Nat.succ_pos j, h1.1, ?_⟩
        rw [h2, ← h1.2]; exact .refl
      · simp only [sqPow, MagmaTerm.ap.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1; subst h2
        rcases sqPow_inner_step_join k j hL with ⟨u', hu', hstar⟩ | ⟨w, hj, heq, hstar⟩
        · refine Or.inl ⟨u', hu', ?_⟩
          exact (mRewStar_apL hstar).trans (mRewStar_apR (sqPow_rewStar (.single hu') j))
        · have hj' : j = (j - 1) + 1 := by omega
          have hstep_sq : MRew [sqPowRule k] (sqPow j u) (sqPow (j - 1) u) := by
            rw [hj', sqPow]
            have hstep := MRew.root (R := [sqPowRule k]) (List.mem_singleton.mpr rfl)
              (fun n => if n = 0 then w else sqPow (j - 1) u)
            simpa [sqPowRule, MagmaTerm.subst, sqPow_subst, heq] using hstep
          refine Or.inr ⟨sqPow 1 w, Nat.succ_pos j, ?_, ?_⟩
          · rw [Nat.succ_sub_one, hj', sqPow, heq]
            show sqPow 1 (sqPow k w) = sqPow k (sqPow 1 w)
            exact sqPow_comm 1 k w
          · rw [Nat.succ_sub_one]
            conv_rhs => rw [hj', sqPow]
            exact (mRewStar_apL hstar).trans (mRewStar_apR (.single hstep_sq))
      · simp only [sqPow, MagmaTerm.ap.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1; subst h2
        rcases sqPow_inner_step_join k j hR with ⟨u', hu', hstar⟩ | ⟨w, hj, heq, hstar⟩
        · refine Or.inl ⟨u', hu', ?_⟩
          exact (mRewStar_apL (sqPow_rewStar (.single hu') j)).trans (mRewStar_apR hstar)
        · have hj' : j = (j - 1) + 1 := by omega
          have hstep_sq : MRew [sqPowRule k] (sqPow j u) (sqPow (j - 1) u) := by
            rw [hj', sqPow]
            have hstep := MRew.root (R := [sqPowRule k]) (List.mem_singleton.mpr rfl)
              (fun n => if n = 0 then w else sqPow (j - 1) u)
            simpa [sqPowRule, MagmaTerm.subst, sqPow_subst, heq] using hstep
          refine Or.inr ⟨sqPow 1 w, Nat.succ_pos j, ?_, ?_⟩
          · rw [Nat.succ_sub_one, hj', sqPow, heq]
            show sqPow 1 (sqPow k w) = sqPow k (sqPow 1 w)
            exact sqPow_comm 1 k w
          · rw [Nat.succ_sub_one]
            conv_rhs => rw [hj', sqPow]
            exact (mRewStar_apL (.single hstep_sq)).trans (mRewStar_apR hstar)

theorem sqPow_root_peak (k : ℕ) (σ : ℕ → MagmaTerm) {t2 : MagmaTerm}
    (h2 : MRew [sqPowRule k] ((sqPowRule k).1.subst σ) t2) :
    ∃ d, MRewStar [sqPowRule k] (σ 1) d ∧ MRewStar [sqPowRule k] t2 d := by
  simp only [sqPowRule, MagmaTerm.subst, sqPow_subst] at h2
  rcases mrew_single_inv h2 with ⟨σ', h1, ht2⟩ | ⟨a, a', b, h1, ht2, hL⟩ | ⟨a, b, b', h1, ht2, hR⟩
  · simp only [MagmaTerm.subst, sqPow_subst, MagmaTerm.ap.injEq] at h1 ht2
    rw [ht2, ← h1.2]; exact ⟨σ 1, .refl, .refl⟩
  · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj h1; subst ht2
    rcases sqPow_inner_step_join k k hL with ⟨u', _, hstar⟩ | ⟨w, _, heq, hstar⟩
    · refine ⟨σ 1, .refl, (mRewStar_apL hstar).tail ?_⟩
      have hstep := MRew.root (R := [sqPowRule k]) (List.mem_singleton.mpr rfl)
        (fun n => if n = 0 then u' else σ 1)
      simpa [sqPowRule, MagmaTerm.subst, sqPow_subst] using hstep
    · refine ⟨σ 1, .refl, (mRewStar_apL hstar).tail ?_⟩
      rw [heq]
      have hstep := MRew.root (R := [sqPowRule k]) (List.mem_singleton.mpr rfl)
        (fun n => if n = 0 then w else σ 1)
      simpa [sqPowRule, MagmaTerm.subst, sqPow_subst] using hstep
  · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj h1; subst ht2
    exact ⟨b', .single hR, .single (by
      have hstep := MRew.root (R := [sqPowRule k]) (List.mem_singleton.mpr rfl)
        (fun n => if n = 0 then σ 0 else b')
      simpa [sqPowRule, MagmaTerm.subst, sqPow_subst] using hstep)⟩

theorem sqPow_local_confluent (k : ℕ) :
    ∀ {s t1 t2 : MagmaTerm}, MRew [sqPowRule k] s t1 → MRew [sqPowRule k] s t2 →
      ∃ d, MRewStar [sqPowRule k] t1 d ∧ MRewStar [sqPowRule k] t2 d := by
  intro s t1 t2 h1 h2
  induction h1 generalizing t2 with
  | root hr σ =>
      simp only [List.mem_singleton] at hr; cases hr
      exact sqPow_root_peak k σ h2
  | apL hL ih =>
      rcases mrew_single_inv h2 with ⟨σ, heq, ht2⟩ | ⟨a, a', b, heq, ht2, hL2⟩ | ⟨a, b, b', heq, ht2, hR2⟩
      · subst ht2
        obtain ⟨d, hd1, hd2⟩ := sqPow_root_peak k σ (heq ▸ MRew.apL hL)
        exact ⟨d, hd2, hd1⟩
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; subst ht2
        obtain ⟨d, hd1, hd2⟩ := ih hL2
        exact ⟨.ap d _, mRewStar_apL hd1, mRewStar_apL hd2⟩
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; subst ht2
        exact ⟨.ap _ _, .single (MRew.apR hR2), .single (MRew.apL hL)⟩
  | apR hR ih =>
      rcases mrew_single_inv h2 with ⟨σ, heq, ht2⟩ | ⟨a, a', b, heq, ht2, hL2⟩ | ⟨a, b, b', heq, ht2, hR2⟩
      · subst ht2
        obtain ⟨d, hd1, hd2⟩ := sqPow_root_peak k σ (heq ▸ MRew.apR hR)
        exact ⟨d, hd2, hd1⟩
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; subst ht2
        exact ⟨.ap _ _, .single (MRew.apL hL2), .single (MRew.apR hR)⟩
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; subst ht2
        obtain ⟨d, hd1, hd2⟩ := ih hR2
        exact ⟨.ap _ d, mRewStar_apR hd1, mRewStar_apR hd2⟩

/-- Open Convergence of the Infinite Nonlinear-Erasing Overlapping Family `sqPowRule k` (`k ≥ 0`). -/
theorem sqPow_convergent (k : ℕ) : IsConvergent [sqPowRule k] := by
  have hwf : WellFounded (fun b a => MRew [sqPowRule k] a b) := by
    have hlt : ∀ a b, MRew [sqPowRule k] a b → termSize b < termSize a := by
      intro a b h
      induction h with
      | root hr σ =>
          simp only [List.mem_singleton] at hr; cases hr
          simp only [sqPowRule, MagmaTerm.subst, termSize]; omega
      | apL _ ih => simp only [termSize]; omega
      | apR _ ih => simp only [termSize]; omega
    exact InvImage.wf termSize Nat.lt_wfRel.wf |>.mono (fun a b h => hlt b a h)
  exact ⟨hwf, newman_of_local hwf (fun h1 h2 => sqPow_local_confluent k h1 h2)⟩

/-- Computable normalizer for `sqPowRule k`. -/
def normSqPow (k : ℕ) (t : MagmaTerm) : MagmaTerm := normCollapsing (sqPowRule k).1 1 t

theorem normSqPow_spec (k : ℕ) (t : MagmaTerm) :
    MRewStar [sqPowRule k] t (normSqPow k t) ∧ IsNF [sqPowRule k] (normSqPow k t) :=
  normCollapsingFuel_spec (L := (sqPowRule k).1) (x := 1) ⟨_, _, rfl⟩
    (sqPowRule_occurs_1 k) (termSize t) t (le_refl _)

/-! ### Finite separation -/

def subterms : MagmaTerm → List MagmaTerm
  | .var i => [.var i]
  | .ap a b => (.ap a b) :: (subterms a ++ subterms b)

theorem mem_subterms_self (t : MagmaTerm) : t ∈ subterms t := by
  cases t <;> simp [subterms]

theorem mem_subterms_apL {t a b : MagmaTerm} (h : .ap a b ∈ subterms t) : a ∈ subterms t := by
  induction t with
  | var _ => simp [subterms] at h
  | ap t1 t2 ih1 ih2 =>
      simp only [subterms, List.mem_cons, List.mem_append] at h ⊢
      rcases h with heq | h1 | h2
      · cases heq; exact Or.inr (Or.inl (mem_subterms_self a))
      · exact Or.inr (Or.inl (ih1 h1))
      · exact Or.inr (Or.inr (ih2 h2))

theorem mem_subterms_apR {t a b : MagmaTerm} (h : .ap a b ∈ subterms t) : b ∈ subterms t := by
  induction t with
  | var _ => simp [subterms] at h
  | ap t1 t2 ih1 ih2 =>
      simp only [subterms, List.mem_cons, List.mem_append] at h ⊢
      rcases h with heq | h1 | h2
      · cases heq; exact Or.inr (Or.inr (mem_subterms_self b))
      · exact Or.inr (Or.inl (ih1 h1))
      · exact Or.inr (Or.inr (ih2 h2))

theorem isNF_subterm {R : List (MagmaTerm × MagmaTerm)} {t u : MagmaTerm} (ht : IsNF R t) (hu : u ∈ subterms t) :
    IsNF R u := by
  induction t with
  | var _ => simp only [subterms, List.mem_singleton] at hu; subst hu; exact ht
  | ap a b iha ihb =>
      simp only [subterms, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ha | hb
      · exact ht
      · exact iha (fun a' h => ht (.ap a' b) (MRew.apL h)) ha
      · exact ihb (fun b' h => ht (.ap a b') (MRew.apR h)) hb

def isSqPowB : ℕ → MagmaTerm → Bool
  | 0, _ => true
  | k + 1, .ap a b => decide (a = b) && isSqPowB k a
  | _ + 1, .var _ => false

theorem isSqPowB_iff : ∀ k t, isSqPowB k t = true ↔ ∃ u, t = sqPow k u
  | 0, t => ⟨fun _ => ⟨t, rfl⟩, fun _ => rfl⟩
  | k + 1, .var _ => ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => MagmaTerm.noConfusion h⟩
  | k + 1, .ap a b => by
      simp only [isSqPowB, Bool.and_eq_true, decide_eq_true_eq, isSqPowB_iff k a]
      constructor
      · rintro ⟨rfl, u, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, h⟩
        simp only [sqPow, MagmaTerm.ap.injEq] at h
        exact ⟨h.1.trans h.2.symm, u, h.1⟩

/-- A finite model of `sqPowRule k` separates `s` and `t` exactly if their normal forms differ. -/
theorem sqPow_finSep_iff (k : ℕ) (s t : MagmaTerm) :
    FinSepM [sqPowRule k] s t ↔ normSqPow k s ≠ normSqPow k t := by
  have hs := normSqPow_spec k s
  have ht := normSqPow_spec k t
  constructor
  · rintro ⟨M, _, op, hM, γ, hne⟩ heq
    have hd : Derives [sqPowRule k] s t :=
      (convergent_derives_iff_same_nf (sqPow_convergent k) hs.1 hs.2 ht.1 ht.2).mpr heq
    exact hne ((derives_iff_valid [sqPowRule k] s t).mp hd M op hM γ)
  · intro hne
    let ns := normSqPow k s
    let nt := normSqPow k t
    let S : List MagmaTerm := subterms ns ++ subterms nt
    have hS_closed : ∀ a b, MagmaTerm.ap a b ∈ S → a ∈ S ∧ b ∈ S := by
      intro a b hab
      simp only [S, List.mem_append] at hab ⊢
      rcases hab with h1 | h2
      · exact ⟨Or.inl (mem_subterms_apL h1), Or.inl (mem_subterms_apR h1)⟩
      · exact ⟨Or.inr (mem_subterms_apL h2), Or.inr (mem_subterms_apR h2)⟩
    have hS_nf : ∀ u ∈ S, IsNF [sqPowRule k] u := by
      intro u hu
      simp only [S, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact isNF_subterm hs.2 h1
      · exact isNF_subterm ht.2 h2
    let M := Option { u : MagmaTerm // u ∈ S }
    have hfinM : Finite M := by
      let f : { u : MagmaTerm // u ∈ S } → Fin S.length := fun x => ⟨S.idxOf x.1, List.idxOf_lt_length_of_mem x.2⟩
      have hf : Function.Injective f := fun x y hxy => Subtype.ext (by
        have hidx : S.idxOf x.1 = S.idxOf y.1 := congrArg Fin.val hxy
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem x.2)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem y.2)
        rw [← h1, ← h2]; simp [hidx])
      have _ : Finite { u : MagmaTerm // u ∈ S } := Finite.of_injective f hf
      infer_instance
    let isLeftId : M → Bool
      | none => true
      | some u => isSqPowB k u.1
    let op : M → M → M := fun a b =>
      if isLeftId a then b
      else match a, b with
        | some u, some v =>
            if h : MagmaTerm.ap u.1 v.1 ∈ S then some ⟨MagmaTerm.ap u.1 v.1, h⟩ else none
        | _, _ => none
    have hLeftId_op : ∀ a b, isLeftId a = true → op a b = b := fun a b ha => by
      simp [op, ha]
    have hsq_eval : ∀ (j : ℕ) (a : M),
        isLeftId ((sqPow j (.var 0)).eval op (fun _ => a)) = true ∨
        ∃ (u : { x : MagmaTerm // x ∈ S }) (hmem : sqPow j u.1 ∈ S),
          a = some u ∧ (sqPow j (.var 0)).eval op (fun _ => a) = some ⟨sqPow j u.1, hmem⟩ := by
      intro j a
      induction j with
      | zero =>
          cases a with
          | none => exact Or.inl rfl
          | some u => exact Or.inr ⟨u, u.2, rfl, rfl⟩
      | succ j ih =>
          simp only [sqPow, MagmaTerm.eval]
          rcases ih with hid | ⟨u, hmem, ha, hval⟩
          · rw [hLeftId_op _ _ hid]; exact Or.inl hid
          · rw [hval]
            by_cases hid : isLeftId (some ⟨sqPow j u.1, hmem⟩) = true
            · rw [hLeftId_op (some ⟨sqPow j u.1, hmem⟩) (some ⟨sqPow j u.1, hmem⟩) hid]
              exact Or.inl hid
            · have hf : isLeftId (some ⟨sqPow j u.1, hmem⟩) = false := by
                cases h' : isLeftId (some ⟨sqPow j u.1, hmem⟩) <;> simp_all
              by_cases hnext : MagmaTerm.ap (sqPow j u.1) (sqPow j u.1) ∈ S
              · exact Or.inr ⟨u, hnext, ha, by simp [op, hf, hnext]⟩
              · exact Or.inl (by simp [op, hf, hnext, isLeftId])
    have hMod : MModels op [sqPowRule k] := by
      intro r hr γ
      simp only [List.mem_singleton] at hr; subst hr
      simp only [sqPowRule, MagmaTerm.eval]
      have hcongr : (sqPow k (.var 0)).eval op γ = (sqPow k (.var 0)).eval op (fun _ => γ 0) := by
        have hc : ∀ m, (sqPow m (.var 0)).eval op γ = (sqPow m (.var 0)).eval op (fun _ => γ 0) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => simp only [sqPow, MagmaTerm.eval, ih]
        exact hc k
      rw [hcongr]
      rcases hsq_eval k (γ 0) with hid | ⟨u, hmem, -, hval⟩
      · exact hLeftId_op _ _ hid
      · rw [hval]
        have hid : isLeftId (some ⟨sqPow k u.1, hmem⟩) = true :=
          (isSqPowB_iff k (sqPow k u.1)).mpr ⟨u.1, rfl⟩
        exact hLeftId_op (some ⟨sqPow k u.1, hmem⟩) (γ 1) hid
    let γ : ℕ → M := fun i => if h : MagmaTerm.var i ∈ S then some ⟨.var i, h⟩ else none
    have heval : ∀ u : MagmaTerm, ∀ hu : u ∈ S, u.eval op γ = some ⟨u, hu⟩ := by
      intro u
      induction u with
      | var i => intro hu; simp [MagmaTerm.eval, γ, hu]
      | ap a b iha ihb =>
          intro hu
          obtain ⟨ha, hb⟩ := hS_closed a b hu
          simp only [MagmaTerm.eval, iha ha, ihb hb]
          have hnotId : isLeftId (some ⟨a, ha⟩) = false := by
            by_contra htrue
            have ht' : isSqPowB k a = true := by cases h' : isSqPowB k a <;> simp_all [isLeftId]
            obtain ⟨w, rfl⟩ := (isSqPowB_iff k a).mp ht'
            have hstep : MRew [sqPowRule k] (.ap (sqPow k w) b) b := by
              have h := MRew.root (R := [sqPowRule k]) (List.mem_singleton.mpr rfl)
                (fun n => if n = 0 then w else b)
              simpa [sqPowRule, MagmaTerm.subst, sqPow_subst] using h
            exact hS_nf _ hu b hstep
          simp [op, hnotId, hu]
    have hns_mem : ns ∈ S := List.mem_append_left _ (mem_subterms_self ns)
    have hnt_mem : nt ∈ S := List.mem_append_right _ (mem_subterms_self nt)
    have hseq : s.eval op γ = ns.eval op γ :=
      (derives_iff_valid [sqPowRule k] s ns).mp (derives_of_mrewStar hs.1) M op hMod γ
    have hteq : t.eval op γ = nt.eval op γ :=
      (derives_iff_valid [sqPowRule k] t nt).mp (derives_of_mrewStar ht.1) M op hMod γ
    refine ⟨M, hfinM, op, hMod, γ, ?_⟩
    rw [hseq, hteq, heval ns hns_mem, heval nt hnt_mem]
    intro heq
    exact hne (congrArg Subtype.val (Option.some.inj heq))

/-! ## 2. Associativity, read from left to right -/

def assocRule : MagmaTerm × MagmaTerm := (.ap (.ap (.var 0) (.var 1)) (.var 2), .ap (.var 0) (.ap (.var 1) (.var 2)))

def assocWeight : MagmaTerm → ℕ
  | .var _ => 1
  | .ap a b => 2 * assocWeight a + assocWeight b

theorem assocWeight_pos : ∀ t : MagmaTerm, 1 ≤ assocWeight t
  | .var _ => le_refl 1
  | .ap a b => by
      have ha := assocWeight_pos a
      have hb := assocWeight_pos b
      simp only [assocWeight]; omega

theorem assocWeight_lt_of_mrew {s t : MagmaTerm} (h : MRew [assocRule] s t) :
    assocWeight t < assocWeight s := by
  induction h with
  | root hr σ =>
      simp only [List.mem_singleton] at hr; cases hr
      have h0 := assocWeight_pos (σ 0)
      simp only [assocRule, MagmaTerm.subst, assocWeight]; omega
  | apL _ ih => simp only [assocWeight]; omega
  | apR _ ih => simp only [assocWeight]; omega

/-- Flatten a binary term to its associative word of variable indices. -/
def flattenAssoc : MagmaTerm → List ℕ
  | .var i => [i]
  | .ap a b => flattenAssoc a ++ flattenAssoc b

theorem flattenAssoc_ne_nil : ∀ t : MagmaTerm, flattenAssoc t ≠ []
  | .var _ => List.cons_ne_nil _ _
  | .ap a _ => List.append_ne_nil_of_left_ne_nil (flattenAssoc_ne_nil a) _

def rightAssocOf : List ℕ → MagmaTerm
  | [] => .var 0
  | [i] => .var i
  | i :: j :: rest => .ap (.var i) (rightAssocOf (j :: rest))

theorem flattenAssoc_rightAssocOf : ∀ l : List ℕ, l ≠ [] → flattenAssoc (rightAssocOf l) = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | i :: j :: rest, _ => by
      simp only [rightAssocOf, flattenAssoc, List.singleton_append]
      exact congrArg (i :: ·) (flattenAssoc_rightAssocOf (j :: rest) (List.cons_ne_nil _ _))

theorem rightAssocOf_isNF : ∀ l : List ℕ, IsNF [assocRule] (rightAssocOf l)
  | [] => fun _ h => by
      rcases mrew_single_inv h with ⟨σ, heq, _⟩ | ⟨_, _, _, heq, _, _⟩ | ⟨_, _, _, heq, _, _⟩ <;>
        simp [rightAssocOf, assocRule, MagmaTerm.subst] at heq
  | [_] => fun _ h => by
      rcases mrew_single_inv h with ⟨σ, heq, _⟩ | ⟨_, _, _, heq, _, _⟩ | ⟨_, _, _, heq, _, _⟩ <;>
        simp [rightAssocOf, assocRule, MagmaTerm.subst] at heq
  | i :: j :: rest => fun _ h => by
      rcases mrew_single_inv h with ⟨σ, heq, _⟩ | ⟨a, a', b, heq, _, hL⟩ | ⟨a, b, b', heq, _, hR⟩
      · simp [rightAssocOf, assocRule, MagmaTerm.subst] at heq
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq
        rcases mrew_single_inv hL with ⟨σ, heq', _⟩ | ⟨_, _, _, heq', _, _⟩ | ⟨_, _, _, heq', _, _⟩ <;>
          simp [assocRule, MagmaTerm.subst] at heq'
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq
        exact rightAssocOf_isNF (j :: rest) _ hR

theorem mrewStar_assoc_append : ∀ (l1 l2 : List ℕ), l1 ≠ [] → l2 ≠ [] →
    MRewStar [assocRule] (.ap (rightAssocOf l1) (rightAssocOf l2)) (rightAssocOf (l1 ++ l2))
  | [], _, h1, _ => absurd rfl h1
  | [i], l2, _, h2 => by
      cases l2 with
      | nil => exact absurd rfl h2
      | cons j rest => rfl
  | i :: j :: rest, l2, _, h2 => by
      have hroot : MRew [assocRule]
          (.ap (.ap (.var i) (rightAssocOf (j :: rest))) (rightAssocOf l2))
          (.ap (.var i) (.ap (rightAssocOf (j :: rest)) (rightAssocOf l2))) := by
        have h := MRew.root (R := [assocRule]) (List.mem_singleton.mpr rfl)
          (fun n => match n with | 0 => .var i | 1 => rightAssocOf (j :: rest) | _ => rightAssocOf l2)
        simpa [assocRule, MagmaTerm.subst] using h
      have hrest := mrewStar_assoc_append (j :: rest) l2 (List.cons_ne_nil _ _) h2
      exact ReflTransGen.head hroot (mRewStar_apR hrest)

theorem mrewStar_to_rightAssoc : ∀ t : MagmaTerm, MRewStar [assocRule] t (rightAssocOf (flattenAssoc t))
  | .var _ => .refl
  | .ap a b =>
      have ha := mrewStar_to_rightAssoc a
      have hb := mrewStar_to_rightAssoc b
      ((mRewStar_apL ha).trans (mRewStar_apR hb)).trans
        (mrewStar_assoc_append (flattenAssoc a) (flattenAssoc b)
          (flattenAssoc_ne_nil a) (flattenAssoc_ne_nil b))

theorem flattenAssoc_mrew {s t : MagmaTerm} (h : MRew [assocRule] s t) : flattenAssoc s = flattenAssoc t := by
  induction h with
  | root hr σ =>
      simp only [List.mem_singleton] at hr; cases hr
      simp only [assocRule, MagmaTerm.subst, flattenAssoc, List.append_assoc]
  | apL _ ih => simp [flattenAssoc, ih]
  | apR _ ih => simp [flattenAssoc, ih]

theorem flattenAssoc_mrewStar {s t : MagmaTerm} (h : MRewStar [assocRule] s t) :
    flattenAssoc s = flattenAssoc t := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (flattenAssoc_mrew hs)

/-- Open Convergence of Right-Associativity (`assocRule`, nontrivial critical overlap). -/
theorem assoc_convergent : IsConvergent [assocRule] := by
  refine ⟨InvImage.wf assocWeight Nat.lt_wfRel.wf |>.mono (fun _ _ h => assocWeight_lt_of_mrew h), ?_⟩
  intro a b c hab hac
  refine ⟨rightAssocOf (flattenAssoc a), ?_, ?_⟩
  · rw [flattenAssoc_mrewStar hab]; exact mrewStar_to_rightAssoc b
  · rw [flattenAssoc_mrewStar hac]; exact mrewStar_to_rightAssoc c

/-- A finite model of `assocRule` separates `s` and `t` exactly if their lists of variables differ.
-/
theorem assoc_finSep_iff (s t : MagmaTerm) :
    FinSepM [assocRule] s t ↔ flattenAssoc s ≠ flattenAssoc t := by
  constructor
  · rintro ⟨M, _, op, hM, γ, hne⟩ hfl
    have hd : Derives [assocRule] s t :=
      (convergent_derives_iff_same_nf assoc_convergent
        (mrewStar_to_rightAssoc s) (rightAssocOf_isNF _)
        (mrewStar_to_rightAssoc t) (rightAssocOf_isNF _)).mpr (by rw [hfl])
    exact hne ((derives_iff_valid [assocRule] s t).mp hd M op hM γ)
  · intro hne
    let L := max (flattenAssoc s).length (flattenAssoc t).length
    let V := max (maxVar s) (maxVar t) + 1
    let Word := { w : List (Fin V) // w.length ≤ L }
    have hfinWord : Finite Word := by
      let enc : Word → (Fin L → Option (Fin V)) := fun w i =>
        if h : i.val < w.1.length then some (w.1[i.val]) else none
      have hinj : Function.Injective enc := by
        intro w1 w2 h
        apply Subtype.ext
        have hlen : w1.1.length = w2.1.length := by
          by_contra hne_len
          rcases Nat.lt_or_gt_of_ne hne_len with hlt | hgt
          · have hiL : w1.1.length < L := lt_of_lt_of_le hlt w2.2
            have he := congrFun h ⟨w1.1.length, hiL⟩
            simp [enc, hlt] at he
          · have hiL : w2.1.length < L := lt_of_lt_of_le hgt w1.2
            have he := congrFun h ⟨w2.1.length, hiL⟩
            simp [enc, hgt] at he
        apply List.ext_getElem hlen
        intro i hi1 hi2
        have he := congrFun h ⟨i, lt_of_lt_of_le hi1 w1.2⟩
        simp only [enc, hi1, hi2, ↓reduceDIte] at he
        exact Option.some.inj he
      exact Finite.of_injective enc hinj
    let op : Option Word → Option Word → Option Word := fun a b =>
      match a, b with
      | some u, some v => if h : (u.1 ++ v.1).length ≤ L then some ⟨u.1 ++ v.1, h⟩ else none
      | _, _ => none
    have hMod : MModels op [assocRule] := by
      intro r hr γ
      simp only [List.mem_singleton] at hr; subst hr
      simp only [assocRule, MagmaTerm.eval]
      cases γ 0 with
      | none => simp [op]
      | some u =>
          cases γ 1 with
          | none => simp [op]
          | some v =>
              cases γ 2 with
              | none => simp [op]
              | some w =>
                  simp only [op]
                  by_cases h1 : (u.1 ++ v.1).length ≤ L <;>
                    by_cases h2 : (v.1 ++ w.1).length ≤ L <;>
                    by_cases h3 : (u.1 ++ v.1 ++ w.1).length ≤ L <;>
                    simp_all [List.append_assoc] <;> omega
    let γ : ℕ → Option Word := fun i =>
      if h : i < V then
        if hL : 1 ≤ L then some ⟨[⟨i, h⟩], by simpa using hL⟩ else none
      else none
    have hL1 : 1 ≤ L := by
      have : 1 ≤ (flattenAssoc s).length := by
        cases h : flattenAssoc s with
        | nil => exact absurd h (flattenAssoc_ne_nil s)
        | cons _ _ => simp
      omega
    have hocc : ∀ u : MagmaTerm, ∀ i ∈ flattenAssoc u, varsLt V u → i < V := by
      intro u; induction u with
      | var n => intro i hi hv; simp [flattenAssoc] at hi; subst hi; exact hv
      | ap a b iha ihb =>
          intro i hi ⟨ha, hb⟩; simp [flattenAssoc] at hi
          rcases hi with h1 | h2; exact iha i h1 ha; exact ihb i h2 hb
    have heval : ∀ u : MagmaTerm, (flattenAssoc u).length ≤ L → (hvu : varsLt V u) →
        ∃ h : (flattenAssoc u).length ≤ L,
          u.eval op γ = some ⟨(flattenAssoc u).pmap (fun i hi => ⟨i, hi⟩) (fun i hi => hocc u i hi hvu),
            by simpa using h⟩ := by
      intro u hu hvu
      induction u with
      | var i =>
          have hiV : i < V := hvu
          refine ⟨hu, ?_⟩
          simp [MagmaTerm.eval, γ, hiV, hL1, flattenAssoc]
      | ap a b iha ihb =>
          simp only [flattenAssoc, List.length_append] at hu
          obtain ⟨_, ha⟩ := iha (by omega) hvu.1
          obtain ⟨_, hb⟩ := ihb (by omega) hvu.2
          refine ⟨by simp [flattenAssoc]; omega, ?_⟩
          simp only [MagmaTerm.eval, ha, hb, op]
          rw [dite_eq_left (by simp; omega)]
          congr 1; apply Subtype.ext
          simp [flattenAssoc, List.pmap_append]
    have hvs : varsLt V s := varsLt_mono (by omega) s (varsLt_maxVar s)
    have hvt : varsLt V t := varsLt_mono (by omega) t (varsLt_maxVar t)
    obtain ⟨_, hs_ev⟩ := heval s (Nat.le_max_left _ _) hvs
    obtain ⟨_, ht_ev⟩ := heval t (Nat.le_max_right _ _) hvt
    refine ⟨Option Word, inferInstance, op, hMod, γ, ?_⟩
    rw [hs_ev, ht_ev]
    intro heq
    have hlist := congrArg (fun x : Word => x.1.map Fin.val) (Option.some.inj heq)
    have hmap : ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < V),
        (l.pmap (fun i hi => (⟨i, hi⟩ : Fin V)) hl).map Fin.val = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ih => intro hl; simp [ih]
    simp only [hmap] at hlist
    exact hne hlist

/-! ## 3. Convergent rules without the finite separation property -/

def nrfLHS (k : ℕ) : MagmaTerm :=
  .ap (leftCombU 0 k) (.ap (leftCombU 0 k) (.ap (eVar 0) (.var 1)))

def nrfRule (k : ℕ) : MagmaTerm × MagmaTerm := (nrfLHS k, .var 1)

theorem leftCombU_size_gt_diag (u : ℕ) (σ : ℕ → MagmaTerm) :
    ∀ {k : ℕ}, 1 ≤ k → termSize (MagmaTerm.ap (σ u) (σ u)) < termSize ((leftCombU u k).subst σ)
  | 0, hk => by omega
  | 1, _ => by simp only [leftCombU, eVar, MagmaTerm.subst, termSize]; omega
  | k + 2, _ => by
      have ih := leftCombU_size_gt_diag u σ (k := k + 1) (by omega)
      simp only [leftCombU, eVar, MagmaTerm.subst, termSize] at ih ⊢
      omega

theorem leftCombU_not_diag_of_ge2 (u : ℕ) {k : ℕ} (hk : 2 ≤ k) (σ : ℕ → MagmaTerm) (t : MagmaTerm) :
    (leftCombU u k).subst σ ≠ .ap t t := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  intro h
  simp only [leftCombU, eVar, MagmaTerm.subst, MagmaTerm.ap.injEq] at h
  have heq : (leftCombU u (k' + 1)).subst σ = MagmaTerm.ap (σ u) (σ u) := h.1.trans h.2.symm
  have hgt := leftCombU_size_gt_diag u σ (k := k' + 1) (by omega)
  rw [heq] at hgt
  exact Nat.lt_irrefl _ hgt

theorem leftCombU_ne_nrfLHS {k : ℕ} (hk : 2 ≤ k) (j : ℕ) (σ1 σ2 : ℕ → MagmaTerm) :
    (leftCombU 0 j).subst σ1 ≠ (nrfLHS k).subst σ2 := by
  intro h
  cases j with
  | zero =>
      simp only [leftCombU, eVar, nrfLHS, MagmaTerm.subst, MagmaTerm.ap.injEq] at h
      have h2 := h.1.symm.trans h.2
      have hsz := congrArg termSize h2
      simp only [termSize] at hsz; omega
  | succ j' =>
      simp only [leftCombU, eVar, nrfLHS, MagmaTerm.subst, MagmaTerm.ap.injEq] at h
      have h2 := h.2.1.symm.trans h.2.2
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      simp only [leftCombU, eVar, MagmaTerm.subst, MagmaTerm.ap.injEq] at h2
      have hsz := congrArg termSize h2.1.2
      simp only [termSize] at hsz; omega

theorem nrfLHS_no_proper_overlap {k : ℕ} (hk : 2 ≤ k) {S : MagmaTerm}
    (hsub : StrictSubterm S (nrfLHS k)) (hnv : ∃ a b, S = .ap a b) (σ1 σ2 : ℕ → MagmaTerm) :
    S.subst σ1 ≠ (nrfLHS k).subst σ2 := by
  cases hsub with
  | left _ _ heq => subst heq; exact leftCombU_ne_nrfLHS hk k σ1 σ2
  | right _ _ heq =>
      subst heq; intro h
      simp only [nrfLHS, eVar, MagmaTerm.subst, MagmaTerm.ap.injEq] at h
      exact leftCombU_not_diag_of_ge2 0 hk σ2 (σ1 0) h.2.1.symm
  | inLeft h1 =>
      obtain ⟨j, _, rfl⟩ := leftCombU_subterm_cases 0 k h1 hnv
      exact leftCombU_ne_nrfLHS hk j σ1 σ2
  | inRight h1 =>
      cases h1 with
      | left _ _ heq => subst heq; exact leftCombU_ne_nrfLHS hk k σ1 σ2
      | right _ _ heq =>
          subst heq; intro h
          simp only [nrfLHS, eVar, MagmaTerm.subst, MagmaTerm.ap.injEq] at h
          exact leftCombU_not_diag_of_ge2 0 hk σ2 (σ1 0) h.1.symm
      | inLeft h2 =>
          obtain ⟨j, _, rfl⟩ := leftCombU_subterm_cases 0 k h2 hnv
          exact leftCombU_ne_nrfLHS hk j σ1 σ2
      | inRight h2 =>
          cases h2 with
          | left _ _ heq => subst heq; exact leftCombU_ne_nrfLHS hk 0 σ1 σ2
          | right _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
          | inLeft h3 =>
              cases h3 with
              | left _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
              | right _ _ heq => obtain ⟨a, b, hab⟩ := hnv; rw [hab] at heq; cases heq
              | inLeft h4 => cases h4
              | inRight h4 => cases h4
          | inRight h3 => cases h3

/-- Open Convergence of the Infinite Non-Residually-Finite Family `nrfRule k` (`k ≥ 2`). -/
theorem nrfFam_convergent {k : ℕ} (hk : 2 ≤ k) : IsConvergent [nrfRule k] :=
  singleCollapsing_convergent ⟨_, _, rfl⟩ (by simp [nrfLHS, MagmaTerm.occurs])
    (fun hsub hnv σ1 σ2 => nrfLHS_no_proper_overlap hk hsub hnv σ1 σ2)

def nrfRotLHS (k : ℕ) : MagmaTerm :=
  .ap (eVar 0) (.ap (leftCombU 0 k) (.ap (leftCombU 0 k) (.var 1)))

/-- Every finite model of `nrfRule k` satisfies `nrfRotLHS k ≈ .var 1`, but the two sides are
different normal forms. -/
theorem nrfFam_not_residually_finite {k : ℕ} (hk : 2 ≤ k) :
    IsNF [nrfRule k] (nrfRotLHS k) ∧
    IsNF [nrfRule k] (.var 1) ∧
    nrfRotLHS k ≠ .var 1 ∧
    ¬ Derives [nrfRule k] (nrfRotLHS k) (.var 1) ∧
    ¬ FinSepM [nrfRule k] (nrfRotLHS k) (.var 1) := by
  have hvid : ∀ t : MagmaTerm, t.subst MagmaTerm.var = t := fun t => by
    induction t with | var _ => rfl | ap a b iha ihb => simp [MagmaTerm.subst, iha, ihb]
  have hnf_var : ∀ n, IsNF [nrfRule k] (.var n) := fun n _ h => by
    rcases mrew_single_inv h with ⟨σ, heq, _⟩ | ⟨_, _, _, heq, _, _⟩ | ⟨_, _, _, heq, _, _⟩ <;>
      simp [nrfRule, nrfLHS, MagmaTerm.subst] at heq
  have hnf_comb : ∀ j, IsNF [nrfRule k] (leftCombU 0 j) := by
    intro j; induction j with
    | zero =>
        intro _ h
        rcases mrew_single_inv h with ⟨σ, heq, _⟩ | ⟨_, _, _, heq, _, hL⟩ | ⟨_, _, _, heq, _, hR⟩
        · exact leftCombU_ne_nrfLHS hk 0 MagmaTerm.var σ (by simpa [hvid, nrfRule] using heq)
        · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; exact hnf_var 0 _ hL
        · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; exact hnf_var 0 _ hR
    | succ j ih =>
        intro _ h
        rcases mrew_single_inv h with ⟨σ, heq, _⟩ | ⟨_, _, _, heq, _, hL⟩ | ⟨_, _, _, heq, _, hR⟩
        · exact leftCombU_ne_nrfLHS hk (j + 1) MagmaTerm.var σ (by simpa [hvid, nrfRule] using heq)
        · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; exact ih _ hL
        · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq
          rcases mrew_single_inv hR with ⟨σ, heq', _⟩ | ⟨_, _, _, heq', _, hL'⟩ | ⟨_, _, _, heq', _, hR'⟩
          · exact leftCombU_ne_nrfLHS hk 0 MagmaTerm.var σ (by simpa [hvid, nrfRule, leftCombU] using heq')
          · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq'; exact hnf_var 0 _ hL'
          · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq'; exact hnf_var 0 _ hR'
  have hnf_rot : IsNF [nrfRule k] (nrfRotLHS k) := by
    intro _ h
    rcases mrew_single_inv h with ⟨σ, heq, _⟩ | ⟨_, _, _, heq, _, hL⟩ | ⟨_, _, _, heq, _, hR⟩
    · simp only [nrfRotLHS, nrfRule, nrfLHS, eVar, MagmaTerm.subst, MagmaTerm.ap.injEq] at heq
      exact leftCombU_not_diag_of_ge2 0 hk σ (.var 0) heq.1.symm
    · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq; exact hnf_comb 0 _ hL
    · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq
      rcases mrew_single_inv hR with ⟨σ, heq', _⟩ | ⟨_, _, _, heq', _, hL'⟩ | ⟨_, _, _, heq', _, hR'⟩
      · simp [nrfRule, nrfLHS, eVar, MagmaTerm.subst] at heq'
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq'; exact hnf_comb k _ hL'
      · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq'
        rcases mrew_single_inv hR' with ⟨σ, heq'', _⟩ | ⟨_, _, _, heq'', _, hL''⟩ | ⟨_, _, _, heq'', _, hR''⟩
        · simp [nrfRule, nrfLHS, MagmaTerm.subst] at heq''
        · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq''; exact hnf_comb k _ hL''
        · obtain ⟨rfl, rfl⟩ := MagmaTerm.ap.inj heq''; exact hnf_var 1 _ hR''
  have hne : nrfRotLHS k ≠ .var 1 := fun h => by cases h
  have hnd : ¬ Derives [nrfRule k] (nrfRotLHS k) (.var 1) := fun hd =>
    hne ((convergent_derives_iff_same_nf (nrfFam_convergent hk)
      .refl hnf_rot .refl (hnf_var 1)).mp hd)
  have hnfs : ¬ FinSepM [nrfRule k] (nrfRotLHS k) (.var 1) := by
    rintro ⟨M, hfin, op, hM, γ, hsep⟩
    have _ : Finite M := hfin
    let x := γ 0
    let y := γ 1
    let a := (leftCombU 0 k).eval op (fun _ => x)
    let b := op x x
    let f : M → M := fun z => op a (op a z)
    let g : M → M := fun z => op b z
    have hfg : ∀ z : M, f (g z) = z := by
      intro z
      have h := hM (nrfRule k) (List.mem_singleton.mpr rfl) (fun n => if n = 0 then x else z)
      have hc : ∀ m, (leftCombU 0 m).eval op (fun n => if n = 0 then x else z) =
          (leftCombU 0 m).eval op (fun _ => x) := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [leftCombU, eVar, MagmaTerm.eval, ih]
      simpa [nrfRule, nrfLHS, eVar, MagmaTerm.eval, hc, f, g, a, b] using h
    have hf_surj : Function.Surjective f := fun z => ⟨g z, hfg z⟩
    have hf_inj : Function.Injective f := Finite.injective_iff_surjective.mpr hf_surj
    have hgf : g (f y) = y := hf_inj (by rw [hfg (f y)])
    have hc2 : ∀ m, (leftCombU 0 m).eval op γ = (leftCombU 0 m).eval op (fun _ => x) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [leftCombU, eVar, MagmaTerm.eval, ih, x]
    apply hsep
    simpa [nrfRotLHS, eVar, MagmaTerm.eval, hc2, f, g, a, b, x, y] using hgf
  exact ⟨hnf_rot, hnf_var 1, hne, hnd, hnfs⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.ConvergentRules.DecidableClasses
