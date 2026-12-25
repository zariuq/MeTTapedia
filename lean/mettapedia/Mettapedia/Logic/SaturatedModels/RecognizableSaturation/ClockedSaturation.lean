module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedTerms

/-!
# The clause set a prover stops with, saturated for every deterministic system

`Out S` lists the ground instances of 20 clause schemas and one equation per rule of `S`, each with
the literal selected in the recorded run. The set contains the resolvent "no tree reaches both
outputs" and its clock instances instead of proving them from smaller clauses.

`saturated`: for every system whose rules pass the syntactic test `System.check`, all ground
inferences from this set, under the path order of `ClockedTerms` and this selection, are redundant.
The proof ranges over all ground inferences between all data instances: every overlap position,
self-overlap, orientation and unifier is covered, and no unifier is computed. The rules of `S`
enter only through orthogonality: different left sides clash and none matches an output.

With refutational completeness this yields a model of the clocked theory from the final clause set
alone (`theory_of_saturation`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

local notation "SModels" =>
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Models

/-! ## The clauses -/

noncomputable abbrev eqn (a b : T) : Lit T := Lit.make false a b
noncomputable abbrev ne (a b : T) : Lit T := Lit.make true a b

theorem ne_comm' (a b : T) : ne a b = ne b a := Lit.ext (max_comm _ _) rfl (min_comm _ _)

section Defs

variable (S : System)

/-- The oriented unit equations. -/
inductive Rule : T → T → Prop
  | runz {x : T} (hx : Data x) : Rule (Rn Z x) x
  | runs {t x : T} (ht : Data t) (hx : Data x) : Rule (Rn (Sc t) x) (Rn t (St x))
  | c0 : Rule h0 (H S.out0)
  | c1 : Rule h1 (H S.out1)
  | st0 : Rule (St (H S.out0)) (H S.out0)
  | st1 : Rule (St (H S.out1)) (H S.out1)
  | rn0 {t : T} (ht : Data t) : Rule (Rn t (H S.out0)) (H S.out0)
  | rn1 {t : T} (ht : Data t) : Rule (Rn t (H S.out1)) (H S.out1)
  | mach {r : BPat × BPat} (hr : r ∈ S.rules) {θ : ℕ → T} (hθ : ∀ n, Data (θ n)) :
      Rule (St (pat θ r.1)) (pat θ r.2)

/-- Ground clauses with their selected literal, if any. -/
inductive Out : Clause T → Option (Lit T) → Prop
  | unit {l r : T} (h : Rule S l r) : Out (eqn l r ::ₘ 0) none
  | sep {t x : T} (ht : Data t) (hx : Data x) :
      Out (eqn (Sp x) Tt ::ₘ ne h0 (Rn t x) ::ₘ 0) none
  | dist : Out (ne h0 h1 ::ₘ 0) (some (ne h0 h1))
  | distH : Out (ne (H S.out0) (H S.out1) ::ₘ 0) (some (ne (H S.out0) (H S.out1)))
  | nsep {t x : T} (ht : Data t) (hx : Data x) :
      Out (ne h1 (Rn t x) ::ₘ ne (Sp x) Tt ::ₘ 0) (some (ne h1 (Rn t x)))
  | nsepH {t x : T} (ht : Data t) (hx : Data x) :
      Out (ne (Sp x) Tt ::ₘ ne (H S.out1) (Rn t x) ::ₘ 0) (some (ne (Sp x) Tt))
  | nsepZ {x : T} (hx : Data x) :
      Out (ne (Sp x) Tt ::ₘ ne (H S.out1) x ::ₘ 0) (some (ne (Sp x) Tt))
  | nsepS {t x : T} (ht : Data t) (hx : Data x) :
      Out (ne (Sp x) Tt ::ₘ ne (H S.out1) (Rn t (St x)) ::ₘ 0) (some (ne (Sp x) Tt))
  | nsepOut : Out (ne (Sp (H S.out1)) Tt ::ₘ 0) (some (ne (Sp (H S.out1)) Tt))
  | zr {t x : T} (ht : Data t) (hx : Data x) :
      Out (ne (H S.out1) x ::ₘ ne (H S.out0) (Rn t x) ::ₘ 0) (some (ne (H S.out1) x))
  | rr {t t' x : T} (ht : Data t) (ht' : Data t') (hx : Data x) :
      Out (ne (H S.out1) (Rn t x) ::ₘ ne (H S.out0) (Rn t' x) ::ₘ 0) (some (ne (H S.out1) (Rn t x)))
  | rs {t t' x : T} (ht : Data t) (ht' : Data t') (hx : Data x) :
      Out (ne (H S.out0) (Rn t' x) ::ₘ ne (H S.out1) (Rn t (St x)) ::ₘ 0)
        (some (ne (H S.out0) (Rn t' x)))
  | zs {t x : T} (ht : Data t) (hx : Data x) :
      Out (ne (H S.out0) x ::ₘ ne (H S.out1) (Rn t (St x)) ::ₘ 0) (some (ne (H S.out0) x))

/-- The clause set. -/
def final : Set (Clause T) := {C | ∃ s, Out S C s}

variable {S}

theorem Out.selected {C : Clause T} {L : Lit T} (h : Out S C (some L)) :
    L ∈ C ∧ L.negative = true := by
  cases h <;> exact ⟨Multiset.mem_cons_self _ _, rfl⟩

variable (S)

open Classical in
/-- The selection of the run, as a function on ground clauses. -/
noncomputable def selection : Selection T where
  sel C := if h : ∃ L, Out S C (some L) then some h.choose else none
  mem := by
    intro C L h
    split at h
    · next hex => cases h; exact hex.choose_spec.selected.1
    · cases h
  negative := by
    intro C L h
    split at h
    · next hex => cases h; exact hex.choose_spec.selected.2
    · cases h

variable {S}

theorem out_of_sel {C : Clause T} {L : Lit T} (h : (selection S).sel C = some L) :
    Out S C (some L) := by
  classical
  unfold selection at h
  simp only at h
  split at h
  · next hex => cases h; exact hex.choose_spec
  · cases h

theorem not_out_of_sel {C : Clause T} (h : (selection S).sel C = none) (L : Lit T) :
    ¬ Out S C (some L) := by
  classical
  intro hL
  unfold selection at h
  simp only at h
  split at h
  · cases h
  · next hex => exact hex ⟨L, hL⟩

end Defs

/-! ## Facts about the rules -/

variable {S : System} {M : ℕ}

theorem clash_pat : ∀ (a b : BPat) (θ θ' : ℕ → T), a.clash b = true → pat θ a ≠ pat θ' b
  | .leaf, .pair _ _, _, _, _ => fun h => by cases h
  | .pair _ _, .leaf, _, _, _ => fun h => by cases h
  | .pair a b, .pair a' b', θ, θ', h => fun e => by
      have := P_inj e
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact clash_pat a a' θ θ' h this.1
      · exact clash_pat b b' θ θ' h this.2
  | .var _, _, _, _, h => by simp [BPat.clash] at h
  | .leaf, .var _, _, _, h => by simp [BPat.clash] at h
  | .leaf, .leaf, _, _, h => by simp [BPat.clash] at h
  | .pair _ _, .var _, _, _, h => by simp [BPat.clash] at h

theorem pat_eq_vars (θ θ' : ℕ → T) : ∀ a : BPat, pat θ a = pat θ' a →
    ∀ n, a.occurs n = true → θ n = θ' n
  | .var m, h, n, hn => by
      have : m = n := by simpa [BPat.occurs] using hn
      subst this; exact h
  | .leaf, _, _, hn => by simp [BPat.occurs] at hn
  | .pair a b, h, n, hn => by
      have := P_inj h
      rcases Bool.or_eq_true_iff.mp hn with hn | hn
      · exact pat_eq_vars θ θ' a this.1 n hn
      · exact pat_eq_vars θ θ' b this.2 n hn

theorem pat_congr (θ θ' : ℕ → T) : ∀ a : BPat, (∀ n, a.occurs n = true → θ n = θ' n) →
    pat θ a = pat θ' a
  | .var n, h => h n (by simp [BPat.occurs])
  | .leaf, _ => rfl
  | .pair a b, h => by
      simp only [pat]
      rw [pat_congr θ θ' a fun n hn => h n (by simp [BPat.occurs, hn]),
        pat_congr θ θ' b fun n hn => h n (by simp [BPat.occurs, hn])]

/-- What the syntactic test gives for instances by arbitrary terms. -/
structure Orthogonal (S : System) : Prop where
  vars : ∀ r ∈ S.rules, ∀ n, r.2.occurs n = true → r.1.occurs n = true
  unique : ∀ r ∈ S.rules, ∀ r' ∈ S.rules, ∀ θ θ' : ℕ → T, pat θ r.1 = pat θ' r'.1 →
    pat θ r.2 = pat θ' r'.2
  out0 : ∀ r ∈ S.rules, ∀ θ : ℕ → T, pat θ r.1 ≠ emb S.out0
  out1 : ∀ r ∈ S.rules, ∀ θ : ℕ → T, pat θ r.1 ≠ emb S.out1
  built : ∀ r ∈ S.rules, ∀ n, r.1 ≠ .var n
  ne : S.out0 ≠ S.out1

theorem orthogonal_of_check (h : S.check M = true) : Orthogonal S := by
  simp only [System.check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hvars, hclash⟩, hout⟩, hne⟩ := h
  have vars : ∀ r ∈ S.rules, ∀ n, r.2.occurs n = true → r.1.occurs n = true := by
    intro r hr n hn
    rcases (hvars r hr).2 n (BPat.occurs_lt r.2 (hvars r hr).1 n hn) with h | h
    · rw [hn] at h; exact absurd h (by decide)
    · exact h
  refine ⟨vars, ?_, ?_, ?_, ?_, hne⟩
  · intro r hr r' hr' θ θ' e
    rcases hclash r hr r' hr' with rfl | hc
    · exact pat_congr θ θ' r.2 fun n hn => pat_eq_vars θ θ' r.1 e n (vars r hr n hn)
    · exact absurd e (clash_pat _ _ θ θ' hc)
  · intro r hr θ e
    exact clash_pat _ _ θ θ (hout r hr).1 (by rw [pat_ofTree]; exact e)
  · intro r hr θ e
    exact clash_pat _ _ θ θ (hout r hr).2 (by rw [pat_ofTree]; exact e)
  · intro r hr n hn
    have := (hout r hr).1
    rw [hn] at this
    cases hb : BPat.ofTree S.out0 <;> rw [hb] at this <;> simp [BPat.clash] at this

theorem Rule.data {l r : T} (h : Rule S l r) : Data l ∧ Data r := by
  have hz : Data Z := by show Con.z ≠ Con.tt; decide
  have hh0 : Data h0 := by show Con.h0 ≠ Con.tt; decide
  have hh1 : Data h1 := by show Con.h1 ≠ Con.tt; decide
  cases h with
  | runz hx => exact ⟨data_Rn.mpr ⟨hz, hx⟩, hx⟩
  | runs ht hx => exact ⟨data_Rn.mpr ⟨data_Sc.mpr ht, hx⟩, data_Rn.mpr ⟨ht, data_St.mpr hx⟩⟩
  | c0 => exact ⟨hh0, data_H _⟩
  | c1 => exact ⟨hh1, data_H _⟩
  | st0 => exact ⟨data_St.mpr (data_H _), data_H _⟩
  | st1 => exact ⟨data_St.mpr (data_H _), data_H _⟩
  | rn0 ht => exact ⟨data_Rn.mpr ⟨ht, data_H _⟩, data_H _⟩
  | rn1 ht => exact ⟨data_Rn.mpr ⟨ht, data_H _⟩, data_H _⟩
  | mach hr hθ => exact ⟨data_St.mpr (data_pat hθ _), data_pat hθ _⟩

theorem occ_le (θ : ℕ → T) : ∀ (a : BPat) (n : ℕ), a.occurs n = true → θ n ≤ pat θ a
  | .var m, n, h => by
      have : m = n := by simpa [BPat.occurs] using h
      subst this; exact le_rfl
  | .leaf, _, h => by simp [BPat.occurs] at h
  | .pair a b, n, h => by
      have h1 : pat θ a < P (pat θ a) (pat θ b) :=
        GroundSimplification.subterm (sig := sig) Fn.p ![pat θ a, pat θ b] 0
      have h2 : pat θ b < P (pat θ a) (pat θ b) :=
        GroundSimplification.subterm (sig := sig) Fn.p ![pat θ a, pat θ b] 1
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact (occ_le θ a n h).trans h1.le
      · exact (occ_le θ b n h).trans h2.le

theorem Rule.lt (hS : Orthogonal S) {l r : T} (h : Rule S l r) : r < l := by
  cases h with
  | runz _ => exact lt_Rn_right _ _
  | runs _ _ => exact runs_decreasing _ _
  | c0 => exact H_lt_h0 _
  | c1 => exact H_lt_h1 _
  | st0 => exact lt_St _
  | st1 => exact lt_St _
  | rn0 _ => exact lt_Rn_right _ _
  | rn1 _ => exact lt_Rn_right _ _
  | mach hr hθ =>
    exact pat_lt (f := .step) (by decide) _ fun n hn =>
      (occ_le _ _ n (hS.vars _ hr n hn)).trans_lt (lt_St _)

theorem no_rule_L {r : T} : ¬ Rule S L r := by
  intro h; generalize e : L = l at h; cases h <;> cases e

theorem no_rule_Z {r : T} : ¬ Rule S Z r := by
  intro h; generalize e : Z = l at h; cases h <;> cases e

theorem no_rule_P {a b r : T} : ¬ Rule S (P a b) r := by
  intro h; generalize e : P a b = l at h; cases h <;> cases e

theorem no_rule_Sc {a r : T} : ¬ Rule S (Sc a) r := by
  intro h; generalize e : Sc a = l at h; cases h <;> cases e

theorem rule_h0 {r : T} (h : Rule S h0 r) : r = H S.out0 := by
  generalize e : h0 = l at h
  cases h <;> first | rfl | cases e

theorem rule_h1 {r : T} (h : Rule S h1 r) : r = H S.out1 := by
  generalize e : h1 = l at h
  cases h <;> first | rfl | cases e

theorem rule_Rn {t x r : T} (h : Rule S (Rn t x) r) : (t = Z ∧ r = x) ∨
    (∃ t', t = Sc t' ∧ Data t' ∧ r = Rn t' (St x)) ∨ (x = H S.out0 ∧ r = H S.out0) ∨
      x = H S.out1 ∧ r = H S.out1 := by
  generalize e : Rn t x = l at h
  cases h with
  | runz _ => obtain ⟨rfl, rfl⟩ := Rn_inj e; exact Or.inl ⟨rfl, rfl⟩
  | runs ht _ => obtain ⟨rfl, rfl⟩ := Rn_inj e; exact Or.inr (Or.inl ⟨_, rfl, ht, rfl⟩)
  | rn0 _ => obtain ⟨rfl, rfl⟩ := Rn_inj e; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | rn1 _ => obtain ⟨rfl, rfl⟩ := Rn_inj e; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | c0 => cases e
  | c1 => cases e
  | st0 => cases e
  | st1 => cases e
  | mach _ _ => cases e

theorem rule_St {y r : T} (h : Rule S (St y) r) : (y = H S.out0 ∧ r = H S.out0) ∨
    (y = H S.out1 ∧ r = H S.out1) ∨ ∃ rr ∈ S.rules, ∃ θ : ℕ → T, (∀ n, Data (θ n)) ∧
      y = pat θ rr.1 ∧ r = pat θ rr.2 := by
  generalize e : St y = l at h
  cases h with
  | st0 => exact Or.inl ⟨St_inj e, rfl⟩
  | st1 => exact Or.inr (Or.inl ⟨St_inj e, rfl⟩)
  | mach hr hθ => exact Or.inr (Or.inr ⟨_, hr, _, hθ, St_inj e, rfl⟩)
  | runz _ => cases e
  | runs _ _ => cases e
  | c0 => cases e
  | c1 => cases e
  | rn0 _ => cases e
  | rn1 _ => cases e

/-- Trees contain no left side. -/
theorem emb_normal {l r : T} (h : Rule S l r) : ∀ (t : BTree) (c : Ctx sig), emb t ≠ c.fill l
  | .leaf, c, e => by
      obtain ⟨_, rfl⟩ := fill_const e.symm
      exact no_rule_L h
  | .pair a b, c, e => by
      rcases fill_P e.symm with ⟨_, rfl⟩ | ⟨d, hd, _⟩ | ⟨d, hd, _⟩
      · exact no_rule_P h
      · exact emb_normal h a d hd
      · exact emb_normal h b d hd

theorem emb_ne_St (t : BTree) (y : T) : emb t ≠ St y := by
  cases t <;> intro h <;> cases h

theorem pat_ne_St {S : System} (hS : Orthogonal S) {r : BPat × BPat} (hr : r ∈ S.rules)
    (θ : ℕ → T) (y : T) : pat θ r.1 ≠ St y := by
  intro h
  cases hb : r.1 with
  | var n => exact hS.built r hr n hb
  | leaf => rw [hb] at h; cases h
  | pair a b => rw [hb] at h; cases h

/-- The output values contain no left side. -/
theorem H_normal (hS : Orthogonal S) {o : BTree} (ho : o = S.out0 ∨ o = S.out1) {l r : T}
    (h : Rule S l r) (c : Ctx sig) : H o ≠ c.fill l := by
  intro e
  rcases fill_St e.symm with ⟨_, rfl⟩ | ⟨d, hd, _⟩
  · rcases rule_St h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rr, hr, θ, _, h, _⟩
    · exact emb_ne_St _ _ h
    · exact emb_ne_St _ _ h
    · rcases ho with rfl | rfl
      · exact hS.out0 rr hr θ h.symm
      · exact hS.out1 rr hr θ h.symm
  · exact emb_normal h o d hd

/-- A left side inside an instance of a tree pattern lies inside the value of a variable. -/
theorem pat_overlap {l r : T} (h : Rule S l r) (θ : ℕ → T) : ∀ (a : BPat) (c : Ctx sig),
    pat θ a = c.fill l → ∃ n, a.occurs n = true ∧ ∃ d : Ctx sig, θ n = d.fill l
  | .var n, c, e => ⟨n, by simp [BPat.occurs], c, e⟩
  | .leaf, c, e => by
      obtain ⟨_, rfl⟩ := fill_const e.symm
      exact absurd h no_rule_L
  | .pair a b, c, e => by
      rcases fill_P e.symm with ⟨_, rfl⟩ | ⟨d, hd, _⟩ | ⟨d, hd, _⟩
      · exact absurd h no_rule_P
      · obtain ⟨n, hn, d', hd'⟩ := pat_overlap h θ a d hd
        exact ⟨n, by simp [BPat.occurs, hn], d', hd'⟩
      · obtain ⟨n, hn, d', hd'⟩ := pat_overlap h θ b d hd
        exact ⟨n, by simp [BPat.occurs, hn], d', hd'⟩

theorem pat_le {θ' θ : ℕ → T} (h : ∀ n, θ' n ≤ θ n) : ∀ a : BPat, pat θ' a ≤ pat θ a
  | .var n => h n
  | .leaf => le_rfl
  | .pair a b => app_le_app (sig := sig) Fn.p (a := ![pat θ' a, pat θ' b]) (b := ![pat θ a, pat θ b])
      (Fin.forall_fin_two.mpr ⟨pat_le h a, pat_le h b⟩)

theorem pat_lt_of_occurs {θ' θ : ℕ → T} (h : ∀ n, θ' n ≤ θ n) {n : ℕ} (hn : θ' n < θ n) :
    ∀ a : BPat, a.occurs n = true → pat θ' a < pat θ a
  | .var m, ho => by
      have : m = n := by simpa [BPat.occurs] using ho
      subst this; exact hn
  | .leaf, ho => by simp [BPat.occurs] at ho
  | .pair a b, ho => by
      have each := (Fin.forall_fin_two (p := fun i => ![pat θ' a, pat θ' b] i ≤ ![pat θ a, pat θ b] i)).mpr
        ⟨pat_le h a, pat_le h b⟩
      rcases Bool.or_eq_true_iff.mp ho with ho | ho
      · exact app_lt_app (sig := sig) Fn.p (a := ![pat θ' a, pat θ' b]) (b := ![pat θ a, pat θ b])
          each 0 (pat_lt_of_occurs h hn a ho)
      · exact app_lt_app (sig := sig) Fn.p (a := ![pat θ' a, pat θ' b]) (b := ![pat θ a, pat θ b])
          each 1 (pat_lt_of_occurs h hn b ho)

/-! ## Interpretations -/

section Interpretations

variable (I : Congruence sig)

theorem rel_symm {a b : T} (h : I.rel a b) : I.rel b a := I.equivalence.symm h
theorem rel_trans {a b c : T} (h : I.rel a b) (h' : I.rel b c) : I.rel a c := I.equivalence.trans h h'
theorem rel_refl (a : T) : I.rel a a := I.equivalence.refl a

theorem rel_St {x x' : T} (h : I.rel x x') : I.rel (St x) (St x') := by
  have := I.compatible (.app Fn.step ![x] 0 .hole) h
  simpa only [Ctx.fill, upd_one, St] using this

theorem rel_Sp {x x' : T} (h : I.rel x x') : I.rel (Sp x) (Sp x') := by
  have := I.compatible (.app Fn.sep ![x] 0 .hole) h
  simpa only [Ctx.fill, upd_one, Sp] using this

theorem rel_Sc {x x' : T} (h : I.rel x x') : I.rel (Sc x) (Sc x') := by
  have := I.compatible (.app Fn.s ![x] 0 .hole) h
  simpa only [Ctx.fill, upd_one, Sc] using this

theorem rel_Rn {t t' x x' : T} (h : I.rel t t') (h' : I.rel x x') : I.rel (Rn t x) (Rn t' x') := by
  have e1 := I.compatible (.app Fn.run ![t, x] 0 .hole) h
  have e2 := I.compatible (.app Fn.run ![t', x] 1 .hole) h'
  simp only [Ctx.fill, upd_two_0, upd_two_1] at e1 e2
  exact rel_trans I e1 e2

theorem rel_P {t t' x x' : T} (h : I.rel t t') (h' : I.rel x x') : I.rel (P t x) (P t' x') := by
  have e1 := I.compatible (.app Fn.p ![t, x] 0 .hole) h
  have e2 := I.compatible (.app Fn.p ![t', x] 1 .hole) h'
  simp only [Ctx.fill, upd_two_0, upd_two_1] at e1 e2
  exact rel_trans I e1 e2

theorem rel_pat {θ θ' : ℕ → T} (h : ∀ n, I.rel (θ n) (θ' n)) : ∀ a : BPat, I.rel (pat θ a) (pat θ' a)
  | .var n => h n
  | .leaf => rel_refl I _
  | .pair a b => rel_P I (rel_pat h a) (rel_pat h b)

theorem models_ne {a b : T} {C : Clause T} :
    SModels I.rel (ne a b ::ₘ C) ↔ ¬ I.rel a b ∨ SModels I.rel C := by
  rw [models_cons, Lit.holds_make fun _ _ h => rel_symm I h]; simp

theorem models_eqn {a b : T} {C : Clause T} :
    SModels I.rel (eqn a b ::ₘ C) ↔ I.rel a b ∨ SModels I.rel C := by
  rw [models_cons, Lit.holds_make fun _ _ h => rel_symm I h]; simp

theorem models_nil : ¬ SModels I.rel (0 : Clause T) := not_models_zero _

end Interpretations

/-! ## Comparing clauses -/

theorem ne_lt_ne {a b c d : T} (h : max a b < max c d) : ne a b < ne c d := Lit.lt_of_lhs_lt h

theorem eqn_eq_pos {l r : T} (h : r < l) : eqn l r = Lit.pos l r h.le := Lit.make_false_eq_pos h.le

theorem eqn_lt_ne {l r c d : T} (hr : r < l) (h : l ≤ max c d) : eqn l r < ne c d := by
  rw [eqn_eq_pos hr]
  exact Lit.pos_lt_of_negative rfl h

theorem eqn_lt_eqn {l r c d : T} (hr : r < l) (h : l < max c d) : eqn l r < eqn c d := by
  refine Lit.lt_of_lhs_lt ?_
  rw [Lit.make_lhs, Lit.make_lhs, max_eq_left hr.le]; exact h

theorem lower_all {C D : Clause T} (hD : D ≠ 0) (h : ∀ K ∈ C, ∃ K' ∈ D, K < K') : ClauseLT C D :=
  dm_of_all_below C D hD h

theorem lower_two {K K' : Lit T} {D : Clause T} (h : ∃ J ∈ D, K < J) (h' : ∃ J ∈ D, K' < J) :
    ClauseLT (K ::ₘ K' ::ₘ 0) D := by
  refine lower_all (fun e => ?_) fun J hJ => ?_
  · obtain ⟨J, hJ, _⟩ := h
    rw [e] at hJ; exact Multiset.notMem_zero J hJ
  · rcases Multiset.mem_cons.mp hJ with rfl | hJ
    · exact h
    · rcases Multiset.mem_cons.mp hJ with rfl | hJ
      · exact h'
      · exact absurd hJ (Multiset.notMem_zero J)

theorem lower_one {K : Lit T} {D : Clause T} (h : ∃ J ∈ D, K < J) : ClauseLT (K ::ₘ 0) D := by
  refine lower_all (fun e => ?_) fun J hJ => ?_
  · obtain ⟨J, hJ, _⟩ := h
    rw [e] at hJ; exact Multiset.notMem_zero J hJ
  · rcases Multiset.mem_cons.mp hJ with rfl | hJ
    · exact h
    · exact absurd hJ (Multiset.notMem_zero J)

/-- Replace the first literal by a smaller one. -/
theorem lower_first {K K' A : Lit T} (h : K' < K) : ClauseLT (A ::ₘ K' ::ₘ 0) (K ::ₘ A ::ₘ 0) := by
  have := dm_replace (A ::ₘ 0) (K' ::ₘ 0) K fun y hy => by
    rcases Multiset.mem_cons.mp hy with rfl | hy
    · exact h
    · exact absurd hy (Multiset.notMem_zero y)
  exact this

theorem lower_drop (K A : Lit T) : ClauseLT (A ::ₘ 0) (K ::ₘ A ::ₘ 0) := clauseLT_cons _ K

section Use

variable {I : Congruence sig} {main : Clause T}
  (hyp : ∀ D ∈ lowerSet (final S) main, SModels I.rel D)
include hyp

theorem use_rule {l r : T} (h : Rule S l r) (lt : ∃ J ∈ main, eqn l r < J) :
    I.rel l r := by
  have := hyp _ ⟨⟨_, .unit h⟩, lower_one lt⟩
  rcases (models_eqn I).mp this with h | h
  · exact h
  · exact absurd h (models_nil I)

/-- In a clause with the literal `a ≉ b`, every rule whose left side is at most `a` or `b` may be
used. -/
theorem use_rule_ne (hS : Orthogonal S) {l r a b : T} (h : Rule S l r) (mem : ne a b ∈ main)
    (le : l ≤ max a b) : I.rel l r :=
  use_rule hyp h ⟨_, mem, eqn_lt_ne (h.lt hS) le⟩

theorem use_two {a b c d : T} {s : Option (Lit T)} (h : Out S (ne a b ::ₘ ne c d ::ₘ 0) s)
    (lt : ClauseLT (ne a b ::ₘ ne c d ::ₘ 0) main) : ¬ I.rel a b ∨ ¬ I.rel c d := by
  rcases (models_ne I).mp (hyp _ ⟨⟨_, h⟩, lt⟩) with h | h
  · exact Or.inl h
  · rcases (models_ne I).mp h with h | h
    · exact Or.inr h
    · exact absurd h (models_nil I)

theorem use_distH {a b : T} (mem : ne a b ∈ main) (h0' : H S.out0 < max a b)
    (h1' : H S.out1 < max a b) : ¬ I.rel (H S.out0) (H S.out1) := by
  rcases (models_ne I).mp (hyp _ ⟨⟨_, .distH⟩, lower_one ⟨_, mem, ne_lt_ne (max_lt h0' h1')⟩⟩) with
    h | h
  · exact h
  · exact absurd h (models_nil I)

end Use

/-! ## Premises -/

theorem mem_two {K A B : Lit T} (h : K ∈ A ::ₘ B ::ₘ 0) : K = A ∨ K = B := by
  rcases Multiset.mem_cons.mp h with h | h
  · exact Or.inl h
  · rcases Multiset.mem_cons.mp h with h | h
    · exact Or.inr h
    · exact absurd h (Multiset.notMem_zero K)

/-- A positive literal of a clause without selection. -/
theorem positive_cases {L : Lit T} {C : Clause T} (h : Out S (L ::ₘ C) none)
    (pos : L.negative = false) : (∃ l r, Rule S l r ∧ L = eqn l r ∧ C = 0) ∨
      ∃ t x, Data t ∧ Data x ∧ L = eqn (Sp x) Tt ∧ C = ne h0 (Rn t x) ::ₘ 0 := by
  generalize hM : L ::ₘ C = M' at h
  cases h with
  | unit h =>
    have hL : L ∈ eqn _ _ ::ₘ (0 : Clause T) := hM ▸ Multiset.mem_cons_self L C
    rcases Multiset.mem_cons.mp hL with rfl | hL
    · exact Or.inl ⟨_, _, h, rfl, (Multiset.cons_inj_right _).mp hM⟩
    · exact absurd hL (Multiset.notMem_zero L)
  | sep ht hx =>
    have hL : L ∈ eqn (Sp _) Tt ::ₘ ne h0 (Rn _ _) ::ₘ (0 : Clause T) :=
      hM ▸ Multiset.mem_cons_self L C
    rcases mem_two hL with rfl | rfl
    · exact Or.inr ⟨_, _, ht, hx, rfl, (Multiset.cons_inj_right _).mp hM⟩
    · cases pos

theorem out_of_free {C : Clause T} (h : C ∈ final S) (free : (selection S).sel C = none) :
    Out S C none := by
  obtain ⟨s, hs⟩ := h
  cases s with
  | none => exact hs
  | some L => exact absurd hs (not_out_of_sel free L)

/-- The rule supplied by a side premise. -/
theorem side_cases (hS : Orthogonal S) {l r : T} {D : Clause T} (dec : r < l)
    (h : Lit.pos l r dec.le ::ₘ D ∈ final S)
    (free : (selection S).sel (Lit.pos l r dec.le ::ₘ D) = none) : (Rule S l r ∧ D = 0) ∨
      ∃ t x, Data t ∧ Data x ∧ l = Sp x ∧ r = Tt ∧ D = ne h0 (Rn t x) ::ₘ 0 := by
  rcases positive_cases (out_of_free h free) rfl with ⟨l', r', hr, e, rfl⟩ | ⟨t, x, ht, hx, e, rfl⟩
  · rw [eqn_eq_pos (hr.lt hS)] at e
    obtain rfl : l = l' := congrArg Lit.lhs e
    obtain rfl : r = r' := congrArg Lit.rhs e
    exact Or.inl ⟨hr, rfl⟩
  · rw [eqn_eq_pos (Tt_lt_Sp x)] at e
    exact Or.inr ⟨t, x, ht, hx, congrArg Lit.lhs e, congrArg Lit.rhs e, rfl⟩

/-- An eligible negative literal is the selected one. -/
theorem eligible_cases {L : Lit T} {C : Clause T} (h : L ::ₘ C ∈ final S) (neg : L.negative = true)
    (el : Eligible (selection S) L C) : Out S (L ::ₘ C) (some L) := by
  rcases el with el | ⟨free, top⟩
  · exact out_of_sel el
  · exfalso
    have out := out_of_free h free
    generalize hM : L ::ₘ C = M' at out
    cases out with
    | unit h =>
      have hL : L ∈ eqn _ _ ::ₘ (0 : Clause T) := hM ▸ Multiset.mem_cons_self L C
      rcases Multiset.mem_cons.mp hL with rfl | hL
      · cases neg
      · exact Multiset.notMem_zero L hL
    | @sep t x ht hx =>
      have hL : L ∈ eqn (Sp x) Tt ::ₘ ne h0 (Rn t x) ::ₘ (0 : Clause T) :=
        hM ▸ Multiset.mem_cons_self L C
      rcases mem_two hL with rfl | rfl
      · cases neg
      · have hS' : eqn (Sp x) Tt ∈ ne h0 (Rn t x) ::ₘ C := by
          rw [hM]; exact Multiset.mem_cons_self _ _
        have big : ne h0 (Rn t x) < eqn (Sp x) Tt := by
          refine Lit.lt_of_lhs_lt ?_
          rw [Lit.make_lhs, Lit.make_lhs, max_eq_left (Tt_lt_Sp x).le]
          exact max_lt (data_lt_Sp x _ (by show Con.h0 ≠ Con.tt; decide))
            (data_lt_Sp x _ (data_Rn.mpr ⟨ht, hx⟩))
        rcases Multiset.mem_cons.mp hS' with e | hC
        · exact absurd (congrArg Lit.negative e) (by simp)
        · exact absurd (top _ hC) (not_le.mpr big)

/-! ## The inferences -/

theorem max_of_le {a b : T} (h : a ≤ b) : max a b = b := max_eq_right h

/-- Superposition of one unit equation into another. -/
theorem unit_into_unit (hS : Orthogonal S) {l r l' r' : T} (h : Rule S l r) (h' : Rule S l' r')
    (c : Ctx sig) (at_ : l' = c.fill l) (smaller : eqn l r < eqn l' r') :
    RedundantInference (final S) (eqn l' r' ::ₘ 0) (eqn (c.fill r) r' ::ₘ 0) := by
  have hl := h.lt hS
  have hl' := h'.lt hS
  have rhs_lt : l = l' → r < r' := by
    rintro rfl
    rcases Lit.lt_iff.mp smaller with h | ⟨_, h | ⟨_, h⟩⟩
    · rw [Lit.make_lhs, Lit.make_lhs, max_eq_left hl.le, max_eq_left hl'.le] at h
      exact absurd h (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
    · simpa [Lit.make, min_eq_right hl.le, min_eq_right hl'.le] using h
  intro I hyp
  refine (models_eqn I).mpr (Or.inl ?_)
  -- rules with a left side below `l'` hold in `I`
  have use : ∀ {a b : T}, Rule S a b → a < l' → I.rel a b := fun ha lt =>
    use_rule hyp ha ⟨_, Multiset.mem_cons_self _ _, eqn_lt_eqn (ha.lt hS)
      (by rw [max_eq_left hl'.le]; exact lt)⟩
  have inner : c ≠ .hole → I.rel (c.fill r) l' := fun hc => by
    rw [at_]
    exact I.compatible c (rel_symm I (use h (at_ ▸ c.lt_fill hc l)))
  cases h' with
  | runz hx =>
    rcases fill_Rn at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, _⟩ | ⟨d, hd, hb⟩
    · have := rhs_lt rfl
      rcases rule_Rn h with ⟨_, rfl⟩ | ⟨_, e, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd this (lt_irrefl _)
      · cases e
      · exact absurd this (lt_irrefl _)
      · exact absurd this (lt_irrefl _)
    · obtain ⟨_, rfl⟩ := fill_const hd.symm
      exact absurd h no_rule_Z
    · have lx : l ≤ r' := hd ▸ d.le_fill l
      have step : I.rel (d.fill r) r' := by
        rw [hd]; exact I.compatible d (rel_symm I (use h (lx.trans_lt (lt_Rn_right _ _))))
      have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
      rw [hb]
      exact rel_trans I (use (.runz hx') (Rn_lt_right _ (hd ▸ d.fill_lt_fill hl))) step
  | @runs t x ht hx =>
    rcases fill_Rn at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, hb⟩ | ⟨d, hd, hb⟩
    · have := rhs_lt rfl
      show I.rel r (Rn t (St x))
      have back : ∀ o, x = H o → Rule S (St (H o)) (H o) → Rule S (Rn t (H o)) (H o) →
          I.rel (H o) (Rn t (St x)) := by
        rintro o rfl r1 r2
        refine rel_symm I (rel_trans I (rel_Rn I (rel_refl I t) (use r1 (St_lt_Rn (lt_Rn_right _ _)))) ?_)
        exact use r2 (Rn_lt_left (lt_Sc t) _)
      rcases rule_Rn h with ⟨e, _⟩ | ⟨t', e, _, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
      · cases e
      · obtain rfl := Sc_inj e
        exact absurd this (lt_irrefl _)
      · exact back _ e .st0 (.rn0 ht)
      · exact back _ e .st1 (.rn1 ht)
    · rcases fill_Sc hd.symm with ⟨_, rfl⟩ | ⟨d', hd', hb'⟩
      · exact absurd h no_rule_Sc
      · have lt' : l ≤ t := hd' ▸ d'.le_fill l
        have small : d'.fill r < t := hd' ▸ d'.fill_lt_fill hl
        have step : I.rel (d'.fill r) t := by
          rw [hd']
          exact I.compatible d' (rel_symm I (use h ((lt'.trans_lt (lt_Sc t)).trans (lt_Rn_left _ _))))
        have ht' : Data (d'.fill r) := data_refill d' (hd' ▸ ht) h.data.2
        rw [hb, hb']
        exact rel_trans I (use (.runs ht' hx) (Rn_lt_left (app_lt_app (sig := sig) Fn.s
          (a := ![d'.fill r]) (b := ![t]) (Fin.forall_fin_one.mpr small.le) 0 small) _))
          (rel_Rn I step (rel_refl I _))
    · have lx : l ≤ x := hd ▸ d.le_fill l
      have step : I.rel (d.fill r) x := by
        rw [hd]; exact I.compatible d (rel_symm I (use h (lx.trans_lt (lt_Rn_right _ _))))
      have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
      rw [hb]
      exact rel_trans I (use (.runs ht hx') (Rn_lt_right _ (hd ▸ d.fill_lt_fill hl)))
        (rel_Rn I (rel_refl I t) (rel_St I step))
  | c0 =>
    obtain ⟨rfl, rfl⟩ := fill_const at_.symm
    have := rhs_lt rfl
    rw [rule_h0 h] at this
    exact absurd this (lt_irrefl _)
  | c1 =>
    obtain ⟨rfl, rfl⟩ := fill_const at_.symm
    have := rhs_lt rfl
    rw [rule_h1 h] at this
    exact absurd this (lt_irrefl _)
  | st0 =>
    rcases fill_St at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, _⟩
    · have := rhs_lt rfl
      rcases rule_St h with ⟨_, rfl⟩ | ⟨e, _⟩ | ⟨rr, hr, θ, _, e, _⟩
      · exact absurd this (lt_irrefl _)
      · exact absurd (H_injective e) hS.ne
      · exact absurd e.symm (pat_ne_St hS hr θ _)
    · exact absurd hd (H_normal hS (Or.inl rfl) h d)
  | st1 =>
    rcases fill_St at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, _⟩
    · have := rhs_lt rfl
      rcases rule_St h with ⟨e, _⟩ | ⟨_, rfl⟩ | ⟨rr, hr, θ, _, e, _⟩
      · exact absurd (H_injective e).symm hS.ne
      · exact absurd this (lt_irrefl _)
      · exact absurd e.symm (pat_ne_St hS hr θ _)
    · exact absurd hd (H_normal hS (Or.inr rfl) h d)
  | @rn0 t ht =>
    rcases fill_Rn at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, hb⟩ | ⟨d, hd, _⟩
    · have := rhs_lt rfl
      rcases rule_Rn h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨e, _⟩
      · exact absurd this (lt_irrefl _)
      · exact absurd this (not_lt.mpr (H_lt_Rn _ _ _).le)
      · exact absurd this (lt_irrefl _)
      · exact absurd (H_injective e) hS.ne
    · rw [hb]
      exact use (.rn0 (data_refill d (hd ▸ ht) h.data.2)) (Rn_lt_left (hd ▸ d.fill_lt_fill hl) _)
    · exact absurd hd (H_normal hS (Or.inl rfl) h d)
  | @rn1 t ht =>
    rcases fill_Rn at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, hb⟩ | ⟨d, hd, _⟩
    · have := rhs_lt rfl
      rcases rule_Rn h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨e, _⟩ | ⟨_, rfl⟩
      · exact absurd this (lt_irrefl _)
      · exact absurd this (not_lt.mpr (H_lt_Rn _ _ _).le)
      · exact absurd (H_injective e).symm hS.ne
      · exact absurd this (lt_irrefl _)
    · rw [hb]
      exact use (.rn1 (data_refill d (hd ▸ ht) h.data.2)) (Rn_lt_left (hd ▸ d.fill_lt_fill hl) _)
    · exact absurd hd (H_normal hS (Or.inr rfl) h d)
  | @mach rr hr θ hθ =>
    rcases fill_St at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, hb⟩
    · have := rhs_lt rfl
      rcases rule_St h with ⟨e, _⟩ | ⟨e, _⟩ | ⟨rr', hr', θ', _, e, rfl⟩
      · exact absurd e (pat_ne_St hS hr θ _)
      · exact absurd e (pat_ne_St hS hr θ _)
      · rw [hS.unique rr hr rr' hr' θ θ' e] at this
        exact absurd this (lt_irrefl _)
    · classical
      obtain ⟨n, hn, d', hd'⟩ := pat_overlap h θ rr.1 d hd
      have small : d'.fill r < θ n := hd' ▸ d'.fill_lt_fill hl
      have ll : l < St (pat θ rr.1) :=
        ((hd' ▸ d'.le_fill l : l ≤ θ n).trans (occ_le θ _ n hn)).trans_lt (lt_St _)
      let θ' : ℕ → T := fun m => if m = n then d'.fill r else θ m
      have at_n : θ' n = d'.fill r := ite_eq_left rfl
      have off : ∀ m, m ≠ n → θ' m = θ m := fun m hm => ite_eq_right hm
      have le' : ∀ m, θ' m ≤ θ m := fun m => by
        by_cases hm : m = n
        · subst hm; rw [at_n]; exact small.le
        · rw [off m hm]
      have rel' : ∀ m, I.rel (θ m) (θ' m) := fun m => by
        by_cases hm : m = n
        · subst hm; rw [at_n, hd']; exact I.compatible d' (use h ll)
        · rw [off m hm]; exact rel_refl I _
      have hθ' : ∀ m, Data (θ' m) := fun m => by
        by_cases hm : m = n
        · subst hm; rw [at_n]; exact data_refill d' (hd' ▸ hθ m) h.data.2
        · rw [off m hm]; exact hθ m
      have small' : St (pat θ' rr.1) < St (pat θ rr.1) :=
        St_lt (pat_lt_of_occurs le' (by rw [at_n]; exact small) rr.1 hn)
      rw [hb]
      have e1 : I.rel (d.fill r) (pat θ rr.1) := by
        rw [hd]; exact I.compatible d (rel_symm I (use h ll))
      refine rel_trans I (rel_St I (rel_trans I e1 (rel_pat I rel' rr.1))) ?_
      exact rel_trans I (use (.mach hr hθ') small') (rel_symm I (rel_pat I rel' rr.2))

/-- Superposition of a unit equation into `sep x ∨ h0 ≉ run t x`. -/
theorem unit_into_sep (hS : Orthogonal S) {l r t x : T} (h : Rule S l r) (ht : Data t)
    (hx : Data x) (c : Ctx sig) (at_ : Sp x = c.fill l) :
    RedundantInference (final S) (eqn (Sp x) Tt ::ₘ ne h0 (Rn t x) ::ₘ 0)
      (eqn (c.fill r) Tt ::ₘ ne h0 (Rn t x) ::ₘ 0) := by
  have hl := h.lt hS
  rcases fill_Sp at_.symm with ⟨_, rfl⟩ | ⟨d, hd, hb⟩
  · exact absurd h.data.1 (not_data_Sp x)
  · intro I hyp
    have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
    have small : d.fill r < x := hd ▸ d.fill_lt_fill hl
    have hh0 : Data h0 := by show Con.h0 ≠ Con.tt; decide
    have below : ∀ {a b : T}, Data a → Data b → ne a b < eqn (Sp x) Tt := fun ha hb => by
      refine Lit.lt_of_lhs_lt ?_
      rw [Lit.make_lhs, Lit.make_lhs, max_eq_left (Tt_lt_Sp x).le]
      exact max_lt (data_lt_Sp x _ ha) (data_lt_Sp x _ hb)
    have rule : I.rel l r := use_rule hyp h ⟨_, Multiset.mem_cons_self _ _, eqn_lt_eqn hl
      (by rw [max_eq_left (Tt_lt_Sp x).le]; exact data_lt_Sp x l h.data.1)⟩
    have step : I.rel (d.fill r) x := by rw [hd]; exact I.compatible d (rel_symm I rule)
    have inst := hyp (eqn (Sp (d.fill r)) Tt ::ₘ ne h0 (Rn t (d.fill r)) ::ₘ 0)
      ⟨⟨_, .sep ht hx'⟩, lower_two ⟨_, Multiset.mem_cons_self _ _, eqn_lt_eqn (Tt_lt_Sp _)
        (by rw [max_eq_left (Tt_lt_Sp x).le]; exact Sp_lt small)⟩
        ⟨_, Multiset.mem_cons_self _ _, below hh0 (data_Rn.mpr ⟨ht, hx'⟩)⟩⟩
    rw [hb]
    rcases (models_eqn I).mp inst with e | e
    · exact (models_eqn I).mpr (Or.inl e)
    · refine (models_eqn I).mpr (Or.inr ?_)
      rcases (models_ne I).mp e with e | e
      · exact (models_ne I).mpr (Or.inl fun e' =>
          e (rel_trans I e' (rel_Rn I (rel_refl I t) (rel_symm I step))))
      · exact absurd e (models_nil I)

/-! ### Negative literals -/

theorem models_two (I : Congruence sig) {a b c d : T} :
    SModels I.rel (ne a b ::ₘ ne c d ::ₘ 0) ↔ ¬ (I.rel a b ∧ I.rel c d) := by
  rw [models_ne, models_ne, or_iff_left (models_nil I), not_and_or]

theorem models_single (I : Congruence sig) {a b : T} :
    SModels I.rel (ne a b ::ₘ 0) ↔ ¬ I.rel a b := by
  rw [models_ne, or_iff_left (models_nil I)]

theorem ne_lt_right (a : T) {b b' : T} (h : b' < b) : ne a b' < ne a b := by
  rw [ne_comm' a b', ne_comm' a b]
  exact Lit.make_lt_make true h le_rfl

theorem sp_ne_lt {x x' : T} (h : x' < x) : ne (Sp x') Tt < ne (Sp x) Tt :=
  Lit.make_lt_make true (Sp_lt h) le_rfl

theorem data_ne_lt {a b : T} (ha : Data a) (hb : Data b) (x : T) : ne a b < ne (Sp x) Tt :=
  ne_lt_ne (lt_of_lt_of_le (max_lt (data_lt_Sp x a ha) (data_lt_Sp x b hb)) (le_max_left _ _))

theorem data_h0 : Data h0 := by show Con.h0 ≠ Con.tt; decide
theorem data_h1 : Data h1 := by show Con.h1 ≠ Con.tt; decide
theorem data_Z : Data Z := by show Con.z ≠ Con.tt; decide

theorem swap_mem {A B : Lit T} (h : B ::ₘ A ::ₘ 0 ∈ final S) : A ::ₘ B ::ₘ 0 ∈ final S := by
  rwa [Multiset.cons_swap]

/-- Superposition of a unit equation into the selected negative literal. -/
theorem unit_into_negative (hS : Orthogonal S) {L : Lit T} {C : Clause T} {c : Ctx sig} {l r : T}
    (out : Out S (L ::ₘ C) (some L)) (h : Rule S l r) (at_ : L.lhs = c.fill l)
    (lt : ClauseLT (ne (c.fill r) L.rhs ::ₘ C) (L ::ₘ C)) :
    RedundantInference (final S) (L ::ₘ C) (ne (c.fill r) L.rhs ::ₘ C) := by
  have hl := h.lt hS
  have of_mem : ∀ {M E : Clause T}, E ∈ final S → ClauseLT E M → RedundantInference (final S) M E :=
    fun m lt => Entails.of_mem ⟨m, lt⟩
  generalize hM : L ::ₘ C = M at out lt ⊢
  cases out with
  | dist =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    rw [Lit.make_lhs, max_eq_right h0_lt_h1.le] at at_
    obtain ⟨rfl, rfl⟩ := fill_const at_.symm
    obtain rfl := rule_h1 h
    have hr : (ne h0 h1).rhs = h0 := min_eq_left h0_lt_h1.le
    intro I hyp
    rw [hr]
    refine (models_single I).mpr fun e => ?_
    refine use_distH hyp (Multiset.mem_cons_self _ _) ((H_lt_h0 _).trans_le (le_max_left _ _))
      ((H_lt_h0 _).trans_le (le_max_left _ _)) (rel_symm I (rel_trans I e ?_))
    exact use_rule_ne hyp hS .c0 (Multiset.mem_cons_self _ _) (le_max_left _ _)
  | distH =>
    exfalso
    rw [Lit.make_lhs] at at_
    rcases max_choice (H S.out0) (H S.out1) with e | e <;> rw [e] at at_
    · exact H_normal hS (Or.inl rfl) h c at_
    · exact H_normal hS (Or.inr rfl) h c at_
  | @nsep t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    rw [Lit.make_lhs] at at_
    rcases le_total (Rn t x) h1 with ho | ho
    · have hr : (ne h1 (Rn t x)).rhs = Rn t x := min_eq_right ho
      rw [max_eq_left ho] at at_
      obtain ⟨rfl, rfl⟩ := fill_const at_.symm
      obtain rfl := rule_h1 h
      rw [hr] at lt ⊢
      exact of_mem (swap_mem ⟨_, .nsepH ht hx⟩) lt
    · have hr : (ne h1 (Rn t x)).rhs = h1 := min_eq_left ho
      have ho' : h1 < Rn t x := lt_of_le_of_ne ho (by intro e; cases e)
      rw [max_eq_right ho] at at_
      rw [hr] at lt ⊢
      have rule1 : ∀ {I : Congruence sig}, (∀ D ∈ lowerSet (final S)
          (ne h1 (Rn t x) ::ₘ ne (Sp x) Tt ::ₘ 0), SModels I.rel D) → I.rel h1 (H S.out1) :=
        fun hyp => use_rule_ne hyp hS .c1 (Multiset.mem_cons_self _ _) (le_max_left _ _)
      rcases fill_Rn at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, hb⟩ | ⟨d, hd, hb⟩
      · rcases rule_Rn h with ⟨rfl, rfl⟩ | ⟨t', rfl, ht', rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro I hyp
          refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
          rcases use_two hyp (.nsepZ hx) (lower_first (ne_lt_ne (max_lt
            ((H_lt_h1 _).trans_le (le_max_left _ _))
            ((lt_Rn_right _ _).trans_le (le_max_right _ _))))) with n | n
          · exact n e2
          · exact n (rel_symm I (rel_trans I e1 (rule1 hyp)))
        · intro I hyp
          refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
          rcases use_two hyp (.nsepS ht' hx) (lower_first (ne_lt_ne (max_lt
            ((H_lt_h1 _).trans_le (le_max_left _ _))
            ((runs_decreasing _ _).trans_le (le_max_right _ _))))) with n | n
          · exact n e2
          · exact n (rel_symm I (rel_trans I e1 (rule1 hyp)))
        · intro I hyp
          refine (models_two I).mpr fun ⟨e1, _⟩ => ?_
          exact use_distH hyp (Multiset.mem_cons_self _ _) ((H_lt_h1 _).trans_le (le_max_left _ _))
            ((H_lt_h1 _).trans_le (le_max_left _ _)) (rel_trans I e1 (rule1 hyp))
        · intro I hyp
          refine (models_two I).mpr fun ⟨_, e2⟩ => ?_
          have := hyp (ne (Sp (H S.out1)) Tt ::ₘ 0) ⟨⟨_, .nsepOut⟩, lower_drop _ _⟩
          exact (models_single I).mp this e2
      · rw [hb] at lt ⊢
        rw [ne_comm' _ h1] at lt ⊢
        exact of_mem ⟨_, .nsep (data_refill d (hd ▸ ht) h.data.2) hx⟩ lt
      · intro I hyp
        have small : d.fill r < x := hd ▸ d.fill_lt_fill hl
        have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
        have step : I.rel x (d.fill r) := by
          have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
            (((hd ▸ d.le_fill l : l ≤ x).trans (lt_Rn_right t x).le).trans (le_max_right _ _))
          rw [hd]; exact I.compatible d this
        rw [hb]
        refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
        rcases use_two hyp (.nsep ht hx') (lower_two
          ⟨_, Multiset.mem_cons_self _ _, ne_lt_right _ (Rn_lt_right t small)⟩
          ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), sp_ne_lt small⟩) with n | n
        · exact n (rel_symm I e1)
        · exact n (rel_trans I (rel_symm I (rel_Sp I step)) e2)
  | @nsepH t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    have hr : (ne (Sp x) Tt).rhs = Tt := min_eq_right (Tt_lt_Sp x).le
    rw [Lit.make_lhs, max_eq_left (Tt_lt_Sp x).le] at at_
    rcases fill_Sp at_.symm with ⟨_, rfl⟩ | ⟨d, hd, hb⟩
    · exact absurd h.data.1 (not_data_Sp x)
    · intro I hyp
      have small : d.fill r < x := hd ▸ d.fill_lt_fill hl
      have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
      have step : I.rel x (d.fill r) := by
        have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
          ((data_lt_Sp x l h.data.1).le.trans (le_max_left _ _))
        rw [hd]; exact I.compatible d this
      rw [hb, hr]
      refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
      rcases use_two hyp (.nsepH ht hx') (lower_two ⟨_, Multiset.mem_cons_self _ _, sp_ne_lt small⟩
        ⟨_, Multiset.mem_cons_self _ _, data_ne_lt (data_H _) (data_Rn.mpr ⟨ht, hx'⟩) x⟩) with n | n
      · exact n e1
      · exact n (rel_trans I e2 (rel_Rn I (rel_refl I t) step))
  | @nsepZ x hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    have hr : (ne (Sp x) Tt).rhs = Tt := min_eq_right (Tt_lt_Sp x).le
    rw [Lit.make_lhs, max_eq_left (Tt_lt_Sp x).le] at at_
    rcases fill_Sp at_.symm with ⟨_, rfl⟩ | ⟨d, hd, hb⟩
    · exact absurd h.data.1 (not_data_Sp x)
    · intro I hyp
      have small : d.fill r < x := hd ▸ d.fill_lt_fill hl
      have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
      have step : I.rel x (d.fill r) := by
        have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
          ((data_lt_Sp x l h.data.1).le.trans (le_max_left _ _))
        rw [hd]; exact I.compatible d this
      rw [hb, hr]
      refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
      rcases use_two hyp (.nsepZ hx') (lower_two ⟨_, Multiset.mem_cons_self _ _, sp_ne_lt small⟩
        ⟨_, Multiset.mem_cons_self _ _, data_ne_lt (data_H _) hx' x⟩) with n | n
      · exact n e1
      · exact n (rel_trans I e2 step)
  | @nsepS t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    have hr : (ne (Sp x) Tt).rhs = Tt := min_eq_right (Tt_lt_Sp x).le
    rw [Lit.make_lhs, max_eq_left (Tt_lt_Sp x).le] at at_
    rcases fill_Sp at_.symm with ⟨_, rfl⟩ | ⟨d, hd, hb⟩
    · exact absurd h.data.1 (not_data_Sp x)
    · intro I hyp
      have small : d.fill r < x := hd ▸ d.fill_lt_fill hl
      have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
      have step : I.rel x (d.fill r) := by
        have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
          ((data_lt_Sp x l h.data.1).le.trans (le_max_left _ _))
        rw [hd]; exact I.compatible d this
      rw [hb, hr]
      refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
      rcases use_two hyp (.nsepS ht hx') (lower_two ⟨_, Multiset.mem_cons_self _ _, sp_ne_lt small⟩
        ⟨_, Multiset.mem_cons_self _ _,
          data_ne_lt (data_H _) (data_Rn.mpr ⟨ht, data_St.mpr hx'⟩) x⟩) with n | n
      · exact n e1
      · exact n (rel_trans I e2 (rel_Rn I (rel_refl I t) (rel_St I step)))
  | nsepOut =>
    exfalso
    rw [Lit.make_lhs, max_eq_left (Tt_lt_Sp _).le] at at_
    rcases fill_Sp at_.symm with ⟨_, rfl⟩ | ⟨d, hd, _⟩
    · exact not_data_Sp _ h.data.1
    · exact H_normal hS (Or.inr rfl) h d hd
  | @zr t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    rw [Lit.make_lhs] at at_
    rcases le_total x (H S.out1) with ho | ho
    · rw [max_eq_left ho] at at_
      exact absurd at_ (H_normal hS (Or.inr rfl) h c)
    · have hr : (ne (H S.out1) x).rhs = H S.out1 := min_eq_left ho
      rw [max_eq_right ho] at at_
      intro I hyp
      have small : c.fill r < x := at_ ▸ c.fill_lt_fill hl
      have hx' : Data (c.fill r) := data_refill c (at_ ▸ hx) h.data.2
      have step : I.rel x (c.fill r) := by
        have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
          ((at_ ▸ c.le_fill l : l ≤ x).trans (le_max_right _ _))
        rw [at_]; exact I.compatible c this
      rw [hr]
      refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
      rcases use_two hyp (.zr ht hx') (lower_two ⟨_, Multiset.mem_cons_self _ _, ne_lt_right _ small⟩
        ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          ne_lt_right _ (Rn_lt_right t small)⟩) with n | n
      · exact n (rel_symm I e1)
      · exact n (rel_trans I e2 (rel_Rn I (rel_refl I t) step))
  | @rr t t' x ht ht' hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    have hr : (ne (H S.out1) (Rn t x)).rhs = H S.out1 := min_eq_left (H_lt_Rn _ _ _).le
    rw [Lit.make_lhs, max_eq_right (H_lt_Rn _ _ _).le] at at_
    rw [hr] at lt ⊢
    rcases fill_Rn at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, hb⟩ | ⟨d, hd, hb⟩
    · rcases rule_Rn h with ⟨rfl, rfl⟩ | ⟨t1, rfl, ht1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Ctx.fill_hole, ne_comm' _ (H S.out1)] at lt ⊢
        exact of_mem ⟨_, .zr ht' hx⟩ lt
      · rw [Ctx.fill_hole, ne_comm' _ (H S.out1)] at lt ⊢
        exact of_mem (swap_mem ⟨_, .rs ht1 ht' hx⟩) lt
      · intro I hyp
        refine (models_two I).mpr fun ⟨e1, _⟩ => ?_
        exact use_distH hyp (Multiset.mem_cons_self _ _) ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
          ((H_lt_Rn _ _ _).trans_le (le_max_right _ _)) e1
      · intro I hyp
        refine (models_two I).mpr fun ⟨_, e2⟩ => ?_
        have second := Multiset.mem_cons_of_mem (b := ne (H S.out1) (Rn t (H S.out1)))
          (Multiset.mem_cons_self (ne (H S.out0) (Rn t' (H S.out1))) 0)
        exact use_distH hyp second ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
          ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
          (rel_trans I e2 (use_rule_ne hyp hS (.rn1 ht') second (le_max_right _ _)))
    · rw [hb, ne_comm' _ (H S.out1)] at lt ⊢
      exact of_mem ⟨_, .rr (data_refill d (hd ▸ ht) h.data.2) ht' hx⟩ lt
    · intro I hyp
      have small : d.fill r < x := hd ▸ d.fill_lt_fill hl
      have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
      have step : I.rel x (d.fill r) := by
        have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
          (((hd ▸ d.le_fill l : l ≤ x).trans (lt_Rn_right t x).le).trans (le_max_right _ _))
        rw [hd]; exact I.compatible d this
      rw [hb]
      refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
      rcases use_two hyp (.rr ht ht' hx') (lower_two
        ⟨_, Multiset.mem_cons_self _ _, ne_lt_right _ (Rn_lt_right t small)⟩
        ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          ne_lt_right _ (Rn_lt_right t' small)⟩) with n | n
      · exact n (rel_symm I e1)
      · exact n (rel_trans I e2 (rel_Rn I (rel_refl I t') step))
  | @rs t t' x ht ht' hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    have hr : (ne (H S.out0) (Rn t' x)).rhs = H S.out0 := min_eq_left (H_lt_Rn _ _ _).le
    rw [Lit.make_lhs, max_eq_right (H_lt_Rn _ _ _).le] at at_
    rw [hr] at lt ⊢
    rcases fill_Rn at_.symm with ⟨rfl, rfl⟩ | ⟨d, hd, hb⟩ | ⟨d, hd, hb⟩
    · rcases rule_Rn h with ⟨rfl, rfl⟩ | ⟨t1, rfl, ht1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Ctx.fill_hole, ne_comm' _ (H S.out0)] at lt ⊢
        exact of_mem ⟨_, .zs ht hx⟩ lt
      · rw [Ctx.fill_hole, ne_comm' _ (H S.out0)] at lt ⊢
        exact of_mem (swap_mem ⟨_, .rr ht ht1 (data_St.mpr hx)⟩) lt
      · intro I hyp
        refine (models_two I).mpr fun ⟨_, e2⟩ => ?_
        have second := Multiset.mem_cons_of_mem (b := ne (H S.out0) (Rn t' (H S.out0)))
          (Multiset.mem_cons_self (ne (H S.out1) (Rn t (St (H S.out0)))) 0)
        have r1 := use_rule_ne hyp hS .st0 second ((lt_Rn_right _ _).le.trans (le_max_right _ _))
        have r2 := use_rule_ne hyp hS (.rn0 ht) second
          ((Rn_lt_right t (lt_St _)).le.trans (le_max_right _ _))
        exact use_distH hyp second ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
          ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
          (rel_symm I (rel_trans I e2 (rel_trans I (rel_Rn I (rel_refl I t) r1) r2)))
      · intro I hyp
        refine (models_two I).mpr fun ⟨e1, _⟩ => ?_
        exact use_distH hyp (Multiset.mem_cons_self _ _) ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
          ((H_lt_Rn _ _ _).trans_le (le_max_right _ _)) (rel_symm I e1)
    · rw [hb, ne_comm' _ (H S.out0)] at lt ⊢
      exact of_mem ⟨_, .rs ht (data_refill d (hd ▸ ht') h.data.2) hx⟩ lt
    · intro I hyp
      have small : d.fill r < x := hd ▸ d.fill_lt_fill hl
      have hx' : Data (d.fill r) := data_refill d (hd ▸ hx) h.data.2
      have step : I.rel x (d.fill r) := by
        have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
          (((hd ▸ d.le_fill l : l ≤ x).trans (lt_Rn_right t' x).le).trans (le_max_right _ _))
        rw [hd]; exact I.compatible d this
      rw [hb]
      refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
      rcases use_two hyp (.rs ht ht' hx') (lower_two
        ⟨_, Multiset.mem_cons_self _ _, ne_lt_right _ (Rn_lt_right t' small)⟩
        ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          ne_lt_right _ (Rn_lt_right t (St_lt small))⟩) with n | n
      · exact n (rel_symm I e1)
      · exact n (rel_trans I e2 (rel_Rn I (rel_refl I t) (rel_St I step)))
  | @zs t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    rw [Lit.make_lhs] at at_
    rcases le_total x (H S.out0) with ho | ho
    · rw [max_eq_left ho] at at_
      exact absurd at_ (H_normal hS (Or.inl rfl) h c)
    · have hr : (ne (H S.out0) x).rhs = H S.out0 := min_eq_left ho
      rw [max_eq_right ho] at at_
      intro I hyp
      have small : c.fill r < x := at_ ▸ c.fill_lt_fill hl
      have hx' : Data (c.fill r) := data_refill c (at_ ▸ hx) h.data.2
      have step : I.rel x (c.fill r) := by
        have := use_rule_ne hyp hS h (Multiset.mem_cons_self _ _)
          ((at_ ▸ c.le_fill l : l ≤ x).trans (le_max_right _ _))
        rw [at_]; exact I.compatible c this
      rw [hr]
      refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
      rcases use_two hyp (.zs ht hx') (lower_two ⟨_, Multiset.mem_cons_self _ _, ne_lt_right _ small⟩
        ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          ne_lt_right _ (Rn_lt_right t (St_lt small))⟩) with n | n
      · exact n (rel_symm I e1)
      · exact n (rel_trans I e2 (rel_Rn I (rel_refl I t) (rel_St I step)))

/-- Resolution on `sep`: superposition of `sep x ∨ h0 ≉ run t x` into a selected `¬ sep x`. -/
theorem sep_into_negative (hS : Orthogonal S) {L : Lit T} {C : Clause T} {c : Ctx sig} {t0 x0 : T}
    (out : Out S (L ::ₘ C) (some L)) (ht0 : Data t0) (at_ : L.lhs = c.fill (Sp x0)) :
    RedundantInference (final S) (L ::ₘ C)
      (ne (c.fill Tt) L.rhs ::ₘ (ne h0 (Rn t0 x0) ::ₘ 0 + C)) := by
  have absurd_data : ∀ {a b : T}, Data a → Data b → max a b ≠ c.fill (Sp x0) := by
    intro a b ha hb e
    rcases max_choice a b with h | h <;> rw [h] at e
    · exact not_data_Sp x0 (data_fill c _ (e ▸ ha))
    · exact not_data_Sp x0 (data_fill c _ (e ▸ hb))
  have root : ∀ {x : T}, Data x → max (Sp x) Tt = c.fill (Sp x0) → x0 = x := by
    intro x hx e
    rw [max_eq_left (Tt_lt_Sp x).le] at e
    rcases fill_Sp e.symm with ⟨_, e⟩ | ⟨d, hd, _⟩
    · exact Sp_inj e
    · exact absurd (data_fill d _ (hd ▸ hx)) (not_data_Sp x0)
  generalize hM : L ::ₘ C = M at out ⊢
  have rule0 : ∀ {I : Congruence sig} {x : T} {C : Clause T}, (∀ D ∈ lowerSet (final S)
      (ne (Sp x) Tt ::ₘ C), SModels I.rel D) → I.rel h0 (H S.out0) :=
    fun {I x C} hyp => use_rule_ne hyp hS .c0 (Multiset.mem_cons_self _ _)
      ((data_lt_Sp x _ data_h0).le.trans (le_max_left _ _))
  cases out with
  | dist => exact absurd at_ (absurd_data data_h0 data_h1)
  | distH => exact absurd at_ (absurd_data (data_H _) (data_H _))
  | nsep ht hx => exact absurd at_ (absurd_data data_h1 (data_Rn.mpr ⟨ht, hx⟩))
  | zr ht hx => exact absurd at_ (absurd_data (data_H _) hx)
  | rr ht ht' hx => exact absurd at_ (absurd_data (data_H _) (data_Rn.mpr ⟨ht, hx⟩))
  | rs ht ht' hx => exact absurd at_ (absurd_data (data_H _) (data_Rn.mpr ⟨ht', hx⟩))
  | zs ht hx => exact absurd at_ (absurd_data (data_H _) hx)
  | @nsepH t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    obtain rfl := root hx at_
    intro I hyp
    refine (models_ne I).mpr (Or.inr ?_)
    rw [Multiset.cons_add, zero_add]
    refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
    rcases use_two hyp (.rr ht ht0 hx) (lower_two
      ⟨_, Multiset.mem_cons_self _ _, data_ne_lt (data_H _) (data_Rn.mpr ⟨ht, hx⟩) _⟩
      ⟨_, Multiset.mem_cons_self _ _, data_ne_lt (data_H _) (data_Rn.mpr ⟨ht0, hx⟩) _⟩) with n | n
    · exact n e2
    · exact n (rel_trans I (rel_symm I (rule0 hyp)) e1)
  | @nsepZ x hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    obtain rfl := root hx at_
    intro I hyp
    refine (models_ne I).mpr (Or.inr ?_)
    rw [Multiset.cons_add, zero_add]
    refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
    rcases use_two hyp (.zr ht0 hx) (lower_two
      ⟨_, Multiset.mem_cons_self _ _, data_ne_lt (data_H _) hx _⟩
      ⟨_, Multiset.mem_cons_self _ _, data_ne_lt (data_H _) (data_Rn.mpr ⟨ht0, hx⟩) _⟩) with n | n
    · exact n e2
    · exact n (rel_trans I (rel_symm I (rule0 hyp)) e1)
  | @nsepS t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    obtain rfl := root hx at_
    intro I hyp
    refine (models_ne I).mpr (Or.inr ?_)
    rw [Multiset.cons_add, zero_add]
    refine (models_two I).mpr fun ⟨e1, e2⟩ => ?_
    rcases use_two hyp (.rs ht ht0 hx) (lower_two
      ⟨_, Multiset.mem_cons_self _ _, data_ne_lt (data_H _) (data_Rn.mpr ⟨ht0, hx⟩) _⟩
      ⟨_, Multiset.mem_cons_self _ _,
        data_ne_lt (data_H _) (data_Rn.mpr ⟨ht, data_St.mpr hx⟩) _⟩) with n | n
    · exact n (rel_trans I (rel_symm I (rule0 hyp)) e1)
    · exact n e2
  | nsepOut =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    obtain rfl := root (data_H _) at_
    intro I hyp
    refine (models_ne I).mpr (Or.inr ?_)
    rw [add_zero]
    refine (models_single I).mpr fun e => ?_
    have big : ∀ {a : T}, Data a → a < max (Sp (H S.out1)) Tt := fun ha =>
      (data_lt_Sp _ _ ha).trans_le (le_max_left _ _)
    have r1 := use_rule_ne hyp hS (.rn1 ht0) (Multiset.mem_cons_self _ _)
      (big (data_Rn.mpr ⟨ht0, data_H _⟩)).le
    exact use_distH hyp (Multiset.mem_cons_self _ _) (big (data_H _)) (big (data_H _))
      (rel_trans I (rel_symm I (rule0 hyp)) (rel_trans I e r1))

/-- Equality resolution on the selected literal. -/
theorem resolve_negative (hS : Orthogonal S) {L : Lit T} {C : Clause T}
    (out : Out S (L ::ₘ C) (some L)) (triv : L.rhs = L.lhs) :
    RedundantInference (final S) (L ::ₘ C) C := by
  have same : ∀ {a b : T}, (ne a b).rhs = (ne a b).lhs → a = b := by
    intro a b h
    have h' : min a b = max a b := h
    rcases le_total a b with hab | hab
    · rwa [min_eq_left hab, max_eq_right hab] at h'
    · rw [min_eq_right hab, max_eq_left hab] at h'; exact h'.symm
  generalize hM : L ::ₘ C = M at out ⊢
  cases out with
  | dist => cases same triv
  | distH => exact absurd (H_injective (same triv)) hS.ne
  | nsep ht hx => cases same triv
  | nsepH ht hx => cases same triv
  | nsepZ hx => cases same triv
  | nsepS ht hx => cases same triv
  | nsepOut => cases same triv
  | rr ht ht' hx => cases same triv
  | rs ht ht' hx => cases same triv
  | @zr t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    obtain rfl := same triv
    intro I hyp
    have second := Multiset.mem_cons_of_mem (b := ne (H S.out1) (H S.out1))
      (Multiset.mem_cons_self (ne (H S.out0) (Rn t (H S.out1))) 0)
    refine (models_single I).mpr fun e => ?_
    exact use_distH hyp second ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
      ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
      (rel_trans I e (use_rule_ne hyp hS (.rn1 ht) second (le_max_right _ _)))
  | @zs t x ht hx =>
    obtain rfl := (Multiset.cons_inj_right _).mp hM
    obtain rfl := same triv
    intro I hyp
    have second := Multiset.mem_cons_of_mem (b := ne (H S.out0) (H S.out0))
      (Multiset.mem_cons_self (ne (H S.out1) (Rn t (St (H S.out0)))) 0)
    have r1 := use_rule_ne hyp hS .st0 second ((lt_Rn_right _ _).le.trans (le_max_right _ _))
    have r2 := use_rule_ne hyp hS (.rn0 ht) second
      ((Rn_lt_right t (lt_St _)).le.trans (le_max_right _ _))
    refine (models_single I).mpr fun e => ?_
    exact use_distH hyp second ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
      ((H_lt_Rn _ _ _).trans_le (le_max_right _ _))
      (rel_symm I (rel_trans I e (rel_trans I (rel_Rn I (rel_refl I t) r1) r2)))

/-! ## Saturation -/

/-- **The final clause set of every orthogonal system is saturated.** -/
theorem saturated (hS : Orthogonal S) : SelSaturated (selection S) (final S) := by
  intro side main concl inf sides inMain
  cases inf with
  | @posSup l r D C L c dec sideFree sideMax positive larger strict mainFree mainMax smaller =>
    have hside := sides _ rfl
    rcases positive_cases (out_of_free inMain mainFree) positive with
      ⟨l', r', h', rfl, rfl⟩ | ⟨t, x, ht, hx, rfl, rfl⟩
    · have hl' : (eqn l' r').lhs = l' := max_eq_left (h'.lt hS).le
      have hr' : (eqn l' r').rhs = r' := min_eq_right (h'.lt hS).le
      rcases side_cases hS dec hside sideFree with ⟨h, rfl⟩ | ⟨t, x, _, _, rfl, _, _⟩
      · rw [hr', zero_add]
        exact unit_into_unit hS h h' c (hl'.symm.trans larger) (by rw [eqn_eq_pos dec]; exact smaller)
      · rw [hl'] at larger
        exact absurd (data_fill c _ (larger ▸ h'.data.1)) (not_data_Sp x)
    · have hl' : (eqn (Sp x) Tt).lhs = Sp x := max_eq_left (Tt_lt_Sp x).le
      have hr' : (eqn (Sp x) Tt).rhs = Tt := min_eq_right (Tt_lt_Sp x).le
      rcases side_cases hS dec hside sideFree with ⟨h, rfl⟩ | ⟨t', x', _, _, rfl, rfl, _⟩
      · rw [hr', zero_add]
        exact unit_into_sep hS h ht hx c (hl'.symm.trans larger)
      · exfalso
        rw [hl'] at larger
        rcases fill_Sp larger.symm with ⟨_, e⟩ | ⟨d, hd, _⟩
        · obtain rfl := Sp_inj e
          rw [← eqn_eq_pos dec] at smaller
          exact lt_irrefl _ smaller
        · exact not_data_Sp x' (data_fill d _ (hd ▸ hx))
  | @negSup l r D C L c dec sideFree sideMax negative larger strict eligible =>
    have red := (SelInference.negSup (S := selection S) D C L c dec sideFree sideMax negative larger
      strict eligible).concl_lt
    have out := eligible_cases inMain negative eligible
    rcases side_cases hS dec (sides _ rfl) sideFree with ⟨h, rfl⟩ | ⟨t, x, ht, hx, rfl, rfl, rfl⟩
    · rw [zero_add] at red ⊢
      exact unit_into_negative hS out h larger red
    · exact sep_into_negative hS out ht larger
  | eqRes _ L negative trivial eligible =>
    exact resolve_negative hS (eligible_cases inMain negative eligible) trivial
  | eqFact C L L' positive positive' same strict mainFree mainMax =>
    exfalso
    rcases positive_cases (out_of_free inMain mainFree) positive with
      ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩
    · exact Multiset.cons_ne_zero e
    · have : L' ∈ ne h0 (Rn _ _) ::ₘ (0 : Clause T) := e ▸ Multiset.mem_cons_self L' C
      rcases Multiset.mem_cons.mp this with rfl | h
      · cases positive'
      · exact Multiset.notMem_zero _ h

theorem zero_not_mem : (0 : Clause T) ∉ final S := by
  rintro ⟨s, h⟩
  generalize e : (0 : Clause T) = M at h
  cases h <;> exact absurd e.symm (Multiset.cons_ne_zero)

/-- The candidate model of the saturated set. -/
theorem final_satisfiable (hS : Orthogonal S) :
    ∃ I : Congruence sig, ∀ C ∈ final S, SModels I.rel C :=
  selected_satisfiable (saturated hS) zero_not_mem

/-! ## A model of the clocked theory, read off the final clause set -/

section Model

variable (I : Congruence sig)

def setoid : Setoid {t : T // Data t} where
  r a b := I.rel a.1 b.1
  iseqv := ⟨fun a => rel_refl I a.1, fun h => rel_symm I h, fun h h' => rel_trans I h h'⟩

/-- Data terms modulo the congruence. -/
def quotient : Structure where
  D := Quotient (setoid I)
  l := Quotient.mk (setoid I) ⟨L, by show Con.l ≠ Con.tt; decide⟩
  p := Quotient.map₂ (sa := setoid I) (sb := setoid I) (sc := setoid I)
    (fun a b => ⟨P a.1 b.1, data_P.mpr ⟨a.2, b.2⟩⟩) fun _ _ h _ _ h' => rel_P I h h'
  z := Quotient.mk (setoid I) ⟨Z, data_Z⟩
  s := Quotient.map (sa := setoid I) (sb := setoid I)
    (fun a => ⟨Sc a.1, data_Sc.mpr a.2⟩) fun _ _ h => rel_Sc I h
  h0 := Quotient.mk (setoid I) ⟨h0, data_h0⟩
  h1 := Quotient.mk (setoid I) ⟨h1, data_h1⟩
  step := Quotient.map (sa := setoid I) (sb := setoid I)
    (fun a => ⟨St a.1, data_St.mpr a.2⟩) fun _ _ h => rel_St I h
  run := Quotient.map₂ (sa := setoid I) (sb := setoid I) (sc := setoid I)
    (fun a b => ⟨Rn a.1 b.1, data_Rn.mpr ⟨a.2, b.2⟩⟩) fun _ _ h _ _ h' => rel_Rn I h h'
  sep := Quotient.lift (s := setoid I) (fun a => I.rel (Sp a.1) Tt) fun _ _ h =>
    propext ⟨fun e => rel_trans I (rel_Sp I (rel_symm I h)) e, fun e => rel_trans I (rel_Sp I h) e⟩

theorem quotient_pattern (θ : ℕ → {t : T // Data t}) (a : BPat) :
    pattern (quotient I) (fun n => Quotient.mk (setoid I) (θ n)) a =
      Quotient.mk (setoid I) ⟨pat (fun n => (θ n).1) a, data_pat (fun n => (θ n).2) a⟩ := by
  induction a with
  | var n => rfl
  | leaf => rfl
  | pair a b iha ihb => simp only [pattern, iha, ihb]; rfl

theorem quotient_term (t : BTree) :
    term (quotient I) t = Quotient.mk (setoid I) ⟨emb t, data_emb t⟩ := by
  induction t with
  | leaf => rfl
  | pair a b iha ihb => simp only [term, iha, ihb]; rfl

/-- **Every congruence satisfying the final clauses gives a model of all clocked clauses.** -/
theorem quotient_theory (hI : ∀ C ∈ final S, SModels I.rel C) :
    Theory S ⟨true, true, true⟩ (quotient I) := by
  have unit : ∀ {l r : T}, Rule S l r → I.rel l r := fun h => by
    rcases (models_eqn I).mp (hI _ ⟨_, .unit h⟩) with h | h
    · exact h
    · exact absurd h (models_nil I)
  have u0 := unit .c0
  have u1 := unit .c1
  exact
    { st0 := Quotient.sound (s := setoid I)
        (rel_trans I (rel_trans I (rel_St I u0) (unit .st0)) (rel_symm I u0))
      st1 := Quotient.sound (s := setoid I)
        (rel_trans I (rel_trans I (rel_St I u1) (unit .st1)) (rel_symm I u1))
      rule := by
        intro r hr ρ
        obtain ⟨θ, rfl⟩ : ∃ θ : ℕ → {t : T // Data t}, ρ = fun n => Quotient.mk (setoid I) (θ n) :=
          ⟨fun n => (ρ n).out, funext fun n => ((ρ n).out_eq).symm⟩
        rw [quotient_pattern, quotient_pattern]
        exact Quotient.sound (s := setoid I) (unit (.mach hr fun n => (θ n).2))
      halt0 := by
        rw [quotient_term]; exact Quotient.sound (s := setoid I) (rel_symm I u0)
      halt1 := by
        rw [quotient_term]; exact Quotient.sound (s := setoid I) (rel_symm I u1)
      run0 := by
        rintro ⟨x⟩; exact Quotient.sound (s := setoid I) (unit (.runz x.2))
      runs := by
        rintro ⟨t⟩ ⟨x⟩; exact Quotient.sound (s := setoid I) (unit (.runs t.2 x.2))
      runh0 := by
        rintro ⟨t⟩
        exact Quotient.sound (s := setoid I) (rel_trans I (rel_trans I (rel_Rn I (rel_refl I t.1) u0)
          (unit (.rn0 t.2))) (rel_symm I u0))
      runh1 := by
        rintro ⟨t⟩
        exact Quotient.sound (s := setoid I) (rel_trans I (rel_trans I (rel_Rn I (rel_refl I t.1) u1)
          (unit (.rn1 t.2))) (rel_symm I u1))
      dist := fun _ e =>
        (models_single I).mp (hI _ ⟨_, .dist⟩) (Quotient.exact (s := setoid I) e)
      c1 := by
        rintro _ ⟨t⟩ ⟨x⟩ e
        rcases (models_eqn I).mp (hI _ ⟨_, .sep t.2 x.2⟩) with h | h
        · exact h
        · exact absurd (rel_symm I (Quotient.exact (s := setoid I) e)) ((models_single I).mp h)
      c2 := by
        rintro _ ⟨t⟩ ⟨x⟩ e h
        exact (models_two I).mp (hI _ ⟨_, .nsep t.2 x.2⟩)
          ⟨rel_symm I (Quotient.exact (s := setoid I) e), h⟩ }

end Model

/-- **A model of the full clocked theory from the saturated clause set alone.** -/
theorem theory_of_saturation (hS : Orthogonal S) : ∃ J, Theory S ⟨true, true, true⟩ J := by
  obtain ⟨I, hI⟩ := final_satisfiable hS
  exact ⟨quotient I, quotient_theory I hI⟩

/-! ## The three systems -/

theorem machine_orthogonal : Orthogonal machine := orthogonal_of_check (M := 7) (by decide)
theorem compare_orthogonal : Orthogonal compare := orthogonal_of_check (M := 2) (by decide)
theorem parity_orthogonal : Orthogonal parity := orthogonal_of_check (M := 1) (by decide)

/-- **Equally saturated, differently effective.** The final clause sets of the three systems are
saturated by the same argument. The first theory has a finite model, the second a computable but no
finite one, the third no computable one. -/
theorem same_saturation_different_models :
    (SelSaturated (selection parity) (final parity) ∧
      ∃ I : Structure, Finite I.D ∧ Theory parity ⟨true, true, true⟩ I) ∧
    (SelSaturated (selection compare) (final compare) ∧
      (∃ (I : Structure) (_ : Primcodable I.D),
        Theory compare ⟨true, true, true⟩ I ∧ ComputableModel I) ∧
      ¬ ∃ I : Structure, Finite I.D ∧ Theory compare ⟨true, true, true⟩ I) ∧
    (SelSaturated (selection machine) (final machine) ∧
      (∃ I, Theory machine ⟨true, true, true⟩ I) ∧
      ¬ ∃ (I : Structure) (_ : Primcodable I.D),
        Theory machine ⟨true, true, true⟩ I ∧ ComputableModel I) :=
  ⟨⟨saturated parity_orthogonal, parity_finite⟩, ⟨saturated compare_orthogonal, compare_computable⟩,
    saturated machine_orthogonal, theory_of_saturation machine_orthogonal, machine_no_computable true⟩

#print axioms saturated
#print axioms theory_of_saturation
#print axioms same_saturation_different_models

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
