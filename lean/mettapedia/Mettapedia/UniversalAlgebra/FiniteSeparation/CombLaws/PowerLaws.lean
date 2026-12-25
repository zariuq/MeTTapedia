module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.InvolutiveLaw

/-!
# The one-hole laws `x = x ⋆ y ⋆ ⋯ ⋆ y` (`k` times): decided on all identities

For `k ≥ 1`, the law `L_k : x = (⋯((x ⋆ y) ⋆ y)⋯) ⋆ y` (`k` factors `y`) says that every right
translation has order dividing `k`. It is the right-comb law of the word `yᵏ`; for `k ≥ 3` the
variable `y` occurs at least three times, beyond the quadratic class. For every `k ≥ 1`:

* `derives_iff_red`: `L_k ⊢ s ≈ t` iff `red s = red t`, where `red` deletes `k` consecutive equal
  right factors, bottom-up (proved with the normal-form model);
* `finSep_iff_red`: a finite model of `L_k` separates `s` from `t` iff `red s ≠ red t`. The
  separator consists of the normal forms up to a depth bound; right translation by `b` runs
  through the chain `c, c⋆b, …, c⋆bᵏ⁻¹` (`c` without a trailing `b`) as a `k`-cycle when the whole
  chain fits, and fixes it otherwise;
* `finSep_iff_not_derives`: the finite theory of `L_k` is its equational theory , and finite separation for `L_k` is decidable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.PowerLaws

open Magma Encodings.BinaryConstantFree
open CombLaws.InvolutiveLaw (depth varsLt maxVar allTerms mem_allTerms varsLt_mono varsLt_maxVar)

/-- `c ⋆ b ⋆ ⋯ ⋆ b` (`i` factors). -/
def bpow (c b : MagmaTerm) (i : ℕ) : MagmaTerm := (List.replicate i b).foldl MagmaTerm.ap c

theorem bpow_succ (c b : MagmaTerm) (i : ℕ) : bpow c b (i + 1) = .ap (bpow c b i) b := by
  simp [bpow, List.replicate_succ', List.foldl_append]

/-- The law `L_k`. -/
def powLaw (k : ℕ) : MagmaTerm × MagmaTerm := CombLaws.lawW (List.replicate k (0 : Fin 1))

theorem powLaw_eq (k : ℕ) : powLaw k = (.var 0, bpow (.var 0) (.var 1) k) := by
  simp [powLaw, CombLaws.lawW, CombLaws.comb, bpow, List.map_replicate, CombLaws.yv]

theorem subst_bpow (σ : ℕ → MagmaTerm) (c b : MagmaTerm) : ∀ i, (bpow c b i).subst σ = bpow (c.subst σ) (b.subst σ) i
  | 0 => rfl
  | i + 1 => by rw [bpow_succ, bpow_succ, MagmaTerm.subst, subst_bpow σ c b i]

/-- Length of the trailing run of factors `b`. -/
def run (b : MagmaTerm) : MagmaTerm → ℕ
  | .ap c d => if d = b then run b c + 1 else 0
  | .var _ => 0

/-- What is left after removing the trailing run of factors `b`. -/
def base (b : MagmaTerm) : MagmaTerm → MagmaTerm
  | .ap c d => if d = b then base b c else .ap c d
  | .var n => .var n

theorem bpow_base_run (b : MagmaTerm) : ∀ a : MagmaTerm, bpow (base b a) b (run b a) = a
  | .var _ => rfl
  | .ap c d => by
      by_cases h : d = b
      · subst h
        have e1 : base d (.ap c d) = base d c := by simp [base]
        have e2 : run d (.ap c d) = run d c + 1 := by simp [run]
        rw [e1, e2, bpow_succ, bpow_base_run d c]
      · have e1 : base b (.ap c d) = .ap c d := by simp [base, h]
        have e2 : run b (.ap c d) = 0 := by simp [run, h]
        rw [e1, e2]
        rfl

theorem run_base (b : MagmaTerm) : ∀ a : MagmaTerm, run b (base b a) = 0
  | .var _ => rfl
  | .ap c d => by
      by_cases h : d = b
      · have e1 : base b (.ap c d) = base b c := by simp [base, h]
        rw [e1]
        exact run_base b c
      · have e1 : base b (.ap c d) = .ap c d := by simp [base, h]
        rw [e1]
        simp [run, h]

theorem run_bpow {b c : MagmaTerm} (hc : run b c = 0) : ∀ i, run b (bpow c b i) = i
  | 0 => hc
  | i + 1 => by rw [bpow_succ]; simp [run, run_bpow hc i]

theorem base_of_run_zero {b c : MagmaTerm} (hc : run b c = 0) : base b c = c := by
  cases c with
  | var n => rfl
  | ap c' d =>
      by_cases h : d = b
      · simp [run, h] at hc
      · simp [base, h]

theorem base_bpow {b c : MagmaTerm} (hc : run b c = 0) : ∀ i, base b (bpow c b i) = c
  | 0 => base_of_run_zero hc
  | i + 1 => by rw [bpow_succ]; simp [base, base_bpow hc i]

section Fixed

variable (k : ℕ)

/-- Normal forms: no `k` consecutive equal right factors. -/
def NF : MagmaTerm → Prop
  | .var _ => True
  | .ap a b => NF a ∧ NF b ∧ run b a + 1 < k

/-- Apply `⋆ b` to a reduced `a`, deleting a run of `k` factors `b`. -/
def step (a b : MagmaTerm) : MagmaTerm := if run b a + 1 = k then base b a else .ap a b

/-- The normal form. -/
def red : MagmaTerm → MagmaTerm
  | .var n => .var n
  | .ap a b => step k (red a) (red b)

variable {k}

theorem nf_base {b : MagmaTerm} : ∀ {a : MagmaTerm}, NF k a → NF k (base b a)
  | .var _, h => h
  | .ap c d, h => by
      by_cases e : d = b
      · have e1 : base b (.ap c d) = base b c := by simp [base, e]
        rw [e1]
        exact nf_base h.1
      · have e1 : base b (.ap c d) = .ap c d := by simp [base, e]
        rw [e1]
        exact h

theorem run_lt (hk : 0 < k) {b : MagmaTerm} : ∀ {a : MagmaTerm}, NF k a → run b a < k
  | .var _, _ => hk
  | .ap c d, h => by
      by_cases e : d = b
      · subst e
        have e1 : run d (.ap c d) = run d c + 1 := by simp [run]
        rw [e1]
        exact h.2.2
      · simp [run, e, hk]

theorem step_bpow {b c : MagmaTerm} (hc : run b c = 0) {i : ℕ} (hi : i < k) :
    step k (bpow c b i) b = bpow c b ((i + 1) % k) := by
  unfold step
  rw [run_bpow hc, base_bpow hc]
  by_cases h : i + 1 = k
  · rw [ite_eq_left h, h, Nat.mod_self]
    rfl
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega), bpow_succ]

theorem iterate_step_bpow {b c : MagmaTerm} (hk : 0 < k) (hc : run b c = 0) {i : ℕ} (hi : i < k) :
    ∀ j, (fun x => step k x b)^[j] (bpow c b i) = bpow c b ((i + j) % k)
  | 0 => by simp [Nat.mod_eq_of_lt hi]
  | j + 1 => by
      rw [Function.iterate_succ_apply', iterate_step_bpow hk hc hi j,
        step_bpow hc (Nat.mod_lt _ hk), Nat.mod_add_mod, Nat.add_assoc]

/-- `k` applications of `⋆ b` return a normal form to itself. -/
theorem iterate_step (hk : 0 < k) {a b : MagmaTerm} (ha : NF k a) :
    (fun x => step k x b)^[k] a = a := by
  conv_lhs => rw [← bpow_base_run b a]
  rw [iterate_step_bpow hk (run_base b a) (run_lt hk ha), Nat.add_mod_right,
    Nat.mod_eq_of_lt (run_lt hk ha), bpow_base_run]

theorem nf_bpow {b c : MagmaTerm} (hc : run b c = 0) (hnc : NF k c) (hnb : NF k b) :
    ∀ {i : ℕ}, i < k → NF k (bpow c b i)
  | 0, _ => hnc
  | i + 1, hi => by
      rw [bpow_succ]
      exact ⟨nf_bpow hc hnc hnb (by omega), hnb, by rw [run_bpow hc]; omega⟩

theorem step_nf (hk : 0 < k) {a b : MagmaTerm} (ha : NF k a) (hb : NF k b) : NF k (step k a b) := by
  unfold step
  split_ifs with h
  · exact nf_base ha
  · exact ⟨ha, hb, by have := run_lt hk (b := b) ha; omega⟩

theorem red_nf (hk : 0 < k) : ∀ t : MagmaTerm, NF k (red k t)
  | .var _ => trivial
  | .ap a b => step_nf hk (red_nf hk a) (red_nf hk b)

/-! ## Derivability is equality of normal forms -/

theorem derives_step (a b : MagmaTerm) : Derives [powLaw k] (.ap a b) (step k a b) := by
  unfold step
  split_ifs with h
  · have e : MagmaTerm.ap a b = bpow (base b a) b k := by
      rw [← h, bpow_succ, bpow_base_run]
    rw [e]
    have hax := Derives.ax (E := [powLaw k]) (r := powLaw k) (List.mem_singleton.2 rfl)
      (fun n => if n = 0 then base b a else b)
    have h1 : (powLaw k).1.subst (fun n => if n = 0 then base b a else b) = base b a := by
      rw [powLaw_eq]
      simp [MagmaTerm.subst]
    have h2 : (powLaw k).2.subst (fun n => if n = 0 then base b a else b) =
        bpow (base b a) b k := by
      rw [powLaw_eq]
      simp [subst_bpow, MagmaTerm.subst]
    rw [h1, h2] at hax
    exact Derives.symm hax
  · exact Derives.refl _

theorem derives_red : ∀ t : MagmaTerm, Derives [powLaw k] t (red k t)
  | .var _ => Derives.refl _
  | .ap a b => Derives.trans (Derives.cong (derives_red a) (derives_red b)) (derives_step _ _)

/-- The normal-form model. -/
abbrev NFT (k : ℕ) : Type := {t : MagmaTerm // NF k t}

def nfOp (hk : 0 < k) (a b : NFT k) : NFT k := ⟨step k a.1 b.1, step_nf hk a.2 b.2⟩

theorem iterate_val {α : Type} {p : α → Prop} (f : Subtype p → Subtype p) (g : α → α)
    (hfg : ∀ x, (f x).1 = g x.1) : ∀ (j : ℕ) (x : Subtype p), (f^[j] x).1 = g^[j] x.1
  | 0, _ => rfl
  | j + 1, x => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfg, iterate_val f g hfg j]

/-- The law, evaluated: `k` right translations by the value of `y`. -/
theorem eval_law {M : Type} (op : M → M → M) (γ : ℕ → M) :
    (powLaw k).2.eval op γ = (fun x => op x (γ 1))^[k] (γ 0) := by
  rw [powLaw, CombLaws.lawW, CombLaws.eval_comb, List.map_replicate]
  have := CombLaws.foldl_const op (γ 1) (List.replicate k (0 : Fin 1)) (γ 0)
  rw [List.length_replicate, List.map_replicate] at this
  exact this

theorem nf_models (hk : 0 < k) : MModels (nfOp hk) [powLaw k] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  rw [eval_law]
  show γ 0 = _
  apply Subtype.ext
  rw [iterate_val _ (fun x => step k x (γ 1).1) (fun _ => rfl), iterate_step hk (γ 0).2]

theorem eval_nf (hk : 0 < k) :
    ∀ t : MagmaTerm, (t.eval (nfOp hk) fun n => (⟨.var n, trivial⟩ : NFT k)).1 = red k t
  | .var _ => rfl
  | .ap a b => by
      show step k _ _ = step k (red k a) (red k b)
      rw [eval_nf hk a, eval_nf hk b]

/-- Derivability is decided by normal forms. -/
theorem derives_iff_red (hk : 0 < k) (s t : MagmaTerm) : Derives [powLaw k] s t ↔ red k s = red k t := by
  constructor
  · intro h
    have := sound h (nfOp hk) (nf_models hk) (fun n => ⟨.var n, trivial⟩)
    rw [← eval_nf hk s, ← eval_nf hk t, this]
  · intro h
    exact Derives.trans (derives_red s) (h ▸ Derives.symm (derives_red t))

/-! ## The finite separator -/

theorem depth_bpow_le (c b : MagmaTerm) : ∀ i, depth (bpow c b i) ≤ max (depth c) (depth b) + i
  | 0 => by simp [bpow]
  | i + 1 => by
      rw [bpow_succ]
      have := depth_bpow_le c b i
      simp only [depth]
      omega

theorem depth_bpow_mono (c b : MagmaTerm) {i j : ℕ} (h : i ≤ j) : depth (bpow c b i) ≤ depth (bpow c b j) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [bpow_succ]; simp only [depth]; omega

theorem depth_base_le (b : MagmaTerm) : ∀ a : MagmaTerm, depth (base b a) ≤ depth a
  | .var _ => le_rfl
  | .ap c d => by
      by_cases e : d = b
      · have e1 : base b (.ap c d) = base b c := by simp [base, e]
        rw [e1]
        have := depth_base_le b c
        simp only [depth]
        omega
      · simp [base, e]

theorem varsLt_bpow {B : ℕ} {c b : MagmaTerm} (hc : varsLt B c) (hb : varsLt B b) :
    ∀ i, varsLt B (bpow c b i)
  | 0 => hc
  | i + 1 => by rw [bpow_succ]; exact ⟨varsLt_bpow hc hb i, hb⟩

theorem varsLt_base {B : ℕ} (b : MagmaTerm) : ∀ {a : MagmaTerm}, varsLt B a → varsLt B (base b a)
  | .var _, h => h
  | .ap c d, h => by
      by_cases e : d = b
      · have e1 : base b (.ap c d) = base b c := by simp [base, e]
        rw [e1]
        exact varsLt_base b h.1
      · have e1 : base b (.ap c d) = .ap c d := by simp [base, e]
        rw [e1]
        exact h

theorem varsLt_red {B : ℕ} : ∀ {t : MagmaTerm}, varsLt B t → varsLt B (red k t)
  | .var _, h => h
  | .ap _ _, h => by
      show varsLt B (step k _ _)
      unfold step
      split_ifs
      · exact varsLt_base _ (varsLt_red h.1)
      · exact ⟨varsLt_red h.1, varsLt_red h.2⟩

section Separator

variable (k) (B D : ℕ)

/-- Normal forms of depth at most `D` with variables below `B`. -/
def Box : Set MagmaTerm := {t | t ∈ allTerms B D ∧ NF k t}

theorem box_finite : (Box k B D).Finite :=
  (List.finite_toSet (allTerms B D)).subset fun _ h => h.1

theorem mem_box {t : MagmaTerm} : t ∈ Box k B D ↔ depth t ≤ D ∧ varsLt B t ∧ NF k t := by
  show (t ∈ allTerms B D ∧ NF k t) ↔ _
  rw [mem_allTerms, and_assoc]

variable {k B D}

/-- The chain of `a` under `⋆ b` fits in the box. -/
abbrev Fits (k D : ℕ) (a b : MagmaTerm) : Prop := depth (bpow (base b a) b (k - 1)) ≤ D

theorem step_mem (hk : 0 < k) {a b : MagmaTerm} (ha : a ∈ Box k B D) (hb : b ∈ Box k B D)
    (hf : Fits k D a b) : step k a b ∈ Box k B D := by
  rw [mem_box] at ha hb ⊢
  have hr := run_lt hk (b := b) ha.2.2
  have e : step k a b = bpow (base b a) b ((run b a + 1) % k) := by
    conv_lhs => rw [← bpow_base_run b a]
    exact step_bpow (run_base b a) hr
  refine ⟨?_, ?_, step_nf hk ha.2.2 hb.2.2⟩
  · rw [e]
    exact le_trans (depth_bpow_mono _ _ (by have := Nat.mod_lt (run b a + 1) hk; omega)) hf
  · rw [e]
    exact varsLt_bpow (varsLt_base b ha.2.1) hb.2.1 _

/-- Right translation by `b`: along the chain as a `k`-cycle if the chain fits, else fixed. -/
def boxOp (hk : 0 < k) (a b : Box k B D) : Box k B D :=
  if h : Fits k D a.1 b.1 then ⟨step k a.1 b.1, step_mem hk a.2 b.2 h⟩ else a

theorem boxOp_val (hk : 0 < k) (a b : Box k B D) :
    (boxOp hk a b).1 = if Fits k D a.1 b.1 then step k a.1 b.1 else a.1 := by
  unfold boxOp
  split_ifs <;> rfl

/-- The orbit of `a` under right translation by `b` in the box. -/
theorem iterate_boxOp (hk : 0 < k) (a b : Box k B D) : ∀ j,
    ((fun x => boxOp hk x b)^[j] a).1 =
      if Fits k D a.1 b.1 then bpow (base b.1 a.1) b.1 ((run b.1 a.1 + j) % k) else a.1
  | 0 => by
      have hr := run_lt hk (b := b.1) ((mem_box k B D).1 a.2).2.2
      split_ifs
      · simp [Nat.mod_eq_of_lt hr, bpow_base_run]
      · rfl
  | j + 1 => by
      have ih := iterate_boxOp hk a b j
      rw [Function.iterate_succ_apply', boxOp_val]
      set e := (fun x => boxOp hk x b)^[j] a
      by_cases hf : Fits k D a.1 b.1
      · rw [ite_eq_left hf] at ih ⊢
        have hc := run_base b.1 a.1
        have hfe : Fits k D e.1 b.1 := by
          unfold Fits at hf ⊢
          rw [ih, base_bpow hc]
          exact hf
        rw [ite_eq_left hfe, ih, step_bpow hc (Nat.mod_lt _ hk), Nat.mod_add_mod, Nat.add_assoc]
      · rw [ite_eq_right hf] at ih ⊢
        have : e = a := Subtype.ext ih
        rw [this, ite_eq_right hf]

theorem box_models (hk : 0 < k) : MModels (boxOp (B := B) (D := D) hk) [powLaw k] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  rw [eval_law]
  show γ 0 = _
  apply Subtype.ext
  rw [iterate_boxOp hk (γ 0) (γ 1) k]
  have hr := run_lt hk (b := (γ 1).1) ((mem_box k B D).1 (γ 0).2).2.2
  split_ifs
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr, bpow_base_run]
  · rfl

theorem var_mem_box {n : ℕ} (h : n < B) : MagmaTerm.var n ∈ Box k B D :=
  (mem_box k B D).2 ⟨by simp [depth], h, trivial⟩

/-- The assignment sending variable `n` to itself (to `x₀` outside the box). -/
def boxVar (hB : 0 < B) (n : ℕ) : Box k B D :=
  if h : n < B then ⟨.var n, var_mem_box h⟩ else ⟨.var 0, var_mem_box hB⟩

/-- Normal forms of depth at most `D₀` evaluate to themselves when `D₀ + k ≤ D`. -/
theorem eval_box (hk : 0 < k) (hB : 0 < B) {D₀ : ℕ} (hD : D₀ + k ≤ D) :
    ∀ t : MagmaTerm, depth t ≤ D₀ → varsLt B t → NF k t →
      (t.eval (boxOp hk) (boxVar (k := k) (D := D) hB)).1 = t
  | .var n, _, hv, _ => by
      have hv' : n < B := hv
      simp [MagmaTerm.eval, boxVar, hv']
  | .ap a b, hd, hv, hn => by
      have hda : depth a + 1 ≤ D₀ := by simp only [depth] at hd; omega
      have hdb : depth b + 1 ≤ D₀ := by simp only [depth] at hd; omega
      have ea := eval_box hk hB hD a (by omega) hv.1 hn.1
      have eb := eval_box hk hB hD b (by omega) hv.2 hn.2.1
      show (boxOp hk (a.eval (boxOp hk) (boxVar hB)) (b.eval (boxOp hk) (boxVar hB))).1 = _
      rw [boxOp_val, ea, eb]
      have hfit : Fits k D a b := by
        unfold Fits
        have h1 := depth_bpow_le (base b a) b (k - 1)
        have h2 := depth_base_le b a
        omega
      have hstep : step k a b = .ap a b := by
        unfold step
        rw [ite_eq_right (show ¬ (run b a + 1 = k) by have := hn.2.2; omega)]
      rw [ite_eq_left hfit, hstep]

end Separator

/-- Finite separation for `L_k` is decided by normal forms. -/
theorem finSep_iff_red (hk : 0 < k) (s t : MagmaTerm) : FinSepM [powLaw k] s t ↔ red k s ≠ red k t := by
  constructor
  · rintro ⟨M, _, op, hM, γ, hne⟩ h
    exact hne (sound ((derives_iff_red hk s t).2 h) op hM γ)
  · intro hne
    let B := max (maxVar s) (maxVar t) + 1
    let D₀ := max (depth (red k s)) (depth (red k t))
    let D := D₀ + k
    have hB : 0 < B := Nat.succ_pos _
    have vs : varsLt B (red k s) := varsLt_red (varsLt_mono (by simp [B]) (varsLt_maxVar s))
    have vt : varsLt B (red k t) := varsLt_red (varsLt_mono (by simp [B]) (varsLt_maxVar t))
    have : Finite (Box k B D) := (box_finite k B D).to_subtype
    refine ⟨Box k B D, inferInstance, boxOp hk, box_models hk, boxVar hB, fun h => hne ?_⟩
    have es := sound (derives_red s) (boxOp hk) (box_models hk) (boxVar (k := k) (D := D) hB)
    have et := sound (derives_red t) (boxOp hk) (box_models hk) (boxVar (k := k) (D := D) hB)
    rw [es, et] at h
    have := congrArg Subtype.val h
    rwa [eval_box hk hB le_rfl (red k s) (le_max_left _ _) vs (red_nf hk s),
      eval_box hk hB le_rfl (red k t) (le_max_right _ _) vt (red_nf hk t)] at this

/-- The law `L_k` has the finite separation property. -/
theorem finSep_iff_not_derives (hk : 0 < k) (s t : MagmaTerm) :
    FinSepM [powLaw k] s t ↔ ¬ Derives [powLaw k] s t := by
  rw [finSep_iff_red hk, derives_iff_red hk]

/-- Finite separation for `L_k` is decidable: compare normal forms. -/
def finSepDecidable (hk : 0 < k) (s t : MagmaTerm) : Decidable (FinSepM [powLaw k] s t) :=
  decidable_of_iff _ (finSep_iff_red hk s t).symm

end Fixed

/-- Example (`k = 3`): `((x ⋆ y) ⋆ y) ⋆ z` and `x ⋆ z` are separated in a finite model of
`x = ((x ⋆ y) ⋆ y) ⋆ y`, while `(((x ⋆ z) ⋆ y) ⋆ y) ⋆ y` and `x ⋆ z` are not. -/
theorem example_sep3 :
    FinSepM [powLaw 3] (.ap (.ap (.ap (.var 0) (.var 1)) (.var 1)) (.var 2)) (.ap (.var 0) (.var 2)) :=
  (finSep_iff_red (by omega) _ _).2 (by decide)

theorem example_not_sep3 :
    ¬ FinSepM [powLaw 3] (.ap (.ap (.ap (.ap (.var 0) (.var 2)) (.var 1)) (.var 1)) (.var 1))
      (.ap (.var 0) (.var 2)) :=
  fun h => (finSep_iff_red (by omega) _ _).1 h (by decide)

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.PowerLaws
