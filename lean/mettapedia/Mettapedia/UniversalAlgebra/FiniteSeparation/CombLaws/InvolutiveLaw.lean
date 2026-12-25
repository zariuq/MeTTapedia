module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.Basics
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryConstantFree

/-!
# The one-hole law `x = (x ⋆ y) ⋆ y`: decided on all identities

Right translations are involutions. This is `L_w` for `w = y y`, the simplest quadratic
right-comb law, and here everything is proved for **all** identities, not only right combs:

* `derives_iff_red`: `s ≈ t` is derivable iff `red s = red t`, where `red` deletes every
  `(c ⋆ b) ⋆ b ↦ c` bottom-up (the normal-form model);
* `finSep_iff_red`: a finite model separates `s` from `t` iff `red s ≠ red t`; the separator is the
  set of normal forms up to a depth bound, where right translation by `b` pairs `a` with `a ⋆ b`
  when that fits and fixes `a` otherwise (an involution);
* `finSep_iff_not_derives`: the finite theory of the law is its equational theory, and `finSepDecidable`: finite separation is decided
  by comparing normal forms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.InvolutiveLaw

open Magma Encodings.BinaryConstantFree

/-- The law `x = (x ⋆ y) ⋆ y`. -/
def invLaw : MagmaTerm × MagmaTerm := (.var 0, .ap (.ap (.var 0) (.var 1)) (.var 1))

/-- It is the right-comb law of the word `y y`. -/
theorem invLaw_eq : invLaw = CombLaws.lawW [(0 : Fin 1), 0] := rfl

def lastArg : MagmaTerm → Option MagmaTerm
  | .var _ => none
  | .ap _ d => some d

/-- Apply `⋆ b` to a reduced `a`, cancelling `(c ⋆ b) ⋆ b`. -/
def step (a b : MagmaTerm) : MagmaTerm :=
  match a with
  | .ap c d => if d = b then c else .ap (.ap c d) b
  | .var n => .ap (.var n) b

/-- The normal form. -/
def red : MagmaTerm → MagmaTerm
  | .var n => .var n
  | .ap a b => step (red a) (red b)

/-- No subterm `(c ⋆ b) ⋆ b`. -/
def NF : MagmaTerm → Prop
  | .var _ => True
  | .ap a b => NF a ∧ NF b ∧ lastArg a ≠ some b

def depth : MagmaTerm → ℕ
  | .var _ => 0
  | .ap a b => max (depth a) (depth b) + 1

def varsLt (B : ℕ) : MagmaTerm → Prop
  | .var n => n < B
  | .ap a b => varsLt B a ∧ varsLt B b

def maxVar : MagmaTerm → ℕ
  | .var n => n
  | .ap a b => max (maxVar a) (maxVar b)

/-! ## The reduction step -/

@[simp] theorem step_ap_self (c d : MagmaTerm) : step (.ap c d) d = c := by simp [step]

theorem step_ap_ne {c d b : MagmaTerm} (h : d ≠ b) : step (.ap c d) b = .ap (.ap c d) b := by
  simp [step, h]

@[simp] theorem step_var (n : ℕ) (b : MagmaTerm) : step (.var n) b = .ap (.var n) b := rfl

theorem step_nf {a b : MagmaTerm} (ha : NF a) (hb : NF b) : NF (step a b) := by
  cases a with
  | var n => exact ⟨trivial, hb, by simp [lastArg]⟩
  | ap c d =>
      by_cases h : d = b
      · subst h
        rw [step_ap_self]
        exact ha.1
      · rw [step_ap_ne h]
        exact ⟨ha, hb, by simp [lastArg, h]⟩

theorem red_nf : ∀ t : MagmaTerm, NF (red t)
  | .var _ => trivial
  | .ap a b => step_nf (red_nf a) (red_nf b)

theorem step_of_not_last {a b : MagmaTerm} (h : lastArg a ≠ some b) : step a b = .ap a b := by
  cases a with
  | var n => rfl
  | ap c d => exact step_ap_ne fun e => h (by simp [lastArg, e])

/-- Applying `⋆ b` twice to a normal form returns it. -/
theorem step_twice {a b : MagmaTerm} (ha : NF a) : step (step a b) b = a := by
  cases a with
  | var n => simp [step]
  | ap c d =>
      by_cases h : d = b
      · subst h
        rw [step_ap_self, step_of_not_last ha.2.2]
      · rw [step_ap_ne h, step_ap_self]

theorem depth_step_le {a b : MagmaTerm} : depth (step a b) ≤ max (depth a) (depth b) + 1 := by
  cases a with
  | var n => simp [depth]
  | ap c d =>
      by_cases h : d = b
      · subst h
        rw [step_ap_self]
        simp only [depth]
        omega
      · rw [step_ap_ne h]
        simp [depth]

theorem varsLt_step {B : ℕ} {a b : MagmaTerm} (ha : varsLt B a) (hb : varsLt B b) :
    varsLt B (step a b) := by
  cases a with
  | var n => exact ⟨ha, hb⟩
  | ap c d =>
      by_cases h : d = b
      · subst h
        rw [step_ap_self]
        exact ha.1
      · rw [step_ap_ne h]
        exact ⟨ha, hb⟩

theorem varsLt_red {B : ℕ} : ∀ {t : MagmaTerm}, varsLt B t → varsLt B (red t)
  | .var _, h => h
  | .ap _ _, h => varsLt_step (varsLt_red h.1) (varsLt_red h.2)

theorem varsLt_mono {B B' : ℕ} (hB : B ≤ B') : ∀ {t : MagmaTerm}, varsLt B t → varsLt B' t
  | .var _, h => lt_of_lt_of_le h hB
  | .ap _ _, h => ⟨varsLt_mono hB h.1, varsLt_mono hB h.2⟩

theorem varsLt_maxVar : ∀ t : MagmaTerm, varsLt (maxVar t + 1) t
  | .var n => Nat.lt_succ_self n
  | .ap a b => ⟨varsLt_mono (by simp [maxVar]) (varsLt_maxVar a),
      varsLt_mono (by simp [maxVar]) (varsLt_maxVar b)⟩

/-! ## Derivability is equality of normal forms -/

theorem derives_step (a b : MagmaTerm) : Derives [invLaw] (.ap a b) (step a b) := by
  cases a with
  | var n => exact Derives.refl _
  | ap c d =>
      by_cases h : d = b
      · subst h
        rw [step_ap_self]
        have := Derives.ax (E := [invLaw]) (r := invLaw) (List.mem_singleton.2 rfl)
          (fun k => if k = 0 then c else d)
        exact Derives.symm (by simpa [invLaw, MagmaTerm.subst] using this)
      · rw [step_ap_ne h]
        exact Derives.refl _

theorem derives_red : ∀ t : MagmaTerm, Derives [invLaw] t (red t)
  | .var _ => Derives.refl _
  | .ap a b => Derives.trans (Derives.cong (derives_red a) (derives_red b)) (derives_step _ _)

/-- The normal-form model. -/
def NFT : Type := {t : MagmaTerm // NF t}

def nfOp (a b : NFT) : NFT := ⟨step a.1 b.1, step_nf a.2 b.2⟩

theorem nf_models : MModels nfOp [invLaw] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  exact Subtype.ext (step_twice (γ 0).2).symm

theorem eval_nf : ∀ t : MagmaTerm, (t.eval nfOp fun n => (⟨.var n, trivial⟩ : NFT)).1 = red t
  | .var _ => rfl
  | .ap a b => by
      show step _ _ = step (red a) (red b)
      rw [eval_nf a, eval_nf b]

/-- Derivability is decided by normal forms. -/
theorem derives_iff_red (s t : MagmaTerm) : Derives [invLaw] s t ↔ red s = red t := by
  constructor
  · intro h
    have := sound h nfOp nf_models (fun n => ⟨.var n, trivial⟩)
    rw [← eval_nf s, ← eval_nf t, this]
  · intro h
    exact Derives.trans (derives_red s) (h ▸ Derives.symm (derives_red t))

/-! ## The finite separator -/

/-- All terms of depth at most `D` with variables below `B`. -/
def allTerms (B : ℕ) : ℕ → List MagmaTerm
  | 0 => (List.range B).map MagmaTerm.var
  | D + 1 => (List.range B).map MagmaTerm.var ++
      (allTerms B D).flatMap fun a => (allTerms B D).map fun b => .ap a b

theorem mem_allTerms (B : ℕ) : ∀ (D : ℕ) (t : MagmaTerm), t ∈ allTerms B D ↔ depth t ≤ D ∧ varsLt B t
  | 0, .var n => by simp [allTerms, depth, varsLt]
  | 0, .ap a b => by simp [allTerms, depth]
  | D + 1, .var n => by simp [allTerms, depth, varsLt]
  | D + 1, .ap a b => by
      simp only [allTerms, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
        reduceCtorEq, and_false, exists_false, false_or, MagmaTerm.ap.injEq]
      constructor
      · rintro ⟨a', ha', b', hb', rfl, rfl⟩
        rw [mem_allTerms B D] at ha' hb'
        exact ⟨by simp only [depth]; omega, ha'.2, hb'.2⟩
      · rintro ⟨hd, ha, hb⟩
        simp only [depth] at hd
        exact ⟨a, (mem_allTerms B D a).2 ⟨by omega, ha⟩, b,
          (mem_allTerms B D b).2 ⟨by omega, hb⟩, rfl, rfl⟩

section Separator

variable (B D : ℕ)

/-- Normal forms of depth at most `D` with variables below `B`. -/
def Box : Set MagmaTerm := {t | t ∈ allTerms B D ∧ NF t}

theorem box_finite : (Box B D).Finite :=
  (List.finite_toSet (allTerms B D)).subset fun _ h => h.1

theorem mem_box {t : MagmaTerm} : t ∈ Box B D ↔ depth t ≤ D ∧ varsLt B t ∧ NF t := by
  show (t ∈ allTerms B D ∧ NF t) ↔ _
  rw [mem_allTerms, and_assoc]

theorem var_mem_box {n : ℕ} (h : n < B) : MagmaTerm.var n ∈ Box B D :=
  (mem_box B D).2 ⟨by simp [depth], h, trivial⟩

/-- Right translation by `b`: `a ↦ a ⋆ b` reduced, when it fits in the box; otherwise `a`. -/
def boxOp (a b : Box B D) : Box B D :=
  if h : depth (step a.1 b.1) ≤ D then
    ⟨step a.1 b.1, (mem_box B D).2 ⟨h, varsLt_step ((mem_box B D).1 a.2).2.1
      ((mem_box B D).1 b.2).2.1, step_nf ((mem_box B D).1 a.2).2.2 ((mem_box B D).1 b.2).2.2⟩⟩
  else a

theorem boxOp_val (a b : Box B D) :
    (boxOp B D a b).1 = if depth (step a.1 b.1) ≤ D then step a.1 b.1 else a.1 := by
  unfold boxOp
  split_ifs <;> rfl

/-- Every right translation of the box is an involution, so the box is a model of the law. -/
theorem box_models : MModels (boxOp B D) [invLaw] := by
  intro r hr γ
  rw [List.mem_singleton] at hr
  subst hr
  show γ 0 = boxOp B D (boxOp B D (γ 0) (γ 1)) (γ 1)
  have ha := (mem_box B D).1 (γ 0).2
  apply Subtype.ext
  rw [boxOp_val, boxOp_val]
  by_cases h1 : depth (step (γ 0).1 (γ 1).1) ≤ D
  · simp only [h1, ↓reduceIte, step_twice ha.2.2, ha.1]
  · simp only [h1, ↓reduceIte]

/-- The assignment sending variable `n` to itself (to `x₀` outside the box). -/
def boxVar (hB : 0 < B) (n : ℕ) : Box B D :=
  if h : n < B then ⟨.var n, var_mem_box B D h⟩ else ⟨.var 0, var_mem_box B D hB⟩

/-- Normal forms in the box evaluate to themselves. -/
theorem eval_box (hB : 0 < B) : ∀ t : MagmaTerm, depth t ≤ D → varsLt B t → NF t →
    (t.eval (boxOp B D) (boxVar B D hB)).1 = t
  | .var n, _, hv, _ => by
      have hv' : n < B := hv
      simp [MagmaTerm.eval, boxVar, hv']
  | .ap a b, hd, hv, hn => by
      have hda : depth a ≤ D := by simp only [depth] at hd; omega
      have hdb : depth b ≤ D := by simp only [depth] at hd; omega
      have ea := eval_box hB a hda hv.1 hn.1
      have eb := eval_box hB b hdb hv.2 hn.2.1
      show (boxOp B D (a.eval (boxOp B D) (boxVar B D hB)) (b.eval (boxOp B D) (boxVar B D hB))).1 = _
      rw [boxOp_val, ea, eb, step_of_not_last hn.2.2]
      simp only [hd, ↓reduceIte]

end Separator

/-- Finite separation is decided by normal forms. -/
theorem finSep_iff_red (s t : MagmaTerm) : FinSepM [invLaw] s t ↔ red s ≠ red t := by
  constructor
  · rintro ⟨M, _, op, hM, γ, hne⟩ h
    exact hne (sound ((derives_iff_red s t).2 h) op hM γ)
  · intro hne
    let B := max (maxVar s) (maxVar t) + 1
    let D := max (depth (red s)) (depth (red t))
    have hB : 0 < B := Nat.succ_pos _
    have vs : varsLt B (red s) := varsLt_red (varsLt_mono (by simp [B]) (varsLt_maxVar s))
    have vt : varsLt B (red t) := varsLt_red (varsLt_mono (by simp [B]) (varsLt_maxVar t))
    have : Finite (Box B D) := (box_finite B D).to_subtype
    refine ⟨Box B D, inferInstance, boxOp B D, box_models B D, boxVar B D hB, fun h => hne ?_⟩
    have es := sound (derives_red s) (boxOp B D) (box_models B D) (boxVar B D hB)
    have et := sound (derives_red t) (boxOp B D) (box_models B D) (boxVar B D hB)
    rw [es, et] at h
    have := congrArg Subtype.val h
    rwa [eval_box B D hB (red s) (le_max_left _ _) vs (red_nf s),
      eval_box B D hB (red t) (le_max_right _ _) vt (red_nf t)] at this

/-- The law `x = (x ⋆ y) ⋆ y` has the finite separation property. -/
theorem finSep_iff_not_derives (s t : MagmaTerm) : FinSepM [invLaw] s t ↔ ¬ Derives [invLaw] s t := by
  rw [finSep_iff_red, derives_iff_red]

/-- Finite separation for the law is decidable: compare normal forms. -/
instance finSepDecidable (s t : MagmaTerm) : Decidable (FinSepM [invLaw] s t) :=
  decidable_of_iff _ (finSep_iff_red s t).symm

/-- Example: the law separates `(x ⋆ y) ⋆ z` from `(x ⋆ z) ⋆ y` in a finite model. -/
theorem example_sep :
    FinSepM [invLaw] (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.ap (.ap (.var 0) (.var 2)) (.var 1)) :=
  (finSep_iff_red _ _).2 (by decide)

/-- Example: `((x ⋆ y) ⋆ z) ⋆ z` and `x ⋆ y` are not separated. -/
theorem example_not_sep :
    ¬ FinSepM [invLaw] (.ap (.ap (.ap (.var 0) (.var 1)) (.var 2)) (.var 2)) (.ap (.var 0) (.var 1)) :=
  fun h => (finSep_iff_red _ _).1 h (by decide)

end Mettapedia.UniversalAlgebra.FiniteSeparation.CombLaws.InvolutiveLaw
