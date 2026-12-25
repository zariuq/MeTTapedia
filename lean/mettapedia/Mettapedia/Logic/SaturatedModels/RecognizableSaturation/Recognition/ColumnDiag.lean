module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Recognition.Sigma3

/-!
# A `Σ⁰₃` diagonalization over columns

Given an arbitrary primitive recursive four-place predicate `R : ℕ → ℕ → ℕ → ℕ → Bool`, we build
a uniform partial recursive `{0, 1}`-valued function `diagF R (Nat.pair e x)` on inputs
`x = Nat.pair i k`:

* Candidate evaluator `i` owns column `i`, and column `i` may act **at most once**.
* At stage `s`, `readyToAct R e i s` picks the least `k ≤ s` such that
  1. `evaln s (ofNat Code i) (Nat.pair i k)` has already converged to some `v` (handling arbitrary
     non-bit outputs via `v = 0` vs `v ≠ 0`), and
  2. for every `a ≤ i`, there is some `b < k` with `R e a b c = false` for all `c ≤ s`.
  It then prescribes the opposite bit (`0` if `v = 0`, `1` if `v ≠ 0`).
* Because each column evolves independently and monotonically (`colAction_mono`,
  `colAction_unique`), `diagF R` is partial recursive uniformly in `(e, x)` (`partrec_diagF`), and
  its two disjoint enumerable output fibers `0` and `1` admit a computable separator **if and only
  if** `∃ a, ∀ b, ∃ c, R e a b c = true` (`sigma3_iff_separableNat_diagF`).
  On the positive branch, columns `i ≥ a` are decided by waiting for the witnesses for `b < k`,
  while the finitely many columns `i < a` contain at most `a` prescribed cells in total.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

/-- Separability of the `0`-fiber and `1`-fiber of a partial recursive function `ℕ → Part ℕ`. -/
def SeparableNat (f : ℕ → Part ℕ) : Prop :=
  ∃ P : ℕ → Prop, ComputablePred P ∧ (∀ x, 0 ∈ f x → P x) ∧ (∀ x, 1 ∈ f x → ¬ P x)

section ColumnDiag

variable (R : ℕ → ℕ → ℕ → ℕ → Bool)

/-- Bounded test: for all `a ≤ i`, there exists `b < k` such that `R e a b c = false` for all
`c ≤ s`. -/
def unblocked (e i k s : ℕ) : Bool :=
  (List.range (i + 1)).all fun a =>
    (List.range k).any fun b =>
      (List.range (s + 1)).all fun c => !R e a b c

theorem unblocked_iff (e i k s : ℕ) :
    unblocked R e i k s = true ↔ ∀ a ≤ i, ∃ b < k, ∀ c ≤ s, R e a b c = false := by
  simp only [unblocked, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h a ha
    obtain ⟨b, hbk, hbc⟩ := h a (Nat.lt_succ_of_le ha)
    exact ⟨b, hbk, fun c hc => hbc c (Nat.lt_succ_of_le hc)⟩
  · intro h a ha
    obtain ⟨b, hbk, hbc⟩ := h a (Nat.lt_succ_iff.mp ha)
    exact ⟨b, hbk, fun c hc => hbc c (Nat.lt_succ_iff.mp hc)⟩

/-- At stage `s`, check whether column `i` qualifies at some `k ≤ s`, picking the least such `k`
and prescribing the opposite bit (`0` if evaluator output `v = 0`, `1` if `v ≠ 0`). -/
def readyToAct (e i s : ℕ) : Option (ℕ × ℕ) :=
  ((List.range (s + 1)).find? fun k =>
    (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k)).isSome &&
      unblocked R e i k s).bind fun k =>
    (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k)).map fun v =>
      (k, if v = 0 then 0 else 1)

/-- Monotone single-action history of column `i` up to stage `s`. -/
def colAction (e i : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | s + 1 =>
      match colAction e i s with
      | some act => some act
      | none => readyToAct R e i s

theorem colAction_mono {e i : ℕ} {s s' : ℕ} {act : ℕ × ℕ}
    (h : colAction R e i s = some act) (hle : s ≤ s') : colAction R e i s' = some act := by
  induction hle with
  | refl => exact h
  | step _ ih => simp [colAction, ih]

theorem colAction_unique {e i s₁ s₂ : ℕ} {act₁ act₂ : ℕ × ℕ}
    (h₁ : colAction R e i s₁ = some act₁) (h₂ : colAction R e i s₂ = some act₂) :
    act₁ = act₂ := by
  have hm1 := colAction_mono R h₁ (le_max_left s₁ s₂)
  have hm2 := colAction_mono R h₂ (le_max_right s₁ s₂)
  exact Option.some.inj (hm1.symm.trans hm2)

/-- Extract the exact first stage at which column `i` acts. -/
theorem colAction_first_stage {e i s : ℕ} {k b : ℕ}
    (h : colAction R e i s = some (k, b)) :
    ∃ s₀ < s, colAction R e i s₀ = none ∧ readyToAct R e i s₀ = some (k, b) := by
  induction s with
  | zero => cases h
  | succ s ih =>
    simp only [colAction] at h
    cases hp : colAction R e i s with
    | none =>
      rw [hp] at h
      exact ⟨s, Nat.lt_succ_self s, hp, h⟩
    | some act =>
      rw [hp] at h
      cases h
      obtain ⟨s₀, hs₀, hnone, hready⟩ := ih hp
      exact ⟨s₀, Nat.lt_succ_of_lt hs₀, hnone, hready⟩

theorem readyToAct_spec {e i s k b : ℕ} (h : readyToAct R e i s = some (k, b)) :
    k ≤ s ∧
    (∃ v, Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k) = some v ∧
      b = if v = 0 then 0 else 1) ∧
    unblocked R e i k s = true := by
  unfold readyToAct at h
  cases hf : (List.range (s + 1)).find? (fun k =>
      (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k)).isSome &&
        unblocked R e i k s) with
  | none => simp [hf] at h
  | some k₀ =>
    rw [hf, Option.bind_some] at h
    have hmem : k₀ ∈ List.range (s + 1) := List.mem_of_find?_eq_some hf
    have hsat := List.find?_some hf
    simp only [Bool.and_eq_true] at hsat
    cases he : Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k₀) with
    | none => simp [he] at h
    | some v =>
      rw [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hmem), ⟨v, he, rfl⟩, hsat.2⟩

theorem readyToAct_isSome_of_witness {e i s k : ℕ} (hks : k ≤ s)
    (hev : (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k)).isSome = true)
    (hunb : unblocked R e i k s = true) :
    ∃ act, readyToAct R e i s = some act := by
  have hex : ∃ k' ∈ List.range (s + 1),
      ((Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k')).isSome &&
        unblocked R e i k' s) = true :=
    ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hks), by simp [hev, hunb]⟩
  cases hf : (List.range (s + 1)).find? (fun k' =>
      (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i k')).isSome &&
        unblocked R e i k' s) with
  | none =>
    obtain ⟨k', hk', hsat'⟩ := hex
    exact absurd hsat' (by simpa using List.find?_eq_none.mp hf k' hk')
  | some k₀ =>
    have hsat := List.find?_some hf
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hsat
    obtain ⟨v, hv⟩ := hsat.1
    exact ⟨(k₀, if v = 0 then 0 else 1), by simp [readyToAct, hf, hv]⟩

/-- The uniform partial recursive diagonalizer `diagF R (Nat.pair e (Nat.pair i k))`:
waits for a stage `s` where `colAction R e i s = some (k, b)` and outputs `b ∈ {0, 1}`. -/
def diagF (p : ℕ) : Part ℕ :=
  let e := p.unpair.1
  let i := p.unpair.2.unpair.1
  let k := p.unpair.2.unpair.2
  (Nat.rfind fun s => Part.some (match colAction R e i s with
    | some (k', _) => decide (k' = k)
    | none => false)).map fun s =>
      match colAction R e i s with
      | some (_, b) => b
      | none => 0

theorem diagF_mem_iff {e i k b : ℕ} :
    b ∈ diagF R (Nat.pair e (Nat.pair i k)) ↔ ∃ s, colAction R e i s = some (k, b) := by
  unfold diagF
  simp only [Nat.unpair_pair]
  constructor
  · intro h
    have hdom' : (Nat.rfind fun s => Part.some (match colAction R e i s with
      | some (k', _) => decide (k' = k)
      | none => false)).Dom := h.1
    let s := (Nat.rfind fun s => Part.some (match colAction R e i s with
      | some (k', _) => decide (k' = k)
      | none => false)).get hdom'
    have hmem : s ∈ Nat.rfind fun s => Part.some (match colAction R e i s with
      | some (k', _) => decide (k' = k)
      | none => false) := Part.get_mem hdom'
    have hspec := (Nat.mem_rfind.mp hmem).1
    simp only [Part.mem_some_iff] at hspec
    cases ha : colAction R e i s with
    | none => simp [ha] at hspec
    | some act =>
      rcases act with ⟨k', b'⟩
      simp only [ha] at hspec
      have hk' : k' = k := of_decide_eq_true hspec.symm
      have hb : b' = b := by
        have hmap : (match colAction R e i s with | some (_, b) => b | none => 0) ∈
            Part.map (fun s => match colAction R e i s with | some (_, b) => b | none => 0)
              (Nat.rfind fun s => Part.some (match colAction R e i s with
                | some (k', _) => decide (k' = k)
                | none => false)) := Part.mem_map _ hmem
        have heq := Part.mem_unique hmap h
        simpa [ha] using heq
      subst hk'; subst hb
      exact ⟨s, ha⟩
  · rintro ⟨s, hs⟩
    have hdom : (Nat.rfind fun s => Part.some (match colAction R e i s with
        | some (k', _) => decide (k' = k)
        | none => false)).Dom :=
      (@Nat.rfind_dom (fun s => Part.some (match colAction R e i s with
        | some (k', _) => decide (k' = k)
        | none => false))).mpr ⟨s, by simp [hs], fun {_} _ => trivial⟩
    refine ⟨hdom, ?_⟩
    let s' := (Nat.rfind fun s => Part.some (match colAction R e i s with
      | some (k', _) => decide (k' = k)
      | none => false)).get hdom
    have hmem : s' ∈ Nat.rfind fun s => Part.some (match colAction R e i s with
      | some (k', _) => decide (k' = k)
      | none => false) := Part.get_mem hdom
    have hspec := (Nat.mem_rfind.mp hmem).1
    simp only [Part.mem_some_iff] at hspec
    cases ha : colAction R e i s' with
    | none => simp [ha] at hspec
    | some act =>
      rcases act with ⟨k', b'⟩
      have heq := colAction_unique R ha hs
      cases heq
      simp [s', ha]

/-! ## Primitive recursiveness of `colAction` and partial recursiveness of `diagF` -/

private theorem primrec_list_all {α : Type} [Primcodable α]
    {l : α → List ℕ} {p : α → ℕ → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).all (p a) := by
  refine (Primrec.list_foldl hl (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun a => ?_
  have hfold : ∀ (xs : List ℕ) (init : Bool),
      xs.foldl (fun acc x => acc && p a x) init = (init && xs.all (p a)) := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp [ih, Bool.and_assoc]
  simpa using hfold (l a) true

private theorem primrec_list_any {α : Type} [Primcodable α]
    {l : α → List ℕ} {p : α → ℕ → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).any (p a) := by
  refine (Primrec.list_foldl hl (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun a => ?_
  have hfold : ∀ (xs : List ℕ) (init : Bool),
      xs.foldl (fun acc x => acc || p a x) init = (init || xs.any (p a)) := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp [ih, Bool.or_assoc]
  simpa using hfold (l a) false

private theorem primrec_list_find? {α : Type} [Primcodable α]
    {l : α → List ℕ} {p : α → ℕ → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).find? (p a) := by
  have hstep : Primrec₂ fun (a : α) (q : Option ℕ × ℕ) =>
      Option.casesOn (motive := fun _ => Option ℕ) q.1
        (if p a q.2 = true then some q.2 else none) some :=
    (Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const (none : Option ℕ)))
      (Primrec.option_some.comp Primrec.snd).to₂).to₂
  refine (Primrec.list_foldl hl (Primrec.const (none : Option ℕ)) hstep).of_eq fun a => ?_
  · have hfold : ∀ (xs : List ℕ) (init : Option ℕ),
        xs.foldl (fun acc x => Option.casesOn acc (if p a x = true then some x else none) some) init =
          match init with
          | some v => some v
          | none => xs.find? (p a) := by
      intro xs
      induction xs with
      | nil => intro init; cases init <;> rfl
      | cons hd tl ih =>
        intro init
        cases init with
        | some v => simp [ih]
        | none =>
          simp only [List.foldl_cons, List.find?]
          cases p a hd <;> simp [ih]
    simpa using hfold (l a) none

theorem primrec_unblocked (hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) :
    Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => unblocked R q.1.1 q.1.2 q.2.1 q.2.2 := by
  have h1 : Primrec₂ fun (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ) (c : ℕ) =>
      !R q.1.1.1 q.2.1 q.2.2 c :=
    (Primrec.not.comp (hR.comp (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))).to₂
  have h2 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ =>
      (List.range (q.1.2.2 + 1)).all fun c => !R q.1.1.1 q.2.1 q.2.2 c :=
    primrec_list_all (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) h1
  have h3 : Primrec fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      (List.range q.1.2.1).any fun b => (List.range (q.1.2.2 + 1)).all fun c => !R q.1.1.1 q.2 b c :=
    primrec_list_any (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (h2.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  exact primrec_list_all
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))) h3.to₂

theorem primrec_readyToAct (hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) :
    Primrec fun q : (ℕ × ℕ) × ℕ => readyToAct R q.1.1 q.1.2 q.2 := by
  let Q := (ℕ × ℕ) × ℕ
  have htest : Primrec₂ fun (q : Q) (k : ℕ) =>
      (Nat.Partrec.Code.evaln q.2 (Denumerable.ofNat Nat.Partrec.Code q.1.2) (Nat.pair q.1.2 k)).isSome &&
        unblocked R q.1.1 q.1.2 k q.2 :=
    (Primrec.and.comp
      (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.snd.comp Primrec.fst).pair
          ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
          (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))))
      ((primrec_unblocked R hR).comp
        (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))))).to₂
  have hfind : Primrec fun q : Q =>
      (List.range (q.2 + 1)).find? fun k =>
        (Nat.Partrec.Code.evaln q.2 (Denumerable.ofNat Nat.Partrec.Code q.1.2) (Nat.pair q.1.2 k)).isSome &&
          unblocked R q.1.1 q.1.2 k q.2 :=
    primrec_list_find? (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) htest
  have hval : Primrec₂ fun (q : Q) (k : ℕ) =>
      (Nat.Partrec.Code.evaln q.2 (Denumerable.ofNat Nat.Partrec.Code q.1.2) (Nat.pair q.1.2 k)).map fun v =>
        (k, if v = 0 then 0 else 1) := by
    have hev : Primrec fun p : Q × ℕ =>
        Nat.Partrec.Code.evaln p.1.2 (Denumerable.ofNat Nat.Partrec.Code p.1.1.2) (Nat.pair p.1.1.2 p.2) :=
      Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.snd.comp Primrec.fst).pair
          ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).pair
          (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    exact (Primrec.option_map hev
      ((Primrec.snd.comp Primrec.fst).pair
        (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
          (Primrec.const 0) (Primrec.const 1))).to₂).to₂
  exact (Primrec.option_casesOn hfind (Primrec.const none) hval).of_eq fun q => by
    unfold readyToAct
    cases (List.range (q.2 + 1)).find? _ <;> rfl

theorem primrec_colAction (hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) :
    Primrec fun q : (ℕ × ℕ) × ℕ => colAction R q.1.1 q.1.2 q.2 := by
  have hstep : Primrec₂ fun (q : (ℕ × ℕ) × ℕ) (p : ℕ × Option (ℕ × ℕ)) =>
      match p.2 with
      | some act => some act
      | none => readyToAct R q.1.1 q.1.2 p.1 :=
    (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd)
      ((primrec_readyToAct R hR).comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.option_some.comp Primrec.snd).to₂).to₂.of_eq fun q ⟨s, acc⟩ => by
        cases acc <;> rfl
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const (none : Option (ℕ × ℕ))) hstep).of_eq fun q => ?_
  rcases q with ⟨⟨e, i⟩, s⟩
  induction s with
  | zero => rfl
  | succ s ih =>
    simpa [colAction] using congrArg (fun acc => match acc with | some act => some act | none => readyToAct R e i s) ih

theorem partrec_diagF (hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) :
    Partrec (diagF R) := by
  have hcol : Primrec fun p : ℕ × ℕ => colAction R p.1.unpair.1 p.1.unpair.2.unpair.1 p.2 :=
    (primrec_colAction R hR).comp
      (((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))).pair
        Primrec.snd)
  have htest : Primrec fun p : ℕ × ℕ =>
      match colAction R p.1.unpair.1 p.1.unpair.2.unpair.1 p.2 with
      | some (k', _) => decide (k' = p.1.unpair.2.unpair.2)
      | none => false := by
    refine (Primrec.option_casesOn hcol (Primrec.const false)
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))))).decide).to₂).of_eq fun p => ?_
    cases colAction R p.1.unpair.1 p.1.unpair.2.unpair.1 p.2 with
    | none => rfl
    | some act => rfl
  have hfind : Partrec fun p : ℕ =>
      Nat.rfind fun s => Part.some (match colAction R p.unpair.1 p.unpair.2.unpair.1 s with
        | some (k', _) => decide (k' = p.unpair.2.unpair.2)
        | none => false) :=
    Partrec.rfind htest.to_comp.partrec
  have hout : Primrec₂ fun (p s : ℕ) =>
      match colAction R p.unpair.1 p.unpair.2.unpair.1 s with
      | some (_, b) => b
      | none => 0 := by
    refine (Primrec.option_casesOn hcol (Primrec.const 0) (Primrec.snd.comp Primrec.snd).to₂).to₂.of_eq ?_
    intro p s
    cases colAction R p.unpair.1 p.unpair.2.unpair.1 s <;> rfl
  exact hfind.map hout.to_comp

/-! ## Exact `Σ⁰₃` equivalence for `diagF R` -/

/-- **Main diagonalization theorem**: for every primitive recursive `R` and every `e : ℕ`,
`∃ a, ∀ b, ∃ c, R e a b c = true` holds **if and only if** the `0` and `1` fibers of
`fun x => diagF R (Nat.pair e x)` are computably separable. -/
theorem sigma3_iff_separableNat_diagF
    (hR : Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) => R p.1.1 p.1.2 p.2.1 p.2.2) (e : ℕ) :
    (∃ a, ∀ b, ∃ c, R e a b c = true) ↔ SeparableNat (fun x => diagF R (Nat.pair e x)) := by
  constructor
  · -- Positive direction: `∃ a₀, ∀ b, ∃ c, R e a₀ b c = true`.
    rintro ⟨a₀, ha₀⟩
    -- Step 1: For columns `i ≥ a₀`, computably find `waitK k` such that `∀ b < k, ∃ c ≤ waitK k, R e a₀ b c = true`.
    let allCovered : ℕ × ℕ → Bool := fun ks =>
      (List.range ks.1).all fun b => (List.range (ks.2 + 1)).any fun c => R e a₀ b c
    have hallCovered : Primrec allCovered := by
      have h1 : Primrec₂ fun (q : (ℕ × ℕ) × ℕ) (c : ℕ) => R e a₀ q.2 c :=
        (hR.comp (((Primrec.const e).pair (Primrec.const a₀)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
      have h2 : Primrec₂ fun (ks : ℕ × ℕ) (b : ℕ) => (List.range (ks.2 + 1)).any fun c => R e a₀ b c :=
        (primrec_list_any (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))) h1).to₂
      exact primrec_list_all (Primrec.list_range.comp Primrec.fst) h2
    have hex_wait : ∀ k, ∃ s, allCovered (k, s) = true := fun k => by
      have hbound : ∀ m, ∃ s, ∀ b < m, ∃ c ≤ s, R e a₀ b c = true := fun m => by
        induction m with
        | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ m ih =>
          obtain ⟨s, hs⟩ := ih
          obtain ⟨c, hc⟩ := ha₀ m
          refine ⟨max s c, fun b hb => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
          · obtain ⟨c', hc's, hc'⟩ := hs b hlt
            exact ⟨c', hc's.trans (le_max_left _ _), hc'⟩
          · exact ⟨c, le_max_right _ _, hc⟩
      obtain ⟨s, hs⟩ := hbound k
      refine ⟨s, ?_⟩
      simp only [allCovered, List.all_eq_true, List.any_eq_true, List.mem_range]
      intro b hb
      obtain ⟨c, hcs, hc⟩ := hs b hb
      exact ⟨c, Nat.lt_succ_of_le hcs, hc⟩
    let waitK : ℕ → ℕ := fun k => Nat.find (hex_wait k)
    have hwaitK_comp : Computable waitK :=
      (Partrec.rfind (hallCovered.to₂.to_comp.partrec₂)).of_eq_tot fun k => Nat.mem_rfind.mpr
        ⟨by simpa using Nat.find_spec (hex_wait k),
         fun {m} hm => by
           have := Nat.find_min (hex_wait k) hm
           cases h : allCovered (k, m) <;> simp_all⟩
    -- Key stabilization property for `i ≥ a₀`: column `i` cannot newly choose `k` at any stage `s ≥ waitK k`.
    have hstab : ∀ {i k b s : ℕ}, a₀ ≤ i → colAction R e i s = some (k, b) →
        colAction R e i (waitK k + 1) = some (k, b) := by
      intro i k b s hi hs
      obtain ⟨s₀, _, hnone, hready⟩ := colAction_first_stage R hs
      have hunb := (readyToAct_spec R hready).2.2
      have hlt : s₀ < waitK k := by
        by_contra hge
        have hle : waitK k ≤ s₀ := Nat.le_of_not_lt hge
        obtain ⟨b₀, hb₀k, hb₀⟩ := (unblocked_iff R e i k s₀).mp hunb a₀ hi
        have hcov : allCovered (k, waitK k) = true := Nat.find_spec (hex_wait k)
        simp only [allCovered, List.all_eq_true, List.any_eq_true, List.mem_range] at hcov
        obtain ⟨c₀, hc₀w, hc₀⟩ := hcov b₀ hb₀k
        have hfalse := hb₀ c₀ (Nat.le_trans (Nat.lt_succ_iff.mp hc₀w) hle)
        rw [hc₀] at hfalse
        cases hfalse
      have hs0_act : colAction R e i (s₀ + 1) = some (k, b) := by
        simp [colAction, hnone, hready]
      exact colAction_mono R hs0_act (Nat.succ_le_succ (Nat.le_of_lt hlt))
    -- Step 2: Finite exception table for columns `i < a₀` (each acts at most once).
    classical
    let excList : List ℕ :=
      (List.range a₀).filterMap fun i =>
        if h : ∃ s k, colAction R e i s = some (k, 0) then
          some (Nat.pair i h.choose_spec.choose)
        else none
    have hexc_iff : ∀ {i k : ℕ}, i < a₀ →
        (Nat.pair i k ∈ excList ↔ ∃ s, colAction R e i s = some (k, 0)) := by
      intro i k hi
      simp only [excList, List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨i', _, hif⟩
        split at hif
        · next hex =>
          simp only [Option.some.injEq] at hif
          have hp := congrArg Nat.unpair hif
          simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact ⟨hex.choose, hex.choose_spec.choose_spec⟩
        · cases hif
      · rintro ⟨s, hs⟩
        refine ⟨i, hi, ?_⟩
        have hex : ∃ s k, colAction R e i s = some (k, 0) := ⟨s, k, hs⟩
        simp only [hex, ↓reduceDIte, Option.some.injEq]
        have huniq := colAction_unique R hex.choose_spec.choose_spec hs
        exact congrArg (Nat.pair i) (Prod.mk.inj huniq).1
    -- Step 3: Combine the finite table for `i < a₀` and `waitK` for `i ≥ a₀` into a total computable separator.
    let sepBool : ℕ → Bool := fun x =>
      let i := x.unpair.1
      let k := x.unpair.2
      if i < a₀ then decide (x ∈ excList)
      else
        match colAction R e i (waitK k + 1) with
        | some (k', b') => decide (k' = k ∧ b' = 0)
        | none => false
    have hsepBool : Computable sepBool := by
      have hhi : Computable fun x : ℕ =>
          match colAction R e x.unpair.1 (waitK x.unpair.2 + 1) with
          | some (k', b') => decide (k' = x.unpair.2 ∧ b' = 0)
          | none => false := by
        have hact : Computable fun x : ℕ => colAction R e x.unpair.1 (waitK x.unpair.2 + 1) :=
          (primrec_colAction R hR).to_comp.comp
            (((Computable.const e).pair (Primrec.fst.comp Primrec.unpair).to_comp).pair
              (Primrec.succ.to_comp.comp (hwaitK_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp)))
        have hchk : Primrec₂ fun (x : ℕ) (act : ℕ × ℕ) =>
            decide (act.1 = x.unpair.2 ∧ act.2 = 0) :=
          (Primrec.and.comp
            (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))).decide
            (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)).decide).to₂
        refine (Computable.option_casesOn hact (Computable.const false) hchk.to_comp).of_eq fun x => ?_
        cases colAction R e x.unpair.1 (waitK x.unpair.2 + 1) with
        | none => rfl
        | some act => rfl
      have hcond := Computable.cond
        ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const a₀)).decide).to_comp
        (ClockedMachine.primrecPred_mem excList).decide.to_comp
        hhi
      refine hcond.of_eq fun x => ?_
      simp only [sepBool]
      by_cases hlt : x.unpair.1 < a₀ <;> simp [hlt]
    refine ⟨fun x => sepBool x = true, ComputablePred.computable_iff.mpr ⟨sepBool, hsepBool, rfl⟩,
      ?_, ?_⟩
    · intro x h0
      rw [← Nat.pair_unpair x] at h0
      obtain ⟨s, hs⟩ := (diagF_mem_iff R).mp h0
      simp only [sepBool]
      by_cases hlt : x.unpair.1 < a₀
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
        rw [← Nat.pair_unpair x]
        exact (hexc_iff hlt).mpr ⟨s, hs⟩
      · simp only [hlt, ↓reduceIte]
        rw [hstab (Nat.le_of_not_lt hlt) hs]
        simp
    · intro x h1
      rw [← Nat.pair_unpair x] at h1
      obtain ⟨s, hs⟩ := (diagF_mem_iff R).mp h1
      simp only [sepBool]
      by_cases hlt : x.unpair.1 < a₀
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq]
        intro hmem
        rw [← Nat.pair_unpair x] at hmem
        obtain ⟨s', hs'⟩ := (hexc_iff hlt).mp hmem
        have := colAction_unique R hs hs'
        cases this
      · simp only [hlt, ↓reduceIte]
        rw [hstab (Nat.le_of_not_lt hlt) hs]
        simp
  · -- Negative direction (contrapositive): if no `a` works, diagonalize every computable separator.
    intro hsep
    by_contra hno
    push Not at hno
    obtain ⟨P, hP, hP0, hP1⟩ := hsep
    obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp hP
    let g : ℕ → ℕ := fun x => if f x then 1 else 0
    have hg : Computable g :=
      (Computable.cond hf (Computable.const 1) (Computable.const 0)).of_eq fun x => by
        simp only [g]; cases f x <;> rfl
    obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
    let i := Encodable.encode code
    -- For every `a ≤ i`, pick a witness `b_a` with `∀ c, R e a b_a c = false`.
    have hfail : ∀ a, ∃ b, ∀ c, R e a b c = false := fun a => by
      obtain ⟨b, hb⟩ := hno a
      refine ⟨b, fun c => ?_⟩
      cases hrc : R e a b c with
      | false => rfl
      | true => exact absurd hrc (hb c)
    -- Bound all `b_a` for `a ≤ i` below some `K`.
    have hexK : ∀ m, ∃ K, ∀ a < m, ∃ b < K, ∀ c, R e a b c = false := fun m => by
      induction m with
      | zero => exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ih =>
        obtain ⟨K, hK⟩ := ih
        obtain ⟨b, hb⟩ := hfail m
        refine ⟨max K (b + 1), fun a ha => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
        · obtain ⟨b', hb'K, hb'⟩ := hK a hlt
          exact ⟨b', lt_of_lt_of_le hb'K (le_max_left _ _), hb'⟩
        · exact ⟨b, lt_of_lt_of_le (Nat.lt_succ_self b) (le_max_right _ _), hb⟩
    obtain ⟨K, hK⟩ := hexK (i + 1)
    have hmem : g (Nat.pair i K) ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i K) := by
      rw [Denumerable.ofNat_encode, hcode]; exact Part.mem_some _
    obtain ⟨s₀, hs₀⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    let s := max s₀ K
    have hev_s : Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i K) =
        some (g (Nat.pair i K)) :=
      Option.mem_def.mp (Nat.Partrec.Code.evaln_mono (le_max_left s₀ K) hs₀)
    have hunb_s : unblocked R e i K s = true := (unblocked_iff R e i K s).mpr fun a ha => by
      obtain ⟨b, hbK, hb⟩ := hK a (Nat.lt_succ_of_le ha)
      exact ⟨b, hbK, fun c _ => hb c⟩
    obtain ⟨act_r, hact_r⟩ := readyToAct_isSome_of_witness R (le_max_right s₀ K)
      (show (Nat.Partrec.Code.evaln s (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i K)).isSome = true by
        rw [hev_s]; rfl)
      hunb_s
    -- Therefore column `i` must have acted by stage `s + 1`.
    have hacted : ∃ k b, colAction R e i (s + 1) = some (k, b) := by
      cases hc : colAction R e i s with
      | none => exact ⟨act_r.1, act_r.2, by simp only [colAction, hc]; exact hact_r⟩
      | some act => exact ⟨act.1, act.2, by simp [colAction, hc]⟩
    obtain ⟨kStar, bStar, hkStar⟩ := hacted
    obtain ⟨sStar, _, _, hreadyStar⟩ := colAction_first_stage R hkStar
    obtain ⟨_, ⟨vStar, hvStar, hbStar⟩, _⟩ := readyToAct_spec R hreadyStar
    have hv_eq : vStar = g (Nat.pair i kStar) := by
      have h1 : vStar ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i kStar) :=
        Nat.Partrec.Code.evaln_sound hvStar
      have h2 : g (Nat.pair i kStar) ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code i) (Nat.pair i kStar) := by
        rw [Denumerable.ofNat_encode, hcode]; exact Part.mem_some _
      exact Part.mem_unique h1 h2
    have hdiag : bStar ∈ diagF R (Nat.pair e (Nat.pair i kStar)) :=
      (diagF_mem_iff R).mpr ⟨s + 1, hkStar⟩
    have hf_eq := congrFun hfe (Nat.pair i kStar)
    cases hfv : f (Nat.pair i kStar) with
    | false =>
      have hb0 : bStar = 0 := by simp [hbStar, hv_eq, g, hfv]
      rw [hb0] at hdiag
      have hPtrue := hP0 (Nat.pair i kStar) hdiag
      rw [hf_eq, hfv] at hPtrue
      cases hPtrue
    | true =>
      have hb1 : bStar = 1 := by simp [hbStar, hv_eq, g, hfv]
      rw [hb1] at hdiag
      have hPfalse := hP1 (Nat.pair i kStar) hdiag
      exact hPfalse (by rw [hf_eq, hfv])

end ColumnDiag

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.partrec_diagF
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Recognition.sigma3_iff_separableNat_diagF
