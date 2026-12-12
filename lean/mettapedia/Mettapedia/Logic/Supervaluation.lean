module

public import Mettapedia.GSLT.Core.PrefixVerdicts

/-!
# Supervaluation over admissible completions

An information state `s` admits completions `c`; a completion determines the answer `answer c`. The answer
**settled** at `s` is the one every admissible completion gives (`Settles`, the singleton contract of
`PrefixVerdicts.guaranteed`). An early-answer **policy** `p : S → Option α` returns an answer or waits.

* `exact_iff` (the law): a policy answers exactly what is settled iff a decided answer is the answer under every
  completion (`Sound`) and an undecided realizable state has two admissible completions that disagree.
* `Exact.stable`: a decided answer stays decided as information grows (`Refines`); more generally, settled answers
  pull back along any map of completions that keeps admissibility (`Settles.pullback`).
* `Sound.le_exact`, `Exact.unique`: the exact policy is the greatest sound policy, hence unique.
* Strong Kleene composition is always sound (`Sound.and`, `Sound.not`, `Sound.or`). Conjunction stays exact iff
  the positive witnesses of the two parts amalgamate (`exact_and_iff`); a common top completion
  (`amalgamates_of_top`) and independent parts (`amalgamates_of_product`) both give it. Excluded middle is the
  control where it fails.
* Sequencing (`seq`) is sound; it stays exact iff a pending first stage is visible in the composed answer
  (`exact_seq_iff`). The selection being recorded in the answer (`visible_of_recorded`) and a lexicographic
  stage whose completions are closed under reversal (`visible_then_of_reversal`) give visibility; a first stage
  pending between `eq` and `lt` before a constant `lt` is the control where it fails.
* A finite **witness basis** computes the exact policy by finitely many evaluations (`Basis.policy_exact`); an
  extremal pair is a basis for a two-valued answer (`Basis.ofExtremal`). An exact policy always exists
  classically (`exists_exact`); computing it is a separate question.
* Two-valued answers: exactness is the semantic verdict of `PrefixVerdicts` (`verdict_eq_of_exact`,
  `exact_of_verdict`).
* Partial oracles: an evaluator monotone in the information of its oracle is sound for the supervaluation over
  total oracles (`MonotoneEval.sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Supervaluation

open Mettapedia.GSLT.PrefixVerdicts (guaranteed issuedOn Verdict)

variable {S C α β : Type*}

section Settled

variable (admits : S → C → Prop) (answer : C → α)

/-- **The settled answer**: every admissible completion of `s` answers `a`. -/
def Settles (s : S) (a : α) : Prop := a ∈ guaranteed admits (fun c => {answer c}) s

/-- Some completion is admissible. -/
def Realizable (s : S) : Prop := ∃ c, admits s c

/-- Two admissible completions answer differently. -/
def Disagree (s : S) : Prop := ∃ c₁ c₂, admits s c₁ ∧ admits s c₂ ∧ answer c₁ ≠ answer c₂

/-- `t` refines `s`: every completion admissible at `t` is admissible at `s`. -/
def Refines (s t : S) : Prop := ∀ c, admits t c → admits s c

variable {admits answer}

theorem settles_iff {s : S} {a : α} : Settles admits answer s a ↔ ∀ c, admits s c → answer c = a :=
  forall₂_congr fun _ _ => Set.mem_singleton_iff.trans eq_comm

theorem Settles.unique {s : S} (real : Realizable admits s) {a b : α} (ha : Settles admits answer s a)
    (hb : Settles admits answer s b) : a = b := by
  obtain ⟨c, hc⟩ := real
  exact (settles_iff.mp ha c hc).symm.trans (settles_iff.mp hb c hc)

theorem Settles.not_disagree {s : S} {a : α} (settled : Settles admits answer s a) :
    ¬ Disagree admits answer s := by
  rintro ⟨c₁, c₂, h₁, h₂, different⟩
  exact different ((settles_iff.mp settled c₁ h₁).trans (settles_iff.mp settled c₂ h₂).symm)

/-- At a realizable state an answer is settled or two completions disagree. -/
theorem settles_or_disagree {s : S} (real : Realizable admits s) :
    (∃ a, Settles admits answer s a) ∨ Disagree admits answer s := by
  obtain ⟨c, hc⟩ := real
  by_cases all : ∀ c', admits s c' → answer c' = answer c
  · exact .inl ⟨answer c, settles_iff.mpr all⟩
  · push Not at all
    obtain ⟨c', hc', different⟩ := all
    exact .inr ⟨c', c, hc', hc, different⟩

theorem Settles.refine {s t : S} (refines : Refines admits s t) {a : α} (settled : Settles admits answer s a) :
    Settles admits answer t a :=
  Mettapedia.GSLT.PrefixVerdicts.remains_guaranteed refines _ settled

/-- **Settled answers pull back** along a map of completions that keeps admissibility: a state whose completions
map into those of `s` settles what `s` settles. Refinement is the identity map. -/
theorem Settles.pullback {S' C' : Type*} {admits' : S' → C' → Prop} (φ : C' → C) {s : S} {t : S'}
    (along : ∀ c, admits' t c → admits s (φ c)) {a : α} (settled : Settles admits answer s a) :
    Settles admits' (fun c => answer (φ c)) t a :=
  settles_iff.mpr fun c hc => settles_iff.mp settled (φ c) (along c hc)

theorem Realizable.of_refines {s t : S} (refines : Refines admits s t) (real : Realizable admits t) :
    Realizable admits s :=
  real.imp refines

theorem settles_congr {answer' : C → α} {s : S} (same : ∀ c, admits s c → answer c = answer' c) {a : α} :
    Settles admits answer s a ↔ Settles admits answer' s a := by
  simp only [settles_iff]
  exact forall₂_congr fun c hc => by rw [same c hc]

end Settled

section Policies

variable (admits : S → C → Prop) (answer : C → α)

/-- **A sound policy** answers only what is settled. -/
def Sound (p : S → Option α) : Prop := ∀ s a, p s = some a → Settles admits answer s a

/-- **An exact policy** answers exactly what is settled, at every realizable state. -/
def Exact (p : S → Option α) : Prop :=
  ∀ s, Realizable admits s → ∀ a, p s = some a ↔ Settles admits answer s a

variable {admits answer} {p q : S → Option α}

/-- A sound policy is a policy below `guaranteed`; by the early-answer adjunction, its answers, propagated to every
completion they are compatible with, are answers of that completion. -/
theorem sound_iff_issuedOn :
    Sound admits answer p ↔ issuedOn admits (fun s => {a | p s = some a}) ≤ fun c => {answer c} := by
  refine Iff.trans ?_ (Mettapedia.GSLT.PrefixVerdicts.earlyAnswer_adjoint admits _ _).symm
  exact ⟨fun sound s a decided => sound s a decided, fun below s a decided => below s decided⟩

theorem Exact.sound (exact : Exact admits answer p) : Sound admits answer p := by
  intro s a decided
  by_cases real : Realizable admits s
  · exact (exact s real a).mp decided
  · exact settles_iff.mpr fun c hc => (real ⟨c, hc⟩).elim

/-- A sound policy waits wherever two completions disagree. -/
theorem Sound.eq_none_of_disagree (sound : Sound admits answer p) {s : S} (disagree : Disagree admits answer s) :
    p s = none := by
  cases decided : p s with
  | none => rfl
  | some a => exact ((sound s a decided).not_disagree disagree).elim

/-- **The supervaluation law.** A policy is exact iff every decided answer is the answer under every admissible
completion, and every undecided realizable state has two admissible completions that disagree. -/
theorem exact_iff :
    Exact admits answer p ↔
      Sound admits answer p ∧ ∀ s, Realizable admits s → p s = none → Disagree admits answer s := by
  constructor
  · intro exact
    refine ⟨exact.sound, fun s real waiting => ?_⟩
    rcases settles_or_disagree (answer := answer) real with ⟨a, settled⟩ | disagree
    · rw [(exact s real a).mpr settled] at waiting
      cases waiting
    · exact disagree
  · rintro ⟨sound, witnessed⟩ s real a
    refine ⟨sound s a, fun settled => ?_⟩
    cases decided : p s with
    | none => exact ((settled.not_disagree) (witnessed s real decided)).elim
    | some b => rw [settled.unique real (sound s b decided)]

theorem Exact.eq_none_iff (exact : Exact admits answer p) {s : S} (real : Realizable admits s) :
    p s = none ↔ Disagree admits answer s :=
  ⟨(exact_iff.mp exact).2 s real, exact.sound.eq_none_of_disagree⟩

/-- **Once decided, decided**: as information grows, a decided answer of an exact policy stays decided. -/
theorem Exact.stable (exact : Exact admits answer p) {s t : S} (refines : Refines admits s t)
    (real : Realizable admits t) {a : α} (decided : p s = some a) : p t = some a :=
  (exact t real a).mpr ((exact.sound s a decided).refine refines)

/-- **The exact policy is the greatest sound policy**: it decides wherever any sound policy decides. -/
theorem Sound.le_exact (sound : Sound admits answer p) (exact : Exact admits answer q) {s : S}
    (real : Realizable admits s) {a : α} (decided : p s = some a) : q s = some a :=
  (exact s real a).mpr (sound s a decided)

theorem Exact.unique (hp : Exact admits answer p) (hq : Exact admits answer q) {s : S}
    (real : Realizable admits s) : p s = q s := by
  cases decided : p s with
  | some a => exact (hp.sound.le_exact hq real decided).symm
  | none =>
      cases other : q s with
      | none => rfl
      | some b => rw [hq.sound.le_exact hp real other] at decided; cases decided

/-- Classically, an exact policy exists. Whether one is computable is a separate question. -/
theorem exists_exact : ∃ p : S → Option α, Exact admits answer p := by
  classical
  refine ⟨fun s => if h : ∃ a, Settles admits answer s a then some h.choose else none, fun s real a => ?_⟩
  by_cases h : ∃ a, Settles admits answer s a
  · simp only [h, ↓reduceDIte, Option.some.injEq]
    exact ⟨fun chosen => chosen ▸ h.choose_spec, fun settled => h.choose_spec.unique real settled⟩
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun settled => h ⟨a, settled⟩

theorem Exact.congr_answer {answer' : C → α} (exact : Exact admits answer p) (same : ∀ c, answer c = answer' c) :
    Exact admits answer' p := by
  have eq : answer = answer' := funext same
  exact eq ▸ exact

theorem Exact.congr_policy (exact : Exact admits answer p) (same : ∀ s, p s = q s) : Exact admits answer q := by
  have eq : p = q := funext same
  exact eq ▸ exact

end Policies

/-! ## Strong Kleene composition -/

section Kleene

/-- Strong Kleene negation on a decided-or-waiting truth value. -/
def kleeneNot : Option Bool → Option Bool := Option.map not

/-- Strong Kleene conjunction: false as soon as either part is false, true when both are true. -/
def kleeneAnd : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Strong Kleene disjunction, the De Morgan dual. -/
def kleeneOr (x y : Option Bool) : Option Bool := kleeneNot (kleeneAnd (kleeneNot x) (kleeneNot y))

variable {admits : S → C → Prop} {f g : C → Bool} {p q : S → Option Bool}

@[simp] theorem kleeneNot_kleeneNot (x : Option Bool) : kleeneNot (kleeneNot x) = x := by
  rcases x with _ | _ | _ <;> rfl

theorem kleeneAnd_eq_some_false {x y : Option Bool} :
    kleeneAnd x y = some false ↔ x = some false ∨ y = some false := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [kleeneAnd]

theorem kleeneAnd_eq_some_true {x y : Option Bool} :
    kleeneAnd x y = some true ↔ x = some true ∧ y = some true := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [kleeneAnd]

theorem kleeneAnd_eq_none {x y : Option Bool} :
    kleeneAnd x y = none ↔
      (x = none ∧ y = none) ∨ (x = none ∧ y = some true) ∨ (x = some true ∧ y = none) := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [kleeneAnd]

/-- A two-valued disagreement is a true completion and a false one. -/
theorem disagree_bool_iff {s : S} :
    Disagree admits f s ↔ (∃ c, admits s c ∧ f c = true) ∧ ∃ c, admits s c ∧ f c = false := by
  constructor
  · rintro ⟨c₁, c₂, h₁, h₂, d⟩
    cases e₁ : f c₁
    · cases e₂ : f c₂
      · exact absurd (e₁.trans e₂.symm) d
      · exact ⟨⟨c₂, h₂, e₂⟩, ⟨c₁, h₁, e₁⟩⟩
    · cases e₂ : f c₂
      · exact ⟨⟨c₁, h₁, e₁⟩, ⟨c₂, h₂, e₂⟩⟩
      · exact absurd (e₁.trans e₂.symm) d
  · rintro ⟨⟨c₁, h₁, t⟩, ⟨c₂, h₂, e⟩⟩
    exact ⟨c₁, c₂, h₁, h₂, by rw [t, e]; decide⟩

/-- Positive witnesses **amalgamate** at `s`: if each part is true under some admissible completion, both are true
under one. -/
def Amalgamates (admits : S → C → Prop) (f g : C → Bool) (s : S) : Prop :=
  (∃ c, admits s c ∧ f c = true) → (∃ c, admits s c ∧ g c = true) → ∃ c, admits s c ∧ f c = true ∧ g c = true

theorem Sound.not (sound : Sound admits f p) : Sound admits (fun c => !f c) (fun s => kleeneNot (p s)) := by
  intro s a decided
  cases h : p s with
  | none => simp [kleeneNot, h] at decided
  | some b =>
      simp only [kleeneNot, h, Option.map_some, Option.some.injEq] at decided
      subst decided
      exact settles_iff.mpr fun c hc => by rw [settles_iff.mp (sound s b h) c hc]

theorem Exact.not (exact : Exact admits f p) : Exact admits (fun c => !f c) (fun s => kleeneNot (p s)) := by
  refine exact_iff.mpr ⟨exact.sound.not, fun s real waiting => ?_⟩
  have none : p s = none := by
    cases h : p s with
    | none => rfl
    | some b => simp [kleeneNot, h] at waiting
  obtain ⟨c₁, c₂, h₁, h₂, different⟩ := (exact.eq_none_iff real).mp none
  exact ⟨c₁, c₂, h₁, h₂, fun same => different (by simpa using same)⟩

theorem Sound.and (hp : Sound admits f p) (hq : Sound admits g q) :
    Sound admits (fun c => f c && g c) (fun s => kleeneAnd (p s) (q s)) := by
  intro s a decided
  apply settles_iff.mpr
  intro c hc
  cases a
  · rcases kleeneAnd_eq_some_false.mp decided with hx | hy
    · show (f c && g c) = false
      rw [settles_iff.mp (hp s _ hx) c hc]; rfl
    · show (f c && g c) = false
      rw [settles_iff.mp (hq s _ hy) c hc]; exact Bool.and_false _
  · obtain ⟨hx, hy⟩ := kleeneAnd_eq_some_true.mp decided
    show (f c && g c) = true
    rw [settles_iff.mp (hp s _ hx) c hc, settles_iff.mp (hq s _ hy) c hc]; rfl

theorem Sound.or (hp : Sound admits f p) (hq : Sound admits g q) :
    Sound admits (fun c => f c || g c) (fun s => kleeneOr (p s) (q s)) := by
  intro s a decided
  have := (hp.not.and hq.not).not s a decided
  exact (settles_congr (fun c _ => by simp)).mp this

/-- **Strong Kleene conjunction is exact iff positive witnesses amalgamate.** -/
theorem exact_and_iff (hp : Exact admits f p) (hq : Exact admits g q) :
    Exact admits (fun c => f c && g c) (fun s => kleeneAnd (p s) (q s)) ↔
      ∀ s, Realizable admits s → Amalgamates admits f g s := by
  constructor
  · intro exact s real ⟨c₁, h₁, t₁⟩ ⟨c₂, h₂, t₂⟩
    by_contra none
    push Not at none
    have allFalse : Settles admits (fun c => f c && g c) s false :=
      settles_iff.mpr fun c hc => by
        cases hf : f c
        · rfl
        · simpa using none c hc hf
    rcases kleeneAnd_eq_some_false.mp ((exact s real false).mpr allFalse) with hx | hy
    · exact absurd (settles_iff.mp (hp.sound s false hx) c₁ h₁) (by simp [t₁])
    · exact absurd (settles_iff.mp (hq.sound s false hy) c₂ h₂) (by simp [t₂])
  · intro amalgamates
    refine exact_iff.mpr ⟨hp.sound.and hq.sound, fun s real waiting => ?_⟩
    rcases kleeneAnd_eq_none.mp waiting with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · obtain ⟨someF, ⟨c, hc, fc⟩⟩ := disagree_bool_iff.mp ((hp.eq_none_iff real).mp hx)
      obtain ⟨someG, _⟩ := disagree_bool_iff.mp ((hq.eq_none_iff real).mp hy)
      obtain ⟨both, hb, fb, gb⟩ := amalgamates s real someF someG
      exact ⟨both, c, hb, hc, by simp [fb, gb, fc]⟩
    · obtain ⟨c₁, c₂, h₁, h₂, d⟩ := (hp.eq_none_iff real).mp hx
      refine ⟨c₁, c₂, h₁, h₂, ?_⟩
      dsimp only
      rw [settles_iff.mp (hq.sound s true hy) c₁ h₁, settles_iff.mp (hq.sound s true hy) c₂ h₂]
      simpa using d
    · obtain ⟨c₁, c₂, h₁, h₂, d⟩ := (hq.eq_none_iff real).mp hy
      refine ⟨c₁, c₂, h₁, h₂, ?_⟩
      dsimp only
      rw [settles_iff.mp (hp.sound s true hx) c₁ h₁, settles_iff.mp (hp.sound s true hx) c₂ h₂]
      simpa using d

/-- Negative witnesses amalgamate: if each part is false under some admissible completion, both are false
under one. -/
def AmalgamatesFalse (admits : S → C → Prop) (f g : C → Bool) (s : S) : Prop :=
  Amalgamates admits (fun c => !f c) (fun c => !g c) s

/-- **Strong Kleene disjunction is exact iff negative witnesses amalgamate.** -/
theorem exact_or_iff (hp : Exact admits f p) (hq : Exact admits g q) :
    Exact admits (fun c => f c || g c) (fun s => kleeneOr (p s) (q s)) ↔
      ∀ s, Realizable admits s → AmalgamatesFalse admits f g s := by
  refine Iff.trans ?_ (exact_and_iff hp.not hq.not)
  constructor
  · intro exact
    have h : Exact admits (fun c => !f c && !g c) (fun s => kleeneNot (kleeneOr (p s) (q s))) :=
      exact.not.congr_answer fun c => by simp
    exact h.congr_policy fun s => kleeneNot_kleeneNot _
  · intro exact
    have h : Exact admits (fun c => !(!f c && !g c)) (fun s => kleeneOr (p s) (q s)) := exact.not
    exact h.congr_answer fun c => by simp

/-- A **top completion** that makes each part true whenever some admissible completion does amalgamates. -/
theorem amalgamates_of_top {s : S} (top : C) (admitted : admits s top)
    (topF : (∃ c, admits s c ∧ f c = true) → f top = true)
    (topG : (∃ c, admits s c ∧ g c = true) → g top = true) : Amalgamates admits f g s :=
  fun someF someG => ⟨top, admitted, topF someF, topG someG⟩

/-- **Independent parts amalgamate**: completions are pairs, admitted componentwise, and each part reads its own
component. -/
theorem amalgamates_of_product {C₁ C₂ : Type*} {admits₁ : S → C₁ → Prop} {admits₂ : S → C₂ → Prop}
    {f : C₁ → Bool} {g : C₂ → Bool} (s : S) :
    Amalgamates (fun s (c : C₁ × C₂) => admits₁ s c.1 ∧ admits₂ s c.2) (fun c => f c.1) (fun c => g c.2) s :=
  fun ⟨c, ⟨h₁, _⟩, fc⟩ ⟨d, ⟨_, h₂⟩, gd⟩ => ⟨(c.1, d.2), ⟨h₁, h₂⟩, fc, gd⟩

end Kleene

/-! ## Sequencing -/

section Sequencing

variable {admits : S → C → Prop} {f : C → β} {h : β → C → α} {p : S → Option β} {k : β → S → Option α}

/-- **Sequencing**: run the first stage; continue with its decided value, and wait while it waits. -/
def seq (p : S → Option β) (k : β → S → Option α) (s : S) : Option α := (p s).bind fun b => k b s

/-- The first stage is **visible** in the composed answer: where it waits, the composed answer disagrees. -/
def Visible (admits : S → C → Prop) (f : C → β) (h : β → C → α) (p : S → Option β) : Prop :=
  ∀ s, Realizable admits s → p s = none → Disagree admits (fun c => h (f c) c) s

theorem sound_seq (hp : Sound admits f p) (hk : ∀ b, Sound admits (h b) (k b)) :
    Sound admits (fun c => h (f c) c) (seq p k) := by
  intro s a decided
  cases first : p s with
  | none => simp [seq, first] at decided
  | some b =>
      simp only [seq, first, Option.bind_some] at decided
      exact settles_iff.mpr fun c hc => by
        rw [settles_iff.mp (hp s b first) c hc]
        exact settles_iff.mp (hk b s a decided) c hc

/-- **Sequencing is exact iff a waiting first stage is visible in the composed answer.** -/
theorem exact_seq_iff (hp : Exact admits f p) (hk : ∀ b, Exact admits (h b) (k b)) :
    Exact admits (fun c => h (f c) c) (seq p k) ↔ Visible admits f h p := by
  constructor
  · intro exact s real waiting
    exact (exact_iff.mp exact).2 s real (by simp [seq, waiting])
  · intro visible
    refine exact_iff.mpr ⟨sound_seq hp.sound fun b => (hk b).sound, fun s real waiting => ?_⟩
    cases first : p s with
    | none => exact visible s real first
    | some b =>
        simp only [seq, first, Option.bind_some] at waiting
        obtain ⟨c₁, c₂, h₁, h₂, d⟩ := ((hk b).eq_none_iff real).mp waiting
        refine ⟨c₁, c₂, h₁, h₂, ?_⟩
        dsimp only
        rw [settles_iff.mp (hp.sound s b first) c₁ h₁, settles_iff.mp (hp.sound s b first) c₂ h₂]
        exact d

/-- **A recorded selection is visible**: the composed answer reports the first stage's value. -/
theorem visible_of_recorded (hp : Exact admits f p) (record : α → β) (recorded : ∀ b c, record (h b c) = b) :
    Visible admits f h p := by
  intro s real waiting
  obtain ⟨c₁, c₂, h₁, h₂, d⟩ := (hp.eq_none_iff real).mp waiting
  exact ⟨c₁, c₂, h₁, h₂, fun same => d (by simpa [recorded] using congrArg record same)⟩

/-- **A lexicographic stage closed under reversal is visible**: if the admissible completions of every state realize
the reverse of each first-stage order they realize, a waiting first stage is ordered both ways. -/
theorem visible_then_of_reversal {f : C → Ordering} {g : C → Ordering} {p : S → Option Ordering}
    (hp : Exact admits f p) (reversal : ∀ s c, admits s c → ∃ c', admits s c' ∧ f c' = (f c).swap) :
    Visible admits f (fun o c => o.then (g c)) p := by
  intro s real waiting
  obtain ⟨c₁, c₂, h₁, h₂, d⟩ := (hp.eq_none_iff real).mp waiting
  -- some completion orders the first stage strictly
  have strict : ∃ c, admits s c ∧ f c ≠ .eq := by
    by_cases e : f c₁ = .eq
    · exact ⟨c₂, h₂, fun e' => d (e.trans e'.symm)⟩
    · exact ⟨c₁, h₁, e⟩
  obtain ⟨c, hc, ne⟩ := strict
  obtain ⟨c', hc', rev⟩ := reversal s c hc
  refine ⟨c, c', hc, hc', ?_⟩
  simp only [rev]
  cases hf : f c <;> simp_all

end Sequencing

/-! ## Witness bases -/

section Basis

variable {admits : S → C → Prop} {answer : C → α}

/-- **A finite witness basis** at `s`: admissible completions realizing every answer an admissible completion
gives. -/
structure Basis (admits : S → C → Prop) (answer : C → α) (s : S) where
  points : List C
  admitted : ∀ c ∈ points, admits s c
  realizes : ∀ c, admits s c → ∃ b ∈ points, answer b = answer c

/-- The answer of a basis: its common answer, if its points agree. -/
def Basis.policy [DecidableEq α] {s : S} (B : Basis admits answer s) : Option α :=
  match B.points with
  | [] => none
  | b :: rest => if rest.all (fun c => answer c == answer b) then some (answer b) else none

/-- **A basis computes the settled answer** from finitely many evaluations. -/
theorem Basis.policy_exact [DecidableEq α] {s : S} (B : Basis admits answer s) (real : Realizable admits s)
    (a : α) : B.policy = some a ↔ Settles admits answer s a := by
  obtain ⟨points, admitted, realizes⟩ := B
  cases points with
  | nil =>
      obtain ⟨c, hc⟩ := real
      obtain ⟨b, member, _⟩ := realizes c hc
      cases member
  | cons b rest =>
      simp only [Basis.policy]
      constructor
      · intro decided
        split at decided
        · rename_i agree
          cases decided
          refine settles_iff.mpr fun c hc => ?_
          obtain ⟨d, member, same⟩ := realizes c hc
          rw [← same]
          rcases List.mem_cons.mp member with rfl | inRest
          · rfl
          · simpa using List.all_eq_true.mp agree d inRest
        · cases decided
      · intro settled
        have head := settles_iff.mp settled b (admitted b (List.mem_cons_self ..))
        have agree : rest.all (fun c => answer c == answer b) = true :=
          List.all_eq_true.mpr fun c member => by
            rw [settles_iff.mp settled c (admitted c (List.mem_cons_of_mem _ member)), head]
            exact beq_self_eq_true a
        simp only [agree, ↓reduceIte]
        rw [head]

/-- Bases at every state give an exact policy. -/
theorem exact_of_bases [DecidableEq α] (B : ∀ s, Basis admits answer s) :
    Exact admits answer fun s => (B s).policy :=
  fun s real a => (B s).policy_exact real a

/-- **An extremal pair is a basis for a two-valued answer**: if the low completion is true only when every
admissible completion is, and the high completion is true when any is. -/
def Basis.ofExtremal {f : C → Bool} {s : S} (low high : C) (lowAdmitted : admits s low)
    (highAdmitted : admits s high) (lowest : f low = true → ∀ c, admits s c → f c = true)
    (highest : ∀ c, admits s c → f c = true → f high = true) : Basis admits f s where
  points := [low, high]
  admitted c member := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact lowAdmitted
    · exact highAdmitted
  realizes c hc := by
    cases hf : f c
    · refine ⟨low, List.mem_cons_self .., ?_⟩
      cases hl : f low
      · rfl
      · rw [lowest hl c hc] at hf; cases hf
    · exact ⟨high, by simp, (highest c hc hf).trans rfl⟩

end Basis

/-! ## Two-valued answers: the semantic verdict -/

section Verdicts

variable {admits : S → C → Prop} {f : C → Bool} {p : S → Option Bool}

/-- A decided truth value as a verdict; waiting is pending. -/
def toVerdict : Option Bool → Verdict
  | some true => .yes
  | some false => .no
  | none => .pending

/-- A verdict as a decided truth value. -/
def ofVerdict : Verdict → Option Bool
  | .yes => some true
  | .no => some false
  | .pending => none

@[simp] theorem ofVerdict_toVerdict (x : Option Bool) : ofVerdict (toVerdict x) = x := by
  rcases x with _ | _ | _ <;> rfl

@[simp] theorem toVerdict_ofVerdict (v : Verdict) : toVerdict (ofVerdict v) = v := by
  cases v <;> rfl

/-- **An exact two-valued policy is the semantic verdict** of `PrefixVerdicts`. -/
theorem verdict_eq_of_exact (exact : Exact admits f p) {s : S} (real : Realizable admits s) :
    Mettapedia.GSLT.PrefixVerdicts.verdict admits (fun c => f c = true) s = some (toVerdict (p s)) := by
  cases decided : p s with
  | some b =>
      have settled := settles_iff.mp ((exact s real b).mp decided)
      cases b
      · exact (Mettapedia.GSLT.PrefixVerdicts.verdict_no_iff real).mpr fun c hc => by
          rw [settled c hc]; decide
      · exact (Mettapedia.GSLT.PrefixVerdicts.verdict_yes_iff real).mpr fun c hc => settled c hc
  | none =>
      obtain ⟨⟨c₁, h₁, t⟩, ⟨c₂, h₂, e⟩⟩ := disagree_bool_iff.mp ((exact.eq_none_iff real).mp decided)
      exact (Mettapedia.GSLT.PrefixVerdicts.verdict_pending_iff ..).mpr
        ⟨⟨c₁, h₁, t⟩, ⟨c₂, h₂, by rw [e]; decide⟩⟩

/-- **A procedure computing the semantic verdict is an exact policy.** -/
theorem exact_of_verdict {ask : S → Verdict}
    (computes : ∀ s, Realizable admits s →
      Mettapedia.GSLT.PrefixVerdicts.verdict admits (fun c => f c = true) s = some (ask s)) :
    Exact admits f fun s => ofVerdict (ask s) := by
  intro s real a
  have v := computes s real
  show ofVerdict (ask s) = some a ↔ _
  cases hv : ask s with
  | yes =>
      rw [hv] at v
      have settled : Settles admits f s true :=
        settles_iff.mpr ((Mettapedia.GSLT.PrefixVerdicts.verdict_yes_iff real).mp v)
      simp only [ofVerdict, Option.some.injEq]
      exact ⟨fun h => h ▸ settled, fun h => settled.unique real h⟩
  | no =>
      rw [hv] at v
      have all := (Mettapedia.GSLT.PrefixVerdicts.verdict_no_iff real).mp v
      have settled : Settles admits f s false := settles_iff.mpr fun c hc => by simpa using all c hc
      simp only [ofVerdict, Option.some.injEq]
      exact ⟨fun h => h ▸ settled, fun h => settled.unique real h⟩
  | pending =>
      rw [hv] at v
      obtain ⟨⟨c₁, h₁, t⟩, ⟨c₂, h₂, n⟩⟩ := (Mettapedia.GSLT.PrefixVerdicts.verdict_pending_iff ..).mp v
      simp only [ofVerdict, reduceCtorEq, false_iff]
      intro settled
      exact n (by rw [settles_iff.mp settled c₂ h₂, ← settles_iff.mp settled c₁ h₁, t])

end Verdicts

/-! ## Partial oracles -/

section Oracles

variable {Q A R : Type*}

/-- A total oracle completes a partial one: it keeps every answer already given. -/
def Completes (o : Q → Option A) (t : Q → A) : Prop := ∀ q a, o q = some a → t q = a

/-- `o'` extends `o`: it keeps every answer `o` gives. -/
def Extends (o o' : Q → Option A) : Prop := ∀ q a, o q = some a → o' q = some a

/-- **A monotone evaluator**: a decided result survives every extension of the oracle. -/
def MonotoneEval (F : (Q → Option A) → Option R) : Prop :=
  ∀ o o', Extends o o' → ∀ r, F o = some r → F o' = some r

theorem completes_iff_extends (o : Q → Option A) (t : Q → A) :
    Completes o t ↔ Extends o (fun q => some (t q)) :=
  forall₂_congr fun _ _ => imp_congr_right fun _ => Option.some_inj.symm

/-- **A monotone evaluator is sound for the supervaluation over total oracles**: its decided result is the result
under every total completion of the oracle. -/
theorem MonotoneEval.sound {F : (Q → Option A) → Option R} (mono : MonotoneEval F) :
    Sound Completes (fun t => F fun q => some (t q)) fun o => (F o).map some := by
  intro o a decided
  cases h : F o with
  | none => simp [h] at decided
  | some r =>
      simp only [h, Option.map_some, Option.some.injEq] at decided
      subst decided
      exact settles_iff.mpr fun t complete => mono o _ ((completes_iff_extends o t).mp complete) r h

end Oracles

/-! ## Controls -/

namespace Controls

/-- No information: every Boolean completion is admissible. -/
abbrev open₀ : Unit → Bool → Prop := fun _ _ => True

theorem open₀_real : Realizable open₀ () := ⟨true, trivial⟩

/-- The identity answer is exactly waited on. -/
theorem identity_exact : Exact open₀ id fun _ => none := by
  refine exact_iff.mpr ⟨fun _ _ h => ?_, fun _ _ _ => ⟨true, false, trivial, trivial, by decide⟩⟩
  cases h

/-- A constant answer is decided. -/
example : Exact open₀ (fun _ => true) fun _ => some true := by
  refine exact_iff.mpr ⟨fun _ a h => ?_, fun _ _ h => ?_⟩
  · cases h
    exact settles_iff.mpr fun _ _ => rfl
  · cases h

/-- **Excluded middle is settled false, yet strong Kleene waits**: the positive witnesses of `x` and `¬x` do not
amalgamate, so conjunction is sound but not exact. -/
theorem excluded_middle :
    kleeneAnd none none = none ∧ Settles open₀ (fun c => id c && !c) () false ∧
      ¬ Exact open₀ (fun c => id c && !c) (fun s => kleeneAnd ((fun _ => none) s) (kleeneNot ((fun _ => none) s))) := by
  refine ⟨rfl, settles_iff.mpr fun c _ => by cases c <;> rfl, fun exact => ?_⟩
  have := (exact () open₀_real false).mpr (settles_iff.mpr fun c _ => by cases c <;> rfl)
  cases this

/-- The same conjunction over independent coordinates is exact. -/
example : ∀ s, Realizable (fun (_ : Unit) (_ : Bool × Bool) => True) s →
    Amalgamates (fun (_ : Unit) (_ : Bool × Bool) => True) (fun c => c.1) (fun c => c.2) s :=
  fun _ _ ⟨c, _, fc⟩ ⟨d, _, gd⟩ => ⟨(c.1, d.2), trivial, fc, gd⟩

/-- **A first stage pending between `eq` and `lt` before a constant `lt`**: every completion orders `lt`, yet
sequencing waits. The completions are not closed under reversal. -/
theorem lexicographic_invisible :
    let f : Bool → Ordering := fun c => if c then .eq else .lt
    Settles open₀ (fun c => (f c).then .lt) () .lt ∧
      seq (fun (_ : Unit) => (none : Option Ordering)) (fun o (_ : Unit) => some (o.then .lt)) () = none := by
  refine ⟨settles_iff.mpr fun c _ => by cases c <;> rfl, rfl⟩

/-- The pair low/high is a basis for the identity answer. -/
example : (Basis.ofExtremal (admits := open₀) (f := id) (s := ()) false true trivial trivial
    (fun h => by cases h) (fun _ _ _ => rfl)).policy = none := rfl

end Controls

end Mettapedia.Logic.Supervaluation
