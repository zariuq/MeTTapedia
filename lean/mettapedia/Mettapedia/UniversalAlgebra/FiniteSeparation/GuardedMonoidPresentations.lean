module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Logic.Relation

/-!
# Finite separation is undecidable for convergent rewrite systems

A *monadic* term `a₁(a₂(⋯ aₖ(x)⋯))` over unary symbols is the word `[a₁, …, aₖ]`
(outermost symbol first). A monadic rule `l(x) → r(x)` rewrites any occurrence of the
word `l`: `p ++ l ++ q → p ++ r ++ q`. So monadic term rewriting is string rewriting.

An algebra for unary symbols is an action `act : α → D → D`; a word acts by composition.
It satisfies the identity `l(x) = r(x)` when the two composites agree on every element.

## The guard construction

Given a monoid presentation with relations `uⱼ = vⱼ` (`|vⱼ| < |uⱼ|`), add for each
relation two fresh unary symbols `fⱼ` (guard) and `gⱼ` (unguard) and the rules
```
  gⱼ(fⱼ(x)) → x          uⱼ(fⱼ(x)) → vⱼ(fⱼ(x)).
```
* Every left side ends in a guard letter that occurs nowhere else in it, so there are no
  critical pairs; every rule shortens the word. The system is terminating and confluent.
* In a **finite** model `fⱼ` has a left inverse, hence is injective, hence surjective, so
  `uⱼ = vⱼ` holds on all of `D`. Conversely every action of the presented monoid extends
  (guards acting as the identity).

Hence two guard-free words `w₁, w₂` are separated by some finite model of the rewrite
system iff they are separated in some finite quotient of the presented monoid.
For group presentations this is the profinite word problem, which is undecidable
(Bridson–Wilton, Thm 2.1 after Slobodskoi): there is a fixed finitely presented group
whose words surviving in some finite quotient form an r.e. non-recursive set.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.GuardedMonoidPresentations

open Relation

/-! ## 1. Monadic rewriting = string rewriting -/

/-- A monadic rule `l(x) → r(x)`, both sides as words (outermost symbol first). -/
structure Rule (α : Type*) where
  lhs : List α
  rhs : List α

variable {α : Type*}

/-- One rewrite step at any position. -/
def Step (R : List (Rule α)) (w w' : List α) : Prop :=
  ∃ ρ ∈ R, ∃ p q : List α, w = p ++ ρ.lhs ++ q ∧ w' = p ++ ρ.rhs ++ q

/-- A word is in normal form if no left side occurs in it. -/
def NF (R : List (Rule α)) (w : List α) : Prop := ∀ w', ¬ Step R w w'

/-! ## 2. Guard discipline gives a terminating, strongly confluent system -/

/-- Structural hypotheses: each left side is `body ++ [g]` with `g` a guard letter and
`body` guard-free; distinct rules have distinct left sides; no left side is a proper
suffix of another; every rule shortens the word. -/
structure Guarded (R : List (Rule α)) (isGuard : α → Prop) : Prop where
  shape : ∀ ρ ∈ R, ∃ body g, ρ.lhs = body ++ [g] ∧ isGuard g ∧ ∀ x ∈ body, ¬ isGuard x
  lhs_inj : ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ρ₁.lhs = ρ₂.lhs → ρ₁ = ρ₂
  no_suffix : ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ∀ a, a ≠ [] → ρ₁.lhs ≠ a ++ ρ₂.lhs
  shorten : ∀ ρ ∈ R, ρ.rhs.length < ρ.lhs.length

section Guarded

variable {R : List (Rule α)} {isGuard : α → Prop}

theorem step_length_lt (hG : Guarded R isGuard) {w w' : List α} (h : Step R w w') :
    w'.length < w.length := by
  obtain ⟨ρ, hρ, p, q, rfl, rfl⟩ := h
  have := hG.shorten ρ hρ
  simp only [List.length_append]
  omega

/-- Termination: every rewrite sequence is finite. -/
theorem terminating (hG : Guarded R isGuard) : WellFounded (flip (Step R)) := by
  refine Subrelation.wf (r := InvImage (· < ·) List.length) ?_ (InvImage.wf _ wellFounded_lt)
  intro a b h
  exact step_length_lt hG h

/-- If a nonempty word `c` is a suffix of a left side `body₁ ++ [g₁]`, then it ends in `g₁`. -/
private theorem suffix_last {a c body : List α} {g : α} (hc : c ≠ [])
    (h : a ++ c = body ++ [g]) : ∃ c', c = c' ++ [g] := by
  rcases List.eq_nil_or_concat c with h0 | ⟨c', z, rfl⟩
  · exact absurd h0 hc
  · refine ⟨c', ?_⟩
    have h2 : (a ++ c') ++ [z] = body ++ [g] := by simpa [List.concat_eq_append] using h
    have hz : z = g := by simpa using (List.append_inj' h2 rfl).2
    simp [List.concat_eq_append, hz]

/-- A guard letter cannot sit in front of a nonempty tail inside a left side. -/
private theorem no_inner_guard {body pre post : List α} {g g' : α} (hpost : post ≠ [])
    (hbody : ∀ x ∈ body, ¬ isGuard x) (hg' : isGuard g')
    (h : body ++ [g] = pre ++ [g'] ++ post) : False := by
  rcases List.eq_nil_or_concat post with h0 | ⟨post', z, rfl⟩
  · exact hpost h0
  · have h2 : body ++ [g] = (pre ++ [g'] ++ post') ++ [z] := by
      simpa [List.concat_eq_append, List.append_assoc] using h
    have hb : body = pre ++ [g'] ++ post' := (List.append_inj' h2 rfl).1
    exact hbody g' (by rw [hb]; simp) hg'

/-- Overlap lemma. Two occurrences of left sides in the same word are either
disjoint or identical (same rule at the same place). Stated for the case where the
first occurrence starts no later than the second. -/
private theorem overlap_cases (hG : Guarded R isGuard)
    {ρ₁ ρ₂ : Rule α} (h₁ : ρ₁ ∈ R) (h₂ : ρ₂ ∈ R) {q₁ a q₂ : List α}
    (hw : ρ₁.lhs ++ q₁ = a ++ ρ₂.lhs ++ q₂) :
    (∃ m, a = ρ₁.lhs ++ m ∧ q₁ = m ++ ρ₂.lhs ++ q₂) ∨ (a = [] ∧ ρ₁ = ρ₂ ∧ q₁ = q₂) := by
  obtain ⟨body₁, g₁, hl₁, hg₁, hb₁⟩ := hG.shape ρ₁ h₁
  obtain ⟨body₂, g₂, hl₂, hg₂, hb₂⟩ := hG.shape ρ₂ h₂
  rw [List.append_assoc] at hw
  rcases List.append_eq_append_iff.mp hw with ⟨m, ha, hq⟩ | ⟨c, hl, hrest⟩
  · -- a = lhs₁ ++ m : disjoint
    exact Or.inl ⟨m, ha, by rw [hq, List.append_assoc]⟩
  · -- lhs₁ = a ++ c, lhs₂ ++ q₂ = c ++ q₁
    by_cases hc : c = []
    · subst hc
      simp only [List.append_nil] at hl
      exact Or.inl ⟨[], by simp [hl], by simpa using hrest.symm⟩
    · -- c is a nonempty suffix of lhs₁, so c ends with g₁
      have hl' : a ++ c = body₁ ++ [g₁] := by rw [← hl₁, hl]
      obtain ⟨c', rfl⟩ := suffix_last hc hl'
      -- compare lhs₂ with c' ++ [g₁] inside lhs₂ ++ q₂ = c' ++ [g₁] ++ q₁
      rcases List.append_eq_append_iff.mp hrest with ⟨d, hcd, _⟩ | ⟨e, hle, _⟩
      · -- c' ++ [g₁] = lhs₂ ++ d
        by_cases hd : d = []
        · subst hd
          simp only [List.append_nil] at hcd
          -- lhs₂ = c' ++ [g₁] = c, so lhs₁ = a ++ lhs₂
          have hsuf : ρ₁.lhs = a ++ ρ₂.lhs := by rw [hl, hcd]
          by_cases ha : a = []
          · subst ha
            simp only [List.nil_append] at hsuf
            have heq := hG.lhs_inj ρ₁ h₁ ρ₂ h₂ hsuf
            refine Or.inr ⟨rfl, heq, ?_⟩
            have : ρ₂.lhs ++ q₂ = ρ₂.lhs ++ q₁ := by rw [hrest, ← hcd]
            exact (List.append_cancel_left this).symm
          · exact absurd hsuf (hG.no_suffix ρ₁ h₁ ρ₂ h₂ a ha)
        · -- the guard g₂ of lhs₂ sits strictly inside lhs₁
          exfalso
          have : body₁ ++ [g₁] = (a ++ body₂) ++ [g₂] ++ d := by
            rw [← hl₁, hl, hcd, hl₂]; simp [List.append_assoc]
          exact no_inner_guard hd hb₁ hg₂ this
      · -- lhs₂ = c' ++ [g₁] ++ e with e nonempty (else covered above): guard g₁ inside lhs₂
        by_cases he : e = []
        · subst he
          simp only [List.append_nil] at hle
          -- lhs₂ = c, same as the d = [] case
          have hsuf : ρ₁.lhs = a ++ ρ₂.lhs := by rw [hl, hle]
          by_cases ha : a = []
          · subst ha
            simp only [List.nil_append] at hsuf
            have heq := hG.lhs_inj ρ₁ h₁ ρ₂ h₂ hsuf
            refine Or.inr ⟨rfl, heq, ?_⟩
            have : ρ₂.lhs ++ q₂ = ρ₂.lhs ++ q₁ := by rw [hrest, ← hle]
            exact (List.append_cancel_left this).symm
          · exact absurd hsuf (hG.no_suffix ρ₁ h₁ ρ₂ h₂ a ha)
        · exfalso
          have : body₂ ++ [g₂] = c' ++ [g₁] ++ e := by rw [← hl₂, hle]
          exact no_inner_guard he hb₂ hg₁ this

/-- Strong local confluence: two one-step reducts are joined by at most one step on
each side. -/
theorem local_diamond (hG : Guarded R isGuard) (w w₁ w₂ : List α)
    (h₁ : Step R w w₁) (h₂ : Step R w w₂) :
    ∃ w₃, ReflGen (Step R) w₁ w₃ ∧ ReflGen (Step R) w₂ w₃ := by
  obtain ⟨ρ₁, hρ₁, p₁, q₁, hw₁, rfl⟩ := h₁
  obtain ⟨ρ₂, hρ₂, p₂, q₂, hw₂, rfl⟩ := h₂
  have hw : p₁ ++ (ρ₁.lhs ++ q₁) = p₂ ++ (ρ₂.lhs ++ q₂) := by
    simpa [List.append_assoc] using hw₁.symm.trans hw₂
  rcases List.append_eq_append_iff.mp hw with ⟨a, hp, hrest⟩ | ⟨a, hp, hrest⟩
  · -- p₂ = p₁ ++ a
    rcases overlap_cases hG hρ₁ hρ₂ (by simpa [List.append_assoc] using hrest) with
      ⟨m, ha, hq⟩ | ⟨ha, heq, hq⟩
    · refine ⟨p₁ ++ ρ₁.rhs ++ m ++ ρ₂.rhs ++ q₂, ReflGen.single ?_, ReflGen.single ?_⟩
      · exact ⟨ρ₂, hρ₂, p₁ ++ ρ₁.rhs ++ m, q₂, by simp [hq, List.append_assoc], rfl⟩
      · refine ⟨ρ₁, hρ₁, p₁, m ++ ρ₂.rhs ++ q₂, ?_, by simp [List.append_assoc]⟩
        rw [hp, ha]; simp [List.append_assoc]
    · subst heq; subst hq
      refine ⟨p₁ ++ ρ₁.rhs ++ q₁, ReflGen.refl, ?_⟩
      rw [hp, ha, List.append_nil]
  · -- p₁ = p₂ ++ a
    rcases overlap_cases hG hρ₂ hρ₁ (by simpa [List.append_assoc] using hrest) with
      ⟨m, ha, hq⟩ | ⟨ha, heq, hq⟩
    · refine ⟨p₂ ++ ρ₂.rhs ++ m ++ ρ₁.rhs ++ q₁, ReflGen.single ?_, ReflGen.single ?_⟩
      · refine ⟨ρ₂, hρ₂, p₂, m ++ ρ₁.rhs ++ q₁, ?_, by simp [List.append_assoc]⟩
        rw [hp, ha]; simp [List.append_assoc]
      · exact ⟨ρ₁, hρ₁, p₂ ++ ρ₂.rhs ++ m, q₁, by simp [hq, List.append_assoc], rfl⟩
    · subst heq; subst hq
      refine ⟨p₂ ++ ρ₂.rhs ++ q₂, ?_, ReflGen.refl⟩
      rw [hp, ha, List.append_nil]

/-- Confluence (Church–Rosser property of the rewrite relation). -/
theorem confluent (hG : Guarded R isGuard) {a b c : List α}
    (hab : ReflTransGen (Step R) a b) (hac : ReflTransGen (Step R) a c) :
    Join (ReflTransGen (Step R)) b c := by
  refine church_rosser (fun x y z hxy hxz => ?_) hab hac
  obtain ⟨w, h1, h2⟩ := local_diamond hG x y z hxy hxz
  exact ⟨w, h1, h2.to_reflTransGen⟩

/-- Convertible words are joinable. -/
theorem eqvGen_join (hG : Guarded R isGuard) {a b : List α} (h : EqvGen (Step R) a b) :
    Join (ReflTransGen (Step R)) a b := by
  induction h with
  | rel x y hxy => exact ⟨y, ReflTransGen.single hxy, ReflTransGen.refl⟩
  | refl x => exact ⟨x, ReflTransGen.refl, ReflTransGen.refl⟩
  | symm x y _ ih =>
      obtain ⟨w, h1, h2⟩ := ih
      exact ⟨w, h2, h1⟩
  | trans x y z _ _ ihxy ihyz =>
      obtain ⟨u, hxu, hyu⟩ := ihxy
      obtain ⟨v, hyv, hzv⟩ := ihyz
      obtain ⟨w, huw, hvw⟩ := confluent hG hyu hyv
      exact ⟨w, hxu.trans huw, hzv.trans hvw⟩

/-- Words without guard letters are normal forms. -/
theorem nf_of_guardFree (hG : Guarded R isGuard) {w : List α}
    (hw : ∀ x ∈ w, ¬ isGuard x) : NF R w := by
  rintro w' ⟨ρ, hρ, p, q, rfl, -⟩
  obtain ⟨body, g, hl, hg, -⟩ := hG.shape ρ hρ
  exact hw g (by rw [hl]; simp) hg

/-- Distinct guard-free words are kept apart by the rewrite system (they are not
equationally equivalent). -/
theorem guardFree_apart (hG : Guarded R isGuard) {w₁ w₂ : List α}
    (h₁ : ∀ x ∈ w₁, ¬ isGuard x) (h₂ : ∀ x ∈ w₂, ¬ isGuard x) (hne : w₁ ≠ w₂) :
    ¬ EqvGen (Step R) w₁ w₂ := by
  intro h
  obtain ⟨w, hw₁, hw₂⟩ := eqvGen_join hG h
  have e₁ : w₁ = w := by
    rcases hw₁.cases_head with h | ⟨x, hx, -⟩
    · exact h
    · exact absurd hx (nf_of_guardFree hG h₁ x)
  have e₂ : w₂ = w := by
    rcases hw₂.cases_head with h | ⟨x, hx, -⟩
    · exact h
    · exact absurd hx (nf_of_guardFree hG h₂ x)
  exact hne (e₁.trans e₂.symm)

end Guarded

/-! ## 3. Unary algebras (models of monadic identities) -/

/-- Evaluate a word in an action: `[a₁,…,aₖ]` acts as `a₁ ∘ ⋯ ∘ aₖ`. -/
def evalW {D : Type*} (act : α → D → D) : List α → D → D
  | [], d => d
  | a :: w, d => act a (evalW act w d)

@[simp] theorem evalW_nil {D : Type*} (act : α → D → D) (d : D) : evalW act [] d = d := rfl

@[simp] theorem evalW_cons {D : Type*} (act : α → D → D) (a : α) (w : List α) (d : D) :
    evalW act (a :: w) d = act a (evalW act w d) := rfl

theorem evalW_append {D : Type*} (act : α → D → D) (w w' : List α) (d : D) :
    evalW act (w ++ w') d = evalW act w (evalW act w' d) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- An action satisfies a set of monadic identities. -/
def Models {D : Type*} (act : α → D → D) (R : List (Rule α)) : Prop :=
  ∀ ρ ∈ R, ∀ d, evalW act ρ.lhs d = evalW act ρ.rhs d

/-- Soundness of rewriting: a model identifies a word with its reducts. -/
theorem models_step {D : Type*} {act : α → D → D} {R : List (Rule α)} (hM : Models act R)
    {w w' : List α} (h : Step R w w') (d : D) : evalW act w d = evalW act w' d := by
  obtain ⟨ρ, hρ, p, q, rfl, rfl⟩ := h
  simp only [evalW_append, hM ρ hρ]

/-! ## 4. The guard construction for a monoid presentation -/

/-- Letters of the guarded system: presentation letters, guards `fⱼ`, unguards `gⱼ`. -/
inductive Letter (β ι : Type*)
  | base : β → Letter β ι
  | guard : ι → Letter β ι
  | unguard : ι → Letter β ι
  deriving DecidableEq

variable {β ι : Type*}

def Letter.IsGuard : Letter β ι → Prop
  | .guard _ => True
  | _ => False

/-- A monoid presentation: finitely many relations `u = v` with `|v| < |u|`. -/
structure Presentation (β ι : Type*) where
  rels : ι → List β × List β
  idx : List ι
  idx_nodup : idx.Nodup
  shorten : ∀ j ∈ idx, (rels j).2.length < (rels j).1.length

/-- Rewrite rules of the guarded system:
`gⱼ(fⱼ(x)) → x` and `uⱼ(fⱼ(x)) → vⱼ(fⱼ(x))` for each relation index `j`. -/
def guardedRules (P : Presentation β ι) : List (Rule (Letter β ι)) :=
  P.idx.flatMap fun j =>
    [⟨[.unguard j, .guard j], []⟩,
     ⟨(P.rels j).1.map .base ++ [.guard j], (P.rels j).2.map .base ++ [.guard j]⟩]

theorem mem_guardedRules {P : Presentation β ι} {ρ : Rule (Letter β ι)} :
    ρ ∈ guardedRules P ↔ ∃ j ∈ P.idx,
      ρ = ⟨[.unguard j, .guard j], []⟩ ∨
      ρ = ⟨(P.rels j).1.map .base ++ [.guard j], (P.rels j).2.map .base ++ [.guard j]⟩ := by
  simp [guardedRules, List.mem_flatMap]

theorem guarded (P : Presentation β ι) : Guarded (guardedRules P) Letter.IsGuard := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨j, -, rfl | rfl⟩ := mem_guardedRules.mp hρ
    · exact ⟨[.unguard j], .guard j, rfl, trivial, by simp [Letter.IsGuard]⟩
    · refine ⟨(P.rels j).1.map .base, .guard j, rfl, trivial, ?_⟩
      intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      simp [Letter.IsGuard]
  · intro ρ₁ h₁ ρ₂ h₂ heq
    obtain ⟨j₁, hj₁, e₁ | e₁⟩ := mem_guardedRules.mp h₁ <;>
    obtain ⟨j₂, hj₂, e₂ | e₂⟩ := mem_guardedRules.mp h₂ <;> subst e₁ <;> subst e₂
    · simp at heq; subst heq; rfl
    · -- [ug j₁, g j₁] = map base u ++ [g j₂]: impossible (ug is not base) or base mismatch
      exfalso
      simp only at heq
      have hlen := congrArg List.length heq
      simp at hlen
      have hu : (P.rels j₂).1.length = 1 := by omega
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hu
      rw [hb] at heq; simp at heq
    · exfalso
      simp only at heq
      have hlen := congrArg List.length heq
      simp at hlen
      have hu : (P.rels j₁).1.length = 1 := by omega
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hu
      rw [hb] at heq; simp at heq
    · simp only at heq
      have hg : (Letter.guard j₁ : Letter β ι) = .guard j₂ := by
        have := congrArg List.getLast? heq
        simpa using this
      cases hg
      rfl
  · intro ρ₁ h₁ ρ₂ h₂ a ha heq
    obtain ⟨j₁, hj₁, e₁ | e₁⟩ := mem_guardedRules.mp h₁ <;>
    obtain ⟨j₂, hj₂, e₂ | e₂⟩ := mem_guardedRules.mp h₂ <;> subst e₁ <;> subst e₂ <;>
      simp only at heq
    · have := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact ha (List.length_eq_zero_iff.mp (by omega))
    · -- [ug, g] = a ++ (map base u ++ [g]) with a ≠ []: u = [] contradicts shortening,
      -- otherwise lengths force a too short
      have hs := P.shorten j₂ hj₂
      have := congrArg List.length heq
      simp at this
      have : a.length = 0 := by omega
      exact ha (List.length_eq_zero_iff.mp this)
    · -- map base u ++ [g] = a ++ [ug, g]: the letter before the guard would be ug
      exfalso
      have h2 : (P.rels j₁).1.map .base ++ [Letter.guard j₁] =
          (a ++ [Letter.unguard j₂]) ++ [Letter.guard j₂] := by
        rw [heq]; simp [List.append_assoc]
      have hb := (List.append_inj' h2 rfl).1
      have : (Letter.unguard j₂ : Letter β ι) ∈ (P.rels j₁).1.map .base := by
        rw [hb]; simp
      obtain ⟨b, -, hb'⟩ := List.mem_map.mp this
      cases hb'
    · -- map base u₁ ++ [g j₁] = a ++ map base u₂ ++ [g j₂]: j₁ = j₂, then lengths contradict
      have hg : (Letter.guard j₁ : Letter β ι) = .guard j₂ := by
        have := congrArg List.getLast? heq
        simpa using this
      cases hg
      have := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at this
      exact ha (List.length_eq_zero_iff.mp (by omega))
  · intro ρ hρ
    obtain ⟨j, hj, rfl | rfl⟩ := mem_guardedRules.mp hρ
    · simp
    · have := P.shorten j hj
      simp; omega

/-- The guarded system is convergent: terminating and confluent. -/
theorem guardedRules_convergent (P : Presentation β ι) :
    WellFounded (flip (Step (guardedRules P))) ∧
    ∀ {a b c : List (Letter β ι)}, ReflTransGen (Step (guardedRules P)) a b →
      ReflTransGen (Step (guardedRules P)) a c → Join (ReflTransGen (Step (guardedRules P))) b c :=
  ⟨terminating (guarded P), fun hab hac => confluent (guarded P) hab hac⟩

/-- Distinct presentation words (applied to the base point) are kept apart. -/
theorem base_words_apart (P : Presentation β ι) {w₁ w₂ : List β} (hne : w₁ ≠ w₂) :
    ¬ EqvGen (Step (guardedRules P)) (w₁.map .base) (w₂.map .base) := by
  refine guardFree_apart (guarded P) ?_ ?_ ?_
  · intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; simp [Letter.IsGuard]
  · intro x hx; obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx; simp [Letter.IsGuard]
  · intro h; exact hne (List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) h)

/-! ## 5. Finite models of the guarded system are finite actions of the presented monoid -/

/-- Dedekind step. In a finite model of the guarded system every relation holds as an
identity: the guard has a left inverse, so it is injective, so it is surjective. -/
theorem finite_model_satisfies_relations (P : Presentation β ι) {D : Type*} [Finite D]
    {act : Letter β ι → D → D} (hM : Models act (guardedRules P)) (j : ι) (hj : j ∈ P.idx)
    (d : D) :
    evalW act ((P.rels j).1.map .base) d = evalW act ((P.rels j).2.map .base) d := by
  have hinv : ∀ e, act (.unguard j) (act (.guard j) e) = e := by
    intro e
    have := hM ⟨[.unguard j, .guard j], []⟩ (mem_guardedRules.mpr ⟨j, hj, Or.inl rfl⟩) e
    simpa using this
  have hinj : Function.Injective (act (.guard j)) := by
    intro x y hxy
    rw [← hinv x, ← hinv y, hxy]
  obtain ⟨e, rfl⟩ := Finite.injective_iff_surjective.mp hinj d
  have := hM _ (mem_guardedRules.mpr ⟨j, hj, Or.inr rfl⟩) e
  simpa [evalW_append] using this

/-- A monoid homomorphism from the free monoid that respects the relations extends to a
model of the guarded system on the monoid itself (guards act trivially). -/
theorem model_of_hom (P : Presentation β ι) {Q : Type*} [Monoid Q] (φ : FreeMonoid β →* Q)
    (hφ : ∀ j ∈ P.idx, φ (FreeMonoid.ofList (P.rels j).1) = φ (FreeMonoid.ofList (P.rels j).2)) :
    Models (fun (x : Letter β ι) (q : Q) =>
      match x with
      | .base b => φ (FreeMonoid.of b) * q
      | .guard _ => q
      | .unguard _ => q) (guardedRules P) := by
  have key : ∀ (w : List β) (q : Q),
      evalW (fun (x : Letter β ι) (q : Q) =>
        match x with
        | .base b => φ (FreeMonoid.of b) * q
        | .guard _ => q
        | .unguard _ => q) (w.map .base) q = φ (FreeMonoid.ofList w) * q := by
    intro w q
    induction w with
    | nil => simp
    | cons b w ih =>
        simp only [List.map_cons, evalW_cons, ih]
        rw [← mul_assoc, ← map_mul]
        rfl
  intro ρ hρ d
  obtain ⟨j, hj, rfl | rfl⟩ := mem_guardedRules.mp hρ
  · simp
  · simp only [evalW_append, evalW_cons, evalW_nil, key, hφ j hj]

/-- Main equivalence (monoids). Two words are separated by some finite model of the
guarded rewrite system (evaluated at some point) iff they are separated in some finite
monoid quotient of the presented monoid. -/
theorem finSep_iff_finite_quotient (P : Presentation β ι) (w₁ w₂ : List β) :
    (∃ (D : Type) (_ : Finite D) (act : Letter β ι → D → D) (c₀ : D),
        Models act (guardedRules P) ∧
        evalW act (w₁.map .base) c₀ ≠ evalW act (w₂.map .base) c₀) ↔
    (∃ (Q : Type) (_ : Monoid Q) (_ : Finite Q) (φ : FreeMonoid β →* Q),
        (∀ j ∈ P.idx, φ (FreeMonoid.ofList (P.rels j).1) = φ (FreeMonoid.ofList (P.rels j).2)) ∧
        φ (FreeMonoid.ofList w₁) ≠ φ (FreeMonoid.ofList w₂)) := by
  constructor
  · rintro ⟨D, hD, act, c₀, hM, hsep⟩
    -- the transformation monoid of D
    have : Finite (Function.End D) := inferInstanceAs (Finite (D → D))
    let φ : FreeMonoid β →* Function.End D := FreeMonoid.lift fun b => act (.base b)
    have hφ : ∀ (w : List β), (φ (FreeMonoid.ofList w) : D → D) = evalW act (w.map .base) := by
      intro w
      induction w with
      | nil => rfl
      | cons b w ih =>
          funext d
          have : φ (FreeMonoid.ofList (b :: w)) = φ (FreeMonoid.of b) * φ (FreeMonoid.ofList w) := by
            rw [← map_mul]; rfl
          rw [this]
          change (φ (FreeMonoid.of b)) ((φ (FreeMonoid.ofList w) : D → D) d) = _
          rw [ih]
          rfl
    refine ⟨Function.End D, inferInstance, inferInstance, φ, ?_, ?_⟩
    · intro j hj
      apply funext
      intro d
      have h1 := congrFun (hφ (P.rels j).1) d
      have h2 := congrFun (hφ (P.rels j).2) d
      change (φ (FreeMonoid.ofList (P.rels j).1) : D → D) d =
        (φ (FreeMonoid.ofList (P.rels j).2) : D → D) d
      rw [h1, h2]
      exact finite_model_satisfies_relations P hM j hj d
    · intro h
      apply hsep
      have := congrArg (fun f : Function.End D => (f : D → D) c₀) h
      simpa [hφ] using this
  · rintro ⟨Q, hQ, hfin, φ, hrel, hsep⟩
    refine ⟨Q, hfin, _, 1, model_of_hom P φ hrel, ?_⟩
    have key : ∀ (w : List β) (q : Q),
        evalW (fun (x : Letter β ι) (q : Q) =>
          match x with
          | .base b => φ (FreeMonoid.of b) * q
          | .guard _ => q
          | .unguard _ => q) (w.map .base) q = φ (FreeMonoid.ofList w) * q := by
      intro w q
      induction w with
      | nil => simp
      | cons b w ih =>
          simp only [List.map_cons, evalW_cons, ih]
          rw [← mul_assoc, ← map_mul]
          rfl
    rw [key, key, mul_one, mul_one]
    exact hsep

/-! ## 6. Group presentations: the profinite word problem -/

section Groups

variable {γ : Type} [Fintype γ] [DecidableEq γ]

/-- Formal inverse of a letter (Mathlib convention: `(b, true)` is `b`, `(b, false)` is `b⁻¹`). -/
def invLetter (x : γ × Bool) : γ × Bool := (x.1, !x.2)

/-- Relation indices: one per letter (`x · x⁻¹ = 1`) and one per nontrivial relator. -/
abbrev GIdx (rs : List (FreeGroup γ)) := (γ × Bool) ⊕ Fin rs.length

/-- The monoid presentation of the group `⟨γ | rs⟩`: letters `γ × Bool`, relations
`x x⁻¹ = 1` for every letter and `r = 1` for every relator `r ≠ 1`. -/
noncomputable def groupPresentation (rs : List (FreeGroup γ)) : Presentation (γ × Bool) (GIdx rs) where
  rels := fun
    | .inl x => ([x, invLetter x], [])
    | .inr i => ((rs.get i).toWord, [])
  idx := (Finset.univ : Finset (γ × Bool)).toList.map Sum.inl ++
    ((List.finRange rs.length).filter fun i => rs.get i ≠ 1).map Sum.inr
  idx_nodup := by
    refine List.Nodup.append ?_ ?_ ?_
    · exact (Finset.nodup_toList _).map Sum.inl_injective
    · exact ((List.nodup_finRange _).filter _).map Sum.inr_injective
    · intro a ha hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, -, hi⟩ := List.mem_map.mp hb
      cases hi
  shorten := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      simp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hne : rs.get i ≠ 1 := by simpa using (List.mem_filter.mp hi).2
      simp only [List.length_nil]
      exact List.length_pos_iff.mpr (fun h0 => hne (FreeGroup.toWord_eq_nil_iff.mp h0))

omit [Fintype γ] [DecidableEq γ] in
/-- Monoid word evaluation of a letter map agrees with the free-group lift on reduced words. -/
private theorem lift_mk_eq {Q : Type} [Monoid Q] (u : γ → Qˣ) (L : List (γ × Bool)) :
    ((FreeGroup.lift u (FreeGroup.mk L) : Qˣ) : Q) =
      (FreeMonoid.lift (fun x : γ × Bool => ((bif x.2 then u x.1 else (u x.1)⁻¹ : Qˣ) : Q)))
        (FreeMonoid.ofList L) := by
  rw [FreeGroup.lift_mk, FreeMonoid.lift_ofList]
  induction L with
  | nil => simp
  | cons x L ih => rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.prod_cons]

/-- Main equivalence (groups). A reduced word `w` is separated from the base point by
some finite model of the guarded rewrite system iff `w` survives in some finite quotient
of the presented group `⟨γ | rs⟩`. -/
theorem finSep_iff_profinite_nontrivial (rs : List (FreeGroup γ)) (w : FreeGroup γ) :
    (∃ (D : Type) (_ : Finite D) (act : Letter (γ × Bool) (GIdx rs) → D → D) (c₀ : D),
        Models act (guardedRules (groupPresentation rs)) ∧
        evalW act (w.toWord.map .base) c₀ ≠ c₀) ↔
    (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : PresentedGroup {r | r ∈ rs} →* Q),
        φ (PresentedGroup.mk _ w) ≠ 1) := by
  have hmono := finSep_iff_finite_quotient (groupPresentation rs) w.toWord []
  simp only [List.map_nil, evalW_nil] at hmono
  rw [hmono]
  constructor
  · rintro ⟨Q, hQ, hfin, ψ, hrel, hsep⟩
    -- letters and their formal inverses act as mutually inverse units
    have hpair : ∀ x : γ × Bool, ψ (FreeMonoid.of x) * ψ (FreeMonoid.of (invLetter x)) = 1 := by
      intro x
      have hx : Sum.inl x ∈ (groupPresentation rs).idx := by
        simp [groupPresentation]
      have := hrel (Sum.inl x) hx
      simpa [groupPresentation, ← map_mul] using this
    let u : γ → Qˣ := fun b =>
      ⟨ψ (FreeMonoid.of (b, true)), ψ (FreeMonoid.of (b, false)),
        by simpa [invLetter] using hpair (b, true), by simpa [invLetter] using hpair (b, false)⟩
    have hletter : ∀ x : γ × Bool,
        ((bif x.2 then u x.1 else (u x.1)⁻¹ : Qˣ) : Q) = ψ (FreeMonoid.of x) := by
      rintro ⟨b, t⟩; cases t <;> rfl
    have hψlist : ∀ L : List (γ × Bool),
        ψ (FreeMonoid.ofList L) = (L.map fun x => ψ (FreeMonoid.of x)).prod := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih => rw [FreeMonoid.ofList_cons, map_mul, ih, List.map_cons, List.prod_cons]
    have hword : ∀ L : List (γ × Bool),
        ((FreeGroup.lift u (FreeGroup.mk L) : Qˣ) : Q) = ψ (FreeMonoid.ofList L) := by
      intro L
      rw [lift_mk_eq, FreeMonoid.lift_ofList, hψlist]
      congr 1
      exact List.map_congr_left (fun x _ => hletter x)
    have hrels : ∀ r ∈ ({r | r ∈ rs} : Set (FreeGroup γ)), FreeGroup.lift u r = 1 := by
      intro r hr
      by_cases h1 : r = 1
      · simp [h1]
      · obtain ⟨i, rfl⟩ := List.get_of_mem hr
        have h1' : rs[(i : ℕ)] ≠ 1 := by simpa using h1
        have hi : Sum.inr i ∈ (groupPresentation rs).idx := by
          simp [groupPresentation, h1']
        have := hrel (Sum.inr i) hi
        apply Units.ext
        rw [← FreeGroup.mk_toWord (x := rs.get i), hword]
        simpa [groupPresentation] using this
    have : Finite Qˣ := Finite.of_injective _ Units.val_injective
    refine ⟨Qˣ, inferInstance, this, PresentedGroup.toGroup hrels, ?_⟩
    have hcomp : (PresentedGroup.toGroup hrels).comp (PresentedGroup.mk _) = FreeGroup.lift u := by
      apply FreeGroup.ext_hom
      intro b
      rw [FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of hrels
    intro h1
    apply hsep
    have h2 : FreeGroup.lift u w = 1 := by
      rw [← hcomp]; exact h1
    have h3 := congrArg (fun v : Qˣ => (v : Q)) h2
    simp only [Units.val_one] at h3
    rw [← FreeGroup.mk_toWord (x := w), hword] at h3
    rw [h3]
    exact (map_one ψ).symm
  · rintro ⟨Q, hQ, hfin, φ, hsep⟩
    let g : γ → Q := fun b => φ (PresentedGroup.of b)
    let ψ : FreeMonoid (γ × Bool) →* Q :=
      FreeMonoid.lift fun x => bif x.2 then g x.1 else (g x.1)⁻¹
    have hcomp : φ.comp (PresentedGroup.mk _) = FreeGroup.lift g := by
      apply FreeGroup.ext_hom
      intro b
      rw [FreeGroup.lift_apply_of]
      rfl
    have hword : ∀ L : List (γ × Bool),
        ψ (FreeMonoid.ofList L) = φ (PresentedGroup.mk _ (FreeGroup.mk L)) := by
      intro L
      have := congrArg (fun F : FreeGroup γ →* Q => F (FreeGroup.mk L)) hcomp
      simp only [MonoidHom.coe_comp, Function.comp_apply] at this
      rw [this, FreeGroup.lift_mk, FreeMonoid.lift_ofList]
    refine ⟨Q, inferInstance, hfin, ψ, ?_, ?_⟩
    · intro j hj
      rcases j with ⟨b, t⟩ | i
      · change ψ (FreeMonoid.ofList [(b, t), invLetter (b, t)]) = ψ (FreeMonoid.ofList [])
        simp only [ψ, FreeMonoid.lift_ofList, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, invLetter]
        cases t <;> simp
      · simp only [groupPresentation]
        rw [hword, FreeGroup.mk_toWord]
        have hmem : rs.get i ∈ ({r | r ∈ rs} : Set (FreeGroup γ)) := List.get_mem rs i
        have : PresentedGroup.mk {r | r ∈ rs} (rs.get i) = 1 :=
          PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hmem)
        rw [this, map_one]
        rfl
    · rw [hword, FreeGroup.mk_toWord]
      intro h
      apply hsep
      rw [h]
      rfl

end Groups

end Mettapedia.UniversalAlgebra.FiniteSeparation.GuardedMonoidPresentations
