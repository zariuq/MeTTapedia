module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationProjection
public import Mathlib.Data.List.Forall2

/-!
# Branch-local budgets for two implementations of one scoped program

The grade is a bound on the total charge along any *one* branch.
Sequencing spends the first bound before handing the answer to the body;
choice offers both alternatives the starting budget. A relation between
private states weakens as the observer loses future operations.
Primitive preservation lifts through every constructor and is necessary
for the raw language. No part of the proof equates private states.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.Budget

open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

variable {H O : Type} {S T I : Type*} {m n : ℕ}

def charge (price : O → ℕ) : {k : ℕ} → Code H O k → ℕ
  | _, .returnValue _ => 0
  | _, .call op _ => price op
  | _, .choose l r => max (charge price l) (charge price r)
  | _, .sequence x y | _, .sequenceSigma x y => charge price x + charge price y

def Outcome {A : Type*} (R : S → T → Prop)
    (x : WorldResult S A I) (y : WorldResult T A I) : Prop :=
  x.branch = y.branch ∧ x.answer = y.answer ∧ x.intents = y.intents ∧ R x.state y.state

variable (price : O → ℕ) (R : ℕ → S → T → Prop)
  (source : Worlds H O S I m) (target : Worlds H O T I m)

def Decreases : Prop := ∀ ⦃k b s t⦄, k ≤ b → R b s t → R k s t

def Preserves : Prop :=
  ∀ (op : O) (arg : Tm H m) (s : S) (t : T) (path : BranchTrace) (b : ℕ),
    price op ≤ b → R b s t →
    List.Forall₂ (Outcome (R (b - price op))) (source op arg s path) (target op arg t path)

def Simulates : Prop :=
  ∀ ⦃k : ℕ⦄ (p : Code H O k) (σ : Sub H k m) (s : S) (t : T) (path : BranchTrace) (b : ℕ),
    charge price p ≤ b → R b s t →
    List.Forall₂ (Outcome (R (b - charge price p))) (p.worlds source σ s path)
      (p.worlds target σ t path)

theorem lift (mono : Decreases R) (step : Preserves price R source target) :
    Simulates price R source target := by
  intro k p σ s t path b fits before
  induction p generalizing s t path b with
  | returnValue => exact .cons ⟨rfl,rfl,rfl,before⟩ .nil
  | call op arg => exact step op (subst σ arg) s t path b fits before
  | choose p q left right =>
    simp only [charge] at fits
    have l := left σ s t (false :: path) b (by omega) before
    have r := right σ s t (true :: path) b (by omega) before
    simp only [charge,Code.worlds]
    apply List.rel_append
    · exact l.imp (fun _ _ h => ⟨h.1,h.2.1,h.2.2.1,mono (by omega) h.2.2.2⟩)
    exact r.imp (fun _ _ h => ⟨h.1,h.2.1,h.2.2.1,mono (by omega) h.2.2.2⟩)
  | sequence x y first body | sequenceSigma x y first body =>
    rw [charge] at fits ⊢
    rw [Code.worlds,Code.worlds,← Nat.sub_sub]
    refine List.rel_flatMap (first σ s t path b (by omega) before) ?_
    intro u v hv
    have tail := body (consSub u.answer σ) u.state v.state u.branch
      (b - charge price x) (by omega) hv.2.2.2
    dsimp only
    rw [← hv.1,← hv.2.1,← hv.2.2.1]
    refine List.rel_map ?_ tail
    intro w z h
    exact ⟨h.1,by simp only [h.2.1],by simp only [h.2.2.1],h.2.2.2⟩

theorem preserving_iff (mono : Decreases R) :
    Preserves price R source target ↔ Simulates price R source target := by
  refine ⟨lift price R source target mono,?_⟩
  intro sim op arg s t p b fits r
  simpa only [Code.worlds,charge,subst_ids] using
    sim (.call op arg) ids s t p b fits r

def record {A : Type*} (w : WorldResult S A I) := (w.branch,w.answer,w.intents)

theorem public_eq {A : Type*} {u : List (WorldResult S A I)} {v : List (WorldResult T A I)}
    {R' : S → T → Prop} (matchUp : List.Forall₂ (Outcome R') u v) :
    u.map record = v.map record := by
  induction matchUp with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,record,h.1,h.2.1,h.2.2.1,ih]

namespace Controls

/-- Two remaining timeouts can look like one until the second tick. -/
def tick : Worlds Bool Bool ℕ Bool 0 :=
  fun _ x s path => [⟨path,x,s-1,[decide (0 < s)]⟩]

def horizon (b s t : ℕ) := min b s = min b t

theorem weakens : Decreases horizon := by
  intro k b s t h eq
  unfold horizon at *
  omega

theorem until_tick : Simulates (fun _ => 1) horizon tick tick := by
  apply lift _ _ _ _ weakens
  intro _ x s t path b within eq
  change 1 ≤ b at within
  refine .cons ⟨rfl,rfl,?_,?_⟩ .nil
  · have same : 0 < s ↔ 0 < t := by
      unfold horizon at eq
      omega
    simp only [same]
  change min (b-1) (s-1) = min (b-1) (t-1)
  unfold horizon at eq
  omega

def twice : Code Bool Bool 0 := .sequence (.call true (.head false)) (.call true (.var 0))

theorem beyond :
    horizon 1 1 2 ∧ charge (fun _ => 1) twice = 2 ∧
    (twice.worlds tick ids 1 []).map record ≠ (twice.worlds tick ids 2 []).map record := by
  exact ⟨rfl,rfl,by decide⟩

end Controls

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ScopedComputation.Budget
