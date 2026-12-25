module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFreeNoComputableModel

/-!
The 29 clocked clauses as universally quantified first-order obligations.
This is a semantic transcription, not a verified parser or prover trace.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

structure Structure where
  D : Type
  l : D
  p : D → D → D
  z : D
  s : D → D
  h0 : D
  h1 : D
  step : D → D
  run : D → D → D
  sep : D → Prop

variable (I : Structure)

def term : BTree → I.D
  | .leaf => I.l
  | .pair a b => I.p (term a) (term b)

def pattern (ρ : ℕ → I.D) : BPat → I.D
  | .leaf => I.l
  | .var n => ρ n
  | .pair a b => I.p (pattern ρ a) (pattern ρ b)

structure Models : Prop where
  run0 : ∀ x, I.run I.z x = x
  runs : ∀ t x, I.run (I.s t) x = I.run t (I.step x)
  runh0 : ∀ t, I.run t I.h0 = I.h0
  runh1 : ∀ t, I.run t I.h1 = I.h1
  st0 : I.step I.h0 = I.h0
  st1 : I.step I.h1 = I.h1
  machine : ∀ i : Fin 18, ∀ ρ, I.step (pattern I ρ (mL i)) = pattern I ρ (mR i)
  halt0 : I.step (term I (cR .halt [0])) = I.h0
  halt1 : I.step (term I (cR .halt [1])) = I.h1
  dist : I.h0 ≠ I.h1
  c1 : ∀ t x, I.run t x = I.h0 → I.sep x
  c2 : ∀ t x, I.run t x = I.h1 → ¬ I.sep x

theorem subst (ρ : ℕ → BTree) (a : BPat) :
    term I (a.subst ρ) = pattern I (term I ∘ ρ) a := by
  induction a <;> simp_all [BPat.subst, term, pattern]

theorem clock (h : Models I) {a b : BTree} (r : MRun a b) :
    ∀ t, ∃ u, I.run u (term I a) = I.run t (term I b) := by
  induction r using ReflTransGen.head_induction_on with
  | refl => exact fun t => ⟨t, rfl⟩
  | head hxy _ ih =>
    obtain ⟨i, ρ, rfl, rfl⟩ := hxy
    intro t
    obtain ⟨u, hu⟩ := ih t
    exact ⟨I.s u, by rw [h.runs, subst, h.machine, ← subst, hu]⟩

theorem no_computable_sep (h : Models I) [Primcodable I.D]
    (hp : Computable₂ I.p) : ¬ ComputablePred I.sep := by
  intro hs
  obtain ⟨c, hc⟩ := exists_cU
  have num : Computable (fun n => term I (bNum n)) := by
    have hsuc : Computable (I.p I.l) := hp.comp (Computable.const I.l) Computable.id
    have e : ∀ n, term I (bNum n) =
        Nat.rec (motive := fun _ => I.D) I.l (fun _ x => I.p I.l x) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (I.p I.l) ih
    simp_rw [e]
    exact Computable.nat_rec Computable.id (Computable.const I.l)
      ((hsuc.comp (Computable.snd.comp Computable.snd)).to₂)
  have input : Computable (fun e => term I (initTree c (bNum e))) :=
    hp.comp (Computable.const _) (hp.comp (Computable.const _)
      (hp.comp (Computable.const _) (hp.comp num (Computable.const _))))
  obtain ⟨_, hf, he⟩ := ComputablePred.computable_iff.mp hs
  have pred : ComputablePred (fun e => I.sep (term I (initTree c (bNum e)))) := by
    refine ComputablePred.computable_iff.mpr ⟨_, hf.comp input, ?_⟩
    funext e
    exact congrFun he _
  apply U_inseparable
  refine ⟨fun e => I.sep (term I (initTree c (bNum e))), pred, ?_, ?_⟩
  · intro e he
    obtain ⟨u, hu⟩ := clock I h (halts_of_U hc he) (I.s I.z)
    exact h.c1 u _ (hu.trans (by rw [h.runs, h.run0, h.halt0]))
  · intro e he
    obtain ⟨u, hu⟩ := clock I h (halts_of_U hc he) (I.s I.z)
    exact h.c2 u _ (hu.trans (by rw [h.runs, h.run0, h.halt1]))

#print axioms no_computable_sep

noncomputable section

open Classical

/-- Totalize the machine by stuttering at stuck states. -/
def nextState (x : BTree) : BTree :=
  if h : ∃ y, MStep x y then h.choose else x

theorem next_of_step {x y : BTree} (h : MStep x y) : nextState x = y := by
  have hex : ∃ z, MStep x z := ⟨y, h⟩
  rw [nextState, dite_eq_left hex]
  exact mstep_det hex.choose_spec h

theorem next_halt (v : List ℕ) : nextState (cR .halt v) = cR .halt v := by
  exact dite_eq_right (by rintro ⟨x, hx⟩; exact no_succ_halt v x hx)

def execute : BTree → BTree → BTree
  | .leaf, x => x
  | .pair t _, x => execute t (nextState x)

theorem execute_halt (v : List ℕ) (t : BTree) :
    execute t (cR .halt v) = cR .halt v := by
  induction t with
  | leaf => rfl
  | pair t _ ih _ => rw [execute, next_halt, ih]

theorem execute_reaches (t x : BTree) : MRun x (execute t x) := by
  induction t generalizing x with
  | leaf => exact .refl
  | pair t _ ih _ =>
    rw [execute]
    by_cases h : ∃ y, MStep x y
    · rw [next_of_step h.choose_spec]
      exact .head h.choose_spec (ih _)
    · rw [nextState, dite_eq_right h]
      exact ih x

def standard : Structure where
  D := BTree
  l := .leaf
  p := .pair
  z := .leaf
  s t := .pair t .leaf
  h0 := cR .halt [0]
  h1 := cR .halt [1]
  step := nextState
  run := execute
  sep x := MRun x (cR .halt [0])

theorem standard_term (t : BTree) : term standard t = t := by
  induction t <;> simp_all [term, standard]

theorem standard_model : Models standard := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, execute_halt [0], execute_halt [1],
    next_halt [0], next_halt [1], ?_, ?_, ?_, cR_halt_ne, ?_, ?_⟩
  · intro i ρ
    have e : ∀ a, pattern standard ρ a = a.subst ρ := by
      intro a
      induction a with
      | var | leaf => rfl
      | pair _ _ ha hb => exact congrArg₂ BTree.pair ha hb
    rw [e, e]
    exact next_of_step ⟨i, ρ, rfl, rfl⟩
  · rw [standard_term]; exact next_halt [0]
  · rw [standard_term]; exact next_halt [1]
  · intro t x hx
    have h0 := execute_reaches t x
    rw [show execute t x = cR .halt [0] from hx] at h0
    exact h0
  · intro t x hx h0
    have h1 := execute_reaches t x
    rw [show execute t x = cR .halt [1] from hx] at h1
    exact cR_halt_ne (det_terminal h0 (no_succ_halt _) h1 (no_succ_halt _))

end

theorem clocked_boundary :
    (∃ J, Models J) ∧ (∀ J, Models J → ∀ [Primcodable J.D], Computable₂ J.p →
        ¬ ComputablePred J.sep) :=
  ⟨⟨standard, standard_model⟩, fun J h _ hp => no_computable_sep J h hp⟩

#print axioms clocked_boundary
end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
