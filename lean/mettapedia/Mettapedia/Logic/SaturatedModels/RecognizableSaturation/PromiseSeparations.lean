module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Promises
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFreeNoComputableModel

/-!
# A kernel-checked inductive argument for the equality-free family

The shape theorem enumerates the cases of ground ordered resolution and
factoring. The local trace evidence supplies the remaining semantic proof.
This is not a decoder for external P2b certificates or a classification of
all possible first-order redundancy criteria.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PromiseSeparations

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

theorem trace_saturation {c : Turing.ToPartrec.Code} (h : TraceSoundness c) :
    OrdResBGSaturated (EFGnd (efClauseList c)) :=
  saturated_of_terminal_exclusion c h.terminal_exclusion

/-- Satisfiability, saturation and the computability obstruction refer
to the very same list of Horn clauses. -/
theorem trace_saturated_no_computable_model :
    ∃ cU : Turing.ToPartrec.Code,
      TraceSoundness cU ∧ OrdResBGSaturated (EFGnd (efClauseList cU)) ∧
      (∃ I : EFInterp, ∀ C ∈ efClauseList cU, I.modelsO C) ∧
      (∀ I : EFInterp, (∀ C ∈ efClauseList cU, I.modelsO C) →
        ∀ [Primcodable I.D], Computable₂ I.pairI → ¬ ComputablePred I.sepI) := by
  obtain ⟨cU, hcU⟩ := exists_cU
  refine ⟨cU, trace_soundness cU, trace_saturation (trace_soundness cU), ⟨stdEFModel cU, stdEFModel_modelsO cU⟩, ?_⟩
  intro I hI _ hpair hsep
  have hIgnd : ∀ C ∈ EFGnd (efClauseList cU), I.holds C := by
    rintro C ⟨C₀, hC₀, θ, rfl⟩
    exact I.holds_subst (hI C₀ hC₀) θ
  have hIcomp : ∀ C ∈ EFGnd (efCompList cU), I.holds C := by
    rintro C ⟨C₀, hC₀, θ, rfl⟩
    exact hIgnd _ ⟨C₀, List.mem_append_left _ hC₀, θ, rfl⟩
  have hnum_eval : ∀ n, I.eval (bNum n) =
      Nat.rec (motive := fun _ => I.D) I.leafI (fun _ x => I.pairI I.leafI x) n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [bNum, EFInterp.eval, ih]
  have hstep_comp : Computable (fun x : I.D => I.pairI I.leafI x) :=
    hpair.comp (Computable.const I.leafI) Computable.id
  have hnum_comp : Computable (fun n : ℕ => Nat.rec (motive := fun _ => I.D) I.leafI (fun _ x => I.pairI I.leafI x) n) :=
    Computable.nat_rec Computable.id (Computable.const I.leafI)
      ((hstep_comp.comp (Computable.snd.comp Computable.snd)).to₂)
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hsep
  have hcomp_num : ComputablePred (fun e => I.sepI (I.eval (bNum e))) := by
    refine ComputablePred.computable_iff.mpr ⟨fun n => f (Nat.rec (motive := fun _ => I.D) I.leafI
      (fun _ x => I.pairI I.leafI x) n), hf.comp hnum_comp, ?_⟩
    funext n; rw [hnum_eval]; exact congrFun hfeq _
  apply U_inseparable
  refine ⟨fun e => I.sepI (I.eval (bNum e)), hcomp_num, ?_, ?_⟩
  · intro e h0
    have hrun := halts_of_U hcU h0
    have hne : cR .halt [0] ≠ initTree cU (bNum e) := by simp [cR, initTree, t0, t1]
    obtain ⟨prev, htr⟩ := mrun_imp_validTr cU (bNum e) hrun hne
    have hreach := (reach_iff_of_models cU I hIcomp (bNum e) _).mpr htr
    have hc1 : [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [0]))) (pV 1)), false⟩,
        ⟨.sep (pV 0), true⟩] ∈ efClauseList cU := by
      apply List.mem_append_right; simp [sepClauses]
    have hm := holds_pair hIgnd _ _ hc1 (sub7 (bNum e) prev .leaf .leaf .leaf .leaf .leaf)
    simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, BPat.ofTree_subst,
      EFInterp.holdsLit, EFInterp.holdsAtom, ite_true, Bool.false_eq_true, ite_false] at hm
    exact hm.resolve_left (not_not.mpr (by simpa [tr] using hreach))
  · intro e h1
    have hrun := halts_of_U hcU h1
    have hne : cR .halt [1] ≠ initTree cU (bNum e) := by simp [cR, initTree, t0, t1]
    obtain ⟨prev, htr⟩ := mrun_imp_validTr cU (bNum e) hrun hne
    have hreach := (reach_iff_of_models cU I hIcomp (bNum e) _).mpr htr
    have hc2 : [⟨.reach (pV 0) (.pair (.pair .leaf (BPat.ofTree (cR .halt [1]))) (pV 1)), false⟩,
        ⟨.sep (pV 0), false⟩] ∈ efClauseList cU := by
      apply List.mem_append_right; simp [sepClauses]
    have hm := holds_pair hIgnd _ _ hc2 (sub7 (bNum e) prev .leaf .leaf .leaf .leaf .leaf)
    simp only [EFOLit.subst, EFOAtom.subst, BPat.subst, pV, sub7, BPat.ofTree_subst,
      EFInterp.holdsLit, EFInterp.holdsAtom, Bool.false_eq_true, ite_false] at hm
    exact hm.resolve_left (not_not.mpr (by simpa [tr] using hreach))

#print axioms trace_saturation
#print axioms trace_saturated_no_computable_model

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PromiseSeparations
