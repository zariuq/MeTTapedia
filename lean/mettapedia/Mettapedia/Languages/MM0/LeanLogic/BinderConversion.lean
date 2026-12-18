module

public import Mettapedia.Languages.MM0.GSLTQuotient
public import Mettapedia.Languages.MM0.LeanLogic.GSLTControls

/-!
# Where local binder conversion changes MM0 consequences

The authored equality judgment admits elimination of local conversions on
the indicated fragment. A substitution statement can change its literal
status within one class. The small P/Q theory exhibits a stronger failure:
a proof exists in the image theory although *no* representative is provable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.BinderConversion

open Kernel GSLTPresentation GSLTCompleteness GSLTQuotient
open SpecTables GSLTEquivalence GSLTControls

/-- Every bound slot of both authored term tables is visible in an
argument scope. Thus the scope projections suffice for the slot part of
literal readback (`BindingArguments.recover_args`). -/
theorem slots_covered :
    coreTheory.terms.all (fun p => BindingArguments.covered p.2) = true ∧
    leanAlphaTheory.terms.all (fun p => BindingArguments.covered p.2) = true := by
  decide +kernel

/-- Conversion at any depth is conservative for the designated equality
statements of the Lean theory, under its world hypothesis restrictions. -/
theorem equality_iff {ctx : Context} {hyps : List Preterm} {E n l r A : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hg : GroundRegular ctx) (hhyps : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) :
    Modulo leanAlphaTheory ctx hyps (mkEq E n mkEmpty l r A) ↔
      Literal leanAlphaTheory ctx hyps (mkEq E n mkEmpty l r A) := by
  have ht : LHasType ctx (mkEq E n mkEmpty l r A) claimSortIdx :=
    hasType_applyArgs_of_fits td_eq
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hasType_mkEmpty)
        (.cons (.regular hl) (.cons (.regular hr) (.cons (.regular hA) .nil))))))
  exact modulo_iff.trans
    ((leanAlpha_derivesAlpha_eq_iff_literal hwf hg hhyps hE hn hl hr hA).trans
      (literal_iff leanAlphaTheory_tableWF hwf
        (fun h hm => (derives_hasType_claim_of_worldHyp (hhyps h hm)).varsBelow) ht.varsBelow).symm)

/-- In the same theory, changing the binder of a substitution claim
can lose all literal proofs, even with arbitrarily many dummy variables. -/
theorem subst_separation :
    read leanAlphaTheory (ctrl2Ctx, ctrl2SubstX1) = read leanAlphaTheory (ctrl2Ctx, ctrl2SubstX0) ∧
    Literal leanAlphaTheory ctrl2Ctx [] ctrl2SubstX1 ∧
    ¬ Literal leanAlphaTheory ctrl2Ctx [] ctrl2SubstX0 := by
  obtain ⟨_, _, _, _, hd, t, cr, bij, _, h1, h0, _⟩ := ctrl2_same_gslt_reading_and_holds
  refine ⟨(read_eq_iff leanAlphaTheory_tableWF ctrl2_ctx_wf cr bij
    ctrl2_x1_typed ctrl2_x0_typed).mpr ⟨hd.val, t, h1, h0⟩,
    of_kernel leanAlphaTheory_tableWF ctrl2_x1_derivable, ?_⟩
  intro h
  obtain ⟨ds, _, d⟩ := literal_sound leanAlphaTheory_tableWF ctrl2_ctx_wf (by simp) h
  exact ctrl2_x0_literal_unprovable ds d

/-- No simultaneous change of the context names realizes the preceding
local change of spelling. This rules out the entire automorphism group. -/
theorem subst_no_uniform_rename {π : Equiv.Perm Nat} (p : ContextPermutation ctrl2Ctx π) :
    ContextPermutation.act π ctrl2SubstX1 ≠ ctrl2SubstX0 := by
  intro eq
  have d := (p.derives_iff (hs := []) (by simp) ctrl2_x1_typed.varsBelow).mpr ctrl2_x1_derivable
  rw [eq] at d
  exact subst_separation.2.2 (of_kernel leanAlphaTheory_tableWF d)

private theorem remainsQ {c : Context} {a b : Preterm} (he : AlphaEq ce1Theory c a b)
    (ha : ∃ t, a = ce1Q t) : ∃ t, b = ce1Q t := by
  obtain ⟨t, ht⟩ := ha
  have h := congrArg spine ht
  unfold ce1Q at h
  rw [spine_applyArgs_term] at h
  cases he with
  | bvar | rvar => simp [spine_var] at h
  | @term _ tid td xs ys _ hxs hys _ _ =>
      rw [spine_applyArgs_term] at h
      have ht := congrArg Prod.fst h
      have hl := congrArg (fun p => p.2.length) h
      simp only [Preterm.term.injEq] at ht
      have one : ys.length = 1 := hys.trans (hxs.symm.trans hl)
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp one
      subst tid
      exact ⟨y, rfl⟩

/-- A proof of Q needs a change of binder at the intermediate P.
Projecting the final judgments of all literal proofs still misses it. -/
theorem intermediate_conversion :
    Modulo ce1Theory ce1Ctx [] ce1Concl ∧
    ¬ ∃ x : Context × Preterm, Literal ce1Theory x.1 [] x.2 ∧
      read ce1Theory x = read ce1Theory (ce1Ctx, ce1Concl) := by
  constructor
  · obtain ⟨_, _, _, _, hd, _, cr, bij, hs, hr, h⟩ := ctrl1_gslt_holds
    exact modulo_iff.mpr ((derivesAlpha_nil_iff_holds ce1Theory_tableWF
      ce1Theory_binderSortsNonFree ce1_ctx_wf ce1_ctx_ground cr bij
      (hs.symm ▸ ce1_concl_typed) hr).mpr h)
  · rintro ⟨⟨c, a⟩, d, he⟩
    have inv := invariant (P := fun c a => c = ce1Ctx ∧ ∃ t, a = ce1Q t)
      (fun he h => ⟨h.1, remainsQ he h.2⟩) he
    obtain ⟨hc, t, ht⟩ := inv.mpr ⟨rfl, _, rfl⟩
    change c = ce1Ctx at hc
    change a = ce1Q t at ht
    subst c a
    obtain ⟨ds, _, proof⟩ := literal_sound ce1Theory_tableWF ce1_ctx_wf (by simp) d
    exact ctrl1_literal_mm0_unprovable ds t proof

end Mettapedia.Languages.MM0.LeanLogic.BinderConversion
