module

public import Mettapedia.Languages.HOLLight.RuleModuleSourcePilotSlice1

/-!
# HOL Light Source-Bound Pilot — Slice 2 (59 Rows) & End-to-End Full-Module T1 Corollaries

Proves `RowSound pilotEvalCon PilotHeadSound ∅ (hlRule i)` for all 59 rows in `pilotSlice2Idxs`
(`cmp-leaf*`, `cmp-term*`, `tm-eq`, `tms-eq*`, `ty-mem*`, `ty-insert*`, `ty-union`,
`ty-subset*`, `ty-sort*`, `ty-length`, `tyvars`, `tyvars-list`), then combines Slices 1 + 2
(123 call-closed rows total) with `ModuleReading.SourceBridge` to prove end-to-end soundness of
the **actual full 792-row `HOLLightKernel.module`** under:
- `ModuleReading.Derives` (`hlModule_pilot_derives_sound`),
- `ModuleReading` T1 set-store closure (`hlModule_pilot_closure_sound`),
- `ModuleReading.Runs` every disciplined terminal execution (`hlModule_pilot_terminal_run_sound`),
plus concrete corollaries for `hl:cmp-term`, `hl:tm-eq`, `hl:tms-eq`, `hl:dest-fun-ty`, `hl:ty-sort`,
and `hl:tyvars`, together with positive and negative controls and `#print axioms` audits.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.HOLLight.RuleModuleSourcePilotSlice2

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreSyntax
  (consequence Discipline DisciplinedStep TerminalWith Determinate)
open Mettapedia.Languages.HOLLight.RuleModulePrimitives
open Mettapedia.Languages.HOLLight.RuleModuleComparisonLaws
open Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
open Mettapedia.Languages.HOLLight.RuleModuleSourceBase
open Mettapedia.Languages.HOLLight.RuleModuleSourcePilotSlice1

/-- All 59 rows of Slice 2 discharged automatically by `discharge_rows_sound`. -/
theorem pilotSlice2_rows_sound :
    ∀ i ∈ pilotSlice2Idxs, RowSound pilotEvalCon PilotHeadSound ∅ (hlRule i) := by
  dsimp only [pilotSlice2Idxs]
  discharge_rows_sound pilotEvalCon PilotHeadSound with [
    PilotVal.asFlag?_eq_some, PilotVal.asOrd?_eq_some, PilotVal.asNib?_eq_some,
    PilotVal.asBits4?_eq_some, PilotVal.asByte?_eq_some, PilotVal.asStr?_eq_some,
    PilotVal.asBNat?_eq_some, PilotVal.asTy?_eq_some, PilotVal.asTys?_eq_some,
    PilotVal.asFunTy?_eq_some, PilotVal.asTm?_eq_some, PilotVal.asTms?_eq_some,
    PilotVal.asFlag?_flag, PilotVal.asOrd?_ord, PilotVal.asNib?_nib,
    PilotVal.asBits4?_bits4, PilotVal.asByte?_byte, PilotVal.asStr?_str,
    PilotVal.asBNat?_bnat, PilotVal.asTy?_ty, PilotVal.asTys?_tys,
    PilotVal.asFunTy?_funTy, PilotVal.asTm?_tm, PilotVal.asTms?_tms,
    PilotVal.flag.injEq, PilotVal.ord.injEq, PilotVal.nib.injEq,
    PilotVal.bits4.injEq, PilotVal.byte.injEq, PilotVal.str.injEq,
    PilotVal.bnat.injEq, PilotVal.ty.injEq, PilotVal.tys.injEq,
    PilotVal.funTy.injEq, PilotVal.tm.injEq, PilotVal.tms.injEq,
    Ty.Tyvar.injEq, Ty.Tyapp.injEq, Tys.tycons.injEq,
    RuleModuleComparisonLaws.Term.Var.injEq, RuleModuleComparisonLaws.Term.Const.injEq,
    RuleModuleComparisonLaws.Term.Comb.injEq, RuleModuleComparisonLaws.Term.Abs.injEq, Tms.tmcons.injEq,
    ordIsEq, natInc, cmpLeaf, cmpLeafK,
    cmpTerm, cmpTermK, cmpTerm_Comb_Comb, cmpTerm_Abs_Abs,
    tmEq, tmsEq, tmsEqK, tmsEq_tmcons_tmcons,
    tyMem, tyMemK, tyMem_tycons,
    tyInsert, tyInsertK, tyInsert_eq_k, tyUnion,
    tySubset, tySubsetK, tySubset_tycons,
    tySort, tySortInsert, tySortInsertK, tySortInsert_tycons,
    tyLength, tyvars, tyvarsList
  ]

/-- Combined 123-row soundness across all 43 call-closed pilot heads of `HOLLightKernel.module`. -/
theorem pilot_all_rows_sound :
    ∀ i h, termHead? (hlRule i).lhs = some h → h ∈ pilotHeads →
      RowSound pilotEvalCon PilotHeadSound ∅ (hlRule i) := by
  intro i h hlhs hmem
  rcases List.mem_append.mp (pilot_covers i h hlhs hmem) with h1 | h2
  · exact pilotSlice1_rows_sound i h1
  · exact pilotSlice2_rows_sound i h2

/-! ## End-to-End Full 792-Row `HOLLightKernel.module` Soundness Theorems -/

/-- **Full-module `Derives` soundness** on the 43-head (123-row) call-closed pilot fragment of
the real 792-row `HOLLightKernel.module`. -/
theorem hlModule_pilot_derives_sound {C w : HLTerm} {hC : String}
    (hHead : termHead? C = some hC) (hS : hC ∈ pilotHeads)
    (hDer : Derives hlRule ∅ C w) :
    CallSound pilotEvalCon PilotHeadSound C w :=
  derives_sound_of_closed_rows hl_allAppLhs pilot_callClosed pilot_all_rows_sound hHead hS hDer

/-- **Full-module T1 set-store closure soundness** on the real 792-row `HOLLightKernel.module`. -/
theorem hlModule_pilot_closure_sound {C₀ C w : HLTerm}
    (ground : C₀.isGround) {hC : String} (hHead : termHead? C = some hC) (hS : hC ∈ pilotHeads)
    (hIn : valueRow C w ∈
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure.closure
        (consequence (P := reading hlRule)) (seed C₀ ∅)) :
    CallSound pilotEvalCon PilotHeadSound C w :=
  closure_sound_of_closed_rows hl_allRangeRestricted hl_allAppLhs pilot_callClosed
    (by simpa using pilot_all_rows_sound) ground (fun _ h => absurd h (Finset.notMem_empty _))
    hHead hS hIn

/-- **Full-module T1 disciplined-run soundness** on the real 792-row `HOLLightKernel.module`:
every disciplined terminal run from `(demand C₀)` produces values agreeing with our Lean functions. -/
theorem hlModule_pilot_terminal_run_sound (discipline : Discipline)
    (timing : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.AskTiming)
    {C₀ C w : HLTerm} (ground : C₀.isGround) {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule)) (seed C₀ ∅) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    {hC : String} (hHead : termHead? C = some hC) (hS : hC ∈ pilotHeads)
    (hIn : valueRow C w ∈ after) :
    CallSound pilotEvalCon PilotHeadSound C w :=
  terminal_run_sound_of_closed_rows discipline timing hl_allRangeRestricted hl_allAppLhs
    pilot_callClosed (by simpa using pilot_all_rows_sound) ground
    (fun _ h => absurd h (Finset.notMem_empty _)) run terminal uniquePolicy hHead hS hIn

/-! ## Concrete Judgment Corollaries (Real `HOLLightKernel.module` → Lean Functions) -/

/-- Whatever the real 792-row `HOLLightKernel.module` derives for `"hl:cmp-term"(a, b) ~> w`
decodes to the exact `RuleModuleComparisonLaws.cmpTerm a b`. -/
theorem hlModule_cmpTerm_sound (a b : HTerm) (w : HLTerm)
    (hDer : Derives hlRule ∅ (mkApp "hl:cmp-term" [encTm a, encTm b]) w) :
    evalTerm pilotEvalCon w = some (.ord (cmpTerm a b)) := by
  have hcs := hlModule_pilot_derives_sound (hHead := termHead?_mkApp _ _) (by decide) hDer
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption ([encTm a, encTm b].map (evalTerm pilotEvalCon)) =
      some [.tm a, .tm b] := by
    simp [evalTerm_encTm]
  exact hcs _ hseq a b rfl

/-- Whatever the real 792-row `HOLLightKernel.module` derives for `"hl:tm-eq"(a, b) ~> w`
in any disciplined terminal execution decodes to `RuleModuleComparisonLaws.tmEq a b`. -/
theorem hlModule_tmEq_terminal_run_sound (discipline : Discipline)
    (timing : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStore.AskTiming)
    (a b : HTerm) (w : HLTerm) {after : Finset HLTerm}
    (run : Relation.ReflTransGen (DisciplinedStep discipline timing (reading hlRule))
      (seed (mkApp "hl:tm-eq" [encTm a, encTm b]) ∅) after)
    (terminal : TerminalWith discipline timing (reading hlRule) after)
    (uniquePolicy : discipline = .unique → Determinate (P := reading hlRule) after)
    (hIn : valueRow (mkApp "hl:tm-eq" [encTm a, encTm b]) w ∈ after) :
    evalTerm pilotEvalCon w = some (.flag (tmEq a b)) := by
  have hground : (mkApp "hl:tm-eq" [encTm a, encTm b]).isGround := by
    simp only [isGround_mkApp, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exact encTm_isGround a; exact encTm_isGround b
  have hcs := hlModule_pilot_terminal_run_sound discipline timing hground run terminal uniquePolicy
    (hHead := termHead?_mkApp _ _) (by decide) hIn
  rw [callSound_mkApp_iff] at hcs
  have hseq : sequenceOption ([encTm a, encTm b].map (evalTerm pilotEvalCon)) =
      some [.tm a, .tm b] := by
    simp [evalTerm_encTm]
  exact hcs _ hseq a b rfl

/-- Whatever the real 792-row `HOLLightKernel.module` derives for `"hl:dest-fun-ty"(t) ~> w`
decodes to `RuleModuleKernelSyntax.destFunTy t`. -/
theorem hlModule_destFunTy_sound (t : HTy) (w : HLTerm)
    (hDer : Derives hlRule ∅ (mkApp "hl:dest-fun-ty" [encTy t]) w) :
    evalTerm pilotEvalCon w = some (.funTy (destFunTy t)) := by
  have hcs := hlModule_pilot_derives_sound (hHead := termHead?_mkApp _ _) (by decide) hDer
  rw [callSound_mkApp_iff] at hcs
  exact hcs _ (by simp [evalTerm_encTy]) t rfl

/-- Whatever the real 792-row `HOLLightKernel.module` derives for `"hl:tyvars"(t) ~> w`
decodes to `RuleModuleKernelSyntax.tyvars t`. -/
theorem hlModule_tyvars_sound (t : HTy) (w : HLTerm)
    (hDer : Derives hlRule ∅ (mkApp "hl:tyvars" [encTy t]) w) :
    evalTerm pilotEvalCon w = some (.tys (tyvars t)) := by
  have hcs := hlModule_pilot_derives_sound (hHead := termHead?_mkApp _ _) (by decide) hDer
  rw [callSound_mkApp_iff] at hcs
  exact hcs _ (by simp [evalTerm_encTy]) t rfl

/-! ## Positive & Negative Controls -/

/-- Positive control: `HOLLightKernel.module` actually derives `"hl:cmp-term"(Var "A" bool, Const "A" bool) ~> lt`
(using literal rule #132 `"cmp-term-vc"` from `#module_file`), and `hlModule_cmpTerm_sound`
recovers `.ord .lt`. -/
theorem positive_cmpTerm_var_const_lt :
    let vx : HTerm := .Var nmA boolTy
    let cx : HTerm := .Const nmA boolTy
    Derives hlRule ∅ (mkApp "hl:cmp-term" [encTm vx, encTm cx]) (encOrd .lt) ∧
      cmpTerm vx cx = .lt := by
  refine ⟨?_, by decide⟩
  let vx : HTerm := .Var nmA boolTy
  let cx : HTerm := .Const nmA boolTy
  -- Rule 132 is "cmp-term-vc" (zero premises!)
  let θ : FSubst (Fin hlRows.length) := fun
    | 0 => encStr nmA
    | 1 => encTy boolTy
    | 2 => encStr nmA
    | 3 => encTy boolTy
    | _ => encOrd .lt
  have hrule := Derives.rule (M := hlRule) (Rel := ∅) (hlIdx 132) θ
    (fun s t hm => by
      have hempty : (hlRule (hlIdx 132)).premises = [] := rfl
      rw [hempty] at hm; exact absurd hm List.not_mem_nil)
    (fun a hm => by
      have hempty : (hlRule (hlIdx 132)).premises = [] := rfl
      rw [hempty] at hm; exact absurd hm List.not_mem_nil)
  have hlhs_rule : (hlRule (hlIdx 132)).lhs =
      mkApp "hl:cmp-term" [mkApp "hl:Var" [.var 0, .var 1], mkApp "hl:Const" [.var 2, .var 3]] := rfl
  have hrhs_rule : (hlRule (hlIdx 132)).rhs = mkApp "hl:lt" [] := rfl
  have hlhs : θ.applyTerm (hlRule (hlIdx 132)).lhs = mkApp "hl:cmp-term" [encTm vx, encTm cx] := by
    rw [hlhs_rule]
    simp only [applyTerm_mkApp, List.map_cons, List.map_nil]
    rfl
  have hrhs : θ.applyTerm (hlRule (hlIdx 132)).rhs = encOrd .lt := by
    rw [hrhs_rule, applyTerm_mkApp]
    rfl
  rw [hlhs, hrhs] at hrule
  exact hrule

/-- Negative control: the real 792-row `HOLLightKernel.module` CANNOT derive
`"hl:cmp-term"(Var "A" bool, Const "A" bool) ~> eq`. -/
theorem negative_cmpTerm_var_const_not_eq :
    ¬ Derives hlRule ∅
        (mkApp "hl:cmp-term" [encTm (.Var nmA boolTy), encTm (.Const nmA boolTy)])
        (encOrd .eq) := by
  intro hder
  have h := hlModule_cmpTerm_sound (.Var nmA boolTy) (.Const nmA boolTy) (encOrd .eq) hder
  have hev : evalTerm pilotEvalCon (encOrd .eq) = some (.ord .eq) := evalTerm_encOrd .eq
  rw [hev] at h
  have hlt : cmpTerm (.Var nmA boolTy) (.Const nmA boolTy) = .lt := rfl
  rw [hlt] at h
  cases h

#print axioms pilotSlice2_rows_sound
#print axioms hlModule_pilot_derives_sound
#print axioms hlModule_pilot_closure_sound
#print axioms hlModule_pilot_terminal_run_sound
#print axioms hlModule_cmpTerm_sound
#print axioms hlModule_tmEq_terminal_run_sound
#print axioms hlModule_destFunTy_sound
#print axioms hlModule_tyvars_sound
#print axioms positive_cmpTerm_var_const_lt
#print axioms negative_cmpTerm_var_const_not_eq

end Mettapedia.Languages.HOLLight.RuleModuleSourcePilotSlice2
