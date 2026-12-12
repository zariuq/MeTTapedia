module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelTyping

/-!
# Rewrite-Rule Pattern and Scoped-Equation Soundness for `DeduktiKernel.tcalc`

Proves soundness of all `36` `infer` rules in Part 3 (`dkRulesPart3`) of `DeduktiKernel.tcalc`:

* `pat_ok_sound` (`5` rules: `pok/*`, `poks/*`): algebraic pattern shape & total elaboration.
* `infer_lhs_sp_sound` (`6` rules: `lhs/*`, `cp/*`): unconditional syntax and staged Church-style
  typing/equality extraction from any typable LHS instance.
* `solve_eqs_sound` (`16` rules: `se/*`, `so/*`): exact per-rule ledger extraction
  (`cancelledStaticHeads`, `cancelledInjHeads`, `usedPiInj`, `hasCrossSortAssign`, `emptySub`),
  discharging static cancellations via `static_cancellableN` and recording `CancellableN`
  obligations strictly for actually-cancelled `k-inj` heads.
* `check_rule_sound` & `check_rule_group_sound` (`9` rules: `pa/*`, `irs/*`, `cr/one`, `crg/*`):
  unconditional `RuleRecord` construction plus staged Church-style rule preservation witness.

All proofs are sorry-free and axiom-free (only standard Lean axioms).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRuleCheck

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelConversion
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelTyping
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping
  (Sig Decl sigT lookupType lookupBody lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile ProductRule Subsumed)
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.Relation (Confluent)

/-! ## Section 1: Ground pattern-atom predicate and `pat_ok_sound` (`5` rules) -/

/-- Recursive closed-atom guard on ground pattern terms passed to `dk/rule` / `dk/begin-rules`. -/
def patClosedAtoms : TTerm → Bool
  | .app "PVar" [k] => closedAtom k
  | .app "Const" [m, c] => closedAtom m && closedAtom c
  | .app "App" [f, u] => patClosedAtoms f && patClosedAtoms u
  | _ => false

theorem patClosedAtoms_mkTAppSpine {h : TTerm} {args : List TTerm} :
    patClosedAtoms (mkTAppSpine h args) = true ↔
      patClosedAtoms h = true ∧ ∀ a ∈ args, patClosedAtoms a = true := by
  induction args generalizing h with
  | nil => simp
  | cons u us ih =>
      simp only [mkTAppSpine_cons, ih, patClosedAtoms, Bool.and_eq_true, List.mem_cons,
        forall_eq_or_imp, and_assoc]

def PatOkCore : TTerm → Prop
  | .app "pat-ok" [p] =>
      patClosedAtoms p = true →
        ∃ ep, toLFTerm? 0 [] p = some ep ∧ algebraic false ep = true
  | .app "pats-ok" [ps] =>
      ∃ lps, toTList? ps = some lps ∧
        ((∀ p ∈ lps, patClosedAtoms p = true) →
          ∃ eps, List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps ∧
            ∀ ep ∈ eps, algebraic false ep = true)
  | _ => True

private theorem patOk_only_part3_take5 :
    (dkRulesPart2 ++ dkRulesPart3.drop 5 ++ dkRulesPart4 ++ dkRulesPart5 ++
      dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "pat-ok" && h != "pats-ok" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

theorem pat_ok_core_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ j} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ j) : PatOkCore j := by
  refine dk_strong_ind (fun _ x => PatOkCore x)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ dkRulesPart3.take 5
    · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
      simp only [dkRulesPart3, List.take_succ_cons, List.take_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [List.length] at hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [PatOkCore]
      -- pok/pvar
      · intro hcl; simp only [patClosedAtoms] at hcl
        exact ⟨.var (0 + 0 + encTermNat (hoSW τ 0 (.loc 0))), by simp [toLFTerm?, hcl], rfl⟩
      -- pok/const
      · intro hcl; simp only [patClosedAtoms, Bool.and_eq_true] at hcl
        exact ⟨.con (encConst (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1))),
          by simp [toLFTerm?, hcl.1, hcl.2], rfl⟩
      -- pok/app
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have hsp := struct_sound hS hc (hprems _ List.mem_cons_self).1
        have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore, PatOkCore] at hsp ih
        intro hcl
        obtain ⟨hh, lall, hspeq, _, hpeq⟩ := hsp [] rfl
        have hsa := (TCalcSpec.Term.app.inj hspeq).2
        have hheq : hh = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj hsa).1.symm
        have haleq : hoSW τ 0 (.loc 4) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
        subst hheq; dsimp only [mkTAppSpine] at hpeq
        rw [hpeq] at hcl ⊢
        obtain ⟨hch, hca⟩ := patClosedAtoms_mkTAppSpine.mp hcl
        simp only [patClosedAtoms, Bool.and_eq_true] at hch
        obtain ⟨lps, hlps, hgo⟩ := ih
        rw [haleq, toTList?_mkTList] at hlps; cases Option.some.inj hlps
        obtain ⟨eps, hfa, halg⟩ := hgo hca
        refine ⟨mkAppSpine (.con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)))) eps,
          toLFTerm?_mkTAppSpine_iff.mpr ⟨_, eps, by simp [toLFTerm?, hch.1, hch.2], hfa, rfl⟩, ?_⟩
        cases eps using List.reverseRecOn with
        | nil => rfl
        | append_singleton ys y =>
            have h1 := algebraic_mkAppSpine (h := .con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3))))
              (us := ys ++ [y]) rfl halg
            rw [mkAppSpine_app_last] at h1 ⊢; exact h1
      -- poks/nil
      · exact ⟨[], rfl, fun _ => ⟨[], .nil, fun _ h => nomatch h⟩⟩
      -- poks/cons
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have ih1 := (hprems _ List.mem_cons_self).2
        have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, PatOkCore] at ih1 ih2
        obtain ⟨lrest, hlr, hgo⟩ := ih2
        refine ⟨hoSW τ 0 (.loc 0) :: lrest, by simp [toTList?, hlr], fun hcl => ?_⟩
        obtain ⟨ep, hep, hap⟩ := ih1 (hcl _ List.mem_cons_self)
        obtain ⟨erest, hfa, har⟩ := hgo (fun p hp => hcl p (List.mem_cons_of_mem _ hp))
        refine ⟨ep :: erest, .cons hep hfa, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hap
        · exact har u hu'
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3.drop 5 ++ dkRulesPart4 ++ dkRulesPart5 ++
          dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
        · rcases List.mem_append.mp ((List.take_append_drop 5 dkRulesPart3).symm ▸ h3) with h | h
          · exact (hmem h).elim
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp patOk_only_part3_take5 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      dsimp only at hceq; simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [PatOkCore]; split
          · rename_i heq; exact (hall.1.1 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

theorem pats_ok_sound {env store Γ ps} (hS : StoreOk env store) (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "pats-ok" [ps])) :
    ∃ lps, toTList? ps = some lps ∧
      ((∀ p ∈ lps, patClosedAtoms p = true) →
        ∃ eps, List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps ∧
          ∀ ep ∈ eps, algebraic false ep = true) :=
  pat_ok_core_sound hS hΓ hd

/-! ## Section 2: `infer-lhs-sp` and `check-pat` (`6` rules) -/

/-- Well-formedness of an accumulated pattern-variable context `G` (keys are `(PVar k)` with
    `closedAtom k = true`, values elaborate via `Elab 0 []`, keys stay within `allowed`). -/
def PatCtxSynOk (bs : List (TTerm × TTerm)) (allowed : List Nat) (chkNU : Bool) : Prop :=
  ∀ p ∈ bs, ∃ k eT, p.1 = .app "PVar" [k] ∧ closedAtom k = true ∧
    encTermNat k ∈ allowed ∧ Elab 0 [] p.2 eT ∧ (chkNU = true → noULam p.2 = true)

def EqnsSynOk (es : List (TTerm × TTerm)) (chkNU : Bool) : Prop :=
  ∀ p ∈ es, ∃ el er, Elab 0 [] p.1 el ∧ Elab 0 [] p.2 er ∧
    (chkNU = true → noULam p.1 = true ∧ noULam p.2 = true)

def LhsSynCore (env : DeduktiEnv) : TTerm → Prop
  | .app "infer-lhs-sp" [g, eqs, T, ps, out] =>
      ∀ bg le lps eps eT allowed chkNU,
        toTBinds? g = some bg → toTEqns? eqs = some le →
        toTList? ps = some lps →
        List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps →
        Elab 0 [] T eT →
        PatCtxSynOk bg allowed chkNU → EqnsSynOk le chkNU →
        (chkNU = true → env.allTransparentNoULam → noULam T = true) →
        ∃ g' eqs' R bg' le' eR,
          out = .app "lres" [g', eqs', R] ∧
          toTBinds? g' = some bg' ∧ toTEqns? eqs' = some le' ∧
          Elab 0 [] R eR ∧
          PatCtxSynOk bg' (allowed ++ (eps.map patternVars).flatten) (chkNU && false) ∧
          (chkNU = true → env.allTransparentNoULam →
            PatCtxSynOk bg' (allowed ++ (eps.map patternVars).flatten) true ∧
            EqnsSynOk le' true ∧ noULam R = true) ∧
          EqnsSynOk le' false
  | .app "check-pat" [g, eqs, p, A, out] =>
      ∀ bg le ep eA allowed chkNU,
        toTBinds? g = some bg → toTEqns? eqs = some le →
        toLFTerm? 0 [] p = some ep → Elab 0 [] A eA →
        PatCtxSynOk bg allowed chkNU → EqnsSynOk le chkNU →
        (chkNU = true → env.allTransparentNoULam → noULam A = true) →
        ∃ g' eqs' bg' le',
          out = .app "pres" [g', eqs'] ∧
          toTBinds? g' = some bg' ∧ toTEqns? eqs' = some le' ∧
          PatCtxSynOk bg' (allowed ++ patternVars ep) false ∧
          (chkNU = true → env.allTransparentNoULam →
            PatCtxSynOk bg' (allowed ++ patternVars ep) true ∧ EqnsSynOk le' true) ∧
          EqnsSynOk le' false
  | _ => True

private theorem lhs_only_part3_5_6 :
    (dkRulesPart2 ++ dkRulesPart3.take 5 ++ dkRulesPart3.drop 11 ++ dkRulesPart4 ++
      dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "infer-lhs-sp" && h != "check-pat" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

private theorem patCtxSynOk_mono {bs a1 a2 c1 c2}
    (h : PatCtxSynOk bs a1 c1) (hsub : ∀ x ∈ a1, x ∈ a2) (hc : c2 = true → c1 = true) :
    PatCtxSynOk bs a2 c2 := by
  intro p hp
  obtain ⟨k, eT, h1, h2, h3, h4, h5⟩ := h p hp
  exact ⟨k, eT, h1, h2, hsub _ h3, h4, fun h' => h5 (hc h')⟩

private theorem eqnsSynOk_weaken {es c} (h : EqnsSynOk es c) : EqnsSynOk es false := by
  intro p hp; obtain ⟨el, er, h1, h2, _⟩ := h p hp
  exact ⟨el, er, h1, h2, fun hf => by cases hf⟩

theorem infer_lhs_sp_syn_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ j} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ j) : LhsSynCore env j := by
  refine dk_strong_ind (fun _ x => LhsSynCore env x)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart3.drop 5).take 6
    · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
      simp only [dkRulesPart3, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [List.length] at hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [LhsSynCore]
      -- 1. lhs/nil
      · intro bg le lps eps eT allowed chkNU hbg hle hps hfa heT hpg hpe hnuT
        cases hps; cases hfa
        exact ⟨_, _, _, bg, le, eT, rfl, hbg, hle, heT,
          by simpa using patCtxSynOk_mono hpg (fun _ h => h) (fun h => by cases h),
          fun hc hanu => ⟨by simpa using patCtxSynOk_mono hpg (fun _ h => h) (fun _ => hc),
            by simpa [hc] using hpe, hnuT hc hanu⟩,
          eqnsSynOk_weaken hpe⟩
      -- 2. lhs/cons
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_reset1 hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have hw := (hprems _ List.mem_cons_self).1
        have icp := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have ilhs := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          LhsSynCore] at hw icp ilhs
        intro bg le lps eps eT allowed chkNU hbg hle hps hfa heT hpg hpe hnuT
        simp only [toTList?, Option.map_eq_some_iff] at hps
        obtain ⟨rp, hrp, rfl⟩ := hps
        cases hfa with | @cons _ ep1 _ epr hp hpr =>
        obtain ⟨epi, hepi, _, _, hnuw⟩ := whnf_elab_sound hS (ctxOnlyFamHeads_reset hc) hw heT
        obtain ⟨bB, eA, eB, hbeq, hA, hB, _⟩ := hepi.inv_pi
        have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB))
        rw [hoSW_beta1 hτB] at ilhs
        have hnuA : chkNU = true → env.allTransparentNoULam → noULam (hoSW τ 0 (.loc 1)) = true :=
          fun hc hanu => by
            have := hnuw hanu (hnuT hc hanu); rw [hbeq] at this
            exact (Bool.and_eq_true _ _).mp this |>.1
        have hnuB : chkNU = true → env.allTransparentNoULam →
            noULam (hoSubst (hoBetaMap 0 [hoSW τ 0 (.loc 5)]) bB) = true :=
          fun hc hanu => by
            have := hnuw hanu (hnuT hc hanu); rw [hbeq] at this
            exact noULam_subst0 hB (elab_of_toLFTerm? hp) ((Bool.and_eq_true _ _).mp this |>.2)
              (toLFTerm?_noULam hp)
        obtain ⟨g1, eqs1, bg1, le1, hpreq, hbg1, hle1, hpg1f, hpg1nu, hpe1f⟩ :=
          icp bg le _ eA allowed chkNU hbg hle hp hA hpg hpe hnuA
        have hpa := (TCalcSpec.Term.app.inj hpreq).2
        have hg1eq : hoSW τ 0 (.loc 6) = g1 := (List.cons.inj hpa).1
        have he1eq : hoSW τ 0 (.loc 7) = eqs1 := (List.cons.inj (List.cons.inj hpa).2).1
        rw [hg1eq, he1eq] at ilhs
        obtain ⟨g2, eqs2, R, bg2, le2, eR, hreq, hbg2, hle2, heR, hpg2f, _, hpe2f⟩ :=
          ilhs bg1 le1 rp _ (subst0 _ eB) (allowed ++ patternVars _) false
            hbg1 hle1 hrp hpr (elab_subst0 hB (elab_of_toLFTerm? hp)) hpg1f hpe1f (fun h => by cases h)
        refine ⟨g2, eqs2, R, bg2, le2, eR, hreq, hbg2, hle2, heR, ?_, fun hc hanu => ?_, hpe2f⟩
        · simpa [List.append_assoc, List.map_cons, List.flatten_cons] using hpg2f
        · obtain ⟨hpg1t, hpe1t⟩ := hpg1nu hc hanu
          obtain ⟨g2', eqs2', R', bg2', le2', _, hreq', hbg2', hle2', _, _, hpg2t, _⟩ :=
            ilhs bg1 le1 rp _ (subst0 _ eB) (allowed ++ patternVars _) true
              hbg1 hle1 hrp hpr (elab_subst0 hB (elab_of_toLFTerm? hp)) hpg1t hpe1t
              (fun _ _ => hnuB hc hanu)
          rw [hreq] at hreq'
          have ha2 := (TCalcSpec.Term.app.inj hreq').2
          have : g2 = g2' := (List.cons.inj ha2).1
          have : eqs2 = eqs2' := (List.cons.inj (List.cons.inj ha2).2).1
          have : R = R' := (List.cons.inj (List.cons.inj (List.cons.inj ha2).2).2).1
          subst_vars
          rw [hbg2] at hbg2'; cases Option.some.inj hbg2'
          rw [hle2] at hle2'; cases Option.some.inj hle2'
          simpa [List.append_assoc, List.map_cons, List.flatten_cons] using hpg2t rfl hanu
      -- 3. cp/pv-new
      · intro bg le ep eA allowed chkNU hbg hle hep heA hpg hpe hnuA
        obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
        refine ⟨_, _, (.app "PVar" [hoSW τ 0 (.loc 1)], hoSW τ 0 (.loc 3)) :: bg, le,
          rfl, by simp [toTBinds?, hbg], hle, ?_, fun hc hanu => ?_, eqnsSynOk_weaken hpe⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨_, eA, rfl, hkc, by simp [patternVars], heA, fun h => by cases h⟩
          · exact patCtxSynOk_mono hpg (fun _ h => List.mem_append_left _ h) (fun h => by cases h) q hq'
        · refine ⟨fun q hq => ?_, by simpa [hc] using hpe⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨_, eA, rfl, hkc, by simp [patternVars], heA, fun _ => hnuA hc hanu⟩
          · exact patCtxSynOk_mono hpg (fun _ h => List.mem_append_left _ h) (fun _ => hc) q hq'
      -- 4. cp/pv-dup
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hlk := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hlk
        intro bg le ep eA allowed chkNU hbg hle hep heA hpg hpe hnuA
        rcases hlk bg hbg with ⟨hbad, _⟩ | ⟨Tk, hTkeq, hsome⟩
        · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
        · have hTk : hoSW τ 0 (.loc 2) = Tk := (List.cons.inj (TCalcSpec.Term.app.inj hTkeq).2).1
          rw [hTk]
          have hmemB : (.app "PVar" [hoSW τ 0 (.loc 1)], Tk) ∈ bg := lookupBind_mem hsome
          obtain ⟨_, eTk, _, _, _, heTk, hnuTk⟩ := hpg _ hmemB
          refine ⟨_, _, bg, (Tk, hoSW τ 0 (.loc 4)) :: le, rfl, hbg, by simp [toTEqns?, hle],
            patCtxSynOk_mono hpg (fun _ h => List.mem_append_left _ h) (fun h => by cases h),
            fun hc hanu => ⟨patCtxSynOk_mono hpg (fun _ h => List.mem_append_left _ h) (fun _ => hc),
              fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact ⟨eTk, eA, heTk, heA, fun _ => ⟨hnuTk hc, hnuA hc hanu⟩⟩
                · exact let ⟨el, er, h1, h2, h3⟩ := hpe q hq'; ⟨el, er, h1, h2, fun _ => h3 hc⟩⟩,
            fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨eTk, eA, heTk, heA, fun h => by cases h⟩
              · exact eqnsSynOk_weaken hpe q hq'⟩
      -- 5. cp/const
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have hst := derivable_store_head hc (by decide)
          (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hst
        obtain ⟨e, he, _, hte⟩ := hS.symTy_iff.mp hst
        intro bg le ep eA allowed chkNU hbg hle _ heA hpg hpe hnuA
        refine ⟨_, _, bg, (hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 5)) :: le, rfl, hbg,
          by simp [toTEqns?, hle],
          patCtxSynOk_mono hpg (fun _ h => List.mem_append_left _ h) (fun h => by cases h),
          fun hc hanu => ⟨patCtxSynOk_mono hpg (fun _ h => List.mem_append_left _ h) (fun _ => hc),
            fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨e.tyLF, eA, hte ▸ e.tyElab, heA, fun _ => ⟨hte ▸ (hanu.1 e he).1, hnuA hc hanu⟩⟩
              · exact let ⟨el, er, h1, h2, h3⟩ := hpe q hq'; ⟨el, er, h1, h2, fun _ => h3 hc⟩⟩,
          fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨e.tyLF, eA, hte ▸ e.tyElab, heA, fun h => by cases h⟩
            · exact eqnsSynOk_weaken hpe q hq'⟩
      -- 6. cp/app
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
        have hsp := struct_sound hS hc (hprems _ List.mem_cons_self).1
        have hst := derivable_store_head hc (by decide)
          (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        have ilhs := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore, LhsSynCore] at hsp hst ilhs
        obtain ⟨e, he, _, hte⟩ := hS.symTy_iff.mp hst
        intro bg le ep eA allowed chkNU hbg hle hep heA hpg hpe hnuA
        obtain ⟨hh, lsub, hspeq, _, hpeq⟩ := hsp [] rfl
        have hsa := (TCalcSpec.Term.app.inj hspeq).2
        have hheq : hh = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj hsa).1.symm
        have hsub_eq : hoSW τ 0 (.loc 4) = mkTList lsub := (List.cons.inj (List.cons.inj hsa).2).1
        subst hheq; dsimp only [mkTAppSpine] at hpeq; rw [hpeq] at hep
        obtain ⟨eh, esub, heh, hfa, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hep
        obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
        obtain ⟨g1, eqs1, Rc, bg1, le1, eRc, hreq, hbg1, hle1, heRc, hpg1f, hpg1nu, hpe1f⟩ :=
          ilhs bg le lsub esub e.tyLF allowed chkNU hbg hle (hsub_eq ▸ toTList?_mkTList lsub)
            hfa (hte ▸ e.tyElab) hpg hpe (fun _ hanu => hte ▸ (hanu.1 e he).1)
        have hra := (TCalcSpec.Term.app.inj hreq).2
        have hg1eq : hoSW τ 0 (.loc 8) = g1 := (List.cons.inj hra).1
        have he1eq : hoSW τ 0 (.loc 9) = eqs1 := (List.cons.inj (List.cons.inj hra).2).1
        have hRceq : hoSW τ 0 (.loc 10) = Rc := (List.cons.inj (List.cons.inj (List.cons.inj hra).2).2).1
        rw [hg1eq, he1eq, hRceq]
        refine ⟨_, _, bg1, (Rc, hoSW τ 0 (.loc 11)) :: le1, rfl, hbg1, by simp [toTEqns?, hle1],
          by simpa [patternVars_mkAppSpine, patternVars] using hpg1f,
          fun hc hanu => ?_,
          fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨eRc, eA, heRc, heA, fun h => by cases h⟩
            · exact hpe1f q hq'⟩
        obtain ⟨hpg1t, hpe1t, hnuRc⟩ := hpg1nu hc hanu
        refine ⟨by simpa [patternVars_mkAppSpine, patternVars] using hpg1t, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨eRc, eA, heRc, heA, fun _ => ⟨hnuRc, hnuA hc hanu⟩⟩
        · exact hpe1t q hq'
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3.take 5 ++ dkRulesPart3.drop 11 ++ dkRulesPart4 ++
          dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · rcases List.mem_append.mp ((List.take_append_drop 5 dkRulesPart3).symm ▸ h3) with h3a | h3b
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3a)))))
          · rcases List.mem_append.mp ((List.take_append_drop 6 (dkRulesPart3.drop 5)).symm ▸ h3b) with h3m | h3c
            · exact (hmem h3m).elim
            · rw [List.drop_drop] at h3c; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3c))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp lhs_only_part3_5_6 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      dsimp only at hceq; simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [LhsSynCore]; split
          · rename_i heq; exact (hall.1.1 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

/-- Semantic typing invariant for accumulated LHS pattern context `G` at `(Γ, σ)`. -/
def PatCtxSemOk (p : Profile) (θ : Theory) (Γ : Ctx) (σ : Nat → LF.Term)
    (bs : List (TTerm × TTerm)) : Prop :=
  ∀ q ∈ bs, ∃ k eT s, q.1 = .app "PVar" [k] ∧ closedAtom k = true ∧
    toLFTerm? 0 [] q.2 = some eT ∧
    HasType p θ Γ (σ (encTermNat k)) (inst σ eT) ∧
    HasType p θ Γ (inst σ eT) (.srt s) ∧
    (p = LFProfile.standardLF → s = .type)

/-- Semantic invariant for accumulated equality constraints `eqs` at `(Γ, σ)`. -/
def EqnsSemOk (p : Profile) (θ : Theory) (Γ : Ctx) (σ : Nat → LF.Term)
    (es : List (TTerm × TTerm)) : Prop :=
  ∀ q ∈ es, ∃ el er Tl Tr,
    toLFTerm? 0 [] q.1 = some el ∧ toLFTerm? 0 [] q.2 = some er ∧
    Conv θ (inst σ el) (inst σ er) ∧
    HasType p θ Γ (inst σ el) Tl ∧ HasType p θ Γ (inst σ er) Tr ∧
    (Conv θ Tl Tr ∨ ∃ s1 s2, Tl = .srt s1 ∧ Tr = .srt s2)

private theorem hasType_mkAppSpine_split {p : Profile} {θ : Theory} {Γ : Ctx}
    {h : LF.Term} {xs : List LF.Term} {T : LF.Term}
    (ht : HasType p θ Γ (mkAppSpine h xs) T) : ∃ Th, HasType p θ Γ h Th := by
  induction xs generalizing h with
  | nil => exact ⟨T, ht⟩
  | cons x rest ih =>
      obtain ⟨T1, h1⟩ := ih ht
      obtain ⟨_, _, hf, _, _⟩ := h1.app_inv
      exact ⟨_, hf⟩

def LhsSemCore (p : Profile) (θ : Theory) (Γ : Ctx) (σ : Nat → LF.Term) : TTerm → Prop
  | .app "infer-lhs-sp" [g, eqs, T0, ps, out] =>
      ∀ bg le lps eps eT0 fh Tres,
        toTBinds? g = some bg → toTEqns? eqs = some le →
        toTList? ps = some lps →
        List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps →
        toLFTerm? 0 [] T0 = some eT0 →
        PatCtxSemOk p θ Γ σ bg → EqnsSemOk p θ Γ σ le →
        HasType p θ Γ fh (inst σ eT0) →
        HasType p θ Γ (mkAppSpine fh (eps.map (inst σ))) Tres →
        ∃ g' eqs' R bg' le' eR,
          out = .app "lres" [g', eqs', R] ∧
          toTBinds? g' = some bg' ∧ toTEqns? eqs' = some le' ∧
          toLFTerm? 0 [] R = some eR ∧
          PatCtxSemOk p θ Γ σ bg' ∧ EqnsSemOk p θ Γ σ le' ∧
          (∀ q ∈ bg, q ∈ bg') ∧
          (∀ m ∈ (eps.map patternVars).flatten, ∃ k T, (.app "PVar" [k], T) ∈ bg' ∧ encTermNat k = m) ∧
          Conv θ (inst σ eR) Tres ∧
          HasType p θ Γ (mkAppSpine fh (eps.map (inst σ))) (inst σ eR)
  | .app "check-pat" [g, eqs, pat, A, out] =>
      ∀ bg le ep eA sA Tpat,
        toTBinds? g = some bg → toTEqns? eqs = some le →
        toLFTerm? 0 [] pat = some ep → toLFTerm? 0 [] A = some eA →
        HasType p θ Γ (inst σ eA) (.srt sA) →
        (p = LFProfile.standardLF → sA = .type) →
        PatCtxSemOk p θ Γ σ bg → EqnsSemOk p θ Γ σ le →
        HasType p θ Γ (inst σ ep) Tpat →
        Conv θ Tpat (inst σ eA) →
        ∃ g' eqs' bg' le',
          out = .app "pres" [g', eqs'] ∧
          toTBinds? g' = some bg' ∧ toTEqns? eqs' = some le' ∧
          PatCtxSemOk p θ Γ σ bg' ∧ EqnsSemOk p θ Γ σ le' ∧
          (∀ q ∈ bg, q ∈ bg') ∧
          (∀ m ∈ patternVars ep, ∃ k T, (.app "PVar" [k], T) ∈ bg' ∧ encTermNat k = m)
  | _ => True

/-- **Staged Church-style soundness of `infer-lhs-sp` and `check-pat`** (`6` rules) —
    **zero `BetaNormalizing`**, **zero full `SR` on `θ`**, **zero `SortDisjoint`**! -/
theorem infer_lhs_sp_sem_sound {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hfun : Functional p) (hkind : p.sortAxiom .kind = none)
    (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ) (hsr : SubjectReductionSub p θ P)
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ) (σ : Nat → LF.Term)
    {Γctx j} (hΓ : CtxOnlyFamHeads Γctx)
    (hd : SDerivable (DeduktiTheory store) Γctx j) :
    LhsSemCore p θ Γ σ j := by
  have hhead : θ.Headed := halg.headed
  refine dk_strong_ind (fun _ x => LhsSemCore p θ Γ σ x)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart3.drop 5).take 6
    · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
      simp only [dkRulesPart3, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [LhsSemCore]
      -- 1. lhs/nil
      · intro bg le lps eps eT0 fh Tres hbg hle hps hfa heT0 hpg hpe hfh hspT
        cases hps; cases hfa
        exact ⟨_, _, _, bg, le, eT0, rfl, hbg, hle, heT0, hpg, hpe, fun _ h => h,
          fun _ h => by simp at h, HasType.unique hfun hcr hhead hcb fh hfh hspT, hfh⟩
      -- 2. lhs/cons
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_reset1 hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have hw := (hprems _ List.mem_cons_self).1
        have icp := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have ilhs := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          LhsSemCore] at hw icp ilhs
        intro bg le lps eps eT0 fh Tres hbg hle hps hfa heT0 hpg hpe hfh hspT
        simp only [toTList?, Option.map_eq_some_iff] at hps
        obtain ⟨rp, hrp, rfl⟩ := hps
        cases hfa with | @cons _ ep1 _ epr hp hpr =>
        obtain ⟨epi, hepi, _, hred⟩ := whnf_reduces_sound hS hll hnu (ctxOnlyFamHeads_reset hc) hw heT0
        obtain ⟨bB, eA, eB, hbeq, hA, hB, rfl⟩ := (elab_of_toLFTerm? hepi).inv_pi
        have hnuPi := toLFTerm?_noULam hepi; rw [hbeq] at hnuPi
        simp only [noULam, Bool.and_eq_true] at hnuPi
        have hAlf : toLFTerm? 0 [] (hoSW τ 0 (.loc 1)) = some eA := toLFTerm?_of_elab_noULam hA hnuPi.1
        have hBlf : toLFTerm? 1 [] bB = some eB := toLFTerm?_of_elab_noULam hB hnuPi.2
        have hτB := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hB))
        rw [hoSW_beta1 hτB] at ilhs
        have hredI : ReducesSub θ P (inst σ eT0) (.pi (inst σ eA) (instantiate σ 1 eB)) := by
          have h1 := Reduces.instantiate_term env.closedBodies σ 0 hred
          simpa [inst, instantiate] using reduces_to_reducesSub hext hP h1
        have hcvPi : Conv θ (inst σ eT0) (.pi (inst σ eA) (instantiate σ 1 eB)) :=
          Reduces.conv (by simpa [inst, instantiate] using Reduces.instantiate_term hcb σ 0 (Dedukti.Reduces.mono hext hred))
        rcases hfh.correct hcb hct hform hwf with ⟨top, htopEq, htop⟩ | ⟨sT0, hsT0⟩
        · have := hsortTop top htop; subst this
          have h1 := Reduces.instantiate_term hcb σ 0 (Dedukti.Reduces.mono hext hred)
          rw [show instantiate σ 0 eT0 = .srt .kind from htopEq] at h1
          cases (srt_normal hhead .kind).reflTransGen_eq h1
        · have htPi : HasType p θ Γ (.pi (inst σ eA) (instantiate σ 1 eB)) (.srt sT0) :=
            hsr.reduces hwf hsT0 hredI
          obtain ⟨sA, _, _, htA, _, hpmem, _⟩ := htPi.pi_inv
          have hsAStd : p = LFProfile.standardLF → sA = .type := fun h => by
            subst h; exact standardLF_prod_domain hpmem
          have hfhPi : HasType p θ Γ fh (.pi (inst σ eA) (instantiate σ 1 eB)) :=
            .conv hfh hcvPi htPi
          simp only [List.map_cons, mkAppSpine_cons] at hspT
          obtain ⟨Tapp, happ⟩ := hasType_mkAppSpine_split hspT
          obtain ⟨dom, bod, hfh', harg', _⟩ := happ.app_inv
          have hdomEq : Conv θ dom (inst σ eA) :=
            (Conv.pi_injective hcr hhead (HasType.unique hfun hcr hhead hcb fh hfh' hfhPi)).1
          obtain ⟨g1, eqs1, bg1, le1, hpreq, hbg1, hle1, hpg1, hpe1, hsub1, hcov1⟩ :=
            icp bg le _ eA sA dom hbg hle hp hAlf htA hsAStd hpg hpe harg' hdomEq
          have hpa := (TCalcSpec.Term.app.inj hpreq).2
          have hg1eq : hoSW τ 0 (.loc 6) = g1 := (List.cons.inj hpa).1
          have he1eq : hoSW τ 0 (.loc 7) = eqs1 := (List.cons.inj (List.cons.inj hpa).2).1
          rw [hg1eq, he1eq] at ilhs
          have hargA : HasType p θ Γ (inst σ ep1) (inst σ eA) := .conv harg' hdomEq htA
          have hfu : HasType p θ Γ (.app fh (inst σ ep1)) (inst σ (subst0 ep1 eB)) := by
            simp only [inst]; rw [instantiate_subst0]; exact .app hfhPi hargA
          obtain ⟨g2, eqs2, R, bg2, le2, eR, hreq, hbg2, hle2, heR, hpg2, hpe2, hsub2, hcov2, hcvR, htR⟩ :=
            ilhs bg1 le1 rp epr (subst0 ep1 eB) (.app fh (inst σ ep1)) Tres
              hbg1 hle1 hrp hpr (toLFTerm?_subst0 hBlf hp) hpg1 hpe1 hfu hspT
          refine ⟨g2, eqs2, R, bg2, le2, eR, hreq, hbg2, hle2, heR, hpg2, hpe2,
            fun q hq => hsub2 q (hsub1 q hq), fun m hm => ?_, hcvR, htR⟩
          simp only [List.map_cons, List.flatten_cons, List.mem_append] at hm
          rcases hm with h1 | h2
          · obtain ⟨k, T, hmk, henc⟩ := hcov1 m h1; exact ⟨k, T, hsub2 _ hmk, henc⟩
          · exact hcov2 m h2
      -- 3. cp/pv-new
      · intro bg le ep eA sA Tpat hbg hle hep heA htA hsAStd hpg hpe htpat hcv
        obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
        refine ⟨_, _, (.app "PVar" [hoSW τ 0 (.loc 1)], hoSW τ 0 (.loc 3)) :: bg, le,
          rfl, by simp [toTBinds?, hbg], hle, ?_, hpe,
          fun _ h => List.mem_cons_of_mem _ h,
          fun m hm => by
            simp only [patternVars, List.mem_singleton, List.length_nil, Nat.zero_add] at hm
            exact ⟨_, _, List.mem_cons_self, hm.symm⟩⟩
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨_, eA, sA, rfl, hkc, heA,
            .conv (by simpa [inst_var] using htpat) hcv htA, htA, hsAStd⟩
        · exact hpg q hq'
      -- 4. cp/pv-dup
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hlk := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore] at hlk
        intro bg le ep eA sA Tpat hbg hle hep heA htA _ hpg hpe htpat hcv
        obtain ⟨_, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
        rcases hlk bg hbg with ⟨hbad, _⟩ | ⟨Tk, hTkeq, hsome⟩
        · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
        · have hTk : hoSW τ 0 (.loc 2) = Tk := (List.cons.inj (TCalcSpec.Term.app.inj hTkeq).2).1
          rw [hTk]
          have hmemB := lookupBind_mem hsome
          obtain ⟨k', eTk, sTk, hkEq, _, heTk, hσTk, hsTk, _⟩ := hpg _ hmemB
          have : k' = hoSW τ 0 (.loc 1) := (List.cons.inj (TCalcSpec.Term.app.inj hkEq).2).1.symm
          subst this
          have hcvTk : Conv θ (inst σ eTk) (inst σ eA) :=
            .trans _ _ _ (HasType.unique hfun hcr hhead hcb _ hσTk (by simpa [inst_var] using htpat)) hcv
          refine ⟨_, _, bg, (Tk, hoSW τ 0 (.loc 4)) :: le, rfl, hbg, by simp [toTEqns?, hle], hpg, ?_,
            fun _ h => h, fun m hm => by
              simp only [patternVars, List.mem_singleton, List.length_nil, Nat.zero_add] at hm
              exact ⟨_, Tk, hmemB, hm.symm⟩⟩
          intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨eTk, eA, .srt sTk, .srt sA, heTk, heA, hcvTk, hsTk, htA, Or.inr ⟨sTk, sA, rfl, rfl⟩⟩
          · exact hpe q hq'
      -- 5. cp/const
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have hst := derivable_store_head hc (by decide)
          (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hst
        obtain ⟨e, he, hce, hte⟩ := hS.symTy_iff.mp hst
        have hca := (TCalcSpec.Term.app.inj hce).2
        have hm : hoSW τ 0 (.loc 0) = e.modTok := (List.cons.inj hca).1
        have hcn : hoSW τ 0 (.loc 1) = e.nameTok := (List.cons.inj (List.cons.inj hca).2).1
        intro bg le ep eA sA Tpat hbg hle hep heA htA _ hpg hpe htpat hcv
        obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hep).inv_const
        have htyθ : θ.constType e.constName = some e.tyLF := hext.constType _ _ (env.lookupType_of_mem he)
        have hcon : HasType p θ Γ (.con e.constName) e.tyLF := .con htyθ
        have hinstE : inst σ e.tyLF = e.tyLF := instantiate_closed σ e.tyClosed
        obtain ⟨se, hse⟩ := hform e.constName e.tyLF htyθ
        have hseΓ : HasType p θ Γ e.tyLF (.srt se) := by
          have := hse.weaken_many hcb hct Γ
          rwa [List.append_nil, e.tyClosed.lift] at this
        have hcvC : Conv θ (inst σ e.tyLF) (inst σ eA) := by
          rw [hinstE]
          exact .trans _ _ _ (HasType.unique hfun hcr hhead hcb _ hcon (by simpa [inst, hm, hcn, SymEntry.constName] using htpat)) hcv
        refine ⟨_, _, bg, (hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 5)) :: le, rfl, hbg,
          by simp [toTEqns?, hle], hpg, ?_, fun _ h => h, fun _ h => by simp [patternVars] at h⟩
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨e.tyLF, eA, .srt se, .srt sA, hte ▸ toLFTerm?_of_elab_noULam e.tyElab (hnu.1 e he).1,
            heA, hcvC, hinstE.symm ▸ hseΓ, htA, Or.inr ⟨se, sA, rfl, rfl⟩⟩
        · exact hpe q hq'
      -- 6. cp/app
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
        have hsp := struct_sound hS hc (hprems _ List.mem_cons_self).1
        have hst := derivable_store_head hc (by decide)
          (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        have ilhs := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore, LhsSemCore] at hsp hst ilhs
        obtain ⟨e, he, hce, hte⟩ := hS.symTy_iff.mp hst
        have hca := (TCalcSpec.Term.app.inj hce).2
        have hm : hoSW τ 0 (.loc 2) = e.modTok := (List.cons.inj hca).1
        have hcn : hoSW τ 0 (.loc 3) = e.nameTok := (List.cons.inj (List.cons.inj hca).2).1
        intro bg le ep eA sA Tpat hbg hle hep heA htA _ hpg hpe htpat hcv
        obtain ⟨hh, lsub, hspeq, _, hpeq⟩ := hsp [] rfl
        have hsa := (TCalcSpec.Term.app.inj hspeq).2
        have hheq : hh = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj hsa).1.symm
        have hsub_eq : hoSW τ 0 (.loc 4) = mkTList lsub := (List.cons.inj (List.cons.inj hsa).2).1
        subst hheq; dsimp only [mkTAppSpine] at hpeq; rw [hpeq] at hep
        obtain ⟨eh, esub, heh, hfa, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hep
        obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
        have htyθ : θ.constType e.constName = some e.tyLF := hext.constType _ _ (env.lookupType_of_mem he)
        have hinstE : inst σ e.tyLF = e.tyLF := instantiate_closed σ e.tyClosed
        have hspInst : HasType p θ Γ (mkAppSpine (.con e.constName) (esub.map (inst σ))) Tpat := by
          simpa [inst, instantiate_mkAppSpine, hm, hcn, SymEntry.constName] using htpat
        obtain ⟨g1, eqs1, Rc, bg1, le1, eRc, hreq, hbg1, hle1, heRc, hpg1, hpe1, hsub1, hcov1, hcvRc, htRc⟩ :=
          ilhs bg le lsub esub e.tyLF (.con e.constName) Tpat hbg hle
            (hsub_eq ▸ toTList?_mkTList lsub) hfa
            (hte ▸ toLFTerm?_of_elab_noULam e.tyElab (hnu.1 e he).1) hpg hpe
            (hinstE.symm ▸ .con htyθ) hspInst
        have hra := (TCalcSpec.Term.app.inj hreq).2
        have hg1eq : hoSW τ 0 (.loc 8) = g1 := (List.cons.inj hra).1
        have he1eq : hoSW τ 0 (.loc 9) = eqs1 := (List.cons.inj (List.cons.inj hra).2).1
        have hRceq : hoSW τ 0 (.loc 10) = Rc := (List.cons.inj (List.cons.inj (List.cons.inj hra).2).2).1
        rw [hg1eq, he1eq, hRceq]
        have hcvTot : Conv θ (inst σ eRc) (inst σ eA) := .trans _ _ _ hcvRc hcv
        rcases htRc.correct hcb hct hform hwf with ⟨top, htopEq, htop⟩ | ⟨sRc, hsRc⟩
        · have := hsortTop top htop; subst this
          rw [htopEq] at hcvTot
          exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind htA) (.symm _ _ hcvTot)).elim
        · refine ⟨_, _, bg1, (Rc, hoSW τ 0 (.loc 11)) :: le1, rfl, hbg1,
            by simp [toTEqns?, hle1], hpg1, ?_, hsub1, fun m hm =>
              hcov1 m (by simpa [patternVars_mkAppSpine, patternVars] using hm)⟩
          intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨eRc, eA, .srt sRc, .srt sA, heRc, heA, hcvTot, hsRc, htA, Or.inr ⟨sRc, sA, rfl, rfl⟩⟩
          · exact hpe1 q hq'
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3.take 5 ++ dkRulesPart3.drop 11 ++ dkRulesPart4 ++
          dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · rcases List.mem_append.mp ((List.take_append_drop 5 dkRulesPart3).symm ▸ h3) with h3a | h3b
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3a)))))
          · rcases List.mem_append.mp ((List.take_append_drop 6 (dkRulesPart3.drop 5)).symm ▸ h3b) with h3m | h3c
            · exact (hmem h3m).elim
            · rw [List.drop_drop] at h3c; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3c))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp lhs_only_part3_5_6 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      dsimp only at hceq; simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [LhsSemCore]; split
          · rename_i heq; exact (hall.1.1 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

/-! ## Section 3: `IterSubstPv` semantic substitution lifting (zero `SubjectReduction`!) -/

/-- Semantic soundness of a solver substitution `bs : List (TTerm × TTerm)` at `(Γ, σ)`. -/
def SubSemOk (p : Profile) (θ : Theory) (Γ : Ctx) (σ : Nat → LF.Term)
    (bs : List (TTerm × TTerm)) : Prop :=
  ∀ k v, lookupBind bs k = some v → closedAtom k = true →
    ∃ ev Tk Tv, toLFTerm? 0 [] v = some ev ∧
      Conv θ (σ (encTermNat k)) (inst σ ev) ∧
      HasType p θ Γ (σ (encTermNat k)) Tk ∧
      HasType p θ Γ (inst σ ev) Tv ∧
      Conv θ Tk Tv

theorem subSemOk_nil (p θ Γ σ) : SubSemOk p θ Γ σ [] := fun _ _ h => by cases h

theorem subSemOk_cons {p θ Γ σ bs k v ev Tk Tv}
    (hok : SubSemOk p θ Γ σ bs)
    (hv : toLFTerm? 0 [] v = some ev)
    (hcv : Conv θ (σ (encTermNat k)) (inst σ ev))
    (hTk : HasType p θ Γ (σ (encTermNat k)) Tk)
    (hTv : HasType p θ Γ (inst σ ev) Tv)
    (hTy : Conv θ Tk Tv) :
    SubSemOk p θ Γ σ ((k, v) :: bs) := by
  intro k' v' hlk hkc
  simp only [lookupBind] at hlk; split at hlk
  · rename_i heq; cases hlk
    have : k' = k := (termEqB_iff k' k).mp heq
    subst this; exact ⟨ev, Tk, Tv, hv, hcv, hTk, hTv, hTy⟩
  · exact hok k' v' hlk hkc

private theorem substPv_one_sem {p : Profile} {θ : Theory}
    (hkind : p.sortAxiom .kind = none) (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ)
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ) {σ : Nat → LF.Term}
    {sub bs a b ea} (hs : SubstPvSpec sub a b) (hbs : toTBinds? sub = some bs)
    (hok : SubSemOk p θ Γ σ bs) (ha : toLFTerm? 0 [] a = some ea) :
    ∃ eb, toLFTerm? 0 [] b = some eb ∧
      Conv θ (inst σ ea) (inst σ eb) ∧
      (∀ T, HasType p θ Γ (inst σ ea) T ↔ HasType p θ Γ (inst σ eb) T) := by
  classical
  let τ : Nat → LF.Term := fun m =>
    if h : ∃ k v, encTermNat k = m ∧ lookupBind bs k = some v ∧ closedAtom k = true then
      let k := h.choose; let v := h.choose_spec.choose
      have hk := h.choose_spec.choose_spec
      (hok k v hk.2.1 hk.2.2).choose
    else .var m
  have hhit : ∀ k v, lookupBind bs k = some v → closedAtom k = true →
      toLFTerm? 0 [] v = some (τ (encTermNat k)) := by
    intro k v hl hc
    have hex : ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := ⟨k, v, rfl, hl, hc⟩
    simp only [τ, hex, ↓reduceDIte]
    have hsp := hex.choose_spec.choose_spec
    have hk : hex.choose = k := encTermNat_inj hsp.1
    have hlf_eq : ∀ {k0 v0} (h1 : lookupBind bs k0 = some v0) (h2 : closedAtom k0 = true),
        k0 = k → toLFTerm? 0 [] v = some (hok k0 v0 h1 h2).choose := by
      intro k0 v0 h1 h2 heqk; subst heqk
      have hv0 : v0 = v := Option.some.inj (h1.symm.trans hl)
      exact hv0 ▸ (hok k0 v0 h1 h2).choose_spec.choose_spec.choose_spec.1
    exact hlf_eq hsp.2.1 hsp.2.2 hk
  have hmiss : ∀ k, lookupBind bs k = none → closedAtom k = true →
      τ (encTermNat k) = .var (0 + encTermNat k) := by
    intro k hl _
    have hno : ¬ ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := by
      rintro ⟨k', v', henc, hl', _⟩
      have := encTermNat_inj henc; subst this; rw [hl] at hl'; cases hl'
    simp only [τ, hno, ↓reduceDIte, Nat.zero_add]
  have hb := (hs bs hbs).2 [] ea τ ha hhit hmiss
  have hzero : instAbove ([] : List Nat).length τ ea = inst τ ea := by
    rw [List.length_nil]; exact instAbove_zero τ ea
  rw [hzero] at hb
  let σ' : Nat → LF.Term := fun m => inst σ (τ m)
  have hcomp : inst σ (inst τ ea) = inst σ' ea := instantiate_comp σ τ ea 0
  have hvar : ∀ m, Conv θ (σ m) (σ' m) ∧
      (∀ (Δ : Ctx) (U : LF.Term), WellFormedCtx p θ (Δ ++ Γ) →
        (HasType p θ (Δ ++ Γ) (lift Δ.length 0 (σ m)) U ↔
         HasType p θ (Δ ++ Γ) (lift Δ.length 0 (σ' m)) U)) := by
    intro m
    by_cases hex : ∃ k v, encTermNat k = m ∧ lookupBind bs k = some v ∧ closedAtom k = true
    · simp only [σ', τ, hex, ↓reduceDIte]
      have hgo : ∀ {k0 v0} (he : encTermNat k0 = m) (h1 : lookupBind bs k0 = some v0)
          (h2 : closedAtom k0 = true),
          Conv θ (σ m) (inst σ (hok k0 v0 h1 h2).choose) ∧
          (∀ (Δ : Ctx) (U : LF.Term), WellFormedCtx p θ (Δ ++ Γ) →
            (HasType p θ (Δ ++ Γ) (lift Δ.length 0 (σ m)) U ↔
             HasType p θ (Δ ++ Γ) (lift Δ.length 0 (inst σ (hok k0 v0 h1 h2).choose)) U)) := by
        intro k0 v0 he h1 h2; subst he
        obtain ⟨Tk, Tv, _, hcv, hTk, hTv, hTy⟩ := (hok k0 v0 h1 h2).choose_spec
        refine ⟨hcv, fun Δ U hwf' => ⟨fun ha' =>
          inst_conv_var_of_convTy hkind hsortTop hfun hcr halg hcb hct hform hnk hwf' hTk hTv hTy ha',
          fun hb' =>
          inst_conv_var_of_convTy hkind hsortTop hfun hcr halg hcb hct hform hnk hwf' hTv hTk (.symm _ _ hTy) hb'⟩⟩
      exact hgo hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.1
        hex.choose_spec.choose_spec.2.2
    · have : σ' m = σ m := by simp only [σ', τ, hex, ↓reduceDIte, inst_var]
      rw [this]; exact ⟨.refl _, fun _ _ _ => Iff.rfl⟩
  have huses : ∀ (u : LF.Term) (d : Nat), ∃ al, usesOnly al d u = true := by
    have mono : ∀ (l1 l2 : List Nat) (t : LF.Term) (c : Nat),
        (∀ z ∈ l1, z ∈ l2) → usesOnly l1 c t = true → usesOnly l2 c t = true := by
      intro l1 l2 t; induction t with
      | var i => intro c hs hu; simp only [usesOnly, Bool.or_eq_true, decide_eq_true_eq] at hu ⊢
                 exact hu.imp id (hs _)
      | srt _ | con _ => intros; rfl
      | app p q ip iq =>
          intro c hs hu; simp only [usesOnly, Bool.and_eq_true] at hu ⊢
          exact ⟨ip _ hs hu.1, iq _ hs hu.2⟩
      | pi p q ip iq | lam p q ip iq =>
          intro c hs hu; simp only [usesOnly, Bool.and_eq_true] at hu ⊢
          exact ⟨ip _ hs hu.1, iq _ hs hu.2⟩
    intro u; induction u with
    | var i => intro d; exact ⟨[i - d], by by_cases h : i < d <;> simp [usesOnly, h]⟩
    | srt _ | con _ => intro _; exact ⟨[], rfl⟩
    | app f x ihf ihx =>
        intro d; obtain ⟨a1, h1⟩ := ihf d; obtain ⟨a2, h2⟩ := ihx d
        exact ⟨a1 ++ a2, by simp [usesOnly, mono a1 (a1 ++ a2) _ _ (fun _ h => List.mem_append_left _ h) h1,
          mono a2 (a1 ++ a2) _ _ (fun _ h => List.mem_append_right _ h) h2]⟩
    | pi f x ihf ihx | lam f x ihf ihx =>
        intro d; obtain ⟨a1, h1⟩ := ihf d; obtain ⟨a2, h2⟩ := ihx (d + 1)
        exact ⟨a1 ++ a2, by simp [usesOnly, mono a1 (a1 ++ a2) _ _ (fun _ h => List.mem_append_left _ h) h1,
          mono a2 (a1 ++ a2) _ _ (fun _ h => List.mem_append_right _ h) h2]⟩
  obtain ⟨al, hal⟩ := huses ea 0
  refine ⟨inst τ ea, hb, ?_, fun T => ?_⟩
  · rw [hcomp]; exact Conv.instantiate_congr hcb (fun m => (hvar m).1) ea 0
  · rw [hcomp]
    exact ⟨fun h1 => HasType.inst_conv_gen (Δ := []) hcr halg.headed hcb hct hform
        (fun m _ => ⟨(hvar m).1, fun Δ U hw h => ((hvar m).2 Δ U hw).mp h⟩) hal hwf h1,
      fun h2 => HasType.inst_conv_gen (Δ := []) hcr halg.headed hcb hct hform
        (fun m _ => ⟨.symm _ _ (hvar m).1, fun Δ U hw h => ((hvar m).2 Δ U hw).mpr h⟩) hal hwf h2⟩

theorem iterSubstPv_sem {p : Profile} {θ : Theory}
    (hkind : p.sortAxiom .kind = none) (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ)
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ) {σ : Nat → LF.Term}
    {sub bs a b ea} (hi : IterSubstPv sub a b) (hbs : toTBinds? sub = some bs)
    (hok : SubSemOk p θ Γ σ bs) (ha : toLFTerm? 0 [] a = some ea) :
    ∃ eb, toLFTerm? 0 [] b = some eb ∧
      Conv θ (inst σ ea) (inst σ eb) ∧
      (∀ T, HasType p θ Γ (inst σ ea) T ↔ HasType p θ Γ (inst σ eb) T) := by
  induction hi generalizing ea with
  | refl t => exact ⟨ea, ha, .refl _, fun _ => Iff.rfl⟩
  | step hs _ ih =>
      obtain ⟨em, hem, hcm, htm⟩ :=
        substPv_one_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf hs hbs hok ha
      obtain ⟨eb, heb, hcb', htb⟩ := ih hem
      exact ⟨eb, heb, .trans _ _ _ hcm hcb', fun T => (htm T).trans (htb T)⟩

/-! ## Section 4: `solve-eqs` and `solve-one` (`16` rules) + exact `SolveLedger` -/

/-- Exact per-rule obligation ledger extracted from `solve-eqs` / `solve-one`. -/
structure SolveLedger where
  cancelledStatic : List (String × Nat)
  cancelledInj    : List (String × Nat)
  usedPiInj       : Bool
  crossSort       : Bool
  deriving Repr

def SolveLedger.empty : SolveLedger := ⟨[], [], false, false⟩

def SolveLedger.merge (a b : SolveLedger) : SolveLedger where
  cancelledStatic := a.cancelledStatic ++ b.cancelledStatic
  cancelledInj    := a.cancelledInj ++ b.cancelledInj
  usedPiInj       := a.usedPiInj || b.usedPiInj
  crossSort       := a.crossSort || b.crossSort

/-- Syntactic over-approximation of whether a term can have sort `Kind` in `standardLF`
    (by `HasType.top_sort_shape`, only `Srt type` and `Pi _ _` can!). -/
def mayBeKindSorted : TTerm → Bool
  | .app "Srt" [.app "type" []] => true
  | .app "Pi" _ => true
  | _ => false

def SubSynOk (bs : List (TTerm × TTerm)) (chkNU : Bool) : Prop :=
  ∀ k v, lookupBind bs k = some v → closedAtom k = true ∧
    ∃ ev, Elab 0 [] v ev ∧ (chkNU = true → noULam v = true)

def whenSolOk (out : TTerm) (P : TTerm → TTerm → Prop) : Prop :=
  match out with | .app "sol-ok" [sub, raw] => P sub raw | _ => True

def SolveLedgerValid (env : DeduktiEnv) (lg : SolveLedger) : Prop :=
  (∀ cn ∈ lg.cancelledStatic, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .static) ∧
  (∀ cn ∈ lg.cancelledInj, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .injKind)

def SolveSemOblig (p : Profile) (θ : Theory) (lg : SolveLedger) : Prop :=
  (∀ cn ∈ lg.cancelledStatic, ¬ θ.Defines cn.1) ∧
  (∀ cn ∈ lg.cancelledInj, CancellableN θ cn.1 cn.2) ∧
  (lg.crossSort = true → SortDisjoint p θ)

def SolveCore (env : DeduktiEnv) : TTerm → Prop
  | .app "solve-eqs" [_, es, sub, raw, out] =>
      whenSolOk out (fun subO rawO =>
        ∀ les bsub lraw chkNU,
          toTEqns? es = some les → toTBinds? sub = some bsub → toTEqns? raw = some lraw →
          EqnsSynOk les chkNU → SubSynOk bsub chkNU → EqnsSynOk lraw chkNU →
          ∃ bsubO lrawO, ∃ lg : SolveLedger,
            toTBinds? subO = some bsubO ∧ toTEqns? rawO = some lrawO ∧
            SolveLedgerValid env lg ∧
            SubSynOk bsubO false ∧ EqnsSynOk lrawO false ∧
            (chkNU = true → env.allTransparentNoULam → SubSynOk bsubO true ∧ EqnsSynOk lrawO true) ∧
            (∀ {p : Profile} {θ : Theory} {P : RewriteRule → Prop} {Γ : Ctx} {σ : Nat → LF.Term},
              env.allLeftLinear → env.allTransparentNoULam →
              p = env.toProfile →
              (p = LFProfile.standardLF ∨ p = cocProfile) →
              Functional p → p.sortAxiom .kind = none →
              (∀ top, p.sortAxiom top = none → top = .kind) →
              env.toTheory.Extends θ → (∀ r, env.toTheory.rule r → P r) →
              Confluent (Step θ) → θ.LeftAlgebraic →
              θ.ClosedBodies → θ.ClosedTypes → θ.FormedSignature p →
              TheoryNoKind θ → SubjectReductionSub p θ P →
              WellFormedCtx p θ Γ →
              (p = LFProfile.standardLF → ∀ m s, HasType p θ Γ (σ m) (.srt s) → s = .type) →
              EqnsSemOk p θ Γ σ les → SubSemOk p θ Γ σ bsub → EqnsSemOk p θ Γ σ lraw →
              SolveSemOblig p θ lg →
              SubSemOk p θ Γ σ bsubO ∧ EqnsSemOk p θ Γ σ lrawO))
  | .app "solve-one" [_, l, r, es, sub, raw, out] =>
      whenSolOk out (fun subO rawO =>
        ∀ les bsub lraw el er chkNU,
          toTEqns? es = some les → toTBinds? sub = some bsub → toTEqns? raw = some lraw →
          Elab 0 [] l el → Elab 0 [] r er →
          (chkNU = true → noULam l = true ∧ noULam r = true) →
          EqnsSynOk les chkNU → SubSynOk bsub chkNU → EqnsSynOk lraw chkNU →
          ∃ bsubO lrawO, ∃ lg : SolveLedger,
            toTBinds? subO = some bsubO ∧ toTEqns? rawO = some lrawO ∧
            SolveLedgerValid env lg ∧
            SubSynOk bsubO false ∧ EqnsSynOk lrawO false ∧
            (chkNU = true → env.allTransparentNoULam → SubSynOk bsubO true ∧ EqnsSynOk lrawO true) ∧
            (∀ {p : Profile} {θ : Theory} {P : RewriteRule → Prop} {Γ : Ctx} {σ : Nat → LF.Term},
              env.allLeftLinear → env.allTransparentNoULam →
              p = env.toProfile →
              (p = LFProfile.standardLF ∨ p = cocProfile) →
              Functional p → p.sortAxiom .kind = none →
              (∀ top, p.sortAxiom top = none → top = .kind) →
              env.toTheory.Extends θ → (∀ r, env.toTheory.rule r → P r) →
              Confluent (Step θ) → θ.LeftAlgebraic →
              θ.ClosedBodies → θ.ClosedTypes → θ.FormedSignature p →
              TheoryNoKind θ → SubjectReductionSub p θ P →
              WellFormedCtx p θ Γ →
              (p = LFProfile.standardLF → ∀ m s, HasType p θ Γ (σ m) (.srt s) → s = .type) →
              (∃ el' er' Tl Tr, toLFTerm? 0 [] l = some el' ∧ toLFTerm? 0 [] r = some er' ∧
                Conv θ (inst σ el') (inst σ er') ∧
                HasType p θ Γ (inst σ el') Tl ∧ HasType p θ Γ (inst σ er') Tr ∧
                (Conv θ Tl Tr ∨ ∃ s1 s2, Tl = .srt s1 ∧ Tr = .srt s2)) →
              EqnsSemOk p θ Γ σ les → SubSemOk p θ Γ σ bsub → EqnsSemOk p θ Γ σ lraw →
              SolveSemOblig p θ lg →
              SubSemOk p θ Γ σ bsubO ∧ EqnsSemOk p θ Γ σ lrawO))
  | _ => True

private theorem solve_only_part3_11_16 :
    (dkRulesPart2 ++ dkRulesPart3.take 11 ++ dkRulesPart3.drop 27 ++ dkRulesPart4 ++
      dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "solve-eqs" && h != "solve-one" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

private theorem subSynOk_weaken {bs c} (h : SubSynOk bs c) : SubSynOk bs false := fun k v hl =>
  let ⟨hc, ev, hev, _⟩ := h k v hl; ⟨hc, ev, hev, fun hf => by cases hf⟩

private theorem subSynOk_cons {bs k v ev c} (hok : SubSynOk bs c)
    (hkc : closedAtom k = true) (hev : Elab 0 [] v ev) (hnu : c = true → noULam v = true) :
    SubSynOk ((k, v) :: bs) c := by
  intro k' v' hlk; simp only [lookupBind] at hlk; split at hlk
  · rename_i heq; cases hlk
    have : k' = k := (termEqB_iff k' k).mp heq
    subst this; exact ⟨hkc, ev, hev, hnu⟩
  · exact hok k' v' hlk

private theorem eqnsSynOk_cons {es l r el er c} (hok : EqnsSynOk es c)
    (hl : Elab 0 [] l el) (hr : Elab 0 [] r er)
    (hnu : c = true → noULam l = true ∧ noULam r = true) :
    EqnsSynOk ((l, r) :: es) c := fun q hq => by
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact ⟨el, er, hl, hr, hnu⟩
  · exact hok q hq'

private theorem eqnsSemOk_cons {p θ Γ σ es l r} (hok : EqnsSemOk p θ Γ σ es)
    (hlr : ∃ el er Tl Tr, toLFTerm? 0 [] l = some el ∧ toLFTerm? 0 [] r = some er ∧
      Conv θ (inst σ el) (inst σ er) ∧
      HasType p θ Γ (inst σ el) Tl ∧ HasType p θ Γ (inst σ er) Tr ∧
      (Conv θ Tl Tr ∨ ∃ s1 s2, Tl = .srt s1 ∧ Tr = .srt s2)) :
    EqnsSemOk p θ Γ σ ((l, r) :: es) := fun q hq => by
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact hlr
  · exact hok q hq'

private theorem eq_sort_of_not_mayBeKind {p : Profile} {θ : Theory}
    (hp : p = LFProfile.standardLF)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ) {σ : Nat → LF.Term}
    {t : TTerm} {et : LF.Term} {s : Srt}
    (ht : toLFTerm? 0 [] t = some et) (hnk : mayBeKindSorted t = false)
    (hty : HasType p θ Γ (inst σ et) (.srt s)) :
    s = .type ∨ (∃ k, t = .app "PVar" [k]) := by
  subst hp
  cases s with
  | type => exact Or.inl rfl
  | kind =>
      have he := elab_of_toLFTerm? ht
      cases he with
      | @pvar _ _ k _ => exact Or.inr ⟨k, rfl⟩
      | srtType => simp [mayBeKindSorted] at hnk
      | srtKind =>
          obtain ⟨t', ht', _⟩ := hty.sort_inv
          simp [LFProfile.standardLF, LFProfile.typeAxiom] at ht'
      | pi _ _ => simp [mayBeKindSorted] at hnk
      | const _ _ | app _ _ | lam _ _ | ulam _ =>
          rcases DeduktiKernelHelpers.HasType.top_sort_shape hcb hct hform hwf rfl hty with
            ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      | fv hi => simp [idxOf?] at hi
      | bvar hlt => cases hlt

/-- Exact soundness & ledger extraction for all `16` equation-solver rules (`se/*`, `so/*`). -/
theorem solve_eqs_core_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hcan : EnvKindsCanonical env)
    {Γ j} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ j) : SolveCore env j := by
  refine dk_strong_ind (fun _ x => SolveCore env x)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart3.drop 11).take 16
    · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
      simp only [dkRulesPart3, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        simp only [SolveCore]
      -- 1. se/done
      · intro _ bsub lraw chkNU _ hsub hraw _ hsb hsr
        exact ⟨bsub, lraw, .empty, hsub, hraw,
          ⟨fun _ h => by simp [SolveLedger.empty] at h, fun _ h => by simp [SolveLedger.empty] at h⟩,
          subSynOk_weaken hsb, eqnsSynOk_weaken hsr,
          fun hc _ => ⟨hc ▸ hsb, hc ▸ hsr⟩,
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsbS hsrS _ => ⟨hsbS, hsrS⟩⟩
      -- 2. se/oom
      · trivial
      -- 3. se/step
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_atom hpi3
        obtain ⟨ps5, rfl, _⟩ := inv_prem_atom hpi4
        have has1 := struct_sound hS hc (hprems _ List.mem_cons_self).1
        have hae1 := applySub_extra_sound hS hc (hprems _ List.mem_cons_self).1
        have has2 := struct_sound hS hc (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        have hae2 := applySub_extra_sound hS hc (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        have hw1 := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        have hw2 := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
        have iso := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
        dsimp only [List.map, StructCore, AsubExtraCore, SolveCore] at has1 hae1 has2 hae2 hw1 hw2 iso
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres
          rw [hres] at iso; dsimp only [whenSolOk] at iso
          intro les bsub lraw chkNU hes hsub hraw hse hsb hsr
          simp only [toTEqns?, Option.map_eq_some_iff] at hes
          obtain ⟨rest, hrest, rfl⟩ := hes
          obtain ⟨el, er, hel, her, hnulr⟩ := hse _ List.mem_cons_self
          have hse' : EqnsSynOk rest chkNU := fun q hq => hse q (List.mem_cons_of_mem _ hq)
          obtain ⟨⟨el1, hel1⟩, hnul1⟩ := hae1.2 bsub [] el hsub hel (fun k v hl _ => let ⟨_, ev, hev, _⟩ := hsb k v hl; ⟨ev, hev⟩)
          obtain ⟨⟨er1, her1⟩, hnur1⟩ := hae2.2 bsub [] er hsub her (fun k v hl _ => let ⟨_, ev, hev, _⟩ := hsb k v hl; ⟨ev, hev⟩)
          obtain ⟨elw, helw, _, _, hnulw⟩ := whnf_elab_sound hS hc hw1 hel1
          obtain ⟨erw, herw, _, _, hnurw⟩ := whnf_elab_sound hS hc hw2 her1
          have hstep_nu : chkNU = true → env.allTransparentNoULam →
              noULam (hoSW τ 0 (.loc 5)) = true ∧ noULam (hoSW τ 0 (.loc 6)) = true := fun hcf hanu =>
            ⟨hnulw hanu (hnul1 (hnulr hcf).1 (fun k v hl _ => (hsb k v hl).2.choose_spec.2 hcf)),
             hnurw hanu (hnur1 (hnulr hcf).2 (fun k v hl _ => (hsb k v hl).2.choose_spec.2 hcf))⟩
          obtain ⟨bsubO, lrawO, lg, hbo, hro, hlgv, hsf, hrf, hsnu, hsem⟩ :=
            iso rest bsub lraw elw erw false hrest hsub hraw helw herw (fun h => by cases h)
              (eqnsSynOk_weaken hse') (subSynOk_weaken hsb) (eqnsSynOk_weaken hsr)
          refine ⟨bsubO, lrawO, lg, hbo, hro, hlgv, hsf, hrf, fun hcf hanu => ?_, ?_⟩
          · obtain ⟨bsubO', lrawO', _, hbo', hro', _, _, _, hsnu', _⟩ :=
              iso rest bsub lraw elw erw true hrest hsub hraw helw herw (fun _ => hstep_nu hcf hanu)
                (hcf ▸ hse') (hcf ▸ hsb) (hcf ▸ hsr)
            rw [hbo] at hbo'; cases Option.some.inj hbo'
            rw [hro] at hro'; cases Option.some.inj hro'
            exact hsnu' rfl hanu
          · intro p θ P Γ σ hll hnu hpeq hp hfun hkind hsortTop hext hP hcr halg hcb hct hform hnk hsrP
              hwf hstdPV hseS hsbS hsrS hob
            obtain ⟨el0, er0, Tl, Tr, hllf, hrlf, hcv0, hTl, hTr, hTy⟩ := hseS _ List.mem_cons_self
            obtain ⟨el1', hl1lf, hcl1, htl1⟩ :=
              iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf has1 hsub hsbS hllf
            obtain ⟨er1', hr1lf, hcr1, htr1⟩ :=
              iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf has2 hsub hsbS hrlf
            obtain ⟨elw', hlwlf, _, hredl⟩ := whnf_reduces_sound hS hll hnu hc hw1 hl1lf
            obtain ⟨erw', hrwlf, _, hredr⟩ := whnf_reduces_sound hS hll hnu hc hw2 hr1lf
            have hredlI : ReducesSub θ P (inst σ el1') (inst σ elw') :=
              reduces_to_reducesSub hext hP (Reduces.instantiate_term env.closedBodies σ 0 hredl)
            have hredrI : ReducesSub θ P (inst σ er1') (inst σ erw') :=
              reduces_to_reducesSub hext hP (Reduces.instantiate_term env.closedBodies σ 0 hredr)
            have hcvl : Conv θ (inst σ el1') (inst σ elw') :=
              Reduces.conv (Reduces.instantiate_term hcb σ 0 (Dedukti.Reduces.mono hext hredl))
            have hcvr : Conv θ (inst σ er1') (inst σ erw') :=
              Reduces.conv (Reduces.instantiate_term hcb σ 0 (Dedukti.Reduces.mono hext hredr))
            have hlr' : ∃ el' er' Tl Tr,
                toLFTerm? 0 [] (hoSW τ 0 (.loc 5)) = some el' ∧
                toLFTerm? 0 [] (hoSW τ 0 (.loc 6)) = some er' ∧
                Conv θ (inst σ el') (inst σ er') ∧
                HasType p θ Γ (inst σ el') Tl ∧ HasType p θ Γ (inst σ er') Tr ∧
                (Conv θ Tl Tr ∨ ∃ s1 s2, Tl = .srt s1 ∧ Tr = .srt s2) :=
              ⟨elw', erw', Tl, Tr, hlwlf, hrwlf,
                .trans _ _ _ (.symm _ _ (.trans _ _ _ hcl1 hcvl))
                  (.trans _ _ _ hcv0 (.trans _ _ _ hcr1 hcvr)),
                hsrP.reduces hwf ((htl1 Tl).mp hTl) hredlI,
                hsrP.reduces hwf ((htr1 Tr).mp hTr) hredrI, hTy⟩
            exact hsem hll hnu hpeq hp hfun hkind hsortTop hext hP hcr halg hcb hct hform hnk hsrP
              hwf hstdPV hlr' (fun q hq => hseS q (List.mem_cons_of_mem _ hq)) hsbS hsrS hob
        · trivial
      -- 4. so/refl
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have ise := (hprems _ List.mem_cons_self).2
        dsimp only [List.map, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw _ _ chkNU hes hsub hraw _ _ _ hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ := ise les bsub lraw chkNU hes hsub hraw hse hsb hsr
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV _ =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV⟩
        · trivial
      -- 5. so/pv-l
      · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have ise := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨hkc, rfl⟩ := hel.inv_pvar
          obtain ⟨bO, rO, lg, hbo, hro, hlgv, hsf, hrf, hsnu, hsem⟩ :=
            ise les ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: bsub)
              ((.app "PVar" [hoSW τ 0 (.loc 0)], hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes (by simp [toTBinds?, hsub]) (by simp [toTEqns?, hraw])
              hse (subSynOk_cons hsb hkc her (fun c => (hnulr c).2))
              (eqnsSynOk_cons hsr (.pvar hkc) her hnulr)
          let cs : Bool := mayBeKindSorted (hoSW τ 0 (.loc 1)) ||
            decide (env.profile = some (.app "coc" []))
          refine ⟨bO, rO, ⟨lg.cancelledStatic, lg.cancelledInj, lg.usedPiInj, cs || lg.crossSort⟩,
            hbo, hro, hlgv, hsf, hrf, hsnu, ?_⟩
          intro p θ P Γ σ hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP
            hwf hstdPV hlr hseS hsbS hsrS hob
          obtain ⟨el', er', Tl, Tr, hllf, hrlf, hcv, hTl, hTr, hTy⟩ := hlr
          obtain ⟨_, rfl⟩ := (elab_of_toLFTerm? hllf).inv_pvar
          have hTyConv : Conv θ Tl Tr := by
            rcases hTy with hc' | ⟨s1, s2, rfl, rfl⟩
            · exact hc'
            · cases hcs : cs with
              | true =>
                  have := hob.2.2 (by simp [hcs]) Γ _ _ s1 s2 hwf hTl hTr hcv
                  subst this; exact .refl _
              | false =>
                  simp only [cs, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcs
                  have hpStd : p = LFProfile.standardLF := by
                    rw [hpeq]; unfold DeduktiEnv.toProfile toProfile
                    split
                    · rename_i hc'; exact (hcs.2 hc').elim
                    · rfl
                  have hs1 : s1 = .type := hstdPV hpStd _ s1 (by simpa [inst_var] using hTl)
                  have hs2 : s2 = .type := by
                    rcases eq_sort_of_not_mayBeKind hpStd hcb hct hform hwf hrlf hcs.1 hTr with h | ⟨j, hj⟩
                    · exact h
                    · rw [hj] at hrlf
                      obtain ⟨_, rfl⟩ := (elab_of_toLFTerm? hrlf).inv_pvar
                      exact hstdPV hpStd _ s2 (by simpa [inst_var] using hTr)
                  rw [hs1, hs2]; exact .refl _
          have hsbS' := subSemOk_cons hsbS hrlf (by simpa [inst_var] using hcv)
            (by simpa [inst_var] using hTl) hTr hTyConv
          have hsrS' := eqnsSemOk_cons hsrS ⟨_, er', Tl, Tr, hllf, hrlf, hcv, hTl, hTr, Or.inl hTyConv⟩
          exact hsem hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
            hseS hsbS' hsrS' ⟨hob.1, hob.2.1, fun h => hob.2.2 (by simp [h])⟩
        · trivial
      -- 6. so/pv-r
      · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨hkc, rfl⟩ := her.inv_pvar
          obtain ⟨bO, rO, lg, hbo, hro, hlgv, hsf, hrf, hsnu, hsem⟩ :=
            ise les ((hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 0)) :: bsub)
              ((hoSW τ 0 (.loc 0), .app "PVar" [hoSW τ 0 (.loc 1)]) :: lraw) chkNU
              hes (by simp [toTBinds?, hsub]) (by simp [toTEqns?, hraw])
              hse (subSynOk_cons hsb hkc hel (fun c => (hnulr c).1))
              (eqnsSynOk_cons hsr hel (.pvar hkc) hnulr)
          let cs : Bool := mayBeKindSorted (hoSW τ 0 (.loc 0)) ||
            decide (env.profile = some (.app "coc" []))
          refine ⟨bO, rO, ⟨lg.cancelledStatic, lg.cancelledInj, lg.usedPiInj, cs || lg.crossSort⟩,
            hbo, hro, hlgv, hsf, hrf, hsnu, ?_⟩
          intro p θ P Γ σ hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP
            hwf hstdPV hlr hseS hsbS hsrS hob
          obtain ⟨el', er', Tl, Tr, hllf, hrlf, hcv, hTl, hTr, hTy⟩ := hlr
          obtain ⟨_, rfl⟩ := (elab_of_toLFTerm? hrlf).inv_pvar
          have hTyConv : Conv θ Tl Tr := by
            rcases hTy with hc' | ⟨s1, s2, rfl, rfl⟩
            · exact hc'
            · cases hcs : cs with
              | true =>
                  have := hob.2.2 (by simp [hcs]) Γ _ _ s1 s2 hwf hTl hTr hcv
                  subst this; exact .refl _
              | false =>
                  simp only [cs, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcs
                  have hpStd : p = LFProfile.standardLF := by
                    rw [hpeq]; unfold DeduktiEnv.toProfile toProfile
                    split
                    · rename_i hc'; exact (hcs.2 hc').elim
                    · rfl
                  have hs2 : s2 = .type := hstdPV hpStd _ s2 (by simpa [inst_var] using hTr)
                  have hs1 : s1 = .type := by
                    rcases eq_sort_of_not_mayBeKind hpStd hcb hct hform hwf hllf hcs.1 hTl with h | ⟨j, hj⟩
                    · exact h
                    · rw [hj] at hllf
                      obtain ⟨_, rfl⟩ := (elab_of_toLFTerm? hllf).inv_pvar
                      exact hstdPV hpStd _ s1 (by simpa [inst_var] using hTl)
                  rw [hs1, hs2]; exact .refl _
          have hsbS' := subSemOk_cons hsbS hllf (by simpa [inst_var] using Relation.EqvGen.symm _ _ hcv)
            (by simpa [inst_var] using hTr) hTl (.symm _ _ hTyConv)
          have hsrS' := eqnsSemOk_cons hsrS ⟨el', _, Tl, Tr, hllf, hrlf, hcv, hTl, hTr, Or.inl hTyConv⟩
          exact hsem hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
            hseS hsbS' hsrS' ⟨hob.1, hob.2.1, fun h => hob.2.2 (by simp [h])⟩
        · trivial
      -- 7. so/inj-eq
      · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_atom hpi3
        obtain ⟨ps5, rfl, hpi5⟩ := inv_prem_atom hpi4
        obtain ⟨ps6, rfl, hpi6⟩ := inv_prem_atom hpi5
        obtain ⟨ps7, rfl, hpi7⟩ := inv_prem_atom hpi6
        obtain ⟨ps8, rfl, hpi8⟩ := inv_prem_atom hpi7
        obtain ⟨ps9, rfl, _⟩ := inv_prem_atom hpi8
        have hsp1 := struct_sound hS hc (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        have hsp2 := struct_sound hS hc (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
        have hinj := head_inj_sound hS hcan hc (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1
        have hsl := struct_sound hS hc (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).1
        have hzip := struct_sound hS hc (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))).1
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
          StructCore, SolveCore] at hsp1 hsp2 hinj hsl hzip ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨h1, l1, hsp1e, _, hleq⟩ := hsp1 [] rfl
          obtain ⟨h2, l2, hsp2e, _, hreq⟩ := hsp2 [] rfl
          have h1a := (TCalcSpec.Term.app.inj hsp1e).2
          have h2a := (TCalcSpec.Term.app.inj hsp2e).2
          have hh1 : h1 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h1a).1.symm
          have hl1 : hoSW τ 0 (.loc 4) = mkTList l1 := (List.cons.inj (List.cons.inj h1a).2).1
          have hh2 : h2 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h2a).1.symm
          have hl2 : hoSW τ 0 (.loc 5) = mkTList l2 := (List.cons.inj (List.cons.inj h2a).2).1
          subst hh1; subst hh2; dsimp only [mkTAppSpine] at hleq hreq
          obtain ⟨les2, hles2, hlen, hmemZip⟩ := hzip l1 l2 les (hl1 ▸ toTList?_mkTList l1)
            (hl2 ▸ toTList?_mkTList l2) hes
          obtain ⟨_, e1, _, he1, _⟩ := elab_mkTAppSpine_iff.mp (hleq ▸ hel)
          obtain ⟨_, e2, _, he2, _⟩ := elab_mkTAppSpine_iff.mp (hreq ▸ her)
          have hse2 : EqnsSynOk les2 chkNU := by
            intro q hq
            rcases (hmemZip q).mp hq with hq' | hq'
            · exact hse q hq'
            · have hmem1 : q.1 ∈ l1 := (List.of_mem_zip hq').1
              have hmem2 : q.2 ∈ l2 := (List.of_mem_zip hq').2
              obtain ⟨j1, hj1, hje1⟩ := List.mem_iff_getElem.mp hmem1
              obtain ⟨j2, hj2, hje2⟩ := List.mem_iff_getElem.mp hmem2
              have hx1 : Elab 0 [] q.1 (e1[j1]'(he1.length_eq ▸ hj1)) :=
                hje1 ▸ (List.forall₂_iff_get.mp he1).2 j1 hj1 (he1.length_eq ▸ hj1)
              have hx2 : Elab 0 [] q.2 (e2[j2]'(he2.length_eq ▸ hj2)) :=
                hje2 ▸ (List.forall₂_iff_get.mp he2).2 j2 hj2 (he2.length_eq ▸ hj2)
              exact ⟨_, _, hx1, hx2, fun c =>
                ⟨(noULam_mkTAppSpine.mp (hleq ▸ (hnulr c).1)).2 _ hmem1,
                 (noULam_mkTAppSpine.mp (hreq ▸ (hnulr c).2)).2 _ hmem2⟩⟩
          obtain ⟨bO, rO, lg, hbo, hro, hlgv, hsf, hrf, hsnu, hsem⟩ :=
            ise les2 bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hles2 hsub (by simp [toTEqns?, hraw]) hse2 hsb (eqnsSynOk_cons hsr hel her hnulr)
          obtain ⟨sym, hsym, hsymeq, hskind⟩ := hinj
          rcases hskind with ⟨_, hkStat | hkInj⟩ | ⟨hbad, _⟩
          · -- static head: record in `cancelledStatic`, discharged by `static_cancellableN`!
            have hcn_eq : encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)) = sym.constName := by
              have hca := (TCalcSpec.Term.app.inj hsymeq).2
              simp [SymEntry.constName, (List.cons.inj hca).1, (List.cons.inj (List.cons.inj hca).2).1]
            let lg' : SolveLedger :=
              ⟨(sym.constName, l1.length) :: lg.cancelledStatic, lg.cancelledInj, lg.usedPiInj, lg.crossSort⟩
            refine ⟨bO, rO, lg', hbo, hro,
              ⟨fun cn hcn => by
                rcases List.mem_cons.mp hcn with rfl | h'
                · exact ⟨sym, hsym, rfl, hkStat⟩
                · exact hlgv.1 cn h',
               hlgv.2⟩, hsf, hrf, hsnu, ?_⟩
            intro p θ P Γ σ hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP
              hwf hstdPV hlr hseS hsbS hsrS hob
            obtain ⟨el', er', Tl, Tr, hllf, hrlf, hcv, hTl, hTr, hTy⟩ := hlr
            obtain ⟨eh1, ea1, heh1, hea1, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp (hleq ▸ hllf)
            obtain ⟨eh2, ea2, heh2, hea2, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp (hreq ▸ hrlf)
            obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh1).inv_const
            obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh2).inv_const
            have hcanc := static_cancellableN hcr halg.headed (hob.1 _ List.mem_cons_self) l1.length
            simp only [inst, instantiate_mkAppSpine, instantiate, hcn_eq] at hcv hTl hTr
            have hargsCv := hcanc (ea1.map (instantiate σ 0)) (ea2.map (instantiate σ 0))
              (by rw [List.length_map, ← hea1.length_eq])
              (by rw [List.length_map, ← hea2.length_eq, hlen]) hcv
            have hargsTy := (hasType_mkAppSpine_con_arg_types hfun hcr halg.headed hcb hTl hTr hargsCv).1
            have hse2S : EqnsSemOk p θ Γ σ les2 := by
              intro q hq
              rcases (hmemZip q).mp hq with hq' | hq'
              · exact hseS q hq'
              · rw [List.mem_iff_getElem] at hq'
                obtain ⟨i, hi, hqi⟩ := hq'
                rw [List.length_zip] at hi
                have hi1 : i < l1.length := by omega
                have hi2 : i < l2.length := by omega
                have hq1 : q.1 = l1[i] := by rw [← hqi]; simp
                have hq2 : q.2 = l2[i] := by rw [← hqi]; simp
                have h1e := (List.forall₂_iff_get.mp hea1).2 i hi1 (hea1.length_eq ▸ hi1)
                have h2e := (List.forall₂_iff_get.mp hea2).2 i hi2 (hea2.length_eq ▸ hi2)
                have hcvi := (List.forall₂_iff_get.mp hargsCv).2 i (by simpa [← hea1.length_eq]) (by simpa [← hea2.length_eq])
                have htyi := (List.forall₂_iff_get.mp hargsTy).2 i (by simpa [← hea1.length_eq]) (by simpa [← hea2.length_eq])
                obtain ⟨Ux, Uy, hUx, hUy, hUcv⟩ := htyi
                exact ⟨ea1[i]'(hea1.length_eq ▸ hi1), ea2[i]'(hea2.length_eq ▸ hi2), Ux, Uy,
                  hq1 ▸ h1e, hq2 ▸ h2e, by simpa [inst] using hcvi,
                  by simpa [inst] using hUx, by simpa [inst] using hUy, Or.inl hUcv⟩
            exact hsem hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
              hse2S hsbS (eqnsSemOk_cons hsrS ⟨_, _, Tl, Tr, hllf, hrlf,
                by simpa [inst, instantiate_mkAppSpine, hcn_eq] using hcv,
                by simpa [inst, instantiate_mkAppSpine, hcn_eq] using hTl,
                by simpa [inst, instantiate_mkAppSpine, hcn_eq] using hTr, hTy⟩)
              ⟨fun cn h => hob.1 cn (List.mem_cons_of_mem _ h), hob.2.1, hob.2.2⟩
          · -- `k-inj` head: record explicitly in `cancelledInj`!
            have hcn_eq : encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)) = sym.constName := by
              have hca := (TCalcSpec.Term.app.inj hsymeq).2
              simp [SymEntry.constName, (List.cons.inj hca).1, (List.cons.inj (List.cons.inj hca).2).1]
            let lg' : SolveLedger :=
              ⟨lg.cancelledStatic, (sym.constName, l1.length) :: lg.cancelledInj, lg.usedPiInj, lg.crossSort⟩
            refine ⟨bO, rO, lg', hbo, hro,
              ⟨hlgv.1, fun cn hcn => by
                rcases List.mem_cons.mp hcn with rfl | h'
                · exact ⟨sym, hsym, rfl, hkInj⟩
                · exact hlgv.2 cn h'⟩, hsf, hrf, hsnu, ?_⟩
            intro p θ P Γ σ hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP
              hwf hstdPV hlr hseS hsbS hsrS hob
            obtain ⟨el', er', Tl, Tr, hllf, hrlf, hcv, hTl, hTr, hTy⟩ := hlr
            obtain ⟨eh1, ea1, heh1, hea1, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp (hleq ▸ hllf)
            obtain ⟨eh2, ea2, heh2, hea2, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp (hreq ▸ hrlf)
            obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh1).inv_const
            obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh2).inv_const
            have hcanc := hob.2.1 _ List.mem_cons_self
            simp only [inst, instantiate_mkAppSpine, instantiate, hcn_eq] at hcv hTl hTr
            have hargsCv := hcanc (ea1.map (instantiate σ 0)) (ea2.map (instantiate σ 0))
              (by rw [List.length_map, ← hea1.length_eq])
              (by rw [List.length_map, ← hea2.length_eq, hlen]) hcv
            have hargsTy := (hasType_mkAppSpine_con_arg_types hfun hcr halg.headed hcb hTl hTr hargsCv).1
            have hse2S : EqnsSemOk p θ Γ σ les2 := by
              intro q hq
              rcases (hmemZip q).mp hq with hq' | hq'
              · exact hseS q hq'
              · rw [List.mem_iff_getElem] at hq'
                obtain ⟨i, hi, hqi⟩ := hq'
                rw [List.length_zip] at hi
                have hi1 : i < l1.length := by omega
                have hi2 : i < l2.length := by omega
                have hq1 : q.1 = l1[i] := by rw [← hqi]; simp
                have hq2 : q.2 = l2[i] := by rw [← hqi]; simp
                have h1e := (List.forall₂_iff_get.mp hea1).2 i hi1 (hea1.length_eq ▸ hi1)
                have h2e := (List.forall₂_iff_get.mp hea2).2 i hi2 (hea2.length_eq ▸ hi2)
                have hcvi := (List.forall₂_iff_get.mp hargsCv).2 i (by simpa [← hea1.length_eq]) (by simpa [← hea2.length_eq])
                have htyi := (List.forall₂_iff_get.mp hargsTy).2 i (by simpa [← hea1.length_eq]) (by simpa [← hea2.length_eq])
                obtain ⟨Ux, Uy, hUx, hUy, hUcv⟩ := htyi
                exact ⟨ea1[i]'(hea1.length_eq ▸ hi1), ea2[i]'(hea2.length_eq ▸ hi2), Ux, Uy,
                  hq1 ▸ h1e, hq2 ▸ h2e, by simpa [inst] using hcvi,
                  by simpa [inst] using hUx, by simpa [inst] using hUy, Or.inl hUcv⟩
            exact hsem hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
              hse2S hsbS (eqnsSemOk_cons hsrS ⟨_, _, Tl, Tr, hllf, hrlf,
                by simpa [inst, instantiate_mkAppSpine, hcn_eq] using hcv,
                by simpa [inst, instantiate_mkAppSpine, hcn_eq] using hTl,
                by simpa [inst, instantiate_mkAppSpine, hcn_eq] using hTr, hTy⟩)
              ⟨hob.1, fun cn h => hob.2.1 cn (List.mem_cons_of_mem _ h), hob.2.2⟩
          · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
        · trivial
      -- 8. so/inj-neq
      · trivial
      -- 9. so/flex-eq
      · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
        obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨_, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨_, rfl, hpi4⟩ := inv_prem_atom hpi3
        obtain ⟨_, rfl, hpi5⟩ := inv_prem_atom hpi4
        obtain ⟨_, rfl, hpi6⟩ := inv_prem_atom hpi5
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi6
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ :=
            ise les bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes hsub (by simp [toTEqns?, hraw]) hse hsb (eqnsSynOk_cons hsr hel her hnulr)
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV hlr hseS hsbS hsrS hob =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
                hseS hsbS (eqnsSemOk_cons hsrS hlr) hob⟩
        · trivial
      -- 10. so/flex-l
      · obtain ⟨_, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨_, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨_, rfl, hpi4⟩ := inv_prem_atom hpi3
        obtain ⟨_, hpi5⟩ := inv_prem_neq hpi4
        obtain ⟨_, rfl, hpi6⟩ := inv_prem_atom hpi5
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi6
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ :=
            ise les bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes hsub (by simp [toTEqns?, hraw]) hse hsb (eqnsSynOk_cons hsr hel her hnulr)
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV hlr hseS hsbS hsrS hob =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
                hseS hsbS (eqnsSemOk_cons hsrS hlr) hob⟩
        · trivial
      -- 11. so/flex-r
      · obtain ⟨_, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨_, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨_, rfl, hpi4⟩ := inv_prem_atom hpi3
        obtain ⟨_, hpi5⟩ := inv_prem_neq hpi4
        obtain ⟨_, rfl, hpi6⟩ := inv_prem_atom hpi5
        obtain ⟨_, rfl, hpi7⟩ := inv_prem_atom hpi6
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi7
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ :=
            ise les bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes hsub (by simp [toTEqns?, hraw]) hse hsb (eqnsSynOk_cons hsr hel her hnulr)
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV hlr hseS hsbS hsrS hob =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
                hseS hsbS (eqnsSemOk_cons hsrS hlr) hob⟩
        · trivial
      -- 12. so/pi
      · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi1
        have ise := (hprems _ List.mem_cons_self).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨b1, eA1, _, hb1, hA1, _, _⟩ := hel.inv_pi
          obtain ⟨b2, eA2, _, hb2, hA2, _, _⟩ := her.inv_pi
          have hnuA : chkNU = true → noULam (hoSW τ 0 (.loc 0)) = true ∧ noULam (hoSW τ 0 (.loc 2)) = true :=
            fun c => by
              have p1 := (hnulr c).1; have p2 := (hnulr c).2
              rw [hb1] at p1; rw [hb2] at p2
              simp only [noULam, Bool.and_eq_true] at p1 p2; exact ⟨p1.1, p2.1⟩
          obtain ⟨bO, rO, lg, hbo, hro, hlgv, hsf, hrf, hsnu, hsem⟩ :=
            ise ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 2)) :: les) bsub
              ((.app "Pi" [hoSW τ 0 (.loc 0), hoSW τ 0 (.lam (.app "@apply" [.loc 1, .bvar 0]))],
                .app "Pi" [hoSW τ 0 (.loc 2), hoSW τ 0 (.lam (.app "@apply" [.loc 3, .bvar 0]))]) :: lraw)
              chkNU (by simp [toTEqns?, hes]) hsub (by simp [toTEqns?, hraw])
              (eqnsSynOk_cons hse hA1 hA2 hnuA) hsb (eqnsSynOk_cons hsr hel her hnulr)
          refine ⟨bO, rO, ⟨lg.cancelledStatic, lg.cancelledInj, true, lg.crossSort⟩,
            hbo, hro, hlgv, hsf, hrf, hsnu, ?_⟩
          intro p θ P Γ σ hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP
            hwf hstdPV hlr hseS hsbS hsrS hob
          obtain ⟨el', er', Tl, Tr, hllf, hrlf, hcv, hTl, hTr, hTy⟩ := hlr
          obtain ⟨b1', eA1', eB1', hb1', hA1', _, rfl⟩ := (elab_of_toLFTerm? hllf).inv_pi
          obtain ⟨b2', eA2', eB2', hb2', hA2', _, rfl⟩ := (elab_of_toLFTerm? hrlf).inv_pi
          have hn1 := toLFTerm?_noULam hllf; rw [hb1'] at hn1; simp only [noULam, Bool.and_eq_true] at hn1
          have hn2 := toLFTerm?_noULam hrlf; rw [hb2'] at hn2; simp only [noULam, Bool.and_eq_true] at hn2
          obtain ⟨s1, _, _, htA1, _, _, _⟩ := hTl.pi_inv
          obtain ⟨s2, _, _, htA2, _, _, _⟩ := hTr.pi_inv
          have hdomCv := (Conv.pi_injective hcr halg.headed hcv).1
          exact hsem hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
            (eqnsSemOk_cons hseS ⟨eA1', eA2', .srt s1, .srt s2,
              toLFTerm?_of_elab_noULam hA1' hn1.1, toLFTerm?_of_elab_noULam hA2' hn2.1,
              hdomCv, htA1, htA2, Or.inr ⟨s1, s2, rfl, rfl⟩⟩)
            hsbS (eqnsSemOk_cons hsrS ⟨_, _, Tl, Tr, hllf, hrlf, hcv, hTl, hTr, hTy⟩)
            ⟨hob.1, hob.2.1, hob.2.2⟩
        · trivial
      -- 13. so/flx-ot-l
      · obtain ⟨_, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨_, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨_, rfl, hpi4⟩ := inv_prem_atom hpi3
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi4
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ :=
            ise les bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes hsub (by simp [toTEqns?, hraw]) hse hsb (eqnsSynOk_cons hsr hel her hnulr)
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV hlr hseS hsbS hsrS hob =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
                hseS hsbS (eqnsSemOk_cons hsrS hlr) hob⟩
        · trivial
      -- 14. so/flx-ot-r
      · obtain ⟨_, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨_, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨_, rfl, hpi4⟩ := inv_prem_atom hpi3
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi4
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ :=
            ise les bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes hsub (by simp [toTEqns?, hraw]) hse hsb (eqnsSynOk_cons hsr hel her hnulr)
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV hlr hseS hsbS hsrS hob =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
                hseS hsbS (eqnsSemOk_cons hsrS hlr) hob⟩
        · trivial
      -- 15. so/pvapp-l
      · obtain ⟨_, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi2
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ :=
            ise les bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes hsub (by simp [toTEqns?, hraw]) hse hsb (eqnsSynOk_cons hsr hel her hnulr)
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV hlr hseS hsbS hsrS hob =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
                hseS hsbS (eqnsSemOk_cons hsrS hlr) hob⟩
        · trivial
      -- 16. so/pvapp-r
      · obtain ⟨_, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨_, rfl, hpi3⟩ := inv_prem_atom hpi2
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi3
        have ise := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
        simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, SolveCore] at ise
        dsimp only [whenSolOk]; split
        · rename_i subO rawO hres; rw [hres] at ise; dsimp only [whenSolOk] at ise
          intro les bsub lraw el er chkNU hes hsub hraw hel her hnulr hse hsb hsr
          obtain ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6, h7⟩ :=
            ise les bsub ((hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1)) :: lraw) chkNU
              hes hsub (by simp [toTEqns?, hraw]) hse hsb (eqnsSynOk_cons hsr hel her hnulr)
          exact ⟨bO, rO, lg, h1, h2, h3, h4, h5, h6,
            fun hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV hlr hseS hsbS hsrS hob =>
              h7 hll hnu hpeq hp hfun hkind hst hext hP hcr halg hcb hct hform hnk hsrP hwf hstdPV
                hseS hsbS (eqnsSemOk_cons hsrS hlr) hob⟩
        · trivial
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3.take 11 ++ dkRulesPart3.drop 27 ++ dkRulesPart4 ++
          dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · rcases List.mem_append.mp ((List.take_append_drop 11 dkRulesPart3).symm ▸ h3) with h3a | h3b
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3a)))))
          · rcases List.mem_append.mp ((List.take_append_drop 16 (dkRulesPart3.drop 11)).symm ▸ h3b) with h3m | h3c
            · exact (hmem h3m).elim
            · rw [List.drop_drop] at h3c; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3c))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp solve_only_part3_11_16 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [SolveCore]; split
          · rename_i heq; exact (hall.1.1 (TCalcSpec.Term.app.inj heq).1).elim
          · rename_i heq; exact (hall.1.2 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall


/-! ## Section 5: `pvars-bound`, `in-rule-scope`, `check-rule`, and `check-rule-group` (`9` rules) -/

/-- Unconditional `Elab` strengthening of `pvars-bound`: builds an elaboration whose `ULam`
    domains are filled with `.srt .type` (closed, `noKind = true`, `usesOnly allowed = true`),
    and matches `toLFTerm?` verbatim whenever `noULam t = true`. -/
def PvbElabCore (Γ : List (String × TTerm)) : TTerm → Prop
  | .app "pvars-bound" [t] =>
      ∀ gs e (allowed : List Nat), Elab 0 gs t e →
        (∀ k T, ("G", .app "var-ty" [.app "PVar" [k], T]) ∈ Γ →
          closedAtom k = true → encTermNat k ∈ allowed) →
        ∃ e', Elab 0 gs t e' ∧ usesOnly allowed gs.length e' = true ∧
          (ttNoKind t = true → noKind e' = true) ∧
          (noULam t = true → e' = e)
  | _ => True

private theorem pvb_only_part5_17_8 :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
      dkRulesPart5.take 17 ++ dkRulesPart5.drop 25 ++
      dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "pvars-bound" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

theorem pvars_bound_elab_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ t} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "pvars-bound" [t])) :
    PvbElabCore Γ (.app "pvars-bound" [t]) := by
  refine dk_strong_ind PvbElabCore
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart5.drop 17).take 8
    · obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
      simp only [dkRulesPart5, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hsol hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [PvbElabCore]
      -- pvb/srt
      · intro gs e _ he _
        obtain ⟨rs, hrs, rfl⟩ := toSrt?_of_elab_srt he
        refine ⟨.srt rs, he, rfl, fun hk => ?_, fun _ => rfl⟩
        cases rs
        · rfl
        · unfold toSrt? at hrs
          split at hrs
          · cases hrs
          · rename_i heq; rw [heq] at hk; cases hk
          · cases hrs
      -- pvb/const
      · intro gs e _ he _
        obtain ⟨_, _, rfl⟩ := he.inv_const
        exact ⟨_, he, rfl, fun _ => rfl, fun _ => rfl⟩
      -- pvb/fv
      · intro gs e _ he _
        have hfv : ∀ t, Elab 0 gs t e → t = .app "fv" [hoSW τ 0 (.loc 0)] →
            ∃ i, i < gs.length ∧ e = .var (0 + i) := by
          intro t ht heq
          cases ht with
          | fv hi => exact ⟨_, idxOf?_lt hi, rfl⟩
          | bvar _ => cases heq
          | srtType | srtKind | const _ _ | pvar _ | app _ _ | pi _ _ | lam _ _ | ulam _ =>
              exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)
        obtain ⟨i, hlt, rfl⟩ := hfv _ he rfl
        exact ⟨.var (0 + i), he, by simp [usesOnly, hlt], fun _ => rfl, fun _ => rfl⟩
      -- pvb/pvar
      · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
        have hvt := struct_sound hS hc (hprems _ List.mem_cons_self).1
        simp only [List.map, StructCore] at hvt
        intro gs e allowed he hcov
        obtain ⟨hkc, rfl⟩ := he.inv_pvar
        have hmemA := hcov _ _ hvt hkc
        refine ⟨.var (0 + gs.length + encTermNat _), he, ?_, fun _ => rfl, fun _ => rfl⟩
        simp only [usesOnly, Nat.zero_add, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr (by simpa [Nat.add_sub_cancel_left] using hmemA)
      -- pvb/app
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have ihf := (hprems _ List.mem_cons_self).2
        have ihu := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        simp only [List.map, PvbElabCore] at ihf ihu
        intro gs e allowed he hcov
        obtain ⟨ef, eu, hf, hu, rfl⟩ := he.inv_app
        obtain ⟨ef', hf', huf, hkf, hnf⟩ := ihf gs ef allowed hf hcov
        obtain ⟨eu', hu', huu, hku, hnu⟩ := ihu gs eu allowed hu hcov
        exact ⟨.app ef' eu', .app hf' hu', by simp [usesOnly, huf, huu],
          fun hk => by simp only [ttNoKind, Bool.and_eq_true] at hk; simp [noKind, hkf hk.1, hku hk.2],
          fun hn => by simp only [noULam, Bool.and_eq_true] at hn; rw [hnf hn.1, hnu hn.2]⟩
      -- pvb/pi
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        have iha := (hprems _ List.mem_cons_self).2
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1
          (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
        simp only [List.map, PvbElabCore] at iha
        intro gs e allowed he hcov
        obtain ⟨bb, ea, eb, hbeq, ha, hb, rfl⟩ := he.inv_pi
        obtain ⟨ea', ha', hua, hka, hna⟩ := iha gs ea allowed ha hcov
        have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        have ihb := (hL k hbk hkL).2
        simp only [List.map, hoSW_beta1_updLoc (x := 1) hτb (by decide), PvbElabCore] at ihb
        obtain ⟨eb', hb'o, hub, hkb, hnb⟩ := ihb (k :: gs) eb allowed
          ((elab_open_zero_iff hkgs hkbb).mpr hb) hcov
        have hb' : Elab 1 gs bb eb' := (elab_open_zero_iff hkgs hkbb).mp hb'o
        rw [hbeq]
        exact ⟨.pi ea' eb', .pi ha' hb',
          by simp only [usesOnly, Bool.and_eq_true]; exact ⟨hua, by simpa [List.length_cons] using hub⟩,
          fun hk => by
            simp only [ttNoKind, Bool.and_eq_true] at hk
            simp [noKind, hka hk.1, hkb (ttNoKind_open0_fwd hb hk.2)],
          fun hn => by
            simp only [noULam, Bool.and_eq_true] at hn
            rw [hna hn.1, hnb (noULam_open0_fwd hb hn.2)]⟩
      -- pvb/lam
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        have iha := (hprems _ List.mem_cons_self).2
        obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1
          (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
        simp only [List.map, PvbElabCore] at iha
        intro gs e allowed he hcov
        obtain ⟨bb, ea, eb, hbeq, ha, hb, rfl⟩ := he.inv_lam
        obtain ⟨ea', ha', hua, hka, hna⟩ := iha gs ea allowed ha hcov
        have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        have ihb := (hL k hbk hkL).2
        simp only [List.map, hoSW_beta1_updLoc (x := 1) hτb (by decide), PvbElabCore] at ihb
        obtain ⟨eb', hb'o, hub, hkb, hnb⟩ := ihb (k :: gs) eb allowed
          ((elab_open_zero_iff hkgs hkbb).mpr hb) hcov
        have hb' : Elab 1 gs bb eb' := (elab_open_zero_iff hkgs hkbb).mp hb'o
        rw [hbeq]
        exact ⟨.lam ea' eb', .lam ha' hb',
          by simp only [usesOnly, Bool.and_eq_true]; exact ⟨hua, by simpa [List.length_cons] using hub⟩,
          fun hk => by
            simp only [ttNoKind, Bool.and_eq_true] at hk
            simp [noKind, hka hk.1, hkb (ttNoKind_open0_fwd hb hk.2)],
          fun hn => by
            simp only [noULam, Bool.and_eq_true] at hn
            rw [hna hn.1, hnb (noULam_open0_fwd hb hn.2)]⟩
      -- pvb/ulam (fills domain with closed `noKind` `.srt .type`!)
      · obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hprems
        intro gs e allowed he hcov
        obtain ⟨bb, _, eb, hbeq, hb, rfl⟩ := he.inv_ulam
        have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
        let k := freshAbove bound (gs ++ L)
        have hbk : bound ≤ k := le_freshAbove _ _
        have hkgs : k ∉ gs := fun hm => not_mem_freshAbove _ _ (List.mem_append_left _ hm)
        have hkL : k ∉ L := fun hm => not_mem_freshAbove _ _ (List.mem_append_right _ hm)
        have hkbb : k ∉ namesOf bb := solWf_namesOf_lam hsol (by decide) hτb hbk
        have ihb := (hL k hbk hkL).2
        simp only [List.map, hoSW_beta1_updLoc (x := 0) hτb (by decide), PvbElabCore] at ihb
        obtain ⟨eb', hb'o, hub, hkb, _⟩ := ihb (k :: gs) eb allowed
          ((elab_open_zero_iff hkgs hkbb).mpr hb) hcov
        have hb' : Elab 1 gs bb eb' := (elab_open_zero_iff hkgs hkbb).mp hb'o
        rw [hbeq]
        exact ⟨.lam (.srt .type) eb', .ulam hb',
          by simp only [usesOnly, Bool.and_eq_true]; exact ⟨trivial, by simpa [List.length_cons] using hub⟩,
          fun hk => by
            simp only [ttNoKind] at hk
            exact hkb (ttNoKind_open0_fwd hb hk),
          fun hn => by simp [noULam] at hn⟩
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
          dkRulesPart5.take 17 ++ dkRulesPart5.drop 25 ++ dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
        · rcases List.mem_append.mp ((List.take_append_drop 17 dkRulesPart5).symm ▸ h5) with ha | hb
          · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
          · rcases List.mem_append.mp ((List.take_append_drop 8 (dkRulesPart5.drop 17)).symm ▸ hb) with hm | hc'
            · exact (hmem hm).elim
            · rw [List.drop_drop] at hc'; exact Or.inl (Or.inl (Or.inr hc'))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp pvb_only_part5_17_8 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [PvbElabCore]; split
          · rename_i heq; exact (hall.1 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

/-- Unpacking of `in-rule-scope` (`3` rules: `irs/g`, `irs/e`, `irs/go`). -/
def IrsCore (store : TTerm → Prop) (Γ : List (String × TTerm)) : TTerm → Prop
  | .app "in-rule-scope" [g, es, _sub, _pc, rhs, rhs2, rlhs2] =>
      ∀ bg le, toTBinds? g = some bg → toTEqns? es = some le →
        ∃ Γ',
          CtxOnlyFamHeads Γ' ∧
          (∀ x T, ("G", .app "var-ty" [x, T]) ∈ Γ' ↔
            (x, T) ∈ bg ∨ ("G", .app "var-ty" [x, T]) ∈ Γ) ∧
          (∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γ' ↔
            (l, r) ∈ le ∨ (r, l) ∈ le ∨
            ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γ) ∧
          (le = [] → ∀ f, (f, .app "has-e" [.app "unit" []]) ∈ Γ' →
            (f, .app "has-e" [.app "unit" []]) ∈ Γ) ∧
          SDerivable (DeduktiTheory store) Γ' (.app "pvars-bound" [rhs]) ∧
          SDerivable (DeduktiTheory store) Γ' (.app "check-ty" [rhs2, rlhs2])
  | _ => True

private theorem irs_only_part3_30_3 :
    (dkRulesPart2 ++ dkRulesPart3.take 30 ++ dkRulesPart3.drop 33 ++ dkRulesPart4 ++
      dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "in-rule-scope" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

theorem in_rule_scope_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ g es sub pc rhs rhs2 rlhs2} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ
      (.app "in-rule-scope" [g, es, sub, pc, rhs, rhs2, rlhs2])) :
    IrsCore store Γ (.app "in-rule-scope" [g, es, sub, pc, rhs, rhs2, rlhs2]) := by
  refine dk_strong_ind (IrsCore store)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart3.drop 30).take 3
    · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
      simp only [dkRulesPart3, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [IrsCore]
      -- irs/g
      · obtain ⟨bi, ps1, hbi, _, rfl⟩ := inv_prem_with1 hpi
        obtain ⟨bi', rfl, _⟩ := inv_prem_atom hbi
        have ih0 := hprems (.withAssump "G" (.app (dkFamHead "G") ([Term.loc 0, Term.loc 1].map (hoSW τ 0)))
          (.req (.app "in-rule-scope" ([Term.loc 2, Term.loc 3, Term.loc 4, Term.loc 5, Term.loc 6, Term.loc 7, Term.loc 8].map (hoSW τ 0)))))
          (by simp)
        simp only [PremHoldsCtx, List.map, dkFamHead, IrsCore] at ih0
        have ih := ih0.2
        intro bg le hbg hle
        simp only [toTBinds?, Option.map_eq_some_iff] at hbg
        obtain ⟨brest, hbrest, rfl⟩ := hbg
        obtain ⟨Γf, hcf, hG, hE, hHE, hpvb, hchk⟩ := ih brest le hbrest hle
        refine ⟨Γf, hcf, fun x T => ?_, fun l r => ?_, fun hnil f hf => ?_, hpvb, hchk⟩
        · rw [hG, List.mem_cons, List.mem_cons]
          constructor
          · rintro (h | h | h)
            · exact Or.inl (Or.inr h)
            · injection h with _ h2; injection h2 with _ ha; injection ha with hx htl
              injection htl with hT _; exact Or.inl (Or.inl (Prod.ext hx hT))
            · exact Or.inr h
          · rintro ((h | h) | h)
            · cases h; exact Or.inr (Or.inl rfl)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · rw [hE, List.mem_cons]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact absurd (Prod.mk.inj h).1 (by decide)
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr h))
        · have h1 := hHE hnil f hf
          rcases List.mem_cons.mp h1 with h | h
          · injection h with _ h2; injection h2 with hn _; exact absurd hn (by decide)
          · exact h
      -- irs/e
      · obtain ⟨bi1, ps1, hbi1, _, rfl⟩ := inv_prem_with1 hpi
        obtain ⟨bi2, _, hbi2, _, rfl⟩ := inv_prem_with1 hbi1
        obtain ⟨bi3, _, hbi3, _, rfl⟩ := inv_prem_with1 hbi2
        obtain ⟨_, rfl, _⟩ := inv_prem_atom hbi3
        have ih0 := hprems
          (.withAssump "HasE" (.app (dkFamHead "HasE") ([.app "unit" []].map (hoSW τ 0)))
            (.withAssump "E" (.app (dkFamHead "E") ([.app "unit" [], .app "eqn" [.loc 0, .loc 1]].map (hoSW τ 0)))
              (.withAssump "E" (.app (dkFamHead "E") ([.app "unit" [], .app "eqn" [.loc 1, .loc 0]].map (hoSW τ 0)))
                (.req (.app "in-rule-scope" ([.app "cnil" [], .loc 2, .loc 3, .loc 4, .loc 5, .loc 6, .loc 7].map (hoSW τ 0)))))))
          (by simp)
        simp only [PremHoldsCtx, List.map, dkFamHead, hoSW_app_of_ne, ne_eq, String.reduceEq,
          not_false_eq_true, IrsCore] at ih0
        have ih := ih0.2
        intro bg le hbg hle
        simp only [toTBinds?] at hbg; cases hbg
        simp only [toTEqns?, Option.map_eq_some_iff] at hle
        obtain ⟨lrest, hlrest, rfl⟩ := hle
        obtain ⟨Γf, hcf, hG, hE, _, hpvb, hchk⟩ := ih [] lrest rfl hlrest
        refine ⟨Γf, hcf, fun x T => ?_, fun l r => ?_, ?_, hpvb, hchk⟩
        · rw [hG]; simp only [List.not_mem_nil, false_or, List.mem_cons]
          constructor
          · rintro (h | h | h | h)
            · exact absurd (Prod.mk.inj h).1 (by decide)
            · exact absurd (Prod.mk.inj h).1 (by decide)
            · exact absurd (Prod.mk.inj h).1 (by decide)
            · exact h
          · exact fun h => Or.inr (Or.inr (Or.inr h))
        · rw [hE, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons]
          constructor
          · rintro (h | h | h | h | h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl (Or.inr h))
            · injection h with _ h2; injection h2 with _ ha; injection ha with _ htl
              injection htl with heqn _; injection heqn with _ hea; injection hea with hl htl2
              injection htl2 with hr _; exact Or.inr (Or.inl (Or.inl (Prod.ext hr hl)))
            · injection h with _ h2; injection h2 with _ ha; injection ha with _ htl
              injection htl with heqn _; injection heqn with _ hea; injection hea with hl htl2
              injection htl2 with hr _; exact Or.inl (Or.inl (Prod.ext hl hr))
            · exact absurd (Prod.mk.inj h).1 (by decide)
            · exact Or.inr (Or.inr h)
          · rintro ((h | h) | (h | h) | h)
            · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl h
            · cases h; exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · intro hnil; cases hnil
      -- irs/go
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
        obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
        have hpvb := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        have hchk := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
        dsimp only [List.map] at hpvb hchk
        intro bg le hbg hle
        cases hbg; cases hle
        exact ⟨Γ', hc, fun _ _ => by simp, fun _ _ => by simp, fun _ _ h => h, hpvb, hchk⟩
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3.take 30 ++ dkRulesPart3.drop 33 ++ dkRulesPart4 ++
          dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · rcases List.mem_append.mp ((List.take_append_drop 30 dkRulesPart3).symm ▸ h3) with ha | hb
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha)))))
          · rcases List.mem_append.mp ((List.take_append_drop 3 (dkRulesPart3.drop 30)).symm ▸ hb) with hm | hc'
            · exact (hmem hm).elim
            · rw [List.drop_drop] at hc'; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc'))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
        · exact Or.inl (Or.inl (Or.inr h5))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp irs_only_part3_30_3 r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [IrsCore]; split
          · rename_i heq; exact (hall.1 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

/-- Exact per-rule semantic obligations for proving subject reduction of `rr` in `θ`.
    Every obligation is strictly scoped to what `cr/one` actually used for `rr`! -/
def RuleSemOblig (p : Profile) (θ : Theory) (rr : RuleRecord) : Prop :=
  (∀ cn ∈ rr.cancelledStaticHeads, ¬ θ.Defines cn.1) ∧
  (∀ cn ∈ rr.cancelledInjHeads, CancellableN θ cn.1 cn.2) ∧
  (rr.hasCrossSortAssign = true → SortDisjoint p θ) ∧
  (rr.hasFunEqHyp = true →
    (∀ r, θ.rule r → (patternVars r.lhs).Nodup) ∧
    SubjectReductionSub p θ (fun _ => True) ∧
    BetaNormalizing p θ)

/-- Staged Church-style type-preservation witness produced by `check_rule_sound` for `rr`
    checked in pre-rule environment `env`. -/
def RuleSemWitness (env : DeduktiEnv) (rr : RuleRecord) : Prop :=
  ∀ {p : Profile} {θ : Theory} {P : RewriteRule → Prop} {Γ : Ctx} {σ : Nat → LF.Term} {T : LF.Term},
    env.allLeftLinear →
    env.allTransparentNoULam →
    Confluent (Step env.toTheory) →
    p = env.toProfile →
    env.toTheory.Extends θ →
    (∀ r, env.toTheory.rule r → P r) →
    Confluent (Step θ) →
    θ.LeftAlgebraic →
    θ.ClosedBodies →
    θ.ClosedTypes →
    θ.FormedSignature p →
    TheoryNoKind θ →
    SubjectReductionSub p θ P →
    WellFormedCtx p θ Γ →
    noULam rr.rhs = true →
    RuleSemOblig p θ rr →
    HasType p θ Γ (inst σ rr.lhsLF) T →
    HasType p θ Γ (inst σ rr.erhs) T

/-- Helper: a well-formed constant spine `mkAppSpine (.con c) xs` never has top sort `.kind`. -/
private theorem mkAppSpine_con_type_has_sort {p : Profile} {θ : Theory} {Γ : Ctx}
    (_hfun : Functional p) (hkind : p.sortAxiom .kind = none)
    (hsortTop : ∀ top, p.sortAxiom top = none → top = .kind)
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hnk : TheoryNoKind θ) (hwf : WellFormedCtx p θ Γ)
    {c : String} {xs : List LF.Term} {T : LF.Term}
    (ht : HasType p θ Γ (mkAppSpine (.con c) xs) T) :
    ∃ sT, HasType p θ Γ T (.srt sT) := by
  rcases ht.correct hcb hct hform hwf with ⟨top, htopEq, htop⟩ | ⟨sT, hsT⟩
  · have := hsortTop top htop; subst this; subst htopEq
    cases xs using List.reverseRecOn with
    | nil =>
        obtain ⟨Tc, hTc, hcv⟩ := ht.con_inv
        obtain ⟨sc, hsc⟩ := hform c Tc hTc
        exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind hsc) hcv).elim
    | append_singleton ys y =>
        rw [mkAppSpine_app_last] at ht
        obtain ⟨dom, bod, hf, hu, hcv⟩ := ht.app_inv
        rcases hf.correct hcb hct hform hwf with ⟨top', htopEq', htop'⟩ | ⟨sPi, hsPi⟩
        · have := hsortTop top' htop'; subst this; cases htopEq'
        · obtain ⟨_, sB, _, _, hB, _, _⟩ := hsPi.pi_inv
          have hsub : HasType p θ Γ (subst0 y bod) (.srt sB) := by
            simpa [subst0, subst] using hB.subst0 hcb hct hu
          exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind hsub) hcv).elim
  · exact ⟨sT, hsT⟩

private theorem cr_only_part3_33 :
    (dkRulesPart2 ++ dkRulesPart3.take 33 ++ dkRulesPart3.drop 34 ++ dkRulesPart4 ++
      dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "check-rule" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

private theorem crg_only_part3_34_2 :
    (dkRulesPart2 ++ dkRulesPart3.take 34 ++ dkRulesPart4 ++
      dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "check-rule-group" && h != "@apply"
        | _ => false) = true := by
  decide +kernel

/-- Helper deriving `noULam`/`Elab` for `apply-sub-ctx` using `applySub_extra_sound` directly. -/
private def AsubCtxSynCore : TTerm → Prop
  | .app "apply-sub-ctx" [sub, g, g2] =>
      ∀ bs bg, toTBinds? sub = some bs → toTBinds? g = some bg →
        SubSynOk bs false →
        (∀ p ∈ bg, ∃ eT, Elab 0 [] p.2 eT) →
        ∃ bg2, toTBinds? g2 = some bg2 ∧
          List.Forall₂ (fun p q => p.1 = q.1) bg bg2 ∧
          (∀ q ∈ bg2, ∃ eT, Elab 0 [] q.2 eT) ∧
          (SubSynOk bs true → (∀ p ∈ bg, noULam p.2 = true) → ∀ q ∈ bg2, noULam q.2 = true)
  | _ => True

private theorem asub_ctx_syn_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) {Γ sub g g2} (hΓ : CtxOnlyFamHeads Γ)
    (hd : SDerivable (DeduktiTheory store) Γ (.app "apply-sub-ctx" [sub, g, g2])) :
    AsubCtxSynCore (.app "apply-sub-ctx" [sub, g, g2]) := by
  have honly : (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
      dkRulesPart5.take 47 ++ dkRulesPart5.drop 49 ++
      dkRulesPart6a ++ dkRulesPart6b).all (fun r => r.kind != .infer ||
        match r.concls with
        | [.app h _] => h != "apply-sub-ctx" && h != "@apply"
        | _ => false) = true := by
    decide +kernel
  refine dk_strong_ind (fun _ x => AsubCtxSynCore x)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
    (fun _ _ _ ha => by
      obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
    (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hmem : r ∈ (dkRulesPart5.drop 47).take 2
    · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
      simp only [dkRulesPart5, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      all_goals
        cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hpi hceq; rw [hceq]
        simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
        dsimp only [AsubCtxSynCore]
      · intro bs bg _ hbg _ _; cases hbg
        exact ⟨[], rfl, .nil, fun _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
        obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
        have hae := applySub_extra_sound hS hc (hprems _ List.mem_cons_self).1
        have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        dsimp only [List.map, AsubExtraCore, AsubCtxSynCore] at hae ih
        intro bs bg hbs hbg hsb hbgEl
        simp only [toTBinds?, Option.map_eq_some_iff] at hbg
        obtain ⟨brest, hbrest, rfl⟩ := hbg
        obtain ⟨eT, heT⟩ := hbgEl _ List.mem_cons_self
        obtain ⟨⟨eT2, heT2⟩, hnuT2⟩ := hae.2 bs [] eT hbs heT
          (fun k v hl _ => let ⟨_, ev, hev, _⟩ := hsb k v hl; ⟨ev, hev⟩)
        obtain ⟨brest2, hbrest2, hfa, hrel, hrnu⟩ :=
          ih bs brest hbs hbrest hsb (fun p hp => hbgEl p (List.mem_cons_of_mem _ hp))
        refine ⟨(hoSW τ 0 (.loc 5), hoSW τ 0 (.loc 2)) :: brest2,
          by simp [toTBinds?, hbrest2], .cons rfl hfa, fun q hq => ?_, fun hsbt hnut q hq => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨eT2, heT2⟩
          · exact hrel q hq'
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact hnuT2 (hnut _ List.mem_cons_self)
              (fun k v hl _ => (hsbt k v hl).2.choose_spec.2 rfl)
          · exact hrnu hsbt (fun p hp => hnut p (List.mem_cons_of_mem _ hp)) q hq'
    · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++
          dkRulesPart5.take 47 ++ dkRulesPart5.drop 49 ++ dkRulesPart6a ++ dkRulesPart6b := by
        simp only [dkRules, List.mem_append] at hrm ⊢
        rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4))))
        · rcases List.mem_append.mp ((List.take_append_drop 47 dkRulesPart5).symm ▸ h5) with ha | hb
          · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
          · rcases List.mem_append.mp ((List.take_append_drop 2 (dkRulesPart5.drop 47)).symm ▸ hb) with hm | hc'
            · exact (hmem hm).elim
            · rw [List.drop_drop] at hc'; exact Or.inl (Or.inl (Or.inr hc'))
        · exact Or.inl (Or.inr h6a)
        · exact Or.inr h6b
      have hall := List.all_eq_true.mp honly r hother
      obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
      simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
      cases c with
      | app ch _ =>
          simp only [Bool.and_eq_true, bne_iff_ne] at hall
          rw [hceq, hoSW_app_of_ne hall.2]; dsimp only [AsubCtxSynCore]; split
          · rename_i heq; exact (hall.1 (TCalcSpec.Term.app.inj heq).1).elim
          · trivial
      | _ => simp at hall

/-- **Soundness of `check-rule` (`cr/one`)**: unconditionally builds `rr : RuleRecord`
    (with `stage := env.nextStage`, `isAlgebraic`, `rhsVarsBound`, `noKind rr.erhs = true`,
    valid `cancelledStaticHeads`/`cancelledInjHeads`, definable head `sym`) AND its staged
    Church-style type-preservation witness `RuleSemWitness env rr`! -/
theorem check_rule_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hcan : EnvKindsCanonical env)
    {m raw} (hpat : ∀ pc m' c' ps rhs,
      raw = .app "rdef" [pc, .app "sp" [.app "Const" [m', c'], ps], rhs] →
      ∀ lps, toTList? ps = some lps → ∀ p ∈ lps, patClosedAtoms p = true)
    (hd : SDerivable (DeduktiTheory store) [("M", .app "cur-mod" [.app "unit" [], m])]
      (.app "check-rule" [raw])) :
    ∃ (rr : RuleRecord) (sym : SymEntry),
      rr.raw = raw ∧
      rr.stage = env.nextStage ∧
      sym ∈ env.syms ∧
      sym.constName = rr.headName ∧
      (sym.kind = .defKind ∨ sym.kind = .injKind) ∧
      rr.shadowsDef = sym.defRaw.isSome ∧
      noKind rr.erhs = true ∧
      (∀ cn ∈ rr.cancelledStaticHeads, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .static) ∧
      (∀ cn ∈ rr.cancelledInjHeads, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .injKind) ∧
      RuleSemWitness env rr := by
  have hΓ : CtxOnlyFamHeads [("M", .app "cur-mod" [.app "unit" [], m])] :=
    ctxOnlyFamHeads_cons_M ctxOnlyFamHeads_nil
  generalize hj : TCalcSpec.Term.app "check-rule" [raw] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (hΓ.not_mem_other (by decide) hm).elim
  | @rule _ inst hr hsp =>
      cases inst with
      | mk prems concl =>
      cases hr with
      | storeFact hsa => subst hj; exact (hS.not_mem_other (by decide) hsa).elim
      | @inferRule r _ hrm hi =>
          by_cases hmem : r ∈ (dkRulesPart3.drop 33).take 1
          · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
            simp only [dkRulesPart3, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
              List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; cases hconcls
            dsimp only [PaperRule.nlocals, List.length] at hpi hceq
            rw [hceq] at hj
            simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map] at hj
            have hrawEq : raw = .app "rdef" [hoSW τ 0 (.loc 15),
                .app "sp" [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 2)], hoSW τ 0 (.loc 12)] :=
              (List.cons.inj (TCalcSpec.Term.app.inj hj).2).1
            obtain ⟨_, rfl, hpi1⟩ := inv_prem_atom hpi
            obtain ⟨_, rfl, hpi2⟩ := inv_prem_atom hpi1
            obtain ⟨_, rfl, hpi3⟩ := inv_prem_atom hpi2
            obtain ⟨_, rfl, hpi4⟩ := inv_prem_atom hpi3
            obtain ⟨_, rfl, hpi5⟩ := inv_prem_atom hpi4
            obtain ⟨_, rfl, hpi6⟩ := inv_prem_reset1 hpi5
            obtain ⟨_, rfl, hpi7⟩ := inv_prem_reset1 hpi6
            obtain ⟨_, rfl, hpi8⟩ := inv_prem_atom hpi7
            obtain ⟨_, rfl, hpi9⟩ := inv_prem_atom hpi8
            obtain ⟨_, rfl, hpi10⟩ := inv_prem_atom hpi9
            obtain ⟨_, rfl, hpi11⟩ := inv_prem_atom hpi10
            obtain ⟨_, rfl, _⟩ := inv_prem_atom hpi11
            have toReq : ∀ {Γ0 j0}, SPremDerivable (DeduktiTheory store) Γ0 (.req j0) →
                SDerivable (DeduktiTheory store) Γ0 j0 := fun h => by cases h with | req d => exact d
            have toRst : ∀ {Γ0 fs j0}, SPremDerivable (DeduktiTheory store) Γ0 (.reset fs (.req j0)) →
                SDerivable (DeduktiTheory store) (resetFams fs Γ0) j0 := fun h => by
              cases h with | reset d => cases d with | req d' => exact d'
            have hdef_d := toReq (hsp _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hsty_d := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            have hpok_d := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            have hlhs_d := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            have hs1_d  := toRst (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
            have hs2_d  := toRst (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
            have hsc_d  := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
            have hse_d  := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
            have hsr_d  := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
            have hsrl_d := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
            have hirs_d := toReq (hsp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq,
              not_false_eq_true] at hdef_d hsty_d hpok_d hlhs_d hs1_d hs2_d hsc_d hse_d hsr_d hsrl_d hirs_d
            -- 1. Head symbol definable & type lookup
            obtain ⟨sym, hsym, hsymeq, hsymk⟩ := head_definable_sound hS hcan hΓ hdef_d
            obtain ⟨sym2, hsym2, hsym2eq, hThEq⟩ :=
              hS.symTy_iff.mp (derivable_store_head hΓ (by decide) hsty_d)
            have hsymEq : sym2 = sym := by
              rw [hsymeq] at hsym2eq
              have ha := (TCalcSpec.Term.app.inj hsym2eq).2
              exact env.sym_unique hsym2 hsym (List.cons.inj ha).1.symm
                (List.cons.inj (List.cons.inj ha).2).1.symm
            rw [hsymEq] at hThEq
            -- 2. Patterns algebraic & closed
            obtain ⟨lps, hlps, hpokGo⟩ := pats_ok_sound hS hΓ hpok_d
            have hclPs : ∀ p ∈ lps, patClosedAtoms p = true :=
              hpat _ sym.modTok sym.nameTok _ _ (hsymeq ▸ hrawEq) lps hlps
            obtain ⟨eps, hfaPs, halgPs⟩ := hpokGo hclPs
            -- 3. Unconditional syntax of `infer-lhs-sp`
            have hlhsSyn := infer_lhs_sp_syn_sound hS hΓ hlhs_d
            dsimp only [LhsSynCore] at hlhsSyn
            obtain ⟨g', eqs', R', bg, le, eRlhs, hlreq, hbg, hle, heRlhs, hpgF, hpgNU, hpeF⟩ :=
              hlhsSyn [] [] lps eps sym.tyLF [] true rfl rfl hlps hfaPs (hThEq ▸ sym.tyElab)
                (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ hanu => hThEq ▸ (hanu.1 sym hsym).1)
            have hlra := (TCalcSpec.Term.app.inj hlreq).2
            have hgEq : hoSW τ 0 (.loc 3) = g' := (List.cons.inj hlra).1
            have heEq : hoSW τ 0 (.loc 4) = eqs' := (List.cons.inj (List.cons.inj hlra).2).1
            have hREq : hoSW τ 0 (.loc 5) = R' := (List.cons.inj (List.cons.inj (List.cons.inj hlra).2).2).1
            rw [← hgEq] at hbg; rw [← heEq] at hle; rw [← hREq] at heRlhs
            -- 4. Unconditional syntax + ledgers of both `solve-eqs` passes
            have hsol1 := solve_eqs_core_sound hS hcan (ctxOnlyFamHeads_reset hΓ) hs1_d
            have hsol2 := solve_eqs_core_sound hS hcan (ctxOnlyFamHeads_reset hΓ) hs2_d
            simp only [SolveCore, whenSolOk] at hsol1 hsol2
            obtain ⟨bsub1, lraw1, lg1, hbsub1, hlraw1, hlg1v, hsb1F, hrw1F, _, hsem1⟩ :=
              hsol1 le [] [] false hle rfl rfl hpeF (fun _ _ h => by cases h) (fun _ h => nomatch h)
            obtain ⟨bsub2, lraw2, lg2, hbsub2, hlraw2, hlg2v, hsb2F, hrw2F, _, hsem2⟩ :=
              hsol2 lraw1 bsub1 [] false hlraw1 hbsub1 rfl hrw1F hsb1F (fun _ h => nomatch h)
            -- 5. Unconditional syntax of `apply-sub-ctx`, `apply-sub-eqs`, `apply-sub`
            have hscStr := struct_sound hS hΓ hsc_d
            have hseStr := struct_sound hS hΓ hse_d
            have hsrStr := struct_sound hS hΓ hsr_d
            have hsrlStr := struct_sound hS hΓ hsrl_d
            dsimp only [StructCore] at hscStr hseStr hsrStr hsrlStr
            obtain ⟨bg2, hbg2, hbg2Fa⟩ := hscStr bg hbg
            obtain ⟨le2, hle2, hle2Fa⟩ := hseStr lraw2 hlraw2
            have hscSyn := asub_ctx_syn_sound hS hΓ hsc_d
            dsimp only [AsubCtxSynCore] at hscSyn
            obtain ⟨bg2', hbg2', _, hbg2El, hbg2NU⟩ := hscSyn bsub2 bg hbsub2 hbg hsb2F
              (fun p hp => let ⟨_, eT, _, _, _, heT, _⟩ := hpgF p hp; ⟨eT, heT⟩)
            rw [hbg2] at hbg2'; cases Option.some.inj hbg2'
            have haeRhs := applySub_extra_sound hS hΓ hsr_d
            have haeRlhs := applySub_extra_sound hS hΓ hsrl_d
            dsimp only [AsubExtraCore] at haeRhs haeRlhs
            obtain ⟨⟨eRlhs2, heRlhs2⟩, _⟩ := haeRlhs.2 bsub2 [] eRlhs hbsub2 heRlhs
              (fun k v hl _ => let ⟨_, ev, hev, _⟩ := hsb2F k v hl; ⟨ev, hev⟩)
            -- 6. Unpack `in-rule-scope`
            obtain ⟨Γf, hcf, hGiff, hEiff, hHEimp, hpvb_d, hchk_d⟩ :=
              in_rule_scope_sound hS hΓ hirs_d bg2 le2 hbg2 hle2
            -- `CtxElabOk` for `Γf`
            have hctxEl : CtxElabOk [] Γf := by
              refine ⟨fun x T hm => ?_, fun pv T hm => ?_⟩
              · rcases (hGiff _ T).mp hm with hmb | hmg
                · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmb
                  have hi0 : i < bg.length := hbg2Fa.length_eq ▸ hi
                  have hpi_ := (List.forall₂_iff_get.mp hbg2Fa).2 i hi0 hi
                  simp only [List.get_eq_getElem] at hpi_
                  obtain ⟨k, _, hk, _, _, _, _⟩ := hpgF bg[i] (List.getElem_mem hi0)
                  rw [hie, hk] at hpi_
                  exact absurd (TCalcSpec.Term.app.inj hpi_.1).1 (by decide)
                · rcases List.mem_cons.mp hmg with h | h
                  · exact absurd (Prod.mk.inj h).1 (by decide)
                  · cases h
              · rcases (hGiff _ T).mp hm with hmb | hmg
                · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmb
                  have hi0 : i < bg.length := hbg2Fa.length_eq ▸ hi
                  have hpi_ := (List.forall₂_iff_get.mp hbg2Fa).2 i hi0 hi
                  simp only [List.get_eq_getElem] at hpi_
                  obtain ⟨k, _, hk, hkc, _, _, _⟩ := hpgF bg[i] (List.getElem_mem hi0)
                  rw [hie, hk] at hpi_
                  have : k = pv := (List.cons.inj (TCalcSpec.Term.app.inj hpi_.1).2).1
                  subst this
                  exact ⟨hkc, hbg2El _ hmb⟩
                · rcases List.mem_cons.mp hmg with h | h
                  · exact absurd (Prod.mk.inj h).1 (by decide)
                  · cases h
            -- `typing_elab_sound` on `check-ty rhs2 Rlhs2` gives `Elab 0 [] rhs2 erhs2` & `ttNoKind rhs2 = true`!
            obtain ⟨⟨erhs2, herhs2⟩, hnkRhs2, _⟩ := typing_elab_sound hS hcf hchk_d [] eRlhs2 hctxEl heRlhs2
            -- Backward `applySub_extra_sound` on `rhs` gives `Elab 0 [] rhs erhs0` & `ttNoKind rhs = true`!
            obtain ⟨⟨erhs0, herhs0⟩, hnkRhsFn⟩ :=
              haeRhs.1 bsub2 [] erhs2 hbsub2 herhs2 (fun k v hl => (hsb2F k v hl).1)
            have hnkRhs : ttNoKind (hoSW τ 0 (.loc 12)) = true := hnkRhsFn hnkRhs2
            -- `pvars_bound_elab_sound` gives canonical `erhs` with `usesOnly`, `noKind = true`, `noULam → toLFTerm?`!
            have hcovG : ∀ k T, ("G", .app "var-ty" [.app "PVar" [k], T]) ∈ Γf →
                closedAtom k = true →
                encTermNat k ∈ patternVars (mkAppSpine (.con (encConst sym.modTok sym.nameTok)) eps) := by
              intro k T hm _
              rcases (hGiff _ T).mp hm with hmb | hmg
              · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmb
                have hi0 : i < bg.length := hbg2Fa.length_eq ▸ hi
                have hpi_ := (List.forall₂_iff_get.mp hbg2Fa).2 i hi0 hi
                simp only [List.get_eq_getElem] at hpi_
                obtain ⟨k0, _, hk0, _, hmem0, _, _⟩ := hpgF bg[i] (List.getElem_mem hi0)
                rw [hie, hk0] at hpi_
                have : k0 = k := (List.cons.inj (TCalcSpec.Term.app.inj hpi_.1).2).1
                subst this
                simpa [patternVars_mkAppSpine, patternVars] using hmem0
              · rcases List.mem_cons.mp hmg with h | h
                · exact absurd (Prod.mk.inj h).1 (by decide)
                · cases h
            obtain ⟨erhs, herhs, hbound, hnkErhs, hnuDet⟩ :=
              pvars_bound_elab_sound hS hcf hpvb_d [] erhs0
                (patternVars (mkAppSpine (.con (encConst sym.modTok sym.nameTok)) eps)) herhs0 hcovG
            -- Exact obligation flags on `RuleRecord`
            let lg := SolveLedger.merge lg1 lg2
            let envIsNoLam : Bool :=
              env.syms.all (fun e => termNoLam e.tyLF && match e.defLF with | none => true | some b => termNoLam b) &&
              env.allRules.all (fun r => termNoLam r.erhs)
            let hasFunEq : Bool :=
              !le2.isEmpty && !(envIsNoLam && ttNoLam (hoSW τ 0 (.loc 13)) &&
                ttNoLam (hoSW τ 0 (.loc 14)) && bg2.all (fun q => ttNoLam q.2))
            let rr : RuleRecord := {
              stage := env.nextStage
              raw := raw
              pctxRaw := hoSW τ 0 (.loc 15)
              modTok := sym.modTok
              nameTok := sym.nameTok
              mClosed := sym.mClosed
              cClosed := sym.cClosed
              ps := lps
              eps := eps
              psElab := hfaPs
              psNoFv := fun p hp => by
                obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hp
                have := (List.forall₂_iff_get.mp hfaPs).2 i hi (hfaPs.length_eq ▸ hi)
                exact hie ▸ elab_noFv_of_nil (elab_of_toLFTerm? this)
              rhs := hoSW τ 0 (.loc 12)
              erhs := erhs
              rhsElab := herhs
              rhsNoFv := elab_noFv_of_nil herhs
              rawEq := by rw [hrawEq, hsymeq, mkTList_of_toTList? hlps]
              isAlgebraic := algebraic_mkAppSpine rfl halgPs
              rhsVarsBound := hbound
              shadowsDef := sym.defRaw.isSome
              cancelledStaticHeads := lg.cancelledStatic
              cancelledInjHeads := lg.cancelledInj
              usedPiInj := lg.usedPiInj
              hasFunEqHyp := hasFunEq
              hasCrossSortAssign := lg.crossSort
              emptySub := bsub2.isEmpty
            }
            refine ⟨rr, sym, rfl, rfl, hsym, rfl, hsymk, rfl, hnkErhs hnkRhs,
              fun cn hcn => (List.mem_append.mp hcn).elim (hlg1v.1 cn) (hlg2v.1 cn),
              fun cn hcn => (List.mem_append.mp hcn).elim (hlg1v.2 cn) (hlg2v.2 cn), ?_⟩
            -- 7. Staged Church-style `RuleSemWitness env rr`!
            intro p θ P Γ σ T hll hnu hcrE hpeq hext hP hcr halg hcb hct hform hnk hsrP hwf hnuRhs hob htLhs
            have hpDisj : p = LFProfile.standardLF ∨ p = cocProfile := hpeq ▸ toProfile_eq_std_or_coc env.profile
            have hfun : Functional p := by rw [hpeq]; exact toProfile_functional env.profile
            have hkind : p.sortAxiom .kind = none := by
              rw [hpeq]; unfold DeduktiEnv.toProfile; rw [toProfile_sortAxiom]; rfl
            have hsortTop : ∀ top, p.sortAxiom top = none → top = .kind := by
              rw [hpeq]; unfold DeduktiEnv.toProfile; exact toProfile_sortAxiom_top env.profile
            have hsubProf : env.toProfile ⊑ p := hpeq ▸ Subsumed.refl _
            -- Restrict `σ` to `σ₀` (`.srt .kind` outside `patternVars rr.lhsLF`) so `hstdPV` holds for ALL `m`!
            let pvs := patternVars rr.lhsLF
            let σ₀ : Nat → LF.Term := fun m => if m ∈ pvs then σ m else .srt .kind
            have husesAlg : ∀ {b : Bool} (t : LF.Term), algebraic b t = true →
                usesOnly (patternVars t) 0 t = true := by
              have hmono : ∀ {l1 l2 : List Nat} (t : LF.Term) (d : Nat),
                  (∀ x ∈ l1, x ∈ l2) → usesOnly l1 d t = true → usesOnly l2 d t = true := by
                intro l1 l2 t; induction t with
                | var i => intro d hs hu; simp only [usesOnly, Bool.or_eq_true, decide_eq_true_eq] at hu ⊢
                           exact hu.imp id (hs _)
                | srt _ | con _ => intros; rfl
                | app f x ihf ihx =>
                    intro d hs hu; simp only [usesOnly, Bool.and_eq_true] at hu ⊢
                    exact ⟨ihf d hs hu.1, ihx d hs hu.2⟩
                | pi f x ihf ihx | lam f x ihf ihx =>
                    intro d hs hu; simp only [usesOnly, Bool.and_eq_true] at hu ⊢
                    exact ⟨ihf d hs hu.1, ihx (d + 1) hs hu.2⟩
              intro b t; induction t generalizing b with
              | var i => intro _; simp [usesOnly, patternVars]
              | srt _ | con _ => intro _; rfl
              | app f x ihf ihx =>
                  intro ha; simp only [algebraic, Bool.and_eq_true] at ha
                  simp only [usesOnly, patternVars, Bool.and_eq_true]
                  exact ⟨hmono f 0 (fun _ h => List.mem_append_left _ h) (ihf ha.1),
                         hmono x 0 (fun _ h => List.mem_append_right _ h) (ihx ha.2)⟩
              | pi _ _ | lam _ _ => intro ha; simp [algebraic] at ha
            have hσLhs : inst σ₀ rr.lhsLF = inst σ rr.lhsLF :=
              instantiate_congr_of_usesOnly
                (fun m hm => ite_eq_left_iff.mpr (fun hn => (hn hm).elim))
                rr.lhsLF 0 (husesAlg rr.lhsLF rr.isAlgebraic)
            have hσRhs : inst σ₀ rr.erhs = inst σ rr.erhs :=
              instantiate_congr_of_usesOnly
                (fun m hm => ite_eq_left_iff.mpr (fun hn => (hn hm).elim))
                rr.erhs 0 rr.rhsVarsBound
            rw [← hσRhs]
            have htLhs0 : HasType p θ Γ (inst σ₀ rr.lhsLF) T := hσLhs.symm ▸ htLhs
            have htySymθ : θ.constType sym.constName = some sym.tyLF :=
              hext.constType _ _ (env.lookupType_of_mem hsym)
            have hinstSym : inst σ₀ sym.tyLF = sym.tyLF := instantiate_closed σ₀ sym.tyClosed
            have hspInst : HasType p θ Γ (mkAppSpine (.con sym.constName) (eps.map (inst σ₀))) T := by
              simpa [rr, RuleRecord.lhsLF, RuleRecord.headName, SymEntry.constName, inst,
                instantiate_mkAppSpine] using htLhs0
            -- Run `infer_lhs_sp_sem_sound` at `σ₀`
            have hlhsSem := infer_lhs_sp_sem_sound hS hll hnu hfun hkind hsortTop hext hP hcr halg
              hcb hct hform hnk hsrP hwf σ₀ hΓ hlhs_d
            dsimp only [LhsSemCore] at hlhsSem
            obtain ⟨g'_, eqs'_, R'_, bg_, le_, eRlhs_, hlreq_, hbg_, hle_, heRlhsLF,
                hpgSem, hpeSem, _, hcovSem, hcvRlhsT, htRlhs⟩ :=
              hlhsSem [] [] lps eps sym.tyLF (.con sym.constName) T rfl rfl hlps hfaPs
                (hThEq ▸ toLFTerm?_of_elab_noULam sym.tyElab (hnu.1 sym hsym).1)
                (fun _ h => nomatch h) (fun _ h => nomatch h) (hinstSym.symm ▸ .con htySymθ) hspInst
            rw [hlreq] at hlreq_
            have hlra_ := (TCalcSpec.Term.app.inj hlreq_).2
            have hgEq_ : g' = g'_ := (List.cons.inj hlra_).1
            have heEq_ : eqs' = eqs'_ := (List.cons.inj (List.cons.inj hlra_).2).1
            have hREq_ : R' = R'_ := (List.cons.inj (List.cons.inj (List.cons.inj hlra_).2).2).1
            rw [← hgEq_, ← hgEq] at hbg_; rw [hbg] at hbg_; cases Option.some.inj hbg_
            rw [← heEq_, ← heEq] at hle_; rw [hle] at hle_; cases Option.some.inj hle_
            rw [← hREq_, ← hREq] at heRlhsLF
            -- `hstdPV` for `σ₀`: EVERY `m : Nat` has `HasType standardLF θ Γ (σ₀ m) (.srt s) → s = .type`!
            have hstdPV : p = LFProfile.standardLF → ∀ m s,
                HasType p θ Γ (σ₀ m) (.srt s) → s = .type := by
              intro hpS m s hms
              by_cases hm : m ∈ pvs
              · have hm' : m ∈ (eps.map patternVars).flatten := by
                  simpa [pvs, rr, RuleRecord.lhsLF, patternVars_mkAppSpine, patternVars] using hm
                obtain ⟨k, Tk, hmk, henc⟩ := hcovSem m hm'
                obtain ⟨k', eTk, sTk, hkEq, _, _, hσk, hsTk, _⟩ := hpgSem _ hmk
                have : k' = k := (List.cons.inj (TCalcSpec.Term.app.inj hkEq).2).1.symm
                subst this; rw [henc] at hσk
                cases s with
                | type => rfl
                | kind =>
                    have hcvK := HasType.unique hfun hcr halg.headed hcb (σ₀ m) hσk hms
                    exact (not_conv_kind_of_noKind hcr halg hnk (hasType_noKind hkind hsTk) hcvK).elim
              · simp only [σ₀, hm, ↓reduceIte] at hms
                obtain ⟨t', ht', _⟩ := hms.sort_inv
                rw [hkind] at ht'; cases ht'
            -- Run both `solve-eqs` passes semantically!
            have hob1 : SolveSemOblig p θ lg1 :=
              ⟨fun cn h => hob.1 cn (List.mem_append_left _ h),
               fun cn h => hob.2.1 cn (List.mem_append_left _ h),
               fun h => hob.2.2.1 (by simp [rr, lg, SolveLedger.merge, h])⟩
            have hob2 : SolveSemOblig p θ lg2 :=
              ⟨fun cn h => hob.1 cn (List.mem_append_right _ h),
               fun cn h => hob.2.1 cn (List.mem_append_right _ h),
               fun h => hob.2.2.1 (by simp [rr, lg, SolveLedger.merge, h])⟩
            obtain ⟨hsb1Sem, hrw1Sem⟩ := hsem1 hll hnu hpeq hpDisj hfun hkind hsortTop hext hP
              hcr halg hcb hct hform hnk hsrP hwf hstdPV hpeSem (subSemOk_nil _ _ _ _)
              (fun _ h => nomatch h) hob1
            obtain ⟨hsb2Sem, hrw2Sem⟩ := hsem2 hll hnu hpeq hpDisj hfun hkind hsortTop hext hP
              hcr halg hcb hct hform hnk hsrP hwf hstdPV hrw1Sem hsb1Sem
              (fun _ h => nomatch h) hob2
            -- Lift `G2`, `E2`, `rhs2`, `Rlhs2` through `bsub2` via `iterSubstPv_sem`!
            have hctyF : CtxTyped p θ [] [] Γ σ₀ Γf := by
              refine ⟨rfl, fun x T' hm => ?_, fun pv T' hm => ?_⟩
              · rcases (hGiff _ T').mp hm with hmb | hmg
                · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmb
                  have hi0 : i < bg.length := hbg2Fa.length_eq ▸ hi
                  have hpi_ := (List.forall₂_iff_get.mp hbg2Fa).2 i hi0 hi
                  simp only [List.get_eq_getElem] at hpi_
                  obtain ⟨k, _, _, hk, _, _, _, _, _⟩ := hpgSem bg[i] (List.getElem_mem hi0)
                  rw [hie, hk] at hpi_
                  exact absurd (TCalcSpec.Term.app.inj hpi_.1).1 (by decide)
                · rcases List.mem_cons.mp hmg with h | h
                  · exact absurd (Prod.mk.inj h).1 (by decide)
                  · cases h
              · rcases (hGiff _ T').mp hm with hmb | hmg
                · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmb
                  have hi0 : i < bg.length := hbg2Fa.length_eq ▸ hi
                  have hpi_ := (List.forall₂_iff_get.mp hbg2Fa).2 i hi0 hi
                  simp only [List.get_eq_getElem] at hpi_
                  obtain ⟨k, eTk, sTk, hk, hkc, heTkLF, hσk, hsTk, _⟩ := hpgSem bg[i] (List.getElem_mem hi0)
                  rw [hie, hk] at hpi_
                  have : k = pv := (List.cons.inj (TCalcSpec.Term.app.inj hpi_.1).2).1
                  subst this
                  obtain ⟨eT2, heT2LF, hcvT, htTiff⟩ :=
                    iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf
                      hpi_.2 hbsub2 hsb2Sem heTkLF
                  refine ⟨hkc, eT2, elab_of_toLFTerm? heT2LF, elab_det_toLFTerm? (elab_of_toLFTerm? heT2LF), ?_⟩
                  simpa [List.length_nil, lift_zero, inst] using
                    HasType.conv hσk hcvT ((htTiff (.srt sTk)).mp hsTk)
                · rcases List.mem_cons.mp hmg with h | h
                  · exact absurd (Prod.mk.inj h).1 (by decide)
                  · cases h
            have hctxNUF : CtxNoULam Γf := by
              intro x T' hm
              rcases (hGiff x T').mp hm with hmb | hmg
              · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmb
                have hi0 : i < bg.length := hbg2Fa.length_eq ▸ hi
                have hpi_ := (List.forall₂_iff_get.mp hbg2Fa).2 i hi0 hi
                simp only [List.get_eq_getElem] at hpi_
                obtain ⟨_, eTk, _, _, _, heTkLF, _, _, _⟩ := hpgSem bg[i] (List.getElem_mem hi0)
                obtain ⟨_, heT2LF, _, _⟩ :=
                  iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf
                    hpi_.2 hbsub2 hsb2Sem heTkLF
                have hnu' := toLFTerm?_noULam heT2LF
                rw [hie] at hnu'
                exact hnu'
              · rcases List.mem_cons.mp hmg with h | h
                · exact absurd (Prod.mk.inj h).1 (by decide)
                · cases h
            have hEsemF : ∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γf →
                ∃ el er, toLFTerm? 0 [] l = some el ∧ toLFTerm? 0 [] r = some er ∧
                  Conv θ (inst σ₀ el) (inst σ₀ er) := by
              intro l r hm
              have hpair : ∀ a b, (a, b) ∈ le2 →
                  ∃ ea eb, toLFTerm? 0 [] a = some ea ∧ toLFTerm? 0 [] b = some eb ∧
                    Conv θ (inst σ₀ ea) (inst σ₀ eb) := by
                intro a b hab
                obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hab
                have hi0 : i < lraw2.length := hle2Fa.length_eq ▸ hi
                have hpi_ := (List.forall₂_iff_get.mp hle2Fa).2 i hi0 hi
                simp only [List.get_eq_getElem] at hpi_
                obtain ⟨ea0, eb0, _, _, ha0, hb0, hcv0, _, _, _⟩ := hrw2Sem lraw2[i] (List.getElem_mem hi0)
                obtain ⟨ea, hea, hca, _⟩ :=
                  iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf
                    hpi_.1 hbsub2 hsb2Sem ha0
                obtain ⟨eb, heb, hcb', _⟩ :=
                  iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf
                    hpi_.2 hbsub2 hsb2Sem hb0
                rw [hie] at hea heb
                exact ⟨ea, eb, hea, heb, .trans _ _ _ (.symm _ _ hca) (.trans _ _ _ hcv0 hcb')⟩
              rcases (hEiff l r).mp hm with h1 | h2 | h3
              · exact hpair l r h1
              · obtain ⟨er, el, her, hel, hcv⟩ := hpair r l h2
                exact ⟨el, er, hel, her, .symm _ _ hcv⟩
              · rcases List.mem_cons.mp h3 with h | h
                · exact absurd (Prod.mk.inj h).1 (by decide)
                · cases h
            have hrhsLF : toLFTerm? 0 [] (hoSW τ 0 (.loc 12)) = some rr.erhs :=
              toLFTerm?_of_elab_noULam rr.rhsElab hnuRhs
            obtain ⟨erhs2LF_t, hrhs2LF, _, htrhsIff⟩ :=
              iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf
                hsrStr hbsub2 hsb2Sem hrhsLF
            obtain ⟨eRlhs2LF_t, hRlhs2LF, hcvRlhs2, htRlhsIff⟩ :=
              iterSubstPv_sem hkind hsortTop hfun hcr halg hcb hct hform hnk hwf
                hsrlStr hbsub2 hsb2Sem heRlhsLF
            obtain ⟨sR, hsR⟩ := mkAppSpine_con_type_has_sort hfun hkind hsortTop hcr halg hcb hct
              hform hnk hwf htRlhs
            have hsR2 : HasType p θ Γ (inst σ₀ eRlhs2LF_t) (.srt sR) :=
              (htRlhsIff (.srt sR)).mp hsR
            obtain ⟨sT, hsT⟩ := mkAppSpine_con_type_has_sort hfun hkind hsortTop hcr halg hcb hct
              hform hnk hwf hspInst
            -- Dispatch to the sharpest zero-extra-hypothesis callback!
            have hchkTy : HasType p θ Γ (inst σ₀ erhs2LF_t) (inst σ₀ eRlhs2LF_t) := by
              cases hle2Case : le2 with
              | nil =>
                  -- Case 1: NO residual `E` equations → `typingCallbacks_noE` (**ZERO `BetaNormalizing`!**)
                  let cb := typingCallbacks_noE hS hll hnu hcrE hsubProf hpDisj hfun hkind hext hP
                    hcr halg hcb hct hform hnk hsrP σ₀ Γ
                  have hguard : cb.guard Γf :=
                    ⟨(fun f hf => by
                        have h1 := hHEimp hle2Case f hf
                        rcases List.mem_cons.mp h1 with h | h
                        · injection h with _ h2; injection h2 with hn _; exact absurd hn (by decide)
                        · cases h),
                     hctxNUF⟩
                  obtain ⟨et, _, hdet, hty⟩ :=
                    typing_sound_inst hS hcr halg.headed hcb hct hform hkind hsortTop cb hcf hchk_d
                      hguard (toLFTerm?_noULam hrhs2LF) (toLFTerm?_noULam hRlhs2LF)
                      [] [] eRlhs2LF_t sR hwf hctyF (elab_of_toLFTerm? hRlhs2LF)
                      (elab_det_toLFTerm? (elab_of_toLFTerm? hRlhs2LF)) hsR2
                  have heq := hdet erhs2LF_t hrhs2LF
                  subst heq; exact hty
              | cons _ _ =>
                  cases hfunCase : hasFunEq with
                  | false =>
                      -- Case 2: First-order residual `E` equations → `typingCallbacks_openNoLam` (**ZERO `BetaNormalizing`!**)
                      have hflags : envIsNoLam = true ∧ ttNoLam (hoSW τ 0 (.loc 13)) = true ∧
                          ttNoLam (hoSW τ 0 (.loc 14)) = true ∧ bg2.all (fun q => ttNoLam q.2) = true := by
                        simp only [hasFunEq, hle2Case, List.isEmpty_cons, Bool.not_false,
                          Bool.true_and, Bool.not_eq_false', Bool.and_eq_true] at hfunCase
                        exact ⟨hfunCase.1.1.1, hfunCase.1.1.2, hfunCase.1.2, hfunCase.2⟩
                      simp only [envIsNoLam, Bool.and_eq_true, List.all_eq_true] at hflags
                      let cb := typingCallbacks_openNoLam hS hll hnu hcrE hsubProf hpDisj hkind
                        hext hP hcr halg hcb hct hnk hsrP
                        (fun e he => by
                          have h := hflags.1.1 e he
                          refine ⟨h.1, fun b hb => by rw [hb] at h; exact h.2⟩)
                        (fun r hr => hflags.1.2 r hr) σ₀ Γ
                      have hguard : cb.guard Γf := ⟨hEsemF, fun x T' hm => by
                        rcases (hGiff x T').mp hm with hmb | hmg
                        · exact hflags.2.2.2 _ hmb
                        · rcases List.mem_cons.mp hmg with h | h
                          · exact absurd (Prod.mk.inj h).1 (by decide)
                          · cases h⟩
                      obtain ⟨et, _, hdet, hty⟩ :=
                        typing_sound_inst hS hcr halg.headed hcb hct hform hkind hsortTop cb hcf hchk_d
                          hguard hflags.2.1 hflags.2.2.1
                          [] [] eRlhs2LF_t sR hwf hctyF (elab_of_toLFTerm? hRlhs2LF)
                          (elab_det_toLFTerm? (elab_of_toLFTerm? hRlhs2LF)) hsR2
                      have heq := hdet erhs2LF_t hrhs2LF
                      subst heq; exact hty
                  | true =>
                      -- Case 3: Genuine higher-order lambda `E` equations → `typingCallbacks_betaWN`
                      obtain ⟨hllθ, hsrFull, hbn⟩ := hob.2.2.2 hfunCase
                      let cb := typingCallbacks_betaWN hS hll hnu hsubProf hpDisj hfun hkind hext
                        hcr halg hllθ hcb hct hnk hsrFull hbn σ₀ Γ
                      have hguard : cb.guard Γf := ⟨fun l r hm => by
                        obtain ⟨el, er, hel, her, hcv⟩ := hEsemF l r hm
                        exact ⟨el, er, elab_of_toLFTerm? hel, elab_of_toLFTerm? her, hcv⟩, hctxNUF⟩
                      obtain ⟨et, _, hdet, hty⟩ :=
                        typing_sound_inst hS hcr halg.headed hcb hct hform hkind hsortTop cb hcf hchk_d
                          hguard (toLFTerm?_noULam hrhs2LF) (toLFTerm?_noULam hRlhs2LF)
                          [] [] eRlhs2LF_t sR hwf hctyF (elab_of_toLFTerm? hRlhs2LF)
                          (elab_det_toLFTerm? (elab_of_toLFTerm? hRlhs2LF)) hsR2
                      have heq := hdet erhs2LF_t hrhs2LF
                      subst heq; exact hty
            -- Transport back from `(rhs2, Rlhs2)` to `(rhs, T)`!
            have hrhs_at_R2 : HasType p θ Γ (inst σ₀ rr.erhs) (inst σ₀ eRlhs2LF_t) :=
              (htrhsIff (inst σ₀ eRlhs2LF_t)).mpr hchkTy
            exact .conv hrhs_at_R2 (.trans _ _ _ (.symm _ _ hcvRlhs2) hcvRlhsT) hsT
          · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3.take 33 ++ dkRulesPart3.drop 34 ++
                dkRulesPart4 ++ dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b := by
              simp only [dkRules, List.mem_append] at hrm ⊢
              rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
              · rcases List.mem_append.mp ((List.take_append_drop 33 dkRulesPart3).symm ▸ h3) with ha | hb
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha)))))
                · rcases List.mem_append.mp ((List.take_append_drop 1 (dkRulesPart3.drop 33)).symm ▸ hb) with hm | hc'
                  · exact (hmem hm).elim
                  · rw [List.drop_drop] at hc'; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc'))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
              · exact Or.inl (Or.inl (Or.inr h5))
              · exact Or.inl (Or.inr h6a)
              · exact Or.inr h6b
            have hall := List.all_eq_true.mp cr_only_part3_33 r hother
            obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
            simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
            cases c with
            | app ch _ =>
                simp only [Bool.and_eq_true, bne_iff_ne] at hall
                rw [hceq, hoSW_app_of_ne hall.2] at hj
                exact (hall.1 (TCalcSpec.Term.app.inj hj).1.symm).elim
            | _ => simp at hall

/-- **Soundness of `check-rule-group` (`crg/nil`, `crg/cons`)**: produces the exact ordered list
    of `RuleRecord`s checked against the pre-group `env`, all sharing `stage := env.nextStage`,
    each paired with its definable target symbol, `noKind`, ledger validity, and `RuleSemWitness`. -/
theorem check_rule_group_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hcan : EnvKindsCanonical env)
    {m grp} (hpat : ∀ lgrp, toTList? grp = some lgrp →
      ∀ raw ∈ lgrp, ∀ pc m' c' ps rhs,
        raw = .app "rdef" [pc, .app "sp" [.app "Const" [m', c'], ps], rhs] →
        ∀ lps, toTList? ps = some lps → ∀ p ∈ lps, patClosedAtoms p = true)
    (hd : SDerivable (DeduktiTheory store) [("M", .app "cur-mod" [.app "unit" [], m])]
      (.app "check-rule-group" [grp])) :
    ∃ rrs : List RuleRecord,
      grp = mkTList (rrs.map RuleRecord.raw) ∧
      ∀ rr ∈ rrs, ∃ sym ∈ env.syms,
        rr.stage = env.nextStage ∧
        sym.constName = rr.headName ∧
        (sym.kind = .defKind ∨ sym.kind = .injKind) ∧
        rr.shadowsDef = sym.defRaw.isSome ∧
        noKind rr.erhs = true ∧
        (∀ cn ∈ rr.cancelledStaticHeads, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .static) ∧
        (∀ cn ∈ rr.cancelledInjHeads, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .injKind) ∧
        RuleSemWitness env rr := by
  let M : List (String × TTerm) → TTerm → Prop := fun Γ j =>
    match j with
    | .app "check-rule-group" [g] =>
        Γ = [("M", .app "cur-mod" [.app "unit" [], m])] →
        (∀ lgrp, toTList? g = some lgrp →
          ∀ raw ∈ lgrp, ∀ pc m' c' ps rhs,
            raw = .app "rdef" [pc, .app "sp" [.app "Const" [m', c'], ps], rhs] →
            ∀ lps, toTList? ps = some lps → ∀ p ∈ lps, patClosedAtoms p = true) →
        ∃ rrs : List RuleRecord,
          g = mkTList (rrs.map RuleRecord.raw) ∧
          ∀ rr ∈ rrs, ∃ sym ∈ env.syms,
            rr.stage = env.nextStage ∧
            sym.constName = rr.headName ∧
            (sym.kind = .defKind ∨ sym.kind = .injKind) ∧
            rr.shadowsDef = sym.defRaw.isSome ∧
            noKind rr.erhs = true ∧
            (∀ cn ∈ rr.cancelledStaticHeads, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .static) ∧
            (∀ cn ∈ rr.cancelledInjHeads, ∃ e ∈ env.syms, e.constName = cn.1 ∧ e.kind = .injKind) ∧
            RuleSemWitness env rr
    | _ => True
  have hΓ : CtxOnlyFamHeads [("M", .app "cur-mod" [.app "unit" [], m])] :=
    ctxOnlyFamHeads_cons_M ctxOnlyFamHeads_nil
  have hall : M [("M", .app "cur-mod" [.app "unit" [], m])] (.app "check-rule-group" [grp]) := by
    refine dk_strong_ind M
      (fun _ _ _ hc hm => by
        rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
      (fun _ _ _ hsa => by
        obtain ⟨q, _, _, rfl, hm⟩ := hS.only_tables hsa
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
      (fun Γ' r inst _ hrm hi hprems => ?_) hΓ hd
    cases inst with
    | mk prems concl =>
      by_cases hmem : r ∈ dkRulesPart3.drop 34
      · obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
        simp only [dkRulesPart3, List.drop_succ_cons, List.drop_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        all_goals
          cases hconcls; dsimp only [PaperRule.nlocals, List.length] at hpi hceq; rw [hceq]
          simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
          dsimp only [M]
        -- crg/nil
        · intro _ _; exact ⟨[], rfl, fun _ h => nomatch h⟩
        -- crg/cons
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
          have hcr_d := (hprems _ List.mem_cons_self).1
          have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
          dsimp only [List.map, M] at hcr_d ih
          intro hΓeq hpat'
          subst hΓeq
          obtain ⟨rest, hrestEq, hrestOk⟩ := ih rfl (fun lr hlr raw hraw =>
            hpat' (hoSW τ 0 (.loc 0) :: lr) (by simp [toTList?, hlr]) raw (List.mem_cons_of_mem _ hraw))
          obtain ⟨rr, sym, hrawEq, hstg, hsym, hcn, hk, hsh, hnk, hst, hinj, hwit⟩ :=
            check_rule_sound hS hcan (fun pc m' c' ps rhs heq =>
              hpat' (hoSW τ 0 (.loc 0) :: rest.map RuleRecord.raw)
                (by simp [toTList?, hrestEq, toTList?_mkTList]) _ List.mem_cons_self pc m' c' ps rhs heq)
              hcr_d
          refine ⟨rr :: rest, by simp [mkTList, hrawEq, hrestEq], fun r0 hr0 => ?_⟩
          rcases List.mem_cons.mp hr0 with rfl | hr0'
          · exact ⟨sym, hsym, hstg, hcn, hk, hsh, hnk, hst, hinj, hwit⟩
          · exact hrestOk r0 hr0'
      · have hother : r ∈ dkRulesPart2 ++ dkRulesPart3.take 34 ++ dkRulesPart4 ++
            dkRulesPart5 ++ dkRulesPart6a ++ dkRulesPart6b := by
          simp only [dkRules, List.mem_append] at hrm ⊢
          rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
          · rcases List.mem_append.mp ((List.take_append_drop 34 dkRulesPart3).symm ▸ h3) with ha | hb
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
            · exact (hmem hb).elim
          · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
          · exact Or.inl (Or.inl (Or.inr h5))
          · exact Or.inl (Or.inr h6a)
          · exact Or.inr h6b
        have hall' := List.all_eq_true.mp crg_only_part3_34_2 r hother
        obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
        simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall'
        cases c with
        | app ch _ =>
            simp only [Bool.and_eq_true, bne_iff_ne] at hall'
            rw [hceq, hoSW_app_of_ne hall'.2]; dsimp only [M]; split
            · rename_i heq; exact (hall'.1 (TCalcSpec.Term.app.inj heq).1).elim
            · trivial
        | _ => simp at hall'
  exact hall rfl hpat

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRuleCheck
