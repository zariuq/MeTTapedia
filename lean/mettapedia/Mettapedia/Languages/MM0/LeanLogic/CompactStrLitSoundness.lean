module

public import Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSemantics
public import Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness

/-!
# Soundness of `conj.mm0` + `strlit.mm0` (`172..187`), Unified Compact End-to-End Trust Theorem, and Negative Controls

Extends the 109 inherited proofs of `LeanProjAxiomSoundness.all_axioms_sound` (`0..108`) and the
63 inherited proofs of `CompactNatLitSoundness.natLit_axioms_sound` (`109..171`) — ZERO copied
proofs of axioms `0..171` — with the 16 new axioms (`172..187`) of byte-certified
`StrLitSpecTables.leanStrLitTheory`:

1. **Additive conjunction elimination (`172..173`)**: `wfst`, `wsnd` (propositional `And`).
2. **Compact string literal structural axioms (`174..176`)**: `instStrLit`, `substStrLit`, `alphaStrLit`.
3. **Unicode scalar-value validity & character-list builders (`177..182`)**: `validCPLo`, `validCPHi`,
   `validCPsNil`, `validCPsCons`, `charListNil`, `charListCons`.
4. **Fixed specification names & self-certifying `mkStrLit` (`183..184`)**: `strNamesFixed`,
   `mkStrLit` (deriving `IsStrLitReady` directly from `Spec.TypedDefEq.strLitDF`, `natInduct`,
   `has E String`, and the 7 closed `U = 0, Γ = []` constant typing derivations — zero new world
   facts).
5. **Compact string literal typing & expansion (`185..187`)**: `strLitRefl`, `strLitExpand`,
   `strLitExpandDirect`.
6. **Unified `ProjRouteSound leanStrLitTheory (.compact maxNatLitInputDigits maxStrLen)`** and
   **unified `shipped_mmb_replay_lit_asWritten_end_to_end`** (covering BOTH `natlit.mm0` and
   `strlit.mm0`, including deterministic balanced `wconj` world-fact bundling when a theorem
   exceeds `maxDirectWorldHyps = 200`), plus specialized
   `shipped_mmb_replay_strLit_asWritten_end_to_end` with ZERO external `SpecEnvWF`/`EnvClosed`
   premises.
7. **Formal Lean negative controls**: surrogate & out-of-range Unicode scalars (`0xD800`, `0xDFFF`,
   `0x110000`) fail `Nat.isValidChar` and denote `invalidStrLitSentinel ≠ .lit (.strVal s)`;
   forged `isStrLit` world facts and forged leaves nested inside `wconj` trees are refused by
   `LicensedProjApartWith`.

## Explicit Trust Boundaries

1. **Machine-level stock `mm0-c` boundary**: verifies the formalized MM0 kernel and MMB proof
   machine (`ProofEncoding.readExport?`); does not verify stock `mm0-c`'s C source code.
2. **Model boundary**: certifies `Spec.TypedDefEq` / `Spec.TypedHasType` without constructing
   a set-theoretic model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec.NatLitArith (natE zeroE succC)
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.OSLF.Binding (Ctx Var Args Ren rename sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.SpecParserSoundness (specVerifyBytes?)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission (BlockMap)
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics (SemName)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
open Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity
open Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSemantics

/-! ## Section 1: Certified Unpacking & Helpers for Any `StrLitExtBase T` (`172..187`) -/

def strLitAxOf (id : Nat) : TheoremDecl :=
  (leanStrLitTheory.theoremSignature id).getD ⟨[], [], .var 0⟩

section StrLitSoundGeneric
variable {T : Theory} [B_sl : StrLitExtBase T]

theorem strLit_ax_eq_axOf {id : Nat} {ax : TheoremDecl}
    (hlt : id < 188 := by decide)
    (hax : T.theoremSignature id = some ax) : ax = strLitAxOf id := by
  unfold strLitAxOf
  have h1 := (B_sl.strLit_thm_ext id hlt).symm.trans hax
  rw [h1]; rfl

theorem strLit_ax_arg_eq {id : Nat} {ax : TheoremDecl}
    (hlt : id < 188 := by decide)
    (hax : T.theoremSignature id = some ax) (j : Nat) :
    ax.arguments[j]? = (strLitAxOf id).arguments[j]? :=
  congrArg (fun d => d.arguments[j]?) (strLit_ax_eq_axOf hlt hax)

theorem strLit_ax_bound_mem {id : Nat} {ax : TheoremDecl}
    (hlt : id < 188 := by decide)
    (hax : T.theoremSignature id = some ax)
    {u : Nat} (hu : u ∈ boundPositions (strLitAxOf id).arguments := by decide) :
    u ∈ boundPositions ax.arguments := by
  rw [strLit_ax_eq_axOf hlt hax]; exact hu

private theorem fin_forall_cast_sl {α : Type} {P : α → Prop} {l₁ l₂ : List α} (h : l₁ = l₂)
    (hf : ∀ i : Fin l₁.length, P l₁[i]) : ∀ i : Fin l₂.length, P l₂[i] := by
  subst h; exact hf

variable [E_sl : ProjExtExpr T] [C_sl : ProjExtClaims T]

theorem unpackStrLitAxId {E : Spec.Env} {eqs : Spec.Equation → Prop} {id : Nat} {ax : TheoremDecl}
    (hlt : id < 188 := by decide)
    (hax : T.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig T)} {assign : BoundAssign T ax Γ}
    {hHead : MM0Head T}
    (ok : (axiomRule? T ax Γ assign.bMap hHead).isSome = true)
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok).frame).arity
           (emptyFrame (S_world T)).arity)
    (hprems : ∀ p ∈ (liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).premises,
      semJudgment E eqs (p.instantiate σ)) :
    ∃ (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T))
      (_ : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
      (σ' : OSLF.Binding.ContextualFamily.Assignment
              (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
      (tC : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort),
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (strLitAxOf id).conclusion claimSort tC ∧
      (∀ i : Fin (strLitAxOf id).hypotheses.length,
        ∃ tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort,
          ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (strLitAxOf id).hypotheses[i] claimSort tH ∧
          semClaimTerm E eqs (instF σ' tH)) ∧
      (semClaimTerm E eqs (instF σ' tC) →
        semJudgment E eqs ((liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ)) := by
  obtain ⟨regEntries, hre, σ', tC, hreadC, hps, hgoal⟩ := unpackAx ok σ hprems
  have heq : ax = strLitAxOf id := strLit_ax_eq_axOf hlt hax
  have hconcl : ax.conclusion = (strLitAxOf id).conclusion := congrArg TheoremDecl.conclusion heq
  have hhyps : ax.hypotheses = (strLitAxOf id).hypotheses := congrArg TheoremDecl.hypotheses heq
  rw [hconcl] at hreadC
  exact ⟨regEntries, hre, σ', tC, hreadC,
    fin_forall_cast_sl (P := fun h => ∃ tH,
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) h claimSort tH ∧
      semClaimTerm E eqs (instF σ' tH)) hhyps hps, hgoal⟩

omit E_sl C_sl in
private theorem weaken_mkFStrLit {Γ : Ctx (FSig T)} (tcs : FTerm Γ cplistSort) :
    OSLF.Binding.weaken (S := FSig T) (t := exprSort) (mkFStrLit tcs) =
      mkFStrLit (OSLF.Binding.weaken (S := FSig T) (t := exprSort) tcs) := by
  simp only [OSLF.Binding.weaken, mkFStrLit, rename, OSLF.Binding.renameArgs, OSLF.Binding.liftRen]; rfl

omit C_sl in
private theorem reads_const1_zero_eval {B : Frame (mm0Sig T)}
    {rm : RegMap T B} {Δ : Ctx (mm0Sig T)}
    {env_v : VarEnv (mm0Sig T) Δ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)
    {nm : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Δ exprSort}
    (hr : ReadsTerm rm env_v
      (.app (.app (.term 18) nm) (.app (.app (.term 14) (.term 8)) (.term 13))) exprSort t) :
    ∃ tnm, ReadsTerm rm env_v nm nameSort tnm ∧
      ∀ (ρ : GScope Δ) (c : Lean.Name), denName (instF σ' tnm) = SemName.embed c →
        EvalExpr ρ (instF σ' t) (.const c [.zero]) := by
  obtain ⟨tnm, tls, hnm, hls, hd⟩ := reads_constant σ' hr
  obtain ⟨tl, tr, hl, hrest, hcons⟩ := reads_cons σ' hls
  have hbase := reads_base σ' hl
  have hnil := reads_nil σ' hrest
  refine ⟨tnm, hnm, fun ρ c hc => ?_⟩
  rw [hd]
  have hlsEq : denLevels (instF σ' tls) = [.zero] := by rw [hcons, hbase, hnil]
  rw [← hlsEq]
  exact .constant hc

omit C_sl in
private theorem reads_type0_eval {B : Frame (mm0Sig T)}
    {rm : RegMap T B} {Δ : Ctx (mm0Sig T)}
    {env_v : VarEnv (mm0Sig T) Δ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Δ exprSort}
    (hr : ReadsTerm rm env_v (.app (.term 17) (.app (.term 10) (.term 8))) exprSort t)
    (ρ : GScope Δ) :
    EvalExpr ρ (instF σ' t) (.sort (.succ .zero)) := by
  obtain ⟨tl, hl, hd⟩ := reads_univ σ' hr
  obtain ⟨tb, hb, hsucc⟩ := reads_succ σ' hl
  have hbase := reads_base σ' hb
  rw [hd]
  have hEq : denLevel (instF σ' tl) = .succ .zero := by rw [hsucc, hbase]
  rw [← hEq]
  exact .univ

omit B_sl E_sl C_sl in
private theorem env_none_of_reg_sl {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {j s : Nat} {deps : Finset Nat} (harg : ax.arguments[j]? = some (.regular s deps)) :
    axEnv0 ax assign.bMap j = none := by
  have hjLt : j < ax.arguments.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at harg
  have hjNotBd : Kernel.Context.isBound ax.arguments j = false := by
    simp [Kernel.Context.isBound, harg]
  simp only [axEnv0, hjLt, ↓reduceIte]
  cases hlk : assign.bMap.lookup j with
  | none => exact hlk
  | some _ =>
      have hbd := assign.onlyBound j (by simp [hlk])
      unfold boundPositions at hbd
      have := (List.mem_filter.mp hbd).2
      rw [hjNotBd] at this; cases this

/-! ## Section 2: Soundness of All 16 New Axioms (`172..187`) -/

variable [S_sl : StrLitExtSemantics T]

theorem ax_172_wfst (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 172 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', tC, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨tp, _, hp, _, hP0⟩ := reads_wconj σ' E eqs hpr0
  obtain rfl := readsTerm_eq hreadC hp
  exact hgoal (hP0.mp hs0).1

theorem ax_173_wsnd (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 173 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', tC, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, tq, _, hq, hP0⟩ := reads_wconj σ' E eqs hpr0
  obtain rfl := readsTerm_eq hreadC hq
  exact hgoal (hP0.mp hs0).2

theorem ax_174_instStrLit (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 174 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, _, _, _, ha, hb, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨tcs1, hcs1, hd1⟩ := reads_strLit σ' ha
  obtain ⟨tcs2, hcs2, hd2⟩ := reads_strLit σ' hb
  obtain rfl := readsTerm_eq hcs1 hcs2
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hd1] at he
  have hEq : e = denStrLitExpr (instF σ' tcs1) :=
    EvalExpr.unique he (evalExpr_strLit (instF σ' tcs1))
  subst hEq; rw [hd2]
  have hInstL : ∀ ls, (denStrLitExpr (instF σ' tcs1)).instL ls = denStrLitExpr (instF σ' tcs1) := fun ls => by
    unfold denStrLitExpr; cases denCPList (instF σ' tcs1) <;> rfl
  rw [hInstL]
  exact evalExpr_strLit (instF σ' tcs1)

omit S_sl in
theorem ax_175_substStrLit (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 175 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, _, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, _, _, _, hl, hr, hC⟩ := reads_subst σ' E eqs hreadC
  obtain ⟨tcs1, hcs1, hd1⟩ := reads_strLit σ' hl
  obtain ⟨tcs0, hcs0, hd0⟩ := reads_strLit σ' hr
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (strLit_ax_bound_mem (by decide) hax (u := 0))
    (by rw [strLit_ax_arg_eq (by decide) hax 0]; rfl)
  obtain ⟨_, _, hwkCS, _⟩ := rvar_depth1_link hre σ' (ms := cplistSort)
    (by rw [strLit_ax_arg_eq (by decide) hax 2]; rfl) hx hcs0 hcs1
  have hcsEq := hwkCS (by decide) (strLit_ax_bound_mem (by decide) hax (u := 0))
  refine hgoal (hC.mpr ?_)
  exact hd0.trans ((subst0_weaken _ _).symm.trans
    (congrArg (subst0 _) ((hd1.trans (congrArg mkFStrLit hcsEq)).trans (weaken_mkFStrLit _).symm).symm))

omit S_sl in
theorem ax_176_alphaStrLit (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 176 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, _, ha, hb, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨tcs1, hcs1, hd1⟩ := reads_strLit σ' ha
  obtain ⟨tcs2, hcs2, hd2⟩ := reads_strLit σ' hb
  obtain rfl := readsTerm_eq hcs1 hcs2
  exact hgoal (hC.mpr (hd1.trans hd2.symm))

private theorem ax_177_hyp0_eq :
    (strLitAxOf 177).hypotheses[(⟨0, by decide⟩ : Fin (strLitAxOf 177).hypotheses.length)] =
      projOp bAddTermIdx [.var 0, projOp bposTermIdx [.var 1], encodeBnum 55296] := by
  decide +kernel

theorem ax_177_validCPLo (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 177 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨tc, hc, hC⟩ := reads_validCP σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  rw [ax_177_hyp0_eq] at hpr0
  simp only [projOp, bAddTermIdx, bposTermIdx, List.foldl] at hpr0
  obtain ⟨tc', td', t55296, hc', hd', h55296, hP0⟩ := reads_bAdd σ' E eqs hpr0
  obtain ⟨td, _, hbd⟩ := reads_bpos σ' hd'
  obtain rfl := readsTerm_eq hc hc'
  have hsum := hP0.mp hs0
  have hden55296 : denBnum (instF σ' t55296) = 55296 := readsTerm_encodeBnum_den σ' h55296
  have hpos := denPos_pos (instF σ' td)
  exact hgoal (hC.mpr (Or.inl (by omega)))

private theorem ax_178_hyp0_eq :
    (strLitAxOf 178).hypotheses[(⟨0, by decide⟩ : Fin (strLitAxOf 178).hypotheses.length)] =
      projOp bAddTermIdx [encodeBnum 57343, projOp bposTermIdx [.var 1], .var 0] := by
  decide +kernel

private theorem ax_178_hyp1_eq :
    (strLitAxOf 178).hypotheses[(⟨1, by decide⟩ : Fin (strLitAxOf 178).hypotheses.length)] =
      projOp bAddTermIdx [.var 0, projOp bposTermIdx [.var 2], encodeBnum 1114112] := by
  decide +kernel

theorem ax_178_validCPHi (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 178 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨tc, hc, hC⟩ := reads_validCP σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  rw [ax_178_hyp0_eq] at hpr0; rw [ax_178_hyp1_eq] at hpr1
  simp only [projOp, bAddTermIdx, bposTermIdx, List.foldl] at hpr0 hpr1
  obtain ⟨t57343, td1', tc1, h57343, hd1', hc1, hP0⟩ := reads_bAdd σ' E eqs hpr0
  obtain ⟨td1, _, hbd1⟩ := reads_bpos σ' hd1'
  obtain ⟨tc2, td2', t1114112, hc2, hd2', h1114112, hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain ⟨td2, _, hbd2⟩ := reads_bpos σ' hd2'
  obtain rfl := readsTerm_eq hc hc1
  obtain rfl := readsTerm_eq hc hc2
  have hsum0 := hP0.mp hs0
  have hsum1 := hP1.mp hs1
  have hden57343 : denBnum (instF σ' t57343) = 57343 := readsTerm_encodeBnum_den σ' h57343
  have hden1114112 : denBnum (instF σ' t1114112) = 1114112 := readsTerm_encodeBnum_den σ' h1114112
  have hpos1 := denPos_pos (instF σ' td1)
  have hpos2 := denPos_pos (instF σ' td2)
  exact hgoal (hC.mpr (Or.inr ⟨by omega, by omega⟩))

theorem ax_179_validCPsNil (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 179 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨tcs, hcs, hC⟩ := reads_validCPs σ' E eqs hreadC
  exact hgoal (hC.mpr ⟨[], reads_cpNil σ' hcs⟩)

theorem ax_180_validCPsCons (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 180 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨tccs, hccs, hC⟩ := reads_validCPs σ' E eqs hreadC
  obtain ⟨tc, tcs, hc, hcs, hden⟩ := reads_cpCons σ' hccs
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨tc0, hc0, hP0⟩ := reads_validCP σ' E eqs hpr0
  obtain ⟨tcs1, hcs1, hP1⟩ := reads_validCPs σ' E eqs hpr1
  obtain rfl := readsTerm_eq hc hc0
  obtain rfl := readsTerm_eq hcs hcs1
  have hval := hP0.mp hs0
  obtain ⟨chars, hchars⟩ := hP1.mp hs1
  refine hgoal (hC.mpr ⟨Char.ofNatAux (denBnum (instF σ' tc)) hval :: chars, ?_⟩)
  rw [hden]
  simp only [hval, ↓reduceDIte, hchars, Option.map_some]

theorem ax_181_charListNil (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 181 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨tcN, tcoN, tnN, tcsN, tcs, tcl, h1, _, h3, _, h5, h6, hC⟩ :=
    reads_charListOf σ' E eqs hreadC
  have hnil := reads_cpNil σ' h5
  obtain ⟨_, _, hnilE, hcharE, hdCl⟩ := reads_app σ' h6
  obtain ⟨tnN', h3', hevNil⟩ := reads_const1_zero_eval σ' hnilE
  obtain ⟨tcN', h1', hevChar⟩ := reads_const0_eval σ' hcharE
  obtain rfl := readsTerm_eq h3 h3'
  obtain rfl := readsTerm_eq h1 h1'
  refine hgoal (hC.mpr ⟨[], hnil, fun cN _ nN _ hc _ hn _ ρ => ?_⟩)
  rw [hdCl]
  exact .app (hevNil ρ nN hn) (hevChar ρ cN hc)

theorem ax_182_charListCons (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 182 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨tcN, tcoN, tnN, tcsN, tccs, tcl, h1, h2, h3, h4, h5, h6, hC⟩ :=
    reads_charListOf σ' E eqs hreadC
  obtain ⟨tc, tcs, hc, hcs, hden⟩ := reads_cpCons σ' h5
  obtain ⟨_, _, hconsCCh, hrestE, hdCl⟩ := reads_app σ' h6
  obtain ⟨_, _, hconsChar, hcharOfNatC, hdCCh⟩ := reads_app σ' hconsCCh
  obtain ⟨_, _, hconsE, hcharE, hdCC⟩ := reads_app σ' hconsChar
  obtain ⟨_, tnatLitE, hcharOfNatE, hnatLitE, hdChON⟩ := reads_app σ' hcharOfNatC
  obtain ⟨tcsN', h4', hevCons⟩ := reads_const1_zero_eval σ' hconsE
  obtain ⟨tcN', h1', hevChar⟩ := reads_const0_eval σ' hcharE
  obtain ⟨tcoN', h2', hevCharOfNat⟩ := reads_const0_eval σ' hcharOfNatE
  obtain ⟨tc', hc', hdNatLit⟩ := reads_natLit σ' hnatLitE
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨tc0, hc0, hP0⟩ := reads_validCP σ' E eqs hpr0
  obtain ⟨tcN1, tcoN1, tnN1, tcsN1, tcs1, trest1, h1_1, h2_1, h3_1, h4_1, h5_1, h6_1, hP1⟩ :=
    reads_charListOf σ' E eqs hpr1
  obtain rfl := readsTerm_eq h1 h1'; obtain rfl := readsTerm_eq h2 h2'
  obtain rfl := readsTerm_eq h4 h4'; obtain rfl := readsTerm_eq hc hc'
  obtain rfl := readsTerm_eq hc hc0; obtain rfl := readsTerm_eq h1 h1_1
  obtain rfl := readsTerm_eq h2 h2_1; obtain rfl := readsTerm_eq h3 h3_1
  obtain rfl := readsTerm_eq h4 h4_1; obtain rfl := readsTerm_eq hcs h5_1
  obtain rfl := readsTerm_eq hrestE h6_1
  have hval := hP0.mp hs0
  obtain ⟨chars, hchars, hevRest⟩ := hP1.mp hs1
  refine hgoal (hC.mpr ⟨Char.ofNatAux (denBnum (instF σ' tc)) hval :: chars, ?_,
    fun cN coN nN csN hcN hcoN hnN hcsN ρ => ?_⟩)
  · rw [hden]; simp only [hval, ↓reduceDIte, hchars, Option.map_some]
  · rw [hdCl, hdCCh, hdCC, hdChON]
    have hlit : EvalExpr ρ (instF σ' tnatLitE) (.lit (.natVal (Char.ofNatAux (denBnum (instF σ' tc)) hval).toNat)) := by
      rw [hdNatLit, char_ofNatAux_toNat]
      exact evalExpr_natLit (instF σ' tc)
    exact .app (.app (.app (hevCons ρ csN hcsN) (hevChar ρ cN hcN))
      (.app (hevCharOfNat ρ coN hcoN) hlit))
      (hevRest cN coN nN csN hcN hcoN hnN hcsN ρ)

private theorem ax_183_concl_eq :
    (strLitAxOf 183).conclusion =
      projOp isStrNamesTermIdx
        [encodeName Spec.stringName, encodeName Spec.stringOfListName,
         encodeName Spec.charName, encodeName Spec.charOfNatName,
         encodeName Spec.listName, encodeName Spec.listNilName,
         encodeName Spec.listConsName] := by
  decide +kernel

theorem ax_183_strNamesFixed (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 183 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  rw [ax_183_concl_eq] at hreadC
  simp only [projOp, isStrNamesTermIdx, List.foldl] at hreadC
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, hC⟩ :=
    reads_isStrNames σ' E eqs hreadC
  exact hgoal (hC.mpr ⟨
    reads_encodeName_den σ' h1, reads_encodeName_den σ' h2,
    reads_encodeName_den σ' h3, reads_encodeName_den σ' h4,
    reads_encodeName_den σ' h5, reads_encodeName_den σ' h6,
    reads_encodeName_den σ' h7⟩)

theorem ax_184_mkStrLit (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 184 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨regEntries, hre, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, tsN, tolN, tcN, tcoN, tlN, tnN, tcsN, hw, hstrR, hofLR, hchR, hchONR, hlstR, hnilR, hconsR, hC⟩ :=
    reads_isStrLit σ' E eqs hreadC
  -- Premise 0: `isStrNames`
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, hstr0, hofL0, hch0, hchON0, hlst0, hnil0, hcons0, hP0⟩ :=
    reads_isStrNames σ' E eqs hpr0
  obtain rfl := readsTerm_eq hstrR hstr0; obtain rfl := readsTerm_eq hofLR hofL0
  obtain rfl := readsTerm_eq hchR hch0; obtain rfl := readsTerm_eq hchONR hchON0
  obtain rfl := readsTerm_eq hlstR hlst0; obtain rfl := readsTerm_eq hnilR hnil0
  obtain rfl := readsTerm_eq hconsR hcons0
  obtain ⟨hdenStr, hdenOfL, hdenCh, hdenChON, hdenLst, hdenNil, hdenCons⟩ := hP0.mp hs0
  -- Premise 1: `natInduct`
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, hw1, hnatR, hzeroR, hsuccR, hP1⟩ := reads_natInduct σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw1
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP1.mp hs1
  -- Premise 2: `has E strN strU strTy`
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, _, hw2, hstr2, _, _, hP2⟩ := reads_has σ' E eqs hpr2
  obtain rfl := readsTerm_eq hw hw2; obtain rfl := readsTerm_eq hstrR hstr2
  obtain ⟨strNm, ciStr, hdenStr', hlkStr, hallStr, _⟩ := hP2.mp hs2
  have hStrNmEq : strNm = Spec.stringName := SemName.embed_injective (hdenStr'.symm.trans hdenStr)
  subst hStrNmEq
  -- Premise 3: `Nat.zero : Nat`
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hl3, hr3, hA3, hex3⟩ := extract_eq0 σ' hpr3 hs3
  obtain ⟨_, hzl3, hevZl3⟩ := reads_const0_eval σ' hl3
  obtain ⟨_, hzr3, hevZr3⟩ := reads_const0_eval σ' hr3
  obtain ⟨_, hna3, hevNa3⟩ := reads_const0_eval σ' hA3
  obtain rfl := readsTerm_eq hzeroR hzl3; obtain rfl := readsTerm_eq hzeroR hzr3
  obtain rfl := readsTerm_eq hnatR hna3
  have hzTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE :=
    hex3 (hevZl3 _ _ hdenZero) (hevZr3 _ _ hdenZero) (hevNa3 _ _ hdenNat)
  -- Premise 4: `Nat.succ : Nat → Nat`
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hl4, hr4, hA4, hex4⟩ := extract_eq0 σ' hpr4 hs4
  obtain ⟨_, hsl4, hevSl4⟩ := reads_const0_eval σ' hl4
  obtain ⟨_, hsr4, hevSr4⟩ := reads_const0_eval σ' hr4
  obtain rfl := readsTerm_eq hsuccR hsl4; obtain rfl := readsTerm_eq hsuccR hsr4
  obtain ⟨_, _, hA4d, hA4b, hdPi4⟩ := reads_pi σ' hA4
  obtain ⟨_, hn4d, hevN4d⟩ := reads_const0_eval σ' hA4d
  obtain ⟨_, hn4b, hevN4b⟩ := reads_const0_eval σ' hA4b
  obtain rfl := readsTerm_eq hnatR hn4d
  have hargNat : ax.arguments[6]? = some (.regular nameSortIdx ∅) := by
    rw [strLit_ax_arg_eq (by decide) hax 6]; rfl
  have hdenNat1 : denName (instF σ' _) = SemName.embed Spec.natName :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargNat
      (by simp [VarEnv.cons, env_none_of_reg_sl hargNat]) hnatR hn4b).trans hdenNat
  have hsTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE) :=
    hex4 (hevSl4 _ _ hdenSucc) (hevSr4 _ _ hdenSucc)
      (by rw [hdPi4]; exact .pi (hevN4d _ _ hdenNat) (hevN4b _ _ hdenNat1))
  -- Premise 5: `Char : Type`
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, _, _, hl5, hr5, hA5, hex5⟩ := extract_eq0 σ' hpr5 hs5
  obtain ⟨_, hcl5, hevCl5⟩ := reads_const0_eval σ' hl5
  obtain ⟨_, hcr5, hevCr5⟩ := reads_const0_eval σ' hr5
  obtain rfl := readsTerm_eq hchR hcl5; obtain rfl := readsTerm_eq hchR hcr5
  have hCharTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.charName []) (.const Spec.charName []) (.sort (.succ .zero)) :=
    hex5 (hevCl5 _ _ hdenCh) (hevCr5 _ _ hdenCh) (reads_type0_eval σ' hA5 _)
  -- Premise 6: `Char.ofNat : Nat → Char`
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, _, _, hl6, hr6, hA6, hex6⟩ := extract_eq0 σ' hpr6 hs6
  obtain ⟨_, hcol6, hevCol6⟩ := reads_const0_eval σ' hl6
  obtain ⟨_, hcor6, hevCor6⟩ := reads_const0_eval σ' hr6
  obtain rfl := readsTerm_eq hchONR hcol6; obtain rfl := readsTerm_eq hchONR hcor6
  obtain ⟨_, _, hA6d, hA6b, hdPi6⟩ := reads_pi σ' hA6
  obtain ⟨_, hn6d, hevN6d⟩ := reads_const0_eval σ' hA6d
  obtain ⟨_, hc6b, hevC6b⟩ := reads_const0_eval σ' hA6b
  obtain rfl := readsTerm_eq hnatR hn6d
  have hargCh : ax.arguments[11]? = some (.regular nameSortIdx ∅) := by
    rw [strLit_ax_arg_eq (by decide) hax 11]; rfl
  have hdenCh1 : denName (instF σ' _) = SemName.embed Spec.charName :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargCh
      (by simp [VarEnv.cons, env_none_of_reg_sl hargCh]) hchR hc6b).trans hdenCh
  have hCharOfNatTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.charOfNatName []) (.const Spec.charOfNatName [])
      (.forallE natE (.const Spec.charName [])) :=
    hex6 (hevCol6 _ _ hdenChON) (hevCor6 _ _ hdenChON)
      (by rw [hdPi6]; exact .pi (hevN6d _ _ hdenNat) (hevC6b _ _ hdenCh1))
  -- Premise 7: `List.nil.{0} : (α : Type) → List.{0} α`
  obtain ⟨_, hpr7, hs7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, _, _, hl7, hr7, hA7, hex7⟩ := extract_eq0 σ' hpr7 hs7
  obtain ⟨_, hnl7, hevNl7⟩ := reads_const1_zero_eval σ' hl7
  obtain ⟨_, hnr7, hevNr7⟩ := reads_const1_zero_eval σ' hr7
  obtain rfl := readsTerm_eq hnilR hnl7; obtain rfl := readsTerm_eq hnilR hnr7
  obtain ⟨_, _, hA7d, hA7b, hdPi7⟩ := reads_pi σ' hA7
  obtain ⟨_, _, hL7, hx7, hdApp7⟩ := reads_app σ' hA7b
  obtain ⟨_, hlst7, hevLst7⟩ := reads_const1_zero_eval σ' hL7
  have hargLst : ax.arguments[13]? = some (.regular nameSortIdx ∅) := by
    rw [strLit_ax_arg_eq (by decide) hax 13]; rfl
  have hdenLst1 : denName (instF σ' _) = SemName.embed Spec.listName :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargLst
      (by simp [VarEnv.cons, env_none_of_reg_sl hargLst]) hlstR hlst7).trans hdenLst
  obtain ⟨_, hvarX7⟩ := inst_reads_bvar hx7 (s' := exprSort) (v := .zero) (by simp [VarEnv.cons]) σ'
  change instF σ' _ = .var .zero at hvarX7
  have hNilTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.listNilName [.zero]) (.const Spec.listNilName [.zero])
      (.forallE (.sort (.succ .zero)) (.app (.const Spec.listName [.zero]) (.bvar 0))) :=
    hex7 (hevNl7 _ _ hdenNil) (hevNr7 _ _ hdenNil)
      (hdPi7.symm ▸ .pi (reads_type0_eval σ' hA7d _)
        (hdApp7.symm ▸ .app (hevLst7 _ _ hdenLst1) (hvarX7.symm ▸ .var rfl)))
  -- Premise 8: `List.cons.{0} : (α : Type) → α → List.{0} α → List.{0} α`
  obtain ⟨_, hpr8, hs8⟩ := hps ⟨8, by decide⟩
  obtain ⟨_, _, _, hl8, hr8, hA8, hex8⟩ := extract_eq0 σ' hpr8 hs8
  obtain ⟨_, hcsl8, hevCsl8⟩ := reads_const1_zero_eval σ' hl8
  obtain ⟨_, hcsr8, hevCsr8⟩ := reads_const1_zero_eval σ' hr8
  obtain rfl := readsTerm_eq hconsR hcsl8; obtain rfl := readsTerm_eq hconsR hcsr8
  obtain ⟨_, _, hA8d1, hA8b1, hdPi8_1⟩ := reads_pi σ' hA8
  obtain ⟨_, _, hA8d2, hA8b2, hdPi8_2⟩ := reads_pi σ' hA8b1
  obtain ⟨_, _, hA8d3, hA8b3, hdPi8_3⟩ := reads_pi σ' hA8b2
  obtain ⟨_, hvarX8_1⟩ := inst_reads_bvar hA8d2 (s' := exprSort) (v := .zero) (by simp [VarEnv.cons]) σ'
  change instF σ' _ = .var .zero at hvarX8_1
  obtain ⟨_, _, hL8d, hx8_2, hdApp8d⟩ := reads_app σ' hA8d3
  obtain ⟨_, hlst8d, hevLst8d⟩ := reads_const1_zero_eval σ' hL8d
  have hdenLst2 : denName (instF σ' _) = SemName.embed Spec.listName :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargLst
      (by simp [VarEnv.cons, env_none_of_reg_sl hargLst]) hlstR hlst8d).trans hdenLst
  obtain ⟨_, hvarX8_2⟩ := inst_reads_bvar hx8_2 (s' := exprSort) (v := .succ .zero) (by simp [VarEnv.cons]) σ'
  change instF σ' _ = .var (.succ .zero) at hvarX8_2
  obtain ⟨_, _, hL8b, hx8_3, hdApp8b⟩ := reads_app σ' hA8b3
  obtain ⟨_, hlst8b, hevLst8b⟩ := reads_const1_zero_eval σ' hL8b
  have hdenLst3 : denName (instF σ' _) = SemName.embed Spec.listName :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargLst
      (by simp [VarEnv.cons, env_none_of_reg_sl hargLst]) hlstR hlst8b).trans hdenLst
  obtain ⟨_, hvarX8_3⟩ := inst_reads_bvar hx8_3 (s' := exprSort) (v := .succ (.succ .zero)) (by simp [VarEnv.cons]) σ'
  change instF σ' _ = .var (.succ (.succ .zero)) at hvarX8_3
  have hConsTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.listConsName [.zero]) (.const Spec.listConsName [.zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0)
          (.forallE (.app (.const Spec.listName [.zero]) (.bvar 1))
            (.app (.const Spec.listName [.zero]) (.bvar 2))))) :=
    hex8 (hevCsl8 _ _ hdenCons) (hevCsr8 _ _ hdenCons)
      (hdPi8_1.symm ▸ .pi (reads_type0_eval σ' hA8d1 _)
        (hdPi8_2.symm ▸ .pi (hvarX8_1.symm ▸ .var rfl)
          (hdPi8_3.symm ▸ .pi
            (hdApp8d.symm ▸ .app (hevLst8d _ _ hdenLst2) (hvarX8_2.symm ▸ .var rfl))
            (hdApp8b.symm ▸ .app (hevLst8b _ _ hdenLst3) (hvarX8_3.symm ▸ .var rfl)))))
  -- Premise 9: `String.ofList : List.{0} Char → String`
  obtain ⟨_, hpr9, hs9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, _, _, hl9, hr9, hA9, hex9⟩ := extract_eq0 σ' hpr9 hs9
  obtain ⟨_, holl9, hevOll9⟩ := reads_const0_eval σ' hl9
  obtain ⟨_, holr9, hevOlr9⟩ := reads_const0_eval σ' hr9
  obtain rfl := readsTerm_eq hofLR holl9; obtain rfl := readsTerm_eq hofLR holr9
  obtain ⟨_, _, hA9d, hA9b, hdPi9⟩ := reads_pi σ' hA9
  obtain ⟨_, _, hL9, hC9, hdApp9⟩ := reads_app σ' hA9d
  obtain ⟨_, hlst9, hevLst9⟩ := reads_const1_zero_eval σ' hL9
  obtain ⟨_, hch9, hevCh9⟩ := reads_const0_eval σ' hC9
  obtain ⟨_, hstr9, hevStr9⟩ := reads_const0_eval σ' hA9b
  obtain rfl := readsTerm_eq hlstR hlst9; obtain rfl := readsTerm_eq hchR hch9
  have hargStr : ax.arguments[9]? = some (.regular nameSortIdx ∅) := by
    rw [strLit_ax_arg_eq (by decide) hax 9]; rfl
  have hdenStr1 : denName (instF σ' _) = SemName.embed Spec.stringName :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargStr
      (by simp [VarEnv.cons, env_none_of_reg_sl hargStr]) hstrR hstr9).trans hdenStr
  have hOfListTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.stringOfListName []) (.const Spec.stringOfListName [])
      (.forallE Spec.listCharTy (.const Spec.stringName [])) :=
    hex9 (hevOll9 _ _ hdenOfL) (hevOlr9 _ _ hdenOfL)
      (by rw [hdPi9]
          exact .pi (by rw [hdApp9]; exact .app (hevLst9 _ _ hdenLst) (hevCh9 _ _ hdenCh))
            (hevStr9 _ _ hdenStr1))
  exact hgoal (hC.mpr ⟨hdenStr, hdenOfL, hdenCh, hdenChON, hdenLst, hdenNil, hdenCons,
    mkStrLit_ready hwf hlkNat ⟨ciStr, hlkStr, hallStr⟩ hzTy hsTy
      hCharTy hCharOfNatTy hNilTy hConsTy hOfListTy⟩)

theorem ax_185_strLitRefl (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 185 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨tcs1, hcs1, hd1⟩ := reads_strLit σ' hrl
  obtain ⟨tcs2, hcs2, hd2⟩ := reads_strLit σ' hrr
  obtain ⟨tstr, hrstr, hevStr⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, _, hw0, hstr0, _, _, _, _, _, _, hP0⟩ := reads_isStrLit σ' E eqs hpr0
  obtain ⟨tcs0, hcs0, hP1⟩ := reads_validCPs σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrstr hstr0
  obtain rfl := readsTerm_eq hcs1 hcs2; obtain rfl := readsTerm_eq hcs1 hcs0
  obtain ⟨hdenStr, _, _, _, _, _, _, hReady⟩ := hP0.mp hs0
  obtain ⟨chars, hchars⟩ := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  have hExp := hReady (denNum (instF σ' tn)) ΓL (String.ofList chars)
  have hdenEq : denStrLitExpr (instF σ' tcs1) = .lit (.strVal (String.ofList chars)) := by
    simp only [denStrLitExpr, hchars]
  exact ⟨.lit (.strVal (String.ofList chars)), .lit (.strVal (String.ofList chars)),
    .const Spec.stringName [],
    by rw [hd1, ← hdenEq]; exact evalExpr_strLit _,
    by rw [hd2, ← hdenEq]; exact evalExpr_strLit _,
    hevStr ρ Spec.stringName hdenStr,
    .trans hExp (.symm hExp)⟩

theorem ax_186_strLitExpand (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 186 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨tcs, hcs, hdL⟩ := reads_strLit σ' hrl
  obtain ⟨_, _, hofLE, hclE, hdR⟩ := reads_app σ' hrr
  obtain ⟨tofL, hrofL, hevOfL⟩ := reads_const0_eval σ' hofLE
  obtain ⟨tstr, hrstr, hevStr⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, _, hw0, hstr0, hofL0, hch0, hchON0, _, hnil0, hcons0, hP0⟩ :=
    reads_isStrLit σ' E eqs hpr0
  obtain ⟨_, _, _, _, _, _, hch1, hchON1, hnil1, hcons1, hcs1, hcl1, hP1⟩ :=
    reads_charListOf σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrstr hstr0
  obtain rfl := readsTerm_eq hrofL hofL0; obtain rfl := readsTerm_eq hch0 hch1
  obtain rfl := readsTerm_eq hchON0 hchON1; obtain rfl := readsTerm_eq hnil0 hnil1
  obtain rfl := readsTerm_eq hcons0 hcons1; obtain rfl := readsTerm_eq hcs hcs1
  obtain rfl := readsTerm_eq hclE hcl1
  obtain ⟨hdenStr, hdenOfL, hdenCh, hdenChON, _, hdenNil, hdenCons, hReady⟩ := hP0.mp hs0
  obtain ⟨chars, hchars, hevCl⟩ := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  let s := String.ofList chars
  have hdenEq : denStrLitExpr (instF σ' tcs) = .lit (.strVal s) := by
    simp only [denStrLitExpr, hchars, s]
  have hclEq : charListExpr Spec.charName Spec.charOfNatName Spec.listNilName Spec.listConsName chars =
      Spec.charListToConstructor s.toList := by
    rw [charListExpr_spec, String.toList_ofList]
  exact ⟨.lit (.strVal s), Spec.strLitToConstructor s, .const Spec.stringName [],
    by rw [hdL, ← hdenEq]; exact evalExpr_strLit _,
    by rw [hdR]; exact .app (hevOfL ρ Spec.stringOfListName hdenOfL)
        (hclEq ▸ hevCl _ _ _ _ hdenCh hdenChON hdenNil hdenCons ρ),
    hevStr ρ Spec.stringName hdenStr,
    hReady (denNum (instF σ' tn)) ΓL s⟩

theorem ax_187_strLitExpandDirect (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 187 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackStrLitAxId (T := T) (by decide) hax ok σ hprems
  obtain ⟨_, tn, _, _, tr, _, hw, hn, hG, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨tcs, hcs, hdL⟩ := reads_strLit σ' hrl
  obtain ⟨_, _, hofLE, hclE, hdR⟩ := reads_app σ' hrr
  obtain ⟨tofL, hrofL, hevOfL⟩ := reads_const0_eval σ' hofLE
  obtain ⟨tstr, hrstr, hevStr⟩ := reads_const0_eval σ' hrA
  -- Premise 0: `isStrNames`
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, hstr0, hofL0, hch0, hchON0, _, hnil0, hcons0, hP0⟩ :=
    reads_isStrNames σ' E eqs hpr0
  -- Premise 1: `has E strN strU strTy`
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, hw1, hstr1, _, _, hP1⟩ := reads_has σ' E eqs hpr1
  -- Premise 2: `charListOf`
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, _, _, _, hch2, hchON2, hnil2, hcons2, hcs2, hcl2, hP2⟩ :=
    reads_charListOf σ' E eqs hpr2
  -- Premise 3: `eq E n G (app (constant ofListN nil) cl) (app (constant ofListN nil) cl) (constant strN nil)`
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw3, hn3, hG3, hrl3, hrr3, hrA3, hP3⟩ := reads_eq σ' E eqs hpr3
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hn hn3; obtain rfl := readsTerm_eq hG hG3
  obtain rfl := readsTerm_eq hrstr hstr0; obtain rfl := readsTerm_eq hrstr hstr1
  obtain rfl := readsTerm_eq hrofL hofL0; obtain rfl := readsTerm_eq hch0 hch2
  obtain rfl := readsTerm_eq hchON0 hchON2; obtain rfl := readsTerm_eq hnil0 hnil2
  obtain rfl := readsTerm_eq hcons0 hcons2; obtain rfl := readsTerm_eq hcs hcs2
  obtain rfl := readsTerm_eq hclE hcl2
  obtain rfl := readsTerm_eq hrr hrl3; obtain rfl := readsTerm_eq hrr hrr3
  obtain rfl := readsTerm_eq hrA hrA3
  obtain ⟨hdenStr, hdenOfL, hdenCh, hdenChON, _, hdenNil, hdenCons⟩ := hP0.mp hs0
  obtain ⟨strNm, ciStr, hdenStr', hlkStr, hallStr, _⟩ := hP1.mp hs1
  have hStrNmEq : strNm = Spec.stringName := SemName.embed_injective (hdenStr'.symm.trans hdenStr)
  subst hStrNmEq
  obtain ⟨chars, hchars, hevCl⟩ := hP2.mp hs2
  have hEqPrem := hP3.mp hs3
  refine hgoal (hC.mpr fun ΓL ρ hSc => ?_)
  let s := String.ofList chars
  have hdenEq : denStrLitExpr (instF σ' tcs) = .lit (.strVal s) := by
    simp only [denStrLitExpr, hchars, s]
  have hclEq : charListExpr Spec.charName Spec.charOfNatName Spec.listNilName Spec.listConsName chars =
      Spec.charListToConstructor s.toList := by
    rw [charListExpr_spec, String.toList_ofList]
  have hevExp : EvalExpr ρ (instF σ' tr) (Spec.strLitToConstructor s) := by
    rw [hdR]
    exact .app (hevOfL ρ Spec.stringOfListName hdenOfL)
      (hclEq ▸ hevCl _ _ _ _ hdenCh hdenChON hdenNil hdenCons ρ)
  obtain ⟨el₀, er₀, eA₀, hel₀, her₀, heA₀, hdefExp⟩ := hEqPrem ΓL ρ hSc
  cases EvalExpr.unique hel₀ hevExp
  cases EvalExpr.unique her₀ hevExp
  cases EvalExpr.unique heA₀ (hevStr ρ Spec.stringName hdenStr)
  exact ⟨.lit (.strVal s), Spec.strLitToConstructor s, .const Spec.stringName [],
    by rw [hdL, ← hdenEq]; exact evalExpr_strLit _,
    hevExp,
    hevStr ρ Spec.stringName hdenStr,
    .strLitDF rfl ⟨ciStr, hlkStr, hallStr⟩ hdefExp⟩

/-- All 16 new axioms (`172..187`) of `conj.mm0 + strlit.mm0` are sound in any `StrLitExtSemantics T`. -/
theorem strLit_axioms_sound (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    ∀ k : Fin 16, AxiomSoundAt T E eqs (172 + k.val)
  | ⟨0, _⟩ => ax_172_wfst E eqs
  | ⟨1, _⟩ => ax_173_wsnd E eqs
  | ⟨2, _⟩ => ax_174_instStrLit E eqs
  | ⟨3, _⟩ => ax_175_substStrLit E eqs
  | ⟨4, _⟩ => ax_176_alphaStrLit E eqs
  | ⟨5, _⟩ => ax_177_validCPLo E eqs
  | ⟨6, _⟩ => ax_178_validCPHi E eqs
  | ⟨7, _⟩ => ax_179_validCPsNil E eqs
  | ⟨8, _⟩ => ax_180_validCPsCons E eqs
  | ⟨9, _⟩ => ax_181_charListNil E eqs
  | ⟨10, _⟩ => ax_182_charListCons E eqs
  | ⟨11, _⟩ => ax_183_strNamesFixed E eqs
  | ⟨12, _⟩ => ax_184_mkStrLit E eqs hwf
  | ⟨13, _⟩ => ax_185_strLitRefl E eqs
  | ⟨14, _⟩ => ax_186_strLitExpand E eqs
  | ⟨15, _⟩ => ax_187_strLitExpandDirect E eqs
  | ⟨k + 16, hk⟩ => absurd hk (by omega)

end StrLitSoundGeneric

/-! ## Section 3: Unified `ProjRouteSound leanStrLitTheory (.compact maxNatLitInputDigits maxStrLen)` -/

theorem leanStrLit_exprSort_dummyAllowed : DummyAllowedVal leanStrLitTheory exprSortIdx := by
  refine ⟨{ pure := false, strict := false, provable := false, free := false }, ?_, rfl, rfl⟩
  decide

/-- **Unified `ProjRouteSound` instance for `strlit.mm0` (`.compact maxNatLitInputDigits maxStrLen`)**:
reuses `LeanProjAxiomSoundness.all_axioms_sound` for `0..108`,
`CompactNatLitSoundness.natLit_axioms_sound` for `109..171`, and
`strLit_axioms_sound` for `172..187` (ZERO copied proofs of axioms `0..171`). -/
instance strLitCompact_routeSound (maxStrLen : Nat) :
    ProjRouteSound leanStrLitTheory (.compact maxNatLitInputDigits maxStrLen) where
  tableWF_eq := leanStrLitTheory_tableWF
  exprSort_dummyAllowed := leanStrLit_exprSort_dummyAllowed
  evalNatLit _ {_} {_} σ' {_} {_} {_} {_} {_} hread := readsTerm_natLit_encodeBnum_eval σ' hread
  evalStrLit _ {_} {_} σ' {_} {_} {_} {_} {_} hread := readsTerm_strLit_encodeCPList_eval σ' hread
  allAxioms E eqs hwf id _ hfound := by
    by_cases h109 : id < 109
    · exact all_axioms_sound (T := leanStrLitTheory) E eqs ⟨id, h109⟩
    · by_cases h172 : id < 172
      · have hk : id = 109 + (id - 109) := by omega
        rw [hk]
        exact natLit_axioms_sound (T := leanStrLitTheory) E eqs hwf ⟨id - 109, by omega⟩
      · have h188 := leanStrLitTheory_thm_lt hfound
        have hk : id = 172 + (id - 172) := by omega
        rw [hk]
        exact strLit_axioms_sound E eqs hwf ⟨id - 172, by omega⟩
  natInductHyp _ E eqs {_} hΓw Δ {_} {_} {_} hnat hzero hsucc hread :=
    semClaimTerm_weakenBy_natInduct (T := leanStrLitTheory) hΓw Δ hnat hzero hsucc hread
  wconjHyp _ E eqs {_} _ Δ {_} {_} {_} {_} {_} hread :=
    semClaimTerm_weakenBy_wconj E eqs Δ hread

/-! ## Section 4: `Preterm.HasType` (`wconj`, `cplist`, `strLit`) & Unified Compact End-to-End Trust Theorem -/

private theorem foldWConjTree_checkHyp {mode : LitMode} {allowed : List Preterm}
    (hw : mode.supportsWConj = true) :
    ∀ {xs : List Preterm} {t : Preterm},
      (∀ f ∈ xs, checkProjDeclWorldHypWith mode allowed f = true) →
      foldWConjTree xs = some t →
      checkProjDeclWorldHypWith mode allowed t = true := by
  intro xs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      intro t hall hfold
      match xs, hn with
      | [], _ => simp [foldWConjTree] at hfold
      | [p], _ =>
          simp only [foldWConjTree, Option.some.injEq] at hfold; subst hfold
          exact hall p List.mem_cons_self
      | a :: b :: rest, hlen =>
          unfold foldWConjTree at hfold
          dsimp only at hfold
          set mid := (a :: b :: rest).length / 2
          cases hl : foldWConjTree ((a :: b :: rest).take mid) with
          | none => simp [hl] at hfold
          | some l =>
              cases hr : foldWConjTree ((a :: b :: rest).drop mid) with
              | none => simp [hl, hr] at hfold
              | some r =>
                  simp only [hl, hr, Option.some.injEq] at hfold; subst hfold
                  have hlt1 : ((a :: b :: rest).take mid).length < n := by
                    rw [List.length_take]; simp [mid] at hlen ⊢; omega
                  have hlt2 : ((a :: b :: rest).drop mid).length < n := by
                    rw [List.length_drop]; simp [mid] at hlen ⊢; omega
                  have hL := ih _ hlt1 rfl (fun f hf => hall f (List.mem_of_mem_take hf)) hl
                  have hR := ih _ hlt2 rfl (fun f hf => hall f (List.mem_of_mem_drop hf)) hr
                  simp only [projOp, List.foldl, checkProjDeclWorldHypWith, hw, beq_self_eq_true,
                    Bool.and_self, ↓reduceIte, hL, hR]

theorem checkProjDeclWorldFactsWith_packWorldFacts {mode : LitMode}
    {hist : List ProjAdmittedEntry} {rawFacts packed : List Preterm}
    (hraw : checkProjDeclWorldFactsWith mode hist rawFacts = true)
    (hpk : packWorldFacts mode rawFacts = .ok packed) :
    checkProjDeclWorldFactsWith mode hist packed = true := by
  unfold packWorldFacts at hpk
  split at hpk
  · cases hpk; exact hraw
  · split at hpk
    · rename_i hw
      cases hfold : foldWConjTree rawFacts with
      | none =>
          simp only [hfold, Except.ok.injEq] at hpk; subst hpk; rfl
      | some bundled =>
          simp only [hfold, Except.ok.injEq] at hpk; subst hpk
          unfold checkProjDeclWorldFactsWith at hraw ⊢
          simp only [List.all_cons, List.all_nil, Bool.and_true]
          exact foldWConjTree_checkHyp hw (List.all_eq_true.mp hraw) hfold
    · cases hpk

section StrLitHasTypeGeneric
variable {T : Theory}

private theorem termSig_lt93 (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {tid : Nat} {td : TermDecl} (hlt : tid < 93 := by decide)
    (h : leanStrLitTheory.termSignature tid = some td := by decide +kernel) :
    T.termSignature tid = some td :=
  (hTermExt tid hlt).trans h

private theorem foldWConjTree_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} :
    ∀ {xs : List Preterm} {t : Preterm},
      (∀ f ∈ xs, Preterm.HasType T.termSignature ctx f [] claimSortIdx) →
      foldWConjTree xs = some t →
      Preterm.HasType T.termSignature ctx t [] claimSortIdx := by
  intro xs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
      intro t hall hfold
      match xs, hn with
      | [], _ => simp [foldWConjTree] at hfold
      | [p], _ =>
          simp only [foldWConjTree, Option.some.injEq] at hfold; subst hfold
          exact hall p List.mem_cons_self
      | a :: b :: rest, hlen =>
          unfold foldWConjTree at hfold
          dsimp only at hfold
          set mid := (a :: b :: rest).length / 2
          cases hl : foldWConjTree ((a :: b :: rest).take mid) with
          | none => simp [hl] at hfold
          | some l =>
              cases hr : foldWConjTree ((a :: b :: rest).drop mid) with
              | none => simp [hl, hr] at hfold
              | some r =>
                  simp only [hl, hr, Option.some.injEq] at hfold; subst hfold
                  have hlt1 : ((a :: b :: rest).take mid).length < n := by
                    rw [List.length_take]; simp [mid] at hlen ⊢; omega
                  have hlt2 : ((a :: b :: rest).drop mid).length < n := by
                    rw [List.length_drop]; simp [mid] at hlen ⊢; omega
                  have hL := ih _ hlt1 rfl (fun f hf => hall f (List.mem_of_mem_take hf)) hl
                  have hR := ih _ hlt2 rfl (fun f hf => hall f (List.mem_of_mem_drop hf)) hr
                  exact .regular (.regular
                    (.term (termSig_lt93 hTermExt (tid := 84) (td :=
                      ⟨[.regular claimSortIdx ∅, .regular claimSortIdx ∅], claimSortIdx, ∅⟩)))
                    hL) hR

theorem slPackWorldFacts_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {mode : LitMode} {ctx : Kernel.Context}
    {rawFacts packed : List Preterm}
    (hall : ∀ f ∈ rawFacts, Preterm.HasType T.termSignature ctx f [] claimSortIdx)
    (hpk : packWorldFacts mode rawFacts = .ok packed) :
    ∀ p ∈ packed, Preterm.HasType T.termSignature ctx p [] claimSortIdx := by
  unfold packWorldFacts at hpk
  split at hpk
  · cases hpk; exact hall
  · split at hpk
    · cases hfold : foldWConjTree rawFacts with
      | none => simp only [hfold, Except.ok.injEq] at hpk; subst hpk; intro _ h; cases h
      | some bundled =>
          simp only [hfold, Except.ok.injEq] at hpk; subst hpk
          intro p hp
          rw [List.mem_singleton.mp hp]
          exact foldWConjTree_hasType hTermExt hall hfold
    · cases hpk

private theorem slHasType_num
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType T.termSignature ctx (num n) [] numSortIdx := by
  induction n with
  | zero => exact .term (termSig_lt93 hTermExt (tid := 0) (td := ⟨[], numSortIdx, ∅⟩))
  | succ n ih =>
      exact .regular (.term (termSig_lt93 hTermExt (tid := 1)
        (td := ⟨[.regular numSortIdx ∅], numSortIdx, ∅⟩))) ih

private theorem slHasType_word
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType T.termSignature ctx (word n) [] wordSortIdx := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [word]
          exact .term (termSig_lt93 hTermExt (tid := 2) (td := ⟨[], wordSortIdx, ∅⟩))
      | succ k =>
          rw [word]
          have hsub := ih ((k + 1) / 2) (by omega)
          split
          · exact .regular (.term (termSig_lt93 hTermExt (tid := 3)
              (td := ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩))) hsub
          · exact .regular (.term (termSig_lt93 hTermExt (tid := 4)
              (td := ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩))) hsub

private theorem slHasType_encodeName
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (n : Lean.Name) :
    Preterm.HasType T.termSignature ctx (encodeName n) [] nameSortIdx := by
  induction n with
  | anonymous => exact .term (termSig_lt93 hTermExt (tid := 5) (td := ⟨[], nameSortIdx, ∅⟩))
  | str p _ ih =>
      exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 6)
        (td := ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩))) ih)
        (slHasType_word hTermExt _)
  | num p _ ih =>
      exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 7)
        (td := ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩))) ih)
        (slHasType_word hTermExt _)

private theorem slHasType_level
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (l : VLevel) :
    Preterm.HasType T.termSignature ctx (level l) [] levelSortIdx := by
  induction l with
  | zero => exact .term (termSig_lt93 hTermExt (tid := 8) (td := ⟨[], levelSortIdx, ∅⟩))
  | param i =>
      exact .regular (.term (termSig_lt93 hTermExt (tid := 9)
        (td := ⟨[.regular numSortIdx ∅], levelSortIdx, ∅⟩))) (slHasType_num hTermExt i)
  | succ l ih =>
      exact .regular (.term (termSig_lt93 hTermExt (tid := 10)
        (td := ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩))) ih
  | max _ _ iha ihb =>
      exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 11)
        (td := ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩))) iha) ihb
  | imax _ _ iha ihb =>
      exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 12)
        (td := ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩))) iha) ihb

private theorem slHasType_levels
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (ls : List VLevel) :
    Preterm.HasType T.termSignature ctx (levels ls) [] levelsSortIdx := by
  induction ls with
  | nil => exact .term (termSig_lt93 hTermExt (tid := 13) (td := ⟨[], levelsSortIdx, ∅⟩))
  | cons l _ ih =>
      exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 14)
        (td := ⟨[.regular levelSortIdx ∅, .regular levelsSortIdx ∅], levelsSortIdx, ∅⟩)))
        (slHasType_level hTermExt l)) ih

private theorem slHasType_encodePos
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType T.termSignature ctx (encodePos n) [] posSortIdx := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold encodePos
      split
      · exact .term (termSig_lt93 hTermExt (tid := 59) (td := ⟨[], posSortIdx, ∅⟩))
      · rename_i hgt
        split
        · exact .regular (.term (termSig_lt93 hTermExt (tid := 60)
            (td := ⟨[.regular posSortIdx ∅], posSortIdx, ∅⟩))) (ih (n / 2) (by omega))
        · exact .regular (.term (termSig_lt93 hTermExt (tid := 61)
            (td := ⟨[.regular posSortIdx ∅], posSortIdx, ∅⟩))) (ih (n / 2) (by omega))

private theorem slHasType_encodeBnum
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType T.termSignature ctx (encodeBnum n) [] bnumSortIdx := by
  unfold encodeBnum
  split
  · exact .term (termSig_lt93 hTermExt (tid := 62) (td := ⟨[], bnumSortIdx, ∅⟩))
  · exact .regular (.term (termSig_lt93 hTermExt (tid := 63)
      (td := ⟨[.regular posSortIdx ∅], bnumSortIdx, ∅⟩))) (slHasType_encodePos hTermExt n)

private theorem slHasType_encodeCPList
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ctx : Kernel.Context} (cs : List Char) :
    Preterm.HasType T.termSignature ctx (encodeCPList cs) [] cplistSortIdx := by
  induction cs with
  | nil => exact .term (termSig_lt93 hTermExt (tid := 85) (td := ⟨[], cplistSortIdx, ∅⟩))
  | cons c _ ih =>
      exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 86)
        (td := ⟨[.regular bnumSortIdx ∅, .regular cplistSortIdx ∅], cplistSortIdx, ∅⟩)))
        (slHasType_encodeBnum hTermExt c.toNat)) ih

private theorem slHasType_world (base : Nat) :
    Preterm.HasType T.termSignature (pubCtx base) world [] worldSortIdx :=
  .var (binder := .regular worldSortIdx ∅) (pubCtx_zero base)

private theorem slApartTerm_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {maxStrLen base : Nat} :
    ∀ {e : Spec.Expr} {σ : Nat → Preterm} {d next n : Nat} {t : Preterm},
      (∀ i, i < d → Preterm.HasType T.termSignature (pubCtx base) (σ i) [] exprSortIdx) →
      e.ClosedN d →
      1 ≤ next →
      next + specBinderCount e ≤ base + 1 →
      projApartTermWith (.compact maxNatLitInputDigits maxStrLen) σ next e = some (t, n) →
      Preterm.HasType T.termSignature (pubCtx base) t [] exprSortIdx
  | .bvar i, _, _, _, _, _, hσ, hcl, _, _, h => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; exact hσ i hcl
  | .sort l, _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.term (termSig_lt93 hTermExt (tid := 17)
        (td := ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩))) (slHasType_level hTermExt l)
  | .const c ls, _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 18)
        (td := ⟨[.regular nameSortIdx ∅, .regular levelsSortIdx ∅], exprSortIdx, ∅⟩)))
        (slHasType_encodeName hTermExt c)) (slHasType_levels hTermExt ls)
  | .app f a, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hf : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) σ next f with
      | none => simp [hf] at h
      | some pf =>
          cases ha : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) σ next a with
          | none => simp [hf, ha] at h
          | some pa =>
              simp only [hf, ha, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              exact .regular (.regular (.term (termSig_lt93 hTermExt (tid := 19)
                (td := ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩)))
                (slApartTerm_hasType hTermExt hσ hcl.1 h1 (by simp [specBinderCount] at hbd; omega) hf))
                (slApartTerm_hasType hTermExt hσ hcl.2 h1 (by simp [specBinderCount] at hbd; omega) ha)
  | .lam A b, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hA : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) σ (next + 1) A with
      | none => simp [hA] at h
      | some pA =>
          cases hb : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) (bind (.var next) σ) (next + 1) b with
          | none => simp [hA, hb] at h
          | some pb =>
              simp only [hA, hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hnextLe : next ≤ base := by simp [specBinderCount] at hbd; omega
              have hxB := pubCtx_bound h1 hnextLe
              have hσ' : ∀ i, i < d + 1 →
                  Preterm.HasType T.termSignature (pubCtx base)
                    (bind (.var next) σ i) [] exprSortIdx := fun i hi => by
                cases i with
                | zero => exact .var (binder := .bound exprSortIdx) hxB
                | succ j => exact hσ j (by omega)
              exact .regular (.regular (.bound (.term (termSig_lt93 hTermExt (tid := 20)
                (td := ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}],
                  exprSortIdx, ∅⟩))) hxB)
                (slApartTerm_hasType hTermExt hσ hcl.1 (by omega) (by simp [specBinderCount] at hbd; omega) hA))
                (slApartTerm_hasType hTermExt hσ' hcl.2 (by omega) (by simp [specBinderCount] at hbd; omega) hb)
  | .forallE A b, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hA : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) σ (next + 1) A with
      | none => simp [hA] at h
      | some pA =>
          cases hb : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) (bind (.var next) σ) (next + 1) b with
          | none => simp [hA, hb] at h
          | some pb =>
              simp only [hA, hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hnextLe : next ≤ base := by simp [specBinderCount] at hbd; omega
              have hxB := pubCtx_bound h1 hnextLe
              have hσ' : ∀ i, i < d + 1 →
                  Preterm.HasType T.termSignature (pubCtx base)
                    (bind (.var next) σ i) [] exprSortIdx := fun i hi => by
                cases i with
                | zero => exact .var (binder := .bound exprSortIdx) hxB
                | succ j => exact hσ j (by omega)
              exact .regular (.regular (.bound (.term (termSig_lt93 hTermExt (tid := 21)
                (td := ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}],
                  exprSortIdx, ∅⟩))) hxB)
                (slApartTerm_hasType hTermExt hσ hcl.1 (by omega) (by simp [specBinderCount] at hbd; omega) hA))
                (slApartTerm_hasType hTermExt hσ' hcl.2 (by omega) (by simp [specBinderCount] at hbd; omega) hb)
  | .proj tn i s, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hs : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) σ next s with
      | none => simp [hs] at h
      | some ps =>
          rcases ps with ⟨ts, n1⟩
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact .regular (.regular (.regular (.term (termSig_lt93 hTermExt (tid := 45)
            (td := ⟨[.regular nameSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅],
              exprSortIdx, ∅⟩))) (slHasType_encodeName hTermExt tn)) (slHasType_num hTermExt i))
            (slApartTerm_hasType hTermExt (e := s) hσ hcl h1 (by simpa [specBinderCount] using hbd) hs)
  | .letE _ _ _, _, _, _, _, _, _, _, _, _, h => by simp [projApartTermWith] at h
  | .lit (.natVal n), _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTermWith, LitMode.allowsCompactNat, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.term (termSig_lt93 hTermExt (tid := 64)
        (td := ⟨[.regular bnumSortIdx ∅], exprSortIdx, ∅⟩))) (slHasType_encodeBnum hTermExt n)
  | .lit (.strVal s), _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTermWith, LitMode.allowsCompactStr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.term (termSig_lt93 hTermExt (tid := 87)
        (td := ⟨[.regular cplistSortIdx ∅], exprSortIdx, ∅⟩))) (slHasType_encodeCPList hTermExt s.toList)

private theorem slExprApart_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {maxStrLen base : Nat} {e : Spec.Expr} {t : Preterm}
    (hcl : e.ClosedN 0) (hbd : specBinderCount e ≤ base)
    (h : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) e = some t) :
    Preterm.HasType T.termSignature (pubCtx base) t [] exprSortIdx := by
  unfold projExprApartWith at h
  obtain ⟨⟨t', n'⟩, hpa, rfl⟩ := Option.map_eq_some_iff.mp h
  exact slApartTerm_hasType hTermExt (d := 0) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
    hcl le_rfl (by omega) hpa

private theorem slScopeApartAux_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {maxStrLen base H next : Nat} :
    ∀ {Γ : List Spec.Expr} {tG : Preterm} {n : Nat},
      SpecCtxClosed Γ →
      1 ≤ next →
      H + Γ.length < next →
      next + projScopeBinderCount Γ ≤ base + 1 →
      projScopeApartAuxWith (.compact maxNatLitInputDigits maxStrLen) H next Γ = some (tG, n) →
      Preterm.HasType T.termSignature (pubCtx base) tG [] scopeSortIdx
  | [], _, _, _, _, _, _, h => by
      simp only [projScopeApartAuxWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .term (termSig_lt93 hTermExt (tid := 15) (td := ⟨[], scopeSortIdx, ∅⟩))
  | A :: Γ, _, _, hΓ, h1, hlt, hbd, h => by
      simp only [projScopeApartAuxWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hG : projScopeApartAuxWith (.compact maxNatLitInputDigits maxStrLen) H next Γ with
      | none => simp [hG] at h
      | some pG =>
          cases hA : projApartTermWith (.compact maxNatLitInputDigits maxStrLen)
              (projScopeVarSubst H Γ.length) next A with
          | none => simp [hG, hA] at h
          | some pA =>
              simp only [hG, hA, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have htG := slScopeApartAux_hasType hTermExt (base := base) hΓ.2 h1 (by simp at hlt; omega)
                (by simp only [projScopeBinderCount] at hbd; omega) hG
              have hvarLe : H + Γ.length + 1 ≤ base := by
                simp only [List.length_cons] at hlt
                simp only [projScopeBinderCount] at hbd
                omega
              have htVar : Preterm.HasType T.termSignature (pubCtx base)
                  (.var (H + Γ.length + 1)) [] exprSortIdx :=
                .var (binder := .bound exprSortIdx) (pubCtx_bound (by omega) hvarLe)
              have hσ : ∀ i, i < Γ.length →
                  Preterm.HasType T.termSignature (pubCtx base)
                    (projScopeVarSubst H Γ.length i) [] exprSortIdx := fun i hi =>
                .var (binder := .bound exprSortIdx) (pubCtx_bound (by omega) (by omega))
              have htA := slApartTerm_hasType hTermExt hσ hΓ.1 h1
                (by simp only [projScopeBinderCount] at hbd; omega) hA
              exact .regular (.regular (.regular (.term (termSig_lt93 hTermExt (tid := 16)
                (td := ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                  scopeSortIdx, ∅⟩))) htG) htVar) htA

private theorem slJudgmentApart_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {maxStrLen base U : Nat} {l r A : Spec.Expr} {pt : Preterm}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : specBinderCount l ≤ base) (hbr : specBinderCount r ≤ base)
    (hbA : specBinderCount A ≤ base)
    (h : projJudgmentApartWith (.compact maxNatLitInputDigits maxStrLen) U l r A = some pt) :
    Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx := by
  simp only [projJudgmentApartWith, Bind.bind, Option.bind, Pure.pure] at h
  cases htl : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) l with
  | none => simp [htl] at h
  | some tl =>
      cases htr : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) r with
      | none => simp [htl, htr] at h
      | some tr =>
          cases htA : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) A with
          | none => simp [htl, htr, htA] at h
          | some tA =>
              simp only [htl, htr, htA, Option.some.injEq] at h; subst h
              exact .regular (.regular (.regular (.regular (.regular (.regular
                (.term (termSig_lt93 hTermExt (tid := 43)
                  (td := ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
                    .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                    claimSortIdx, ∅⟩)))
                (slHasType_world base))
                (slHasType_num hTermExt U))
                (.term (termSig_lt93 hTermExt (tid := 15) (td := ⟨[], scopeSortIdx, ∅⟩))))
                (slExprApart_hasType hTermExt hl hbl htl))
                (slExprApart_hasType hTermExt hr hbr htr))
                (slExprApart_hasType hTermExt hA hbA htA)

private theorem slJudgmentApartInScope_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {maxStrLen base U H : Nat}
    {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbd : projScopeJudgmentBound H Γ l r A ≤ base)
    (h : projJudgmentApartInScopeWith (.compact maxNatLitInputDigits maxStrLen) U H Γ l r A = some pt) :
    Preterm.HasType T.termSignature (pubCtx base) pt [] claimSortIdx := by
  simp only [projJudgmentApartInScopeWith, projScopeApartWith, projExprApartInScopeWith,
    Bind.bind, Option.bind, Pure.pure] at h
  cases hG : projScopeApartAuxWith (.compact maxNatLitInputDigits maxStrLen) H (H + Γ.length + 1) Γ with
  | none => simp [hG] at h
  | some pG =>
      cases hl' : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) l with
      | none => simp [hG, hl'] at h
      | some pl =>
          cases hr' : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) r with
          | none => simp [hG, hl', hr'] at h
          | some pr =>
              cases hA' : projApartTermWith (.compact maxNatLitInputDigits maxStrLen) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) A with
              | none => simp [hG, hl', hr', hA'] at h
              | some pA =>
                  simp only [hG, hl', hr', hA', Option.map_some, Option.some.injEq] at h; subst h
                  unfold projScopeJudgmentBound at hbd
                  have hσ : ∀ i, i < Γ.length →
                      Preterm.HasType T.termSignature (pubCtx base)
                        (projScopeVarSubst H Γ.length i) [] exprSortIdx := fun i hi =>
                    .var (binder := .bound exprSortIdx) (pubCtx_bound (by omega) (by omega))
                  exact .regular (.regular (.regular (.regular (.regular (.regular
                    (.term (termSig_lt93 hTermExt (tid := 43)
                      (td := ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
                        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                        claimSortIdx, ∅⟩)))
                    (slHasType_world base))
                    (slHasType_num hTermExt U))
                    (slScopeApartAux_hasType hTermExt hΓ (by omega) (by omega) (by omega) hG))
                    (slApartTerm_hasType hTermExt hσ hl (by omega) (by omega) hl'))
                    (slApartTerm_hasType hTermExt hσ hr (by omega) (by omega) hr'))
                    (slApartTerm_hasType hTermExt hσ hA (by omega) (by omega) hA')

private theorem foldl_max_ge_sl {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: xs, init => by
      have ih := foldl_max_ge_sl f xs (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
      · exact ih.2 y htl

private theorem slEntry_facts_hasType
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {maxStrLen base : Nat} {e : ProjAdmittedEntry}
    (hsc : projEntryScoped e = true)
    (hst : ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos)
    (hbd : e.binderBound ≤ base) :
    ∀ f ∈ e.factsWith (.compact maxNatLitInputDigits maxStrLen),
      Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx := by
  let b1 : Nat := e.constInfos.foldl (fun acc ci =>
    let bT := max acc (specBinderCount ci.type)
    match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) 0
  let b2 : Nat := e.equations.foldl (fun acc df =>
    max acc (max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))) b1
  have hb1_fold : ∀ (xs : List Spec.ConstInfo) (init : Nat),
      init ≤ xs.foldl (fun acc ci =>
        let bT := max acc (specBinderCount ci.type)
        match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) init ∧
      ∀ ci ∈ xs,
        specBinderCount ci.type ≤ xs.foldl (fun acc ci =>
          let bT := max acc (specBinderCount ci.type)
          match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) init ∧
        ∀ v, ci.deltaValue? = some v → specBinderCount v ≤ xs.foldl (fun acc ci =>
          let bT := max acc (specBinderCount ci.type)
          match ci.deltaValue? with | some v => max bT (specBinderCount v) | none => bT) init := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a as ih =>
        intro init
        let step := match a.deltaValue? with
          | some v => max (max init (specBinderCount a.type)) (specBinderCount v)
          | none => max init (specBinderCount a.type)
        have hstep_init : init ≤ step := by
          dsimp only [step]
          cases a.deltaValue? with
          | none => exact Nat.le_max_left _ _
          | some _ => exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        have hstep_ty : specBinderCount a.type ≤ step := by
          dsimp only [step]
          cases a.deltaValue? with
          | none => exact Nat.le_max_right _ _
          | some _ => exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hstep_val : ∀ v, a.deltaValue? = some v → specBinderCount v ≤ step := by
          intro v hv; dsimp only [step]; rw [hv]; exact Nat.le_max_right _ _
        have hih := ih step
        refine ⟨Nat.le_trans hstep_init hih.1, fun ci hci => ?_⟩
        rcases List.mem_cons.mp hci with rfl | htl
        · exact ⟨Nat.le_trans hstep_ty hih.1, fun v hv => Nat.le_trans (hstep_val v hv) hih.1⟩
        · exact hih.2 ci htl
  have hb1_le_b2 : b1 ≤ b2 :=
    (foldl_max_ge_sl (fun df : Spec.Equation =>
      max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))
      e.equations b1).1
  have hb2_le_bd : b2 ≤ e.binderBound :=
    (foldl_max_ge_sl (fun r : StructInfoRecord => specBinderCount r.ctorTy) e.structInfos b2).1
  have hb1 : ∀ ci ∈ e.constInfos,
      specBinderCount ci.type ≤ e.binderBound ∧
      ∀ v, ci.deltaValue? = some v → specBinderCount v ≤ e.binderBound := fun ci hci => by
    have hci' := (hb1_fold e.constInfos 0).2 ci hci
    exact ⟨Nat.le_trans hci'.1 (Nat.le_trans hb1_le_b2 hb2_le_bd),
      fun v hv => Nat.le_trans (hci'.2 v hv) (Nat.le_trans hb1_le_b2 hb2_le_bd)⟩
  have hb2 : ∀ df ∈ e.equations,
      specBinderCount df.lhs ≤ e.binderBound ∧
      specBinderCount df.rhs ≤ e.binderBound ∧
      specBinderCount df.type ≤ e.binderBound := fun df hdf => by
    have hge2 := (foldl_max_ge_sl (fun df : Spec.Equation =>
      max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))
      e.equations b1).2 df hdf
    have hall := Nat.le_trans hge2 hb2_le_bd
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hall,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hall),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hall)⟩
  have hb3 : ∀ r ∈ e.structInfos, specBinderCount r.ctorTy ≤ e.binderBound := fun r hr =>
    (foldl_max_ge_sl (fun r : StructInfoRecord => specBinderCount r.ctorTy) e.structInfos b2).2 r hr
  simp only [projEntryScoped, Bool.and_eq_true, List.all_eq_true] at hsc
  intro f hf
  unfold ProjAdmittedEntry.factsWith at hf
  simp only [List.mem_append] at hf
  rcases hf with (((hHas | hDelta) | hExtra) | hStruct) | hNatFact
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hHas
    split at hres
    · simp only [projHasApartWith, Bind.bind, Option.bind, Pure.pure] at hres
      cases htA : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) ci.type with
      | none => simp [htA] at hres
      | some tA =>
          simp only [htA, Option.some.injEq] at hres; subst hres
          have hciSc := hsc.1 ci hci
          simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff] at hciSc
          exact .regular (.regular (.regular (.regular
            (.term (termSig_lt93 hTermExt (tid := 40)
              (td := ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular numSortIdx ∅,
                .regular exprSortIdx ∅], claimSortIdx, ∅⟩)))
            (slHasType_world base))
            (slHasType_encodeName hTermExt ci.name))
            (slHasType_num hTermExt ci.uvars))
            (slExprApart_hasType hTermExt hciSc.1.1 (Nat.le_trans (hb1 ci hci).1 hbd) htA)
    · cases hres
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hDelta
    split at hres
    · cases hv : ci.deltaValue? with
      | none => simp [hv] at hres
      | some v =>
          simp only [hv, projEquationApartWith, Bind.bind, Option.bind, Pure.pure] at hres
          cases htl : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) (.const ci.name (VLevel.params ci.uvars)) with
          | none => simp [htl] at hres
          | some tl =>
              cases htr : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) v with
              | none => simp [htl, htr] at hres
              | some tr =>
                  cases htT : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) ci.type with
                  | none => simp [htl, htr, htT] at hres
                  | some tT =>
                      simp only [htl, htr, htT, Option.some.injEq] at hres; subst hres
                      have hciSc := hsc.1 ci hci
                      simp only [hv, specScopedAt, Bool.and_eq_true, specClosedN_iff] at hciSc
                      exact .regular (.regular (.regular (.regular (.regular
                        (.term (termSig_lt93 hTermExt (tid := 41)
                          (td := ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅,
                            .regular exprSortIdx ∅, .regular exprSortIdx ∅,
                            .regular exprSortIdx ∅], claimSortIdx, ∅⟩)))
                        (slHasType_world base))
                        (slHasType_num hTermExt ci.uvars))
                        (slExprApart_hasType hTermExt
                          (show (Spec.Expr.const ci.name (VLevel.params ci.uvars)).ClosedN 0 from trivial)
                          (Nat.zero_le _) htl))
                        (slExprApart_hasType hTermExt hciSc.2.1 (Nat.le_trans ((hb1 ci hci).2 v hv) hbd) htr))
                        (slExprApart_hasType hTermExt hciSc.1.1 (Nat.le_trans (hb1 ci hci).1 hbd) htT)
    · cases hres
  · obtain ⟨df, hdf, hres⟩ := List.mem_filterMap.mp hExtra
    split at hres
    · simp only [projEquationApartWith, Bind.bind, Option.bind, Pure.pure] at hres
      cases htl : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) df.lhs with
      | none => simp [htl] at hres
      | some tl =>
          cases htr : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) df.rhs with
          | none => simp [htl, htr] at hres
          | some tr =>
              cases htT : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) df.type with
              | none => simp [htl, htr, htT] at hres
              | some tT =>
                  simp only [htl, htr, htT, Option.some.injEq] at hres; subst hres
                  have hdfSc := hsc.2 df hdf
                  simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff] at hdfSc
                  have hbdEq := hb2 df hdf
                  exact .regular (.regular (.regular (.regular (.regular
                    (.term (termSig_lt93 hTermExt (tid := 41)
                      (td := ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅,
                        .regular exprSortIdx ∅, .regular exprSortIdx ∅,
                        .regular exprSortIdx ∅], claimSortIdx, ∅⟩)))
                    (slHasType_world base))
                    (slHasType_num hTermExt df.uvars))
                    (slExprApart_hasType hTermExt hdfSc.1.1.1 (Nat.le_trans hbdEq.1 hbd) htl))
                    (slExprApart_hasType hTermExt hdfSc.1.2.1 (Nat.le_trans hbdEq.2.1 hbd) htr))
                    (slExprApart_hasType hTermExt hdfSc.2.1 (Nat.le_trans hbdEq.2.2 hbd) htT)
    · cases hres
  · obtain ⟨r, hr, hrf⟩ := List.mem_flatMap.mp hStruct
    unfold StructInfoRecord.factsWith at hrf
    simp only [List.mem_append] at hrf
    rcases hrf with hSI | hSEI
    · cases hsf : r.structInfoFactWith? (.compact maxNatLitInputDigits maxStrLen) with
      | none => simp [hsf] at hSI
      | some f' =>
          simp only [hsf, List.mem_singleton] at hSI; subst hSI
          simp only [StructInfoRecord.structInfoFactWith?, projStructInfoApartWith,
            Bind.bind, Option.bind, Pure.pure] at hsf
          cases htC : projExprApartWith (.compact maxNatLitInputDigits maxStrLen) r.ctorTy with
          | none => simp [htC] at hsf
          | some tC =>
              simp only [htC, Option.some.injEq] at hsf; subst hsf
              obtain ⟨_, ⟨_, _, _, _, _, hCtorMem⟩⟩ := hst r hr
              have hCtorSc := hsc.1 _ hCtorMem
              simp only [specScopedAt, Spec.ConstInfo.type, Bool.and_eq_true, specClosedN_iff] at hCtorSc
              exact .regular (.regular (.regular (.regular (.regular (.regular (.regular (.regular
                (.regular
                (.term (termSig_lt93 hTermExt (tid := 52)
                  (td := ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
                    .regular numSortIdx ∅, .regular numSortIdx ∅, .regular numSortIdx ∅,
                    .regular numSortIdx ∅, .regular exprSortIdx ∅, .regular levelSortIdx ∅],
                    claimSortIdx, ∅⟩)))
                (slHasType_world base))
                (slHasType_encodeName hTermExt r.tn))
                (slHasType_encodeName hTermExt r.ctor))
                (slHasType_num hTermExt r.nL))
                (slHasType_num hTermExt r.nP))
                (slHasType_num hTermExt r.nI))
                (slHasType_num hTermExt r.nF))
                (slExprApart_hasType hTermExt hCtorSc.1.1 (Nat.le_trans (hb3 r hr) hbd) htC))
                (slHasType_level hTermExt r.lT)
    · cases hsef : r.structEtaInfoFact? with
      | none => simp [hsef] at hSEI
      | some f' =>
          simp only [hsef, List.mem_singleton] at hSEI; subst hSEI
          unfold StructInfoRecord.structEtaInfoFact? at hsef
          split at hsef
          · cases hsef
            exact .regular (.regular (.regular (.regular (.regular (.regular
              (.term (termSig_lt93 hTermExt (tid := 53)
                (td := ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
                  .regular numSortIdx ∅, .regular numSortIdx ∅, .regular numSortIdx ∅],
                  claimSortIdx, ∅⟩)))
              (slHasType_world base))
              (slHasType_encodeName hTermExt r.tn))
              (slHasType_encodeName hTermExt r.ctor))
              (slHasType_num hTermExt r.nL))
              (slHasType_num hTermExt r.nP))
              (slHasType_num hTermExt r.nF)
          · cases hsef
  · split at hNatFact
    · simp only [List.mem_singleton] at hNatFact; subst hNatFact
      exact .regular (.regular (.regular (.regular
        (.term (termSig_lt93 hTermExt (tid := 75)
          (td := ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
            .regular nameSortIdx ∅], claimSortIdx, ∅⟩)))
        (slHasType_world base))
        (slHasType_encodeName hTermExt Spec.natName))
        (slHasType_encodeName hTermExt Spec.natZeroName))
        (slHasType_encodeName hTermExt Spec.natSuccName)
    · cases hNatFact

end StrLitHasTypeGeneric

private theorem slApartTerm_isSome_of_targetOk {maxStrLen : Nat} :
    ∀ {e : Spec.Expr} (σ : Nat → Preterm) (next : Nat),
      specNoLet e = true →
      (projApartTermWith (.compact maxNatLitInputDigits maxStrLen) σ next e).isSome = true
  | .bvar _, _, _, _ => rfl
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, σ, next, h => by
      simp only [specNoLet, Bool.and_eq_true] at h
      obtain ⟨pf, hf⟩ := Option.isSome_iff_exists.mp (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) σ next h.1)
      obtain ⟨pa, ha⟩ := Option.isSome_iff_exists.mp (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) σ next h.2)
      simp [projApartTermWith, hf, ha]
  | .lam A b, σ, next, h => by
      simp only [specNoLet, Bool.and_eq_true] at h
      obtain ⟨pA, hA⟩ := Option.isSome_iff_exists.mp (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) σ (next + 1) h.1)
      obtain ⟨pb, hb⟩ := Option.isSome_iff_exists.mp (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) (bind (.var next) σ) (next + 1) h.2)
      simp [projApartTermWith, hA, hb]
  | .forallE A b, σ, next, h => by
      simp only [specNoLet, Bool.and_eq_true] at h
      obtain ⟨pA, hA⟩ := Option.isSome_iff_exists.mp (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) σ (next + 1) h.1)
      obtain ⟨pb, hb⟩ := Option.isSome_iff_exists.mp (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) (bind (.var next) σ) (next + 1) h.2)
      simp [projApartTermWith, hA, hb]
  | .proj _ _ s, σ, next, h => by
      simp only [specNoLet] at h
      obtain ⟨ps, hs⟩ := Option.isSome_iff_exists.mp (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) σ next h)
      simp [projApartTermWith, hs]
  | .letE _ _ _, _, _, h => by simp [specNoLet] at h
  | .lit (.natVal _), _, _, _ => rfl
  | .lit (.strVal _), _, _, _ => rfl

private theorem mem_mapM_zipIdx_sl {α β ε : Type} {f : α × Nat → Except ε β} :
    ∀ {xs : List α} {k : Nat} {ys : List β},
      (xs.zipIdx k).mapM f = .ok ys →
      ∀ x ∈ xs, ∃ idx y, y ∈ ys ∧ f (x, idx) = .ok y
  | [], _, _, h, _, hx => by cases hx
  | a :: as, k, ys, h, x, hx => by
      simp only [List.zipIdx_cons, List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases hfa : f (a, k) with
      | error _ => simp [hfa] at h
      | ok y =>
          cases hrest : (as.zipIdx (k + 1)).mapM f with
          | error _ => simp [hfa, hrest] at h
          | ok rs =>
              simp only [hfa, hrest, Except.ok.injEq] at h; subst h
              rcases List.mem_cons.mp hx with rfl | htl
              · exact ⟨k, y, List.mem_cons_self, hfa⟩
              · obtain ⟨idx, y', hy', hfy'⟩ := mem_mapM_zipIdx_sl hrest x htl
                exact ⟨idx, y', List.mem_cons_of_mem _ hy', hfy'⟩

/-- Compact-mode declaration validity (unified over any compact `LitMode`): every main judgment AND
every `let` obligation holds in `Spec.TypedHasType true .strictNeverZero`, AND whenever a declaration
satisfies `mode.targetOk` (i.e., `let`-free, retaining arbitrary `Nat` literals for `.compactNat` and
both `Nat` and `String` literals for `.compact`), its checked expressions ARE verbatim
`rawType.asWritten` and `rawValue.asWritten`. -/
def CompactLitDeclValid (mode : LitMode) (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (d : ArenaProjDeclM mode) : Prop :=
  (∀ ob ∈ d.letObligations,
    Spec.TypedHasType true .strictNeverZero E eqs ob.uvars .safe
      (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type) ∧
  match d with
  | .thm t =>
      Spec.TypedHasType true .strictNeverZero E eqs t.levelParams.length .safe [] t.type (.sort .zero) ∧
      Spec.TypedHasType true .strictNeverZero E eqs t.levelParams.length .safe [] t.value t.type ∧
      (mode.targetOk t.rawType.asWritten = true → t.type = t.rawType.asWritten) ∧
      (mode.targetOk t.rawValue.asWritten = true → t.value = t.rawValue.asWritten)
  | .defn dfn =>
      Spec.TypedHasType true .strictNeverZero E eqs dfn.levelParams.length .safe [] dfn.value dfn.type ∧
      (mode.targetOk dfn.rawType.asWritten = true → dfn.type = dfn.rawType.asWritten) ∧
      (mode.targetOk dfn.rawValue.asWritten = true → dfn.value = dfn.rawValue.asWritten)
  | .axm a =>
      (∃ ℓ : VLevel, Spec.TypedHasType true .strictNeverZero E eqs a.levelParams.length .safe [] a.type (.sort ℓ)) ∧
      (mode.targetOk a.rawType.asWritten = true → a.type = a.rawType.asWritten)
  | .induct _ => True
  | .quot _ => True

private theorem compactStr_asWritten_eq {maxStrLen U : Nat} {target : Spec.Expr}
    (raw : SpecRawExprM (.compact maxNatLitInputDigits maxStrLen) U target)
    (hnoLet : specNoLet raw.asWritten = true) :
    target = raw.asWritten := by
  have h1 : raw.asWritten = raw.expr := raw.expand_eq
  exact raw.zeta_eq.symm.trans (by rw [← h1]; exact specZeta_of_noLet hnoLet)

/-- Generic per-declaration trust theorem given a verified prefix invariant `ProjHistoryInv prior`,
statement membership `s ∈ ss`, and formal MMB replay `checked`. Shared by both legacy `BlockMap`
(`shipped_mmb_replay_compact_asWritten_end_to_end_generic`) and unified ordinary/mutual/nested
`SpecBlockMap` (`NestedInductSoundness`). -/
theorem shipped_mmb_replay_compact_stmt_generic
    {T : Theory} {maxStrLen : Nat}
    [ProjRouteSound T (.compact maxNatLitInputDigits maxStrLen)]
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {ruleCount : Nat}
    {vOf : BlockMap}
    {prior : List ProjAdmittedEntry}
    {d : ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen)}
    {s : PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen)}
    {ss : List (PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (hInv : ProjHistoryInv prior)
    (hsMem : s ∈ ss)
    (hmk : match d with
      | .induct _ | .quot _ => True
      | _ => mkPublicProjDeclStatementWith (.compact maxNatLitInputDigits maxStrLen) vOf prior d = .ok s)
    (checked : ProofEncoding.readExport? T ruleCount file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    CompactLitDeclValid (.compact maxNatLitInputDigits maxStrLen)
      (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d := by
  have hwf := hInv.toSpecEnvWF
  have hCitedPackedOk : ∀ (cited : List ProjAdmittedEntry) (base : Nat) (packed : List Preterm),
      (∀ e ∈ cited, e ∈ prior) →
      (∀ e ∈ cited, e.binderBound ≤ base) →
      packWorldFacts (.compact maxNatLitInputDigits maxStrLen)
        (cited.flatMap (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen))) = .ok packed →
      checkProjDeclWorldFactsWith (.compact maxNatLitInputDigits maxStrLen) prior packed = true ∧
      ∀ f ∈ packed,
        Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx := by
    intro cited base packed hsub hbd hpk
    have hrawLic : checkProjDeclWorldFactsWith (.compact maxNatLitInputDigits maxStrLen) prior
        (cited.flatMap (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen))) = true :=
      checkProjDeclWorldFactsWith_of_subset hsub
    have hrawHt : ∀ f ∈ cited.flatMap (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen)),
        Preterm.HasType T.termSignature (pubCtx base) f [] claimSortIdx := by
      intro f hf
      obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
      exact slEntry_facts_hasType hTermExt (hInv.entriesScoped e (hsub e he))
        (hInv.structSound e (hsub e he)) (hbd e he) f hfe
    exact ⟨checkProjDeclWorldFactsWith_packWorldFacts hrawLic hpk, slPackWorldFacts_hasType hTermExt hrawHt hpk⟩
  have hLetClaimsTyped : ∀ (U : Nat) (lbl : String)
      (lcs : List (ProjLetClaimM (.compact maxNatLitInputDigits maxStrLen))),
      ((d.letObligations.zipIdx).mapM fun (ob, i) => mkProjLetClaimWith prior U lbl i ob) = .ok lcs →
      (∀ lc ∈ lcs, (⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩ : TheoremDecl) ∈
        publicProjDeclTheoremDeclsWithLevelsM ss axLevels) →
      (∀ ob ∈ d.letObligations, ob.uvars = U) →
      ∀ ob ∈ d.letObligations,
        Spec.TypedHasType true .strictNeverZero
          (specEnvOfProjHistory prior) (specEqsOfProjHistory prior)
          ob.uvars .safe (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type := by
    intro U lbl lcs hlcs hmemAll huv ob hob
    rw [huv ob hob]
    obtain ⟨idx, lc, hlcMem, hmkLc⟩ := mem_mapM_zipIdx_sl hlcs ob hob
    simp only [mkProjLetClaimWith, Bind.bind, Except.bind, Pure.pure, Except.pure,
      MonadExcept.throw, MonadExceptOf.throw, throwThe] at hmkLc
    cases hconcl : projLetClaimConclusionWith U (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob with
    | none => simp [hconcl] at hmkLc
    | some pt =>
        simp only [hconcl] at hmkLc
        cases hpk : packWorldFacts (.compact maxNatLitInputDigits maxStrLen)
            ((citedProjLetAdmittedWith prior ob).flatMap
              (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen))) with
        | error _ => simp [hpk] at hmkLc
        | ok pfacts =>
            simp only [hpk, Except.ok.injEq] at hmkLc; subst hmkLc
            have hsub : ∀ e ∈ citedProjLetAdmittedWith prior ob, e ∈ prior := fun e he =>
              List.mem_reverse.mp (collectCitedProjRevWith_subset _ _ (List.mem_reverse.mp he))
            have hfb_le : ∀ e ∈ citedProjLetAdmittedWith prior ob,
                e.binderBound ≤ projLetFactsBound (citedProjLetAdmittedWith prior ob) :=
              (foldl_max_ge_sl ProjAdmittedEntry.binderBound (citedProjLetAdmittedWith prior ob) 0).2
            have hbound_ge : projLetFactsBound (citedProjLetAdmittedWith prior ob) ≤
                projLetClaimBound (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob := by
              unfold projLetClaimBound projScopeJudgmentBound; omega
            obtain ⟨hlic, hht⟩ := hCitedPackedOk (citedProjLetAdmittedWith prior ob)
              (projLetClaimBound (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob) pfacts
              hsub (fun e he => Nat.le_trans (hfb_le e he) hbound_ge) hpk
            have hct := slJudgmentApartInScope_hasType hTermExt ob.ctxClosed ob.valClosed ob.valClosed
              ob.typeClosed le_rfl hconcl
            have hH : projLetFactsBound (citedProjLetAdmittedWith prior ob) + ob.ctx.length ≤
                projLetClaimBound (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob := by
              unfold projLetClaimBound projScopeJudgmentBound; omega
            exact shipped_mmb_replay_route_let_core (T := T)
              (mode := .compact maxNatLitInputDigits maxStrLen)
              hInv.nodup hInv.structSound hwf checked (hmemAll _ hlcMem) hlic hht hct hH
              ob.ctxClosed ob.valClosed ob.valClosed ob.typeClosed hconcl
  have hCollectUvars : ∀ (U : Nat) (Δ : SpecZetaCtx) (hΔc : SpecZetaCtxClosed Δ)
      (hΔl : SpecZetaCtxLevelWF U Δ)
      (hΔn : SpecZetaCtxTargetOk (.compact maxNatLitInputDigits maxStrLen) Δ)
      (e : Spec.Expr) (hcl : e.ClosedN Δ.length) (hlw : e.LevelWF U)
      (hnl : (LitMode.compact maxNatLitInputDigits maxStrLen).allowsLit e = true)
      (ob : ProjLetObligationM (.compact maxNatLitInputDigits maxStrLen)),
      ob ∈ collectSpecLetObligationsM (.compact maxNatLitInputDigits maxStrLen) U Δ hΔc hΔl hΔn e hcl hlw hnl →
      ob.uvars = U := by
    intro U Δ hΔc hΔl hΔn e
    induction e generalizing Δ with
    | bvar _ => intro _ _ _ _ h; simp [collectSpecLetObligationsM] at h
    | sort _ => intro _ _ _ _ h; simp [collectSpecLetObligationsM] at h
    | const _ _ => intro _ _ _ _ h; simp [collectSpecLetObligationsM] at h
    | lit _ => intro _ _ _ _ h; simp [collectSpecLetObligationsM] at h
    | app f a ihf iha =>
        intro hcl hlw hnl ob h
        simp only [collectSpecLetObligationsM, List.mem_append] at h
        rcases h with hL | hR
        · exact ihf Δ hΔc hΔl hΔn hcl.1 hlw.1 rfl ob hL
        · exact iha Δ hΔc hΔl hΔn hcl.2 hlw.2 rfl ob hR
    | lam A b ihA ihb =>
        intro hcl hlw hnl ob h
        simp only [collectSpecLetObligationsM, List.mem_append] at h
        rcases h with hL | hR
        · exact ihA Δ hΔc hΔl hΔn hcl.1 hlw.1 rfl ob hL
        · exact ihb (.vlam (specZetaEnv Δ A) :: Δ) _ _ _ hcl.2 hlw.2 rfl ob hR
    | forallE A b ihA ihb =>
        intro hcl hlw hnl ob h
        simp only [collectSpecLetObligationsM, List.mem_append] at h
        rcases h with hL | hR
        · exact ihA Δ hΔc hΔl hΔn hcl.1 hlw.1 rfl ob hL
        · exact ihb (.vlam (specZetaEnv Δ A) :: Δ) _ _ _ hcl.2 hlw.2 rfl ob hR
    | letE ty val body ihty ihval ihbody =>
        intro hcl hlw hnl ob h
        simp only [collectSpecLetObligationsM, List.mem_append, List.mem_singleton] at h
        rcases h with ((hTy | hVal) | rfl) | hBody
        · exact ihty Δ hΔc hΔl hΔn hcl.1 hlw.1 rfl ob hTy
        · exact ihval Δ hΔc hΔl hΔn hcl.2.1 hlw.2.1 rfl ob hVal
        · rfl
        · exact ihbody (.vlet (specZetaEnv Δ ty) (specZetaEnv Δ val) :: Δ) _ _ _ hcl.2.2 hlw.2.2 rfl ob hBody
    | proj _ _ s ihs =>
        intro hcl hlw hnl ob h
        exact ihs Δ hΔc hΔl hΔn hcl hlw rfl ob h
  cases d with
  | induct _ => exact ⟨(fun _ h => nomatch h), trivial⟩
  | quot _ => exact ⟨(fun _ h => nomatch h), trivial⟩
  | thm t =>
      dsimp only at hmk
      simp only [mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure,
        MonadExcept.throw, MonadExceptOf.throw, throwThe] at hmk
      cases hlbl : projMM0LabelWith (.compact maxNatLitInputDigits maxStrLen) t.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hconcl : projJudgmentApartWith (.compact maxNatLitInputDigits maxStrLen) t.levelParams.length t.value t.value t.type with
          | none => simp [hconcl] at hmk
          | some concl =>
              cases hform : projJudgmentApartWith (.compact maxNatLitInputDigits maxStrLen) t.levelParams.length t.type t.type (.sort .zero) with
              | none => simp [hconcl, hform] at hmk
              | some formConcl =>
                  cases hlcs : ((ArenaProjDeclM.thm t).letObligations.zipIdx.mapM fun (ob, i) =>
                      mkProjLetClaimWith prior t.levelParams.length lbl i ob) with
                  | error _ => simp [hconcl, hform, hlcs] at hmk
                  | ok lcs =>
                      simp only [hconcl, hform, hlcs] at hmk
                      cases hpkV : packWorldFacts (.compact maxNatLitInputDigits maxStrLen)
                          ((citedProjAdmittedWith prior (.thm t)).flatMap
                            (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen))) with
                      | error _ => simp [hpkV] at hmk
                      | ok vfacts =>
                          simp only [hpkV] at hmk
                          cases hpkF : packWorldFacts (.compact maxNatLitInputDigits maxStrLen)
                              ((citedProjTypeAdmittedWith prior (.thm t)).flatMap
                                (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen))) with
                          | error _ => simp [hpkF] at hmk
                          | ok ffacts =>
                              have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevelsM s axLevels,
                                  td ∈ publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                                fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                              simp only [hpkF, Except.ok.injEq] at hmk
                              rw [← hmk] at hInExp
                              have hUvars : ∀ ob ∈ (ArenaProjDeclM.thm t).letObligations, ob.uvars = t.levelParams.length := by
                                intro ob hob
                                simp only [ArenaProjDeclM.letObligations, List.mem_append] at hob
                                rcases hob with h1 | h2
                                · exact hCollectUvars _ [] trivial trivial trivial _ _ _ _ ob h1
                                · exact hCollectUvars _ [] trivial trivial trivial _ _ _ _ ob h2
                              have hLetTyped := hLetClaimsTyped t.levelParams.length lbl lcs hlcs
                                (fun lc hlc => hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevelsM]
                                  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))))
                                hUvars
                              have hfSub : ∀ e ∈ citedProjTypeAdmittedWith prior (.thm t), e ∈ prior := fun e he =>
                                List.mem_reverse.mp (collectCitedProjRevWith_subset _ _ (List.mem_reverse.mp he))
                              have hfBd := foldl_max_ge_sl ProjAdmittedEntry.binderBound
                                (citedProjTypeAdmittedWith prior (.thm t)) (specBinderCount t.type)
                              obtain ⟨hfLic, hfHt⟩ := hCitedPackedOk _ _ ffacts hfSub hfBd.2 hpkF
                              have hfCt := slJudgmentApart_hasType hTermExt t.typeClosed t.typeClosed
                                (show (Spec.Expr.sort .zero).ClosedN 0 from trivial)
                                hfBd.1 hfBd.1 (Nat.zero_le _) hform
                              have hfMem : (⟨pubCtx _, _, formConcl⟩ : TheoremDecl) ∈
                                  publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                                hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevelsM]
                                  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                              have hForm := shipped_mmb_replay_route_core (T := T)
                                (mode := .compact maxNatLitInputDigits maxStrLen) (A := .sort .zero)
                                hInv.nodup hInv.structSound hwf checked hfMem hfLic hfHt hfCt
                                t.typeClosed t.typeClosed trivial hform
                              have hvSub : ∀ e ∈ citedProjAdmittedWith prior (.thm t), e ∈ prior := fun e he =>
                                List.mem_reverse.mp (collectCitedProjRevWith_subset _ _ (List.mem_reverse.mp he))
                              have hvBd := foldl_max_ge_sl ProjAdmittedEntry.binderBound
                                (citedProjAdmittedWith prior (.thm t)) (projDeclBinderBase (.thm t))
                              obtain ⟨hvLic, hvHt⟩ := hCitedPackedOk _ _ vfacts hvSub hvBd.2 hpkV
                              have hbv : specBinderCount t.value ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hvBd.1
                              have hbt : specBinderCount t.type ≤ _ := Nat.le_trans (Nat.le_max_right _ _) hvBd.1
                              have hvCt := slJudgmentApart_hasType hTermExt t.valueClosed t.valueClosed t.typeClosed
                                hbv hbv hbt hconcl
                              have hvMem : (⟨pubCtx _, _, concl⟩ : TheoremDecl) ∈
                                  publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                                hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevelsM]
                                  exact List.mem_append_right _ List.mem_cons_self)
                              have hVal := shipped_mmb_replay_route_core (T := T)
                                (mode := .compact maxNatLitInputDigits maxStrLen)
                                hInv.nodup hInv.structSound hwf checked hvMem hvLic hvHt hvCt
                                t.valueClosed t.valueClosed t.typeClosed hconcl
                              exact ⟨hLetTyped, hForm, hVal,
                                compactStr_asWritten_eq t.rawType, compactStr_asWritten_eq t.rawValue⟩
  | defn dfn =>
      dsimp only at hmk
      simp only [mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure,
        MonadExcept.throw, MonadExceptOf.throw, throwThe] at hmk
      cases hlbl : projMM0LabelWith (.compact maxNatLitInputDigits maxStrLen) dfn.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hconcl : projJudgmentApartWith (.compact maxNatLitInputDigits maxStrLen) dfn.levelParams.length dfn.value dfn.value dfn.type with
          | none => simp [hconcl] at hmk
          | some concl =>
              cases hlcs : ((ArenaProjDeclM.defn dfn).letObligations.zipIdx.mapM fun (ob, i) =>
                  mkProjLetClaimWith prior dfn.levelParams.length lbl i ob) with
              | error _ => simp [hconcl, hlcs] at hmk
              | ok lcs =>
                  simp only [hconcl, hlcs] at hmk
                  cases hpkV : packWorldFacts (.compact maxNatLitInputDigits maxStrLen)
                      ((citedProjAdmittedWith prior (.defn dfn)).flatMap
                        (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen))) with
                  | error _ => simp [hpkV] at hmk
                  | ok vfacts =>
                      have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevelsM s axLevels,
                          td ∈ publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                        fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                      simp only [hpkV, Except.ok.injEq] at hmk
                      rw [← hmk] at hInExp
                      have hUvars : ∀ ob ∈ (ArenaProjDeclM.defn dfn).letObligations, ob.uvars = dfn.levelParams.length := by
                        intro ob hob
                        simp only [ArenaProjDeclM.letObligations, List.mem_append] at hob
                        rcases hob with h1 | h2
                        · exact hCollectUvars _ [] trivial trivial trivial _ _ _ _ ob h1
                        · exact hCollectUvars _ [] trivial trivial trivial _ _ _ _ ob h2
                      have hLetTyped := hLetClaimsTyped dfn.levelParams.length lbl lcs hlcs
                        (fun lc hlc => hInExp _ (by
                          simp only [projDeclTheoremDeclsWithLevelsM]
                          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩))))
                        hUvars
                      have hvSub : ∀ e ∈ citedProjAdmittedWith prior (.defn dfn), e ∈ prior := fun e he =>
                        List.mem_reverse.mp (collectCitedProjRevWith_subset _ _ (List.mem_reverse.mp he))
                      have hvBd := foldl_max_ge_sl ProjAdmittedEntry.binderBound
                        (citedProjAdmittedWith prior (.defn dfn)) (projDeclBinderBase (.defn dfn))
                      obtain ⟨hvLic, hvHt⟩ := hCitedPackedOk _ _ vfacts hvSub hvBd.2 hpkV
                      have hbv : specBinderCount dfn.value ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hvBd.1
                      have hbt : specBinderCount dfn.type ≤ _ := Nat.le_trans (Nat.le_max_right _ _) hvBd.1
                      have hvCt := slJudgmentApart_hasType hTermExt dfn.valueClosed dfn.valueClosed dfn.typeClosed
                        hbv hbv hbt hconcl
                      have hvMem : (⟨pubCtx _, _, concl⟩ : TheoremDecl) ∈
                          publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                        hInExp _ (by
                          simp only [projDeclTheoremDeclsWithLevelsM]
                          exact List.mem_append_right _ List.mem_cons_self)
                      have hVal := shipped_mmb_replay_route_core (T := T)
                        (mode := .compact maxNatLitInputDigits maxStrLen)
                        hInv.nodup hInv.structSound hwf checked hvMem hvLic hvHt hvCt
                        dfn.valueClosed dfn.valueClosed dfn.typeClosed hconcl
                      exact ⟨hLetTyped, hVal,
                        compactStr_asWritten_eq dfn.rawType, compactStr_asWritten_eq dfn.rawValue⟩
  | axm a =>
      dsimp only at hmk
      simp only [mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure] at hmk
      cases hlbl : projMM0LabelWith (.compact maxNatLitInputDigits maxStrLen) a.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hlcs : ((ArenaProjDeclM.axm a).letObligations.zipIdx.mapM fun (ob, i) =>
              mkProjLetClaimWith prior a.levelParams.length lbl i ob) with
          | error _ => simp [hlcs] at hmk
          | ok lcs =>
              simp only [hlcs] at hmk
              cases hpkA : packWorldFacts (.compact maxNatLitInputDigits maxStrLen)
                  ((citedProjAdmittedWith prior (.axm a)).flatMap
                    (ProjAdmittedEntry.factsWith (.compact maxNatLitInputDigits maxStrLen))) with
              | error _ => simp [hpkA] at hmk
              | ok afacts =>
                  have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevelsM s axLevels,
                      td ∈ publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                    fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                  simp only [hpkA, Except.ok.injEq] at hmk
                  rw [← hmk] at hInExp
                  have hUvars : ∀ ob ∈ (ArenaProjDeclM.axm a).letObligations, ob.uvars = a.levelParams.length := fun ob hob =>
                    hCollectUvars _ [] trivial trivial trivial _ _ _ _ ob hob
                  have hLetTyped := hLetClaimsTyped a.levelParams.length lbl lcs hlcs
                    (fun lc hlc => hInExp _ (by
                      simp only [projDeclTheoremDeclsWithLevelsM]
                      exact List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩)))
                    hUvars
                  have hTypeTargetOk : specNoLet a.type = true := by
                    rw [← a.rawType.zeta_eq]
                    exact specZetaEnv_targetOk (mode := .compact maxNatLitInputDigits maxStrLen) (Δ := []) trivial a.rawType.noLit
                  obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.mp
                    (slApartTerm_isSome_of_targetOk (maxStrLen := maxStrLen) (fun _ => .var 1) 1 hTypeTargetOk)
                  have hconcl : projAxiomFormationWith? a (axLevels a.name) =
                      some (op .eq [world, num a.levelParams.length, op .empty [],
                        pa.1, pa.1, op .univ [level (axLevels a.name)]]) := by
                    simp [projAxiomFormationWith?, projJudgmentApartWith, projExprApartWith, projApartTermWith, hpa]
                  have haSub : ∀ e ∈ citedProjAdmittedWith prior (.axm a), e ∈ prior := fun e he =>
                    List.mem_reverse.mp (collectCitedProjRevWith_subset _ _ (List.mem_reverse.mp he))
                  have haBd := foldl_max_ge_sl ProjAdmittedEntry.binderBound
                    (citedProjAdmittedWith prior (.axm a)) (projDeclBinderBase (.axm a))
                  obtain ⟨haLic, haHt⟩ := hCitedPackedOk _ _ afacts haSub haBd.2 hpkA
                  have haCt := slJudgmentApart_hasType hTermExt a.typeClosed a.typeClosed
                    (show (Spec.Expr.sort (axLevels a.name)).ClosedN 0 from trivial)
                    haBd.1 haBd.1 (Nat.zero_le _) hconcl
                  have haMem : (⟨pubCtx _, _, op .eq [world, num a.levelParams.length, op .empty [],
                      pa.1, pa.1, op .univ [level (axLevels a.name)]]⟩ : TheoremDecl) ∈
                      publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                    hInExp _ (by
                      simp only [projDeclTheoremDeclsWithLevelsM, hconcl]
                      exact List.mem_append_right _ List.mem_cons_self)
                  have hForm := shipped_mmb_replay_route_core (T := T)
                    (mode := .compact maxNatLitInputDigits maxStrLen) (A := .sort (axLevels a.name))
                    hInv.nodup hInv.structSound hwf checked haMem haLic haHt haCt
                    a.typeClosed a.typeClosed trivial hconcl
                  exact ⟨hLetTyped, ⟨axLevels a.name, hForm⟩, compactStr_asWritten_eq a.rawType⟩

/-- Generic end-to-end trust theorem for ANY `T : Theory` extending `leanStrLitTheory`'s first
93 term signatures with a `ProjRouteSound T (.compact maxNatLitInputDigits maxStrLen)` instance
(reused verbatim by `leanStrLitTheory` and `leanNatOpsTheory` with ZERO duplicated proof steps). -/
theorem shipped_mmb_replay_compact_asWritten_end_to_end_generic
    {T : Theory} {maxStrLen : Nat}
    [ProjRouteSound T (.compact maxNatLitInputDigits maxStrLen)]
    (hTermExt : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i)
    {specBytes : List UInt8} {specDecls : List ProofDeclaration} {ruleCount : Nat}
    (hSpec : specVerifyBytes? specBytes specDecls = some T)
    {vOf : BlockMap}
    {earlier later : List (ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen))}
    {d : ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen)}
    {ss : List (PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildProjDeclStatementsWith (.compact maxNatLitInputDigits maxStrLen) vOf (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? T ruleCount file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? specBytes specDecls = some T ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactLitDeclValid (.compact maxNatLitInputDigits maxStrLen)
        (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d := by
  obtain ⟨prior, s, hPrior, hInv, hmk, hsMem, _⟩ := buildProjDeclStatementsWith_split built
  have hwf := hInv.toSpecEnvWF
  refine ⟨hSpec, prior, hPrior, hInv.nodup, hwf, (SpecEnvWF.toEnvClosed hwf),
    shipped_mmb_replay_compact_stmt_generic (vOf := vOf) hTermExt axLevels hInv hsMem
      (by cases d with | induct _ | quot _ => trivial | thm _ | defn _ | axm _ => exact hmk) checked⟩

/-- **End-to-End Trust Theorem for `conj.mm0` + `strlit.mm0` (`.compact maxNatLitInputDigits maxStrLen`)**:
takes ONLY the statement builder result `built` and the formalized MMB replay `checked`
(ZERO external `SpecEnvWF`, `EnvClosed`, `Nodup`, or `structSound` premises!), supporting BOTH direct
world-fact hypotheses (`≤ 200`) and deterministic balanced `wconj`-bundled trees (`> 200`), and certifies:
1. Byte-verified `strlit.mm0` specification (`leanStrLitTheory_verified`),
2. Well-formed, duplicate-free prior history `prior` (`SpecEnvWF` & `EnvClosed`),
3. Direct `Spec.TypedHasType true .strictNeverZero` on `d.type`/`d.value` AND verbatim
   `rawType.asWritten`/`rawValue.asWritten` for every `let`-free declaration with arbitrary
   `Nat` AND `String` literals, PLUS scoped `Spec.TypedHasType` for every `let` obligation. -/
theorem shipped_mmb_replay_strLit_asWritten_end_to_end
    {maxStrLen : Nat}
    {vOf : BlockMap}
    {earlier later : List (ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen))}
    {d : ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen)}
    {ss : List (PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildProjDeclStatementsWith (.compact maxNatLitInputDigits maxStrLen) vOf (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanStrLitTheory strLitRuleNames.size file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? leanStrLitBytes leanStrLitDecls = some leanStrLitTheory ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactLitDeclValid (.compact maxNatLitInputDigits maxStrLen)
        (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d :=
  shipped_mmb_replay_compact_asWritten_end_to_end_generic
    (T := leanStrLitTheory) (fun _ _ => rfl) leanStrLitTheory_verified axLevels built checked

/-- Discriminant over the two compact literal MM0 bases (`natlit.mm0` and `strlit.mm0`). -/
inductive CompactLitTarget where
  | natLit
  | strLit (maxStrLen : Nat)

def CompactLitTarget.mode : CompactLitTarget → LitMode
  | .natLit => .compactNat maxNatLitInputDigits
  | .strLit maxStrLen => .compact maxNatLitInputDigits maxStrLen

def CompactLitTarget.theory : CompactLitTarget → Theory
  | .natLit => leanNatLitTheory
  | .strLit _ => leanStrLitTheory

def CompactLitTarget.bytes : CompactLitTarget → List UInt8
  | .natLit => leanNatLitBytes
  | .strLit _ => leanStrLitBytes

def CompactLitTarget.decls : CompactLitTarget → List ProofDeclaration
  | .natLit => leanNatLitDecls
  | .strLit _ => leanStrLitDecls

def CompactLitTarget.ruleCount : CompactLitTarget → Nat
  | .natLit => natLitRuleNames.size
  | .strLit _ => strLitRuleNames.size

/-- **Unified End-to-End Compact Literal Trust Theorem** covering BOTH `natlit.mm0` (`.compactNat`)
and `conj.mm0 + strlit.mm0` (`.compact`) in one single theorem statement with ZERO external
`SpecEnvWF` / `EnvClosed` / `Nodup` / `structSound` premises. -/
theorem shipped_mmb_replay_lit_asWritten_end_to_end
    (tgt : CompactLitTarget)
    {vOf : BlockMap}
    {earlier later : List (ArenaProjDeclM tgt.mode)}
    {d : ArenaProjDeclM tgt.mode}
    {ss : List (PublicProjDeclStatementM tgt.mode)}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildProjDeclStatementsWith tgt.mode vOf (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? tgt.theory tgt.ruleCount file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? tgt.bytes tgt.decls = some tgt.theory ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactLitDeclValid tgt.mode
        (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d := by
  cases tgt with
  | natLit =>
      obtain ⟨hv, prior, hp, hnd, hwf, hcl, hval⟩ :=
        shipped_mmb_replay_natLit_asWritten_end_to_end axLevels built checked
      refine ⟨hv, prior, hp, hnd, hwf, hcl, ?_⟩
      unfold CompactNatLitDeclValid at hval
      unfold CompactLitDeclValid CompactLitTarget.mode
      cases d <;> exact hval
  | strLit maxStrLen =>
      exact shipped_mmb_replay_strLit_asWritten_end_to_end (maxStrLen := maxStrLen) axLevels built checked

/-! ## Section 5: Formal Lean Negative Controls -/

/-- Surrogate lower boundary `0xD800` fails `Nat.isValidChar`. -/
theorem not_validCP_surrogate_lo : ¬ Nat.isValidChar 0xD800 := by
  unfold Nat.isValidChar; omega

/-- Surrogate upper boundary `0xDFFF` fails `Nat.isValidChar`. -/
theorem not_validCP_surrogate_hi : ¬ Nat.isValidChar 0xDFFF := by
  unfold Nat.isValidChar; omega

/-- Out-of-range scalar `0x110000` fails `Nat.isValidChar`. -/
theorem not_validCP_above_max : ¬ Nat.isValidChar 0x110000 := by
  unfold Nat.isValidChar; omega

/-- Any `cplist` term headed by an invalid Unicode scalar (`¬ (denBnum c).isValidChar`, e.g. a
surrogate `0xD800..0xDFFF` or `≥ 0x110000`) has `denCPList = none` and denotes
`invalidStrLitSentinel`, which is strictly distinct from EVERY `Spec.Expr.lit (.strVal s)`. -/
theorem invalid_cp_strLit_ne_any_strVal {Γ : Ctx (FSig leanStrLitTheory)}
    (c : FTerm Γ bnumSort) (cs : FTerm Γ cplistSort)
    (hbad : ¬ (denBnum c).isValidChar) (s : String) :
    denCPList (mkFCPCons c cs) = none ∧
    denStrLitExpr (mkFCPCons c cs) ≠ .lit (.strVal s) := by
  have hnone : denCPList (mkFCPCons c cs) = none := by
    rw [denCPList.eq_def]
    change (if h : (denBnum c).isValidChar then
      (denCPList cs).map (Char.ofNatAux (denBnum c) h :: ·) else none) = none
    exact dite_eq_right_iff.mpr fun h => absurd h hbad
  refine ⟨hnone, ?_⟩
  simp only [denStrLitExpr, hnone, invalidStrLitSentinel, ne_eq, reduceCtorEq, not_false_eq_true]

private def pretermHeadIdxSL : Preterm → Option Nat
  | .term idx => some idx
  | .app f _ => pretermHeadIdxSL f
  | _ => none

private theorem licensedWorldFactWith_head_in_sl {mode : LitMode} {E : Spec.Env}
    {eqs : Spec.Equation → Prop} {f : Preterm}
    (h : LicensedWorldFactWith mode E eqs f) :
    pretermHeadIdxSL f ∈ [some 40, some 41, some 52, some 53, some 75] := by
  rcases h with
    ⟨_, ci, _, _, hpt⟩ | ⟨c, ci, v, _, _, _, hpt⟩ | ⟨df, _, _, hpt⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ΔC, BC, _, _, _, _, hpt⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
  · unfold projHasApartWith at hpt
    cases hA : projExprApartWith mode ci.type with
    | none => simp [hA] at hpt
    | some _ => simp [hA] at hpt; subst hpt; simp [pretermHeadIdxSL, op]; decide
  · unfold projEquationApartWith at hpt
    cases hl : projExprApartWith mode (.const c (VLevel.params ci.uvars)) with
    | none => simp [hl] at hpt
    | some _ =>
        cases hr : projExprApartWith mode v with
        | none => simp [hl, hr] at hpt
        | some _ =>
            cases hT : projExprApartWith mode ci.type with
            | none => simp [hl, hr, hT] at hpt
            | some _ => simp [hl, hr, hT] at hpt; subst hpt; simp [pretermHeadIdxSL, op]; decide
  · unfold projEquationApartWith at hpt
    cases hl : projExprApartWith mode df.lhs with
    | none => simp [hl] at hpt
    | some _ =>
        cases hr : projExprApartWith mode df.rhs with
        | none => simp [hl, hr] at hpt
        | some _ =>
            cases hT : projExprApartWith mode df.type with
            | none => simp [hl, hr, hT] at hpt
            | some _ => simp [hl, hr, hT] at hpt; subst hpt; simp [pretermHeadIdxSL, op]; decide
  · unfold projStructInfoApartWith at hpt
    cases hC : projExprApartWith mode (Spec.Expr.forallTel ΔC BC) with
    | none => simp [hC] at hpt
    | some _ => simp [hC] at hpt; subst hpt; simp [pretermHeadIdxSL, projOp, structInfoTermIdx]
  · subst heq; simp [pretermHeadIdxSL, projStructEtaInfoApart, projOp, structEtaInfoTermIdx]
  · subst heq; simp [pretermHeadIdxSL, natLitNatInductApart, projOp, natInductTermIdx]

private theorem licensedWorldHypWith_not_isStrLit {mode : LitMode} {E : Spec.Env}
    {eqs : Spec.Equation → Prop} {w n1 n2 n3 n4 n5 n6 n7 : Preterm} :
    ¬ LicensedWorldHypWith mode E eqs
        (projOp isStrLitTermIdx [w, n1, n2, n3, n4, n5, n6, n7]) := by
  intro h
  cases h with
  | leaf hl =>
      have hmem := licensedWorldFactWith_head_in_sl hl
      simp [pretermHeadIdxSL, projOp, isStrLitTermIdx] at hmem

/-- **Negative control (forged `isStrLit` world fact refused):** no `isStrLit` claim is EVER
licensed as a world hypothesis under `LicensedProjApartWith`. -/
theorem forged_isStrLit_not_licensed {mode : LitMode} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {hs : List Preterm} (hlic : LicensedProjApartWith mode E eqs hs)
    (w n1 n2 n3 n4 n5 n6 n7 : Preterm) :
    projOp isStrLitTermIdx [w, n1, n2, n3, n4, n5, n6, n7] ∉ hs :=
  fun hmem => licensedWorldHypWith_not_isStrLit (hlic _ hmem)

/-- **Negative control (forged leaf inside a `wconj` tree refused):** wrapping a forged `isStrLit`
fact inside `wconj` is ALSO strictly refused by `LicensedProjApartWith`. -/
theorem forged_wconj_leaf_not_licensed {mode : LitMode} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {hs : List Preterm} (hlic : LicensedProjApartWith mode E eqs hs)
    (h0 w n1 n2 n3 n4 n5 n6 n7 : Preterm) :
    projOp wconjTermIdx [h0, projOp isStrLitTermIdx [w, n1, n2, n3, n4, n5, n6, n7]] ∉ hs := by
  intro hmem
  have hhyp := hlic _ hmem
  cases hhyp with
  | leaf hl =>
      have hin := licensedWorldFactWith_head_in_sl hl
      simp [pretermHeadIdxSL, projOp, wconjTermIdx] at hin
  | conj _ _ hr =>
      exact licensedWorldHypWith_not_isStrLit hr

end Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness
