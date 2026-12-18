module

public import Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics
public import Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness

/-!
# Soundness of `natops.mm0` (`188..241`), Unified Compact End-to-End Trust Theorem, and Negative Controls

Extends the 109 inherited proofs of `LeanProjAxiomSoundness.all_axioms_sound` (`0..108`),
the 63 inherited proofs of `CompactNatLitSoundness.natLit_axioms_sound` (`109..171`), and
the 16 inherited proofs of `CompactStrLitSoundness.strLit_axioms_sound` (`172..187`) — ZERO
copied proofs of axioms `0..187` — with all 54 new axioms (`188..241`) of byte-certified
`NatOpsSpecTables.leanNatOpsTheory`:

1. **Pure binary arithmetic (`188..219`, 32 axioms)**:
   - Euclidean `bDivMod` (`188..189`),
   - Bézout `bGcd` (`190..193`),
   - binary `bLog2` (`194..197`),
   - right shift `bShr` including `bShrHuge` (`198..202`),
   - unified bitwise `bBitStep`, `bSel`, `bBitwise` (`203..219`).
2. **Self-certifying operation & helper families (`220..233`, 14 axioms)**:
   `mkBoolCond`, `mkBoolBranch`, `mkNatEagerId`, `mkNatEagerBeq`, `mkNatDiv`,
   `mkNatModCore`, `mkNatModWrap`, `mkNatGcd`, `mkNatLog2`, `mkNatBitwise`,
   `mkNatLand`, `mkNatLor`, `mkNatXor`, `mkNatShr` — all proved via a small
   certified reflective `Preterm → Option Spec.Expr` evaluator (`evalPreterm_sound`)
   discharging open multi-binder `eq` premises directly into `CompactNatOpsSemantics`.
3. **Compact literal evaluation axioms (`234..241`, 8 axioms)**:
   `natDivEq`, `natModEq`, `natGcdEq`, `natLog2Eq`, `natLandEq`, `natLorEq`,
   `natXorEq`, `natShrEq`.
4. **Unified `ProjRouteSound leanNatOpsTheory (.compact maxNatLitInputDigits maxStrLen)`**
   and **`shipped_mmb_replay_compact_natOps_end_to_end`** (reusing
   `CompactStrLitSoundness.shipped_mmb_replay_compact_asWritten_end_to_end_generic`
   with ZERO duplicated proof steps and ZERO external `SpecEnvWF`/`EnvClosed` premises).
5. **Formal Lean negative controls**:
   - Every new `is*` certificate (`isBoolCond`, `isBoolBranch`, `isNatEager`, `isNatDiv`,
     `isNatMod`, `isNatGcd`, `isNatLog2`, `isNatBitwise`, `isNatLand`, `isNatLor`,
     `isNatXor`, `isNatShr`) is strictly refused as a world hypothesis by
     `LicensedProjApartWith` (both directly and nested inside `wconj` trees).
   - Arithmetic boundary controls: invalid Euclidean remainder (`r ≥ b`), invalid Bézout
     non-divisor, and `bShrHuge` off-by-one (`e = Nat.log2 a`, where `a >>> e = 1 ≠ 0`).

## Explicit Trust Boundaries

1. **Machine-level stock `mm0-c` boundary**: verifies the formalized MM0 kernel and MMB
   proof machine (`ProofEncoding.readExport?`); does not verify stock `mm0-c`'s C source code.
2. **Model boundary**: certifies `Spec.TypedDefEq` / `Spec.TypedHasType` without constructing
   a set-theoretic model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec.NatLitArith (natE zeroE succC succE litE app2 binTy)
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.OSLF.Binding (Ctx Var Args Ren rename liftRen sameVar sameVar_self)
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
open Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables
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
open Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics

/-! ## Section 1: Certified Unpacking & Reflective Multi-Binder `Preterm` Evaluator -/

/-- Certified lookup of axiom `id` in `NatOpsSpecTables.leanNatOpsTheory`. -/
def natOpsAxOf (id : Nat) : TheoremDecl :=
  (leanNatOpsTheory.theoremSignature id).getD ⟨[], [], .var 0⟩

theorem leanNatOpsTheory_thm_lt {id : Nat} {ax : TheoremDecl}
    (hfound : leanNatOpsTheory.theoremSignature id = some ax) : id < 242 := by
  have hmem : (id, ax) ∈ leanNatOpsTheory.theorems := by
    unfold Theory.theoremSignature at hfound
    exact list_lookup_mem hfound
  exact leanNatOps_sort_profile.2.2.1 _ hmem

theorem natOps_ax_eq_axOf {id : Nat} {ax : TheoremDecl}
    (hax : leanNatOpsTheory.theoremSignature id = some ax) : ax = natOpsAxOf id := by
  unfold natOpsAxOf; rw [hax]; rfl

theorem natOps_ax_arg_eq {id : Nat} {ax : TheoremDecl}
    (hax : leanNatOpsTheory.theoremSignature id = some ax) (j : Nat) :
    ax.arguments[j]? = (natOpsAxOf id).arguments[j]? :=
  congrArg (fun d => d.arguments[j]?) (natOps_ax_eq_axOf hax)

theorem natOps_ax_bound_mem {id : Nat} {ax : TheoremDecl}
    (hax : leanNatOpsTheory.theoremSignature id = some ax)
    {u : Nat} (hu : u ∈ boundPositions (natOpsAxOf id).arguments := by decide) :
    u ∈ boundPositions ax.arguments := by
  rw [natOps_ax_eq_axOf hax]; exact hu

private theorem fin_forall_cast_no {α : Type} {P : α → Prop} {l₁ l₂ : List α} (h : l₁ = l₂)
    (hf : ∀ i : Fin l₁.length, P l₁[i]) : ∀ i : Fin l₂.length, P l₂[i] := by
  subst h; exact hf

theorem unpackNatOpsAxId {E : Spec.Env} {eqs : Spec.Equation → Prop} {id : Nat} {ax : TheoremDecl}
    (hax : leanNatOpsTheory.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig leanNatOpsTheory)} {assign : BoundAssign leanNatOpsTheory ax Γ}
    {hHead : MM0Head leanNatOpsTheory}
    (ok : (axiomRule? leanNatOpsTheory ax Γ assign.bMap hHead).isSome = true)
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world ((axiomRule? leanNatOpsTheory ax Γ assign.bMap hHead).get ok).frame).arity
           (emptyFrame (S_world leanNatOpsTheory)).arity)
    (hprems : ∀ p ∈ (liftRule B_world ((axiomRule? leanNatOpsTheory ax Γ assign.bMap hHead).get ok)).premises,
      semJudgment E eqs (p.instantiate σ)) :
    ∃ (regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory))
      (_ : (regularPositions ax.arguments).mapM (axRegEntryFn leanNatOpsTheory ax Γ assign.bMap) = some regEntries)
      (σ' : OSLF.Binding.ContextualFamily.Assignment
              (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
      (tC : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity) Γ claimSort),
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (natOpsAxOf id).conclusion claimSort tC ∧
      (∀ i : Fin (natOpsAxOf id).hypotheses.length,
        ∃ tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity) Γ claimSort,
          ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (natOpsAxOf id).hypotheses[i] claimSort tH ∧
          semClaimTerm E eqs (instF σ' tH)) ∧
      (semClaimTerm E eqs (instF σ' tC) →
        semJudgment E eqs ((liftRule B_world ((axiomRule? leanNatOpsTheory ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ)) := by
  obtain ⟨regEntries, hre, σ', tC, hreadC, hps, hgoal⟩ := unpackAx ok σ hprems
  have heq : ax = natOpsAxOf id := natOps_ax_eq_axOf hax
  have hconcl : ax.conclusion = (natOpsAxOf id).conclusion := congrArg TheoremDecl.conclusion heq
  have hhyps : ax.hypotheses = (natOpsAxOf id).hypotheses := congrArg TheoremDecl.hypotheses heq
  rw [hconcl] at hreadC
  exact ⟨regEntries, hre, σ', tC, hreadC,
    fin_forall_cast_no (P := fun h => ∃ tH,
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) h claimSort tH ∧
      semClaimTerm E eqs (instF σ' tH)) hhyps hps, hgoal⟩

private theorem var_mem_ctx_no {Γ : Ctx (mm0Sig leanNatOpsTheory)} :
    ∀ {s : MM0Sort leanNatOpsTheory}, Var Γ s → s ∈ Γ
  | _, .zero => List.mem_cons_self
  | _, .succ v => List.mem_cons_of_mem _ (var_mem_ctx_no v)

private theorem reg_entry_of_arg_no {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    {assign : BoundAssign leanNatOpsTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanNatOpsTheory ax Γ assign.bMap) = some regEntries)
    {j s : Nat} {deps : Finset Nat} (harg : ax.arguments[j]? = some (.regular s deps)) :
    ∃ (k : Fin regEntries.length) (depIdxs : List Nat),
      (regEntries.get k).1 = j ∧
      axEnv0 ax assign.bMap j = none ∧
      axRegMap ax assign.bMap regEntries j = some ⟨k, depIdxs⟩ := by
  have hjLt : j < ax.arguments.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at harg
  have hjNotBd : Kernel.Context.isBound ax.arguments j = false := by
    simp [Kernel.Context.isBound, harg]
  have hjReg : j ∈ regularPositions ax.arguments := by
    unfold regularPositions
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hjLt, by simp [hjNotBd]⟩
  have hjFst : j ∈ regEntries.map Prod.fst := by
    rw [(regEntries_mem_spec hre).1]; exact hjReg
  have hnone : axEnv0 ax assign.bMap j = none := by
    simp only [axEnv0, hjLt, ↓reduceIte]
    cases hlk : assign.bMap.lookup j with
    | none => exact hlk
    | some _ =>
        have hbd := assign.onlyBound j (by simp [hlk])
        unfold boundPositions at hbd
        have := (List.mem_filter.mp hbd).2
        rw [hjNotBd] at this; cases this
  cases hfind : regEntries.findFinIdx? (fun e => e.1 == j) with
  | none =>
      obtain ⟨e, he, hej⟩ := List.mem_map.mp hjFst
      have hfalse := List.findFinIdx?_eq_none_iff.mp hfind e he
      exact False.elim (hfalse (beq_iff_eq.mpr hej))
  | some k =>
      have hk1 : (regEntries.get k).1 = j := beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp hfind).1
      have hax : ∃ depIdxs, axRegMap ax assign.bMap regEntries j = some ⟨k, depIdxs⟩ := by
        simp only [axRegMap, hfind]; exact ⟨_, rfl⟩
      obtain ⟨depIdxs, hreg⟩ := hax
      exact ⟨k, depIdxs, hk1, hnone, hreg⟩

/-- Monotone scope renaming for `EvalExpr`: if `ρ₂ ∘ r` extends `ρ₁` on every bound variable
mapped to `some i`, then renaming preserves `EvalExpr` (including `natLit`/`strLit` extras). -/
private theorem evalExpr_rename_scope_sub {Γ Δ : Ctx (FSig leanNatOpsTheory)} (hΓ : AllExpr Γ)
    {r : Ren (FSig leanNatOpsTheory) Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ}
    {t : FTerm Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ₁ t e)
    (hsub : ∀ (v : Var Γ exprSort) (i : Nat), ρ₁ v = some i → ρ₂ (r exprSort v) = some i) :
    EvalExpr ρ₂ (rename (S := FSig leanNatOpsTheory) r t) e := by
  induction h generalizing Δ with
  | var hv => exact .var (hsub _ _ hv)
  | univ =>
      change EvalExpr ρ₂ (mkFUniv (rename (S := FSig leanNatOpsTheory) r _)) _
      rw [← denLevel_rename hΓ r _]; exact .univ
  | constant hnm =>
      change EvalExpr ρ₂ (mkFConst (rename (S := FSig leanNatOpsTheory) r _)
        (rename (S := FSig leanNatOpsTheory) r _)) _
      rw [← denLevels_rename hΓ r _]
      exact .constant ((denName_rename hΓ r _).trans hnm)
  | app _ _ ihf iha => exact .app (ihf hΓ hsub) (iha hΓ hsub)
  | @lam _ ρ₁' _ _ _ _ _ _ ihA ihb =>
      refine .lam (ihA hΓ hsub) (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) fun v i hv => ?_)
      cases v with
      | zero => exact hv
      | succ w =>
          change Option.map Nat.succ (ρ₁' w) = some i at hv
          cases hρ : ρ₁' w with
          | none => simp [hρ] at hv
          | some j =>
              simp only [hρ, Option.map_some, Option.some.injEq] at hv
              subst hv
              change Option.map Nat.succ (ρ₂ (r exprSort w)) = some (j + 1)
              rw [hsub w j hρ]; rfl
  | @pi _ ρ₁' _ _ _ _ _ _ ihA ihb =>
      refine .pi (ihA hΓ hsub) (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) fun v i hv => ?_)
      cases v with
      | zero => exact hv
      | succ w =>
          change Option.map Nat.succ (ρ₁' w) = some i at hv
          cases hρ : ρ₁' w with
          | none => simp [hρ] at hv
          | some j =>
              simp only [hρ, Option.map_some, Option.some.injEq] at hv
              subst hv
              change Option.map Nat.succ (ρ₂ (r exprSort w)) = some (j + 1)
              rw [hsub w j hρ]; rfl
  | proj hnm _ ihs =>
      change EvalExpr ρ₂ (mkFProj (rename (S := FSig leanNatOpsTheory) r _)
        (rename (S := FSig leanNatOpsTheory) r _) (rename (S := FSig leanNatOpsTheory) r _)) _
      rw [← denNum_rename hΓ r _]
      exact .proj ((denName_rename hΓ r _).trans hnm) (ihs hΓ hsub)
  | extra hex => exact .extra (ProjExtExpr.extra_rename hΓ r hex)

/-- A closed regular `expr`-sorted variable (`EvalExpr (fun _ => none)` at depth 0) evaluates to
the EXACT SAME `Spec.Expr` `e` at any binder depth `Δ` and under any `GScope Δ`. -/
theorem evalExpr_rvar_closed {ax : TheoremDecl} {Γ Δ : Ctx (mm0Sig leanNatOpsTheory)}
    (hΓ : AllExpr Γ) {assign : BoundAssign leanNatOpsTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanNatOpsTheory ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {j : Nat} (harg : ax.arguments[j]? = some (.regular exprSortIdx ∅))
    {env₁ : VarEnv (mm0Sig leanNatOpsTheory) Δ} (hnone₁ : env₁ j = none)
    {t₀ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity) Γ exprSort}
    {t₁ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity) Δ exprSort}
    (hr₀ : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) exprSort t₀)
    (hr₁ : ReadsTerm (axRegMap ax assign.bMap regEntries) env₁ (.var j) exprSort t₁)
    {e : Spec.Expr} (he₀ : EvalExpr (fun _ => none) (instF σ' t₀) e)
    (ρ : GScope Δ) :
    EvalExpr ρ (instF σ' t₁) e := by
  obtain ⟨k, _, _, hnone0, hreg⟩ := reg_entry_of_arg_no hre harg
  obtain ⟨hs₀, r₀, heq₀, _⟩ := inst_reads_rvar hr₀ hnone0 hreg σ'
  obtain ⟨hs₁, r₁, heq₁, _⟩ := inst_reads_rvar hr₁ hnone₁ hreg σ'
  have hAllK : AllExpr ((axFrame regEntries).arity k).1 := by
    intro s hs
    obtain ⟨⟨⟨s', v⟩, _⟩, _, rfl⟩ := List.mem_map.mp hs
    exact hΓ s' (var_mem_ctx_no v)
  have htrans : ∀ {s : MM0Sort leanNatOpsTheory} (hs : s = exprSort)
      (v : FTerm ((axFrame regEntries).arity k).1 s)
      (r0 : Ren (FSig leanNatOpsTheory) ((axFrame regEntries).arity k).1 Γ)
      (r1 : Ren (FSig leanNatOpsTheory) ((axFrame regEntries).arity k).1 Δ),
      EvalExpr (fun _ => none) (hs ▸ rename (S := FSig leanNatOpsTheory) r0 v) e →
      EvalExpr ρ (hs ▸ rename (S := FSig leanNatOpsTheory) r1 v) e := by
    intro s hs v r0 r1 hv0
    subst hs
    have hbase : EvalExpr (fun _ => none) v e :=
      EvalExpr.of_rename_scope hAllK (ρ₁ := fun _ => none) (ρ₂ := fun _ => none) hv0 (fun _ _ => rfl)
    exact evalExpr_rename_scope_sub hAllK hbase (fun _ _ h => nomatch h)
  unfold instF at he₀ ⊢
  rw [heq₀] at he₀
  rw [heq₁]
  exact htrans hs₀ (σ' k) r₀ r₁ he₀

/-- Executable index lookup in a `List Nat`. -/
def natIdxOf? : List Nat → Nat → Option Nat
  | [], _ => none
  | a :: tl, u => if a = u then some 0 else (natIdxOf? tl u).map (· + 1)

/-- Context obtained by pushing `exprSort` binders for each entry of `bs` onto `Γ`. -/
abbrev ctxPushList (Γ : Ctx (mm0Sig leanNatOpsTheory)) : List Nat → Ctx (mm0Sig leanNatOpsTheory)
  | [] => Γ
  | _ :: bs' => (exprSort : MM0Sort leanNatOpsTheory) :: ctxPushList Γ bs'

/-- Variable environment obtained by extending `env0` with a stack `bs` of `pi`/`lam` binders
(head = innermost binder, corresponding to `.bvar 0`). -/
def envConsList {Γ : Ctx (mm0Sig leanNatOpsTheory)} (env0 : VarEnv (mm0Sig leanNatOpsTheory) Γ) :
    (bs : List Nat) → VarEnv (mm0Sig leanNatOpsTheory) (ctxPushList Γ bs)
  | [] => env0
  | u :: bs' => VarEnv.cons u (exprSort : MM0Sort leanNatOpsTheory) (envConsList env0 bs')

/-- Lift a variable from `Γ` into `ctxPushList Γ bs`. -/
def liftVarList {Γ : Ctx (mm0Sig leanNatOpsTheory)} {s : MM0Sort leanNatOpsTheory}
    (v : Var Γ s) : (bs : List Nat) → Var (ctxPushList Γ bs) s
  | [] => v
  | _ :: bs' => .succ (liftVarList v bs')

/-- `GScope` extended by `pi`/`lam` binders for each entry of `bs`. -/
def pushGScopeList {Γ : Ctx (FSig leanNatOpsTheory)} (ρ : GScope Γ) :
    (bs : List Nat) → GScope (ctxPushList Γ bs)
  | [] => ρ
  | _ :: bs' => pushGScope (pushGScopeList ρ bs')

/-- `GScope` obtained by pushing `push`-bound variables `ws` (head = most recently pushed = `.bvar 0`). -/
def pushVars {Γ : Ctx (FSig leanNatOpsTheory)} : List (Var Γ exprSort) → GScope Γ
  | [] => fun _ => none
  | w :: ws => pushVar w (pushVars ws)

private theorem pushGScopeList_liftVarList {Γ : Ctx (FSig leanNatOpsTheory)} (ρ : GScope Γ)
    (v : Var Γ exprSort) :
    ∀ (bs : List Nat), pushGScopeList ρ bs (liftVarList v bs) = (ρ v).map (· + bs.length)
  | [] => by simp [pushGScopeList, liftVarList]
  | _ :: bs' => by
      change Option.map Nat.succ (pushGScopeList ρ bs' (liftVarList v bs')) = _
      rw [pushGScopeList_liftVarList ρ v bs']
      cases ρ v <;> simp [Nat.add_assoc]

private theorem envConsList_idxOf?_some {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    (env0 : VarEnv (mm0Sig leanNatOpsTheory) Γ) :
    ∀ (bs : List Nat) (u i : Nat),
      natIdxOf? bs u = some i →
      ∃ (v : Var (ctxPushList Γ bs) exprSort),
        envConsList env0 bs u = some ⟨exprSort, v⟩ ∧
        ∀ (ρ : GScope Γ), pushGScopeList ρ bs v = some i
  | [], _, _, h => by simp [natIdxOf?] at h
  | a :: bs', u, i, h => by
      simp only [natIdxOf?] at h
      by_cases hau : a = u
      · subst hau
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨.zero, by simp [envConsList, VarEnv.cons], fun _ => rfl⟩
      · simp only [hau, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨i', hi', rfl⟩ := h
        obtain ⟨v', hv', hsc'⟩ := envConsList_idxOf?_some env0 bs' u i' hi'
        refine ⟨.succ v', ?_, fun ρ => ?_⟩
        · simp [envConsList, VarEnv.cons, Ne.symm hau, hv']
        · change Option.map Nat.succ (pushGScopeList ρ bs' v') = some (i' + 1)
          rw [hsc' ρ]; rfl

private theorem envConsList_idxOf?_none {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    (env0 : VarEnv (mm0Sig leanNatOpsTheory) Γ) :
    ∀ (bs : List Nat) (u : Nat),
      natIdxOf? bs u = none →
      (env0 u = none → envConsList env0 bs u = none) ∧
      (∀ (w : Var Γ exprSort), env0 u = some ⟨exprSort, w⟩ →
        envConsList env0 bs u = some ⟨exprSort, liftVarList w bs⟩)
  | [], _, _ => ⟨fun h => h, fun _ h => h⟩
  | a :: bs', u, h => by
      simp only [natIdxOf?] at h
      by_cases hau : a = u
      · simp [hau] at h
      · simp only [hau, ↓reduceIte, Option.map_eq_none_iff] at h
        obtain ⟨ihNone, ihSome⟩ := envConsList_idxOf?_none env0 bs' u h
        refine ⟨fun h0 => ?_, fun w hw => ?_⟩
        · simp [envConsList, VarEnv.cons, Ne.symm hau, ihNone h0]
        · simp [envConsList, VarEnv.cons, Ne.symm hau, ihSome w hw, liftVarList]

/-- Valid stack of distinct `push`-bound `expr` variables of `ax` (head = most recently pushed). -/
def PushStackValid {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    (assign : BoundAssign leanNatOpsTheory ax Γ) :
    List (Nat × Var Γ exprSort) → Prop
  | [] => True
  | (u, w) :: xs =>
      u ∈ boundPositions ax.arguments ∧
      ax.arguments[u]? = some (.bound exprSortIdx) ∧
      assign.bMap.lookup u = some ⟨exprSort, w⟩ ∧
      u ∉ xs.map Prod.fst ∧
      PushStackValid assign xs

private theorem pushVars_not_mem {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    {assign : BoundAssign leanNatOpsTheory ax Γ} :
    ∀ {xs : List (Nat × Var Γ exprSort)} (_ : PushStackValid assign xs)
      {u : Nat} {w : Var Γ exprSort},
      assign.bMap.lookup u = some ⟨exprSort, w⟩ →
      u ∉ xs.map Prod.fst →
      pushVars (xs.map Prod.snd) w = none
  | [], _, _, _, _, _ => rfl
  | (u', w') :: xs', ⟨_, _, hlk', _, hrest⟩, u, w, hlk, hnot => by
      have hne : u ≠ u' := fun h => hnot (by simp [h])
      have hnot' : u ∉ xs'.map Prod.fst := fun h => hnot (List.mem_cons_of_mem _ h)
      have hsv : sameVar (S := FSig leanNatOpsTheory) w w' = false := by
        refine (sameVar_fsig_eq w w').trans ?_
        cases h : sameVar w w' with
        | false => rfl
        | true => exact absurd (assign.inj u u' exprSort exprSort w w' hlk hlk' h) hne
      change pushVar w' (pushVars (xs'.map Prod.snd)) w = none
      simp only [pushVar, hsv, Bool.false_eq_true, ↓reduceIte, pushVars_not_mem hrest hlk hnot', Option.map_none]

private theorem pushVars_idxOf?_some {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    {assign : BoundAssign leanNatOpsTheory ax Γ} :
    ∀ {xs : List (Nat × Var Γ exprSort)} (_ : PushStackValid assign xs)
      {u k : Nat},
      natIdxOf? (xs.map Prod.fst) u = some k →
      ∃ w : Var Γ exprSort,
        assign.bMap.lookup u = some ⟨exprSort, w⟩ ∧
        axEnv0 ax assign.bMap u = some ⟨exprSort, w⟩ ∧
        pushVars (xs.map Prod.snd) w = some k
  | [], _, _, _, h => by simp [natIdxOf?] at h
  | (u', w') :: xs', ⟨hu', harg', hlk', _, hrest⟩, u, k, h => by
      simp only [List.map_cons, natIdxOf?] at h
      by_cases heq : u' = u
      · subst heq
        simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        have hlt : u' < ax.arguments.length := by
          by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at harg'
        refine ⟨w', hlk', ?_, ?_⟩
        · simp only [axEnv0, hlt]; exact hlk'
        · change pushVar w' (pushVars (xs'.map Prod.snd)) w' = some 0
          simp only [pushVar, sameVar_self (S := FSig leanNatOpsTheory) w', ↓reduceIte]
      · simp only [heq, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨k', hk', rfl⟩ := h
        obtain ⟨w, hlkW, haxE, hpv⟩ := pushVars_idxOf?_some hrest hk'
        have hsv : sameVar (S := FSig leanNatOpsTheory) w w' = false := by
          refine (sameVar_fsig_eq w w').trans ?_
          cases hv : sameVar w w' with
          | false => rfl
          | true => exact absurd (assign.inj u u' exprSort exprSort w w' hlkW hlk' hv) (Ne.symm heq)
        refine ⟨w, hlkW, haxE, ?_⟩
        change pushVar w' (pushVars (xs'.map Prod.snd)) w = some (k' + 1)
        simp only [pushVar, hsv, Bool.false_eq_true, ↓reduceIte, hpv, Option.map_some]

/-- Semantic validity of a regular-name lookup table for `ax`. -/
def RegNameEnvValid (ax : TheoremDecl) {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    (assign : BoundAssign leanNatOpsTheory ax Γ)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    (regNames : Nat → Option Lean.Name) : Prop :=
  ∀ j c, regNames j = some c →
    ax.arguments[j]? = some (.regular nameSortIdx ∅) ∧
    ∃ t₀, ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) nameSort t₀ ∧
      denName (instF σ' t₀) = SemName.embed c

/-- Semantic validity of a closed regular-expression lookup table for `ax`. -/
def RegExprEnvValid (ax : TheoremDecl) {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    (assign : BoundAssign leanNatOpsTheory ax Γ)
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    (regExprs : Nat → Option Spec.Expr) : Prop :=
  ∀ j e, regExprs j = some e →
    ax.arguments[j]? = some (.regular exprSortIdx ∅) ∧
    ∃ t₀, ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) exprSort t₀ ∧
      EvalExpr (fun _ => none) (instF σ' t₀) e

/-- Executable symbolic evaluator translating concrete `natops.mm0` axiom `Preterm`s into
`Spec.Expr`s (with exact de Bruijn indices across nested `push`, `pi`, and `lam`). -/
def evalPreterm (regNames : Nat → Option Lean.Name) (regExprs : Nat → Option Spec.Expr)
    (xs bs : List Nat) (p : Preterm) : Option Spec.Expr :=
  match p with
  | .var u =>
      match natIdxOf? bs u with
      | some i => some (.bvar i)
      | none =>
          match natIdxOf? xs u with
          | some k => some (.bvar (bs.length + k))
          | none => regExprs u
  | .app (.term 17) (.term 8) => some (.sort .zero)
  | .app (.app (.term 18) (.var j)) (.term 13) =>
      match natIdxOf? bs j with
      | some _ => none
      | none => (regNames j).map (fun c => .const c [])
  | .app (.app (.term 19) f) a => do
      let ef ← evalPreterm regNames regExprs xs bs f
      let ea ← evalPreterm regNames regExprs xs bs a
      pure (.app ef ea)
  | .app (.app (.app (.term 20) (.var u)) A) b => do
      let eA ← evalPreterm regNames regExprs xs bs A
      let eb ← evalPreterm regNames regExprs xs (u :: bs) b
      pure (.lam eA eb)
  | .app (.app (.app (.term 21) (.var u)) A) b => do
      let eA ← evalPreterm regNames regExprs xs bs A
      let eb ← evalPreterm regNames regExprs xs (u :: bs) b
      pure (.forallE eA eb)
  | _ => none

/-- Soundness of `evalPreterm`: if `evalPreterm` returns `some e`, then any `ReadsTerm`
at binder stack `bs` evaluates to `e` under `pushGScopeN (pushVars ws) bs.length`. -/
theorem evalPreterm_sound {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    (hΓ : AllExpr Γ) {assign : BoundAssign leanNatOpsTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanNatOpsTheory ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {regNames : Nat → Option Lean.Name} {regExprs : Nat → Option Spec.Expr}
    (hRN : RegNameEnvValid ax assign σ' regNames) (hRE : RegExprEnvValid ax assign σ' regExprs)
    {xs : List (Nat × Var Γ exprSort)} (hxs : PushStackValid assign xs) :
    ∀ (p : Preterm) (bs : List Nat)
      {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity)
        (ctxPushList Γ bs) exprSort}
      {e : Spec.Expr},
      ReadsTerm (axRegMap ax assign.bMap regEntries) (envConsList (axEnv0 ax assign.bMap) bs) p exprSort t →
      evalPreterm regNames regExprs (xs.map Prod.fst) bs p = some e →
      EvalExpr (pushGScopeList (pushVars (xs.map Prod.snd)) bs) (instF σ' t) e := by
  intro p bs t e hr hev
  unfold evalPreterm at hev
  split at hev
  · rename_i u
    cases hbs : natIdxOf? bs u with
    | some i =>
        simp only [hbs, Option.some.injEq] at hev; subst hev
        obtain ⟨v, hv, hsc⟩ := envConsList_idxOf?_some (axEnv0 ax assign.bMap) bs u i hbs
        obtain ⟨hs, hinst⟩ := inst_reads_bvar hr hv σ'
        cases hs
        change instF σ' t = .var v at hinst
        rw [hinst]
        exact .var (hsc (pushVars (xs.map Prod.snd)))
    | none =>
        simp only [hbs] at hev
        obtain ⟨hnoneBs, hsomeBs⟩ := envConsList_idxOf?_none (axEnv0 ax assign.bMap) bs u hbs
        cases hxk : natIdxOf? (xs.map Prod.fst) u with
        | some k =>
            simp only [hxk, Option.some.injEq] at hev; subst hev
            obtain ⟨w, _, haxE, hpv⟩ := pushVars_idxOf?_some hxs hxk
            have hcons := hsomeBs w haxE
            obtain ⟨hs, hinst⟩ := inst_reads_bvar hr hcons σ'
            cases hs
            change instF σ' t = .var (liftVarList w bs) at hinst
            rw [hinst]
            refine .var ?_
            exact (pushGScopeList_liftVarList (Γ := (Γ : Ctx (FSig leanNatOpsTheory)))
              (pushVars (xs.map Prod.snd)) w bs).trans (by rw [hpv]; simp [Nat.add_comm])
        | none =>
            simp only [hxk] at hev
            obtain ⟨harg, t₀, hr₀, he₀⟩ := hRE u e hev
            obtain ⟨_, _, _, hnone0, _⟩ := reg_entry_of_arg_no hre harg
            exact evalExpr_rvar_closed hΓ hre σ' harg (hnoneBs hnone0) hr₀ hr he₀ _
  · simp only [Option.some.injEq] at hev; subst hev
    obtain ⟨tl, hl, hd⟩ := reads_univ σ' hr
    have h0 := reads_base σ' hl
    rw [hd, ← h0]; exact .univ
  · rename_i j
    cases hbs : natIdxOf? bs j with
    | some _ => simp [hbs] at hev
    | none =>
        simp only [hbs, Option.map_eq_some_iff] at hev
        obtain ⟨c, hrc, rfl⟩ := hev
        obtain ⟨harg, t₀, hr₀, hden₀⟩ := hRN j c hrc
        obtain ⟨_, _, _, hnone0, _⟩ := reg_entry_of_arg_no hre harg
        have hnoneBs := (envConsList_idxOf?_none (axEnv0 ax assign.bMap) bs j hbs).1 hnone0
        obtain ⟨tj, hrj, hevC⟩ := reads_const0_eval σ' hr
        have hden := (denName_rvar_eq_of_arg hΓ hre σ' harg hnoneBs hr₀ hrj).trans hden₀
        exact hevC _ c hden
  · rename_i f a
    simp only [Bind.bind, Option.bind, Pure.pure] at hev
    cases hf : evalPreterm regNames regExprs (xs.map Prod.fst) bs f with
    | none => simp [hf] at hev
    | some ef =>
        cases ha : evalPreterm regNames regExprs (xs.map Prod.fst) bs a with
        | none => simp [hf, ha] at hev
        | some ea =>
            simp only [hf, ha, Option.some.injEq] at hev; subst hev
            obtain ⟨tf, ta, hrf, hra, hd⟩ := reads_app σ' hr
            rw [hd]
            exact .app (evalPreterm_sound hΓ hre σ' hRN hRE hxs f bs hrf hf)
              (evalPreterm_sound hΓ hre σ' hRN hRE hxs a bs hra ha)
  · rename_i u A b
    simp only [Bind.bind, Option.bind, Pure.pure] at hev
    cases hA : evalPreterm regNames regExprs (xs.map Prod.fst) bs A with
    | none => simp [hA] at hev
    | some eA =>
        cases hb : evalPreterm regNames regExprs (xs.map Prod.fst) (u :: bs) b with
        | none => simp [hA, hb] at hev
        | some eb =>
            simp only [hA, hb, Option.some.injEq] at hev; subst hev
            obtain ⟨tA, tb, hrA, hrb, hd⟩ := reads_lam σ' hr
            rw [hd]
            exact .lam (evalPreterm_sound hΓ hre σ' hRN hRE hxs A bs hrA hA)
              (evalPreterm_sound hΓ hre σ' hRN hRE hxs b (u :: bs) hrb hb)
  · rename_i u A b
    simp only [Bind.bind, Option.bind, Pure.pure] at hev
    cases hA : evalPreterm regNames regExprs (xs.map Prod.fst) bs A with
    | none => simp [hA] at hev
    | some eA =>
        cases hb : evalPreterm regNames regExprs (xs.map Prod.fst) (u :: bs) b with
        | none => simp [hA, hb] at hev
        | some eb =>
            simp only [hA, hb, Option.some.injEq] at hev; subst hev
            obtain ⟨tA, tb, hrA, hrb, hd⟩ := reads_pi σ' hr
            rw [hd]
            exact .pi (evalPreterm_sound hΓ hre σ' hRN hRE hxs A bs hrA hA)
              (evalPreterm_sound hΓ hre σ' hRN hRE hxs b (u :: bs) hrb hb)
  · cases hev

/-- Executable symbolic scope evaluator translating `push ... empty` into `(xs, ΓSpec)`. -/
def evalPretermScope (args : Kernel.Context)
    (regNames : Nat → Option Lean.Name) (regExprs : Nat → Option Spec.Expr)
    (G : Preterm) : Option (List Nat × List Spec.LocalDecl) :=
  match G with
  | .term 15 => some ([], [])
  | .app (.app (.app (.term 16) G0) (.var u)) A => do
      let (xs, ΓS) ← evalPretermScope args regNames regExprs G0
      match args[u]? with
      | some (.bound s) =>
          if s == exprSortIdx && !(u ∈ xs) then
            let eA ← evalPreterm regNames regExprs xs [] A
            pure (u :: xs, .cdecl eA :: ΓS)
          else none
      | _ => none
  | _ => none

theorem evalPretermScope_sound {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanNatOpsTheory)}
    (hΓ : AllExpr Γ) {assign : BoundAssign leanNatOpsTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanNatOpsTheory ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {regNames : Nat → Option Lean.Name} {regExprs : Nat → Option Spec.Expr}
    (hRN : RegNameEnvValid ax assign σ' regNames) (hRE : RegExprEnvValid ax assign σ' regExprs) :
    ∀ (G : Preterm)
      {tG : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity) Γ scopeSort}
      {us : List Nat} {ΓS : List Spec.LocalDecl},
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) G scopeSort tG →
      evalPretermScope ax.arguments regNames regExprs G = some (us, ΓS) →
      ∃ xs : List (Nat × Var Γ exprSort),
        xs.map Prod.fst = us ∧
        PushStackValid assign xs ∧
        ReadsScope (instF σ' tG) ΓS (pushVars (xs.map Prod.snd)) := by
  intro G tG us ΓS hr hev
  unfold evalPretermScope at hev
  split at hev
  · simp only [Option.some.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    exact ⟨[], rfl, trivial, (reads_empty σ' hr).symm ▸ .empty⟩
  · rename_i G0 u A
    simp only [Bind.bind, Option.bind, Pure.pure] at hev
    cases hG : evalPretermScope ax.arguments regNames regExprs G0 with
    | none => simp [hG] at hev
    | some p =>
        rcases p with ⟨xs0, ΓS0⟩
        simp only [hG] at hev
        cases harg : ax.arguments[u]? with
        | none => simp [harg] at hev
        | some a =>
            cases a with
            | regular _ _ => simp [harg] at hev
            | bound s =>
                simp only [harg] at hev
                by_cases hcond : (s == exprSortIdx && !(u ∈ xs0)) = true
                · simp only [hcond, ↓reduceIte] at hev
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                    decide_eq_false_iff_not] at hcond
                  obtain ⟨rfl, hnotMem⟩ := hcond
                  cases hA : evalPreterm regNames regExprs xs0 [] A with
                  | none => simp [hA] at hev
                  | some eA =>
                      simp only [hA, Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl⟩ := hev
                      obtain ⟨tG0, tu, tA, hrG0, hru, hrA, hdG⟩ := reads_push σ' hr
                      obtain ⟨xs, hmap, hvalid, hsc0⟩ :=
                        evalPretermScope_sound hΓ hre σ' hRN hRE G0 hrG0 hG
                      have huLt : u < ax.arguments.length := by
                        by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at harg
                      have huBd : u ∈ boundPositions ax.arguments := by
                        unfold boundPositions
                        exact List.mem_filter.mpr ⟨List.mem_range.mpr huLt, by simp [Kernel.Context.isBound, harg]⟩
                      obtain ⟨w, hlkW, hvarW⟩ := bvar_depth0_inst σ' huBd harg hru
                      have hnotMem' : u ∉ xs.map Prod.fst := hmap.symm ▸ hnotMem
                      have hfresh : pushVars (xs.map Prod.snd) w = none :=
                        pushVars_not_mem hvalid hlkW hnotMem'
                      have hevA : EvalExpr (pushVars (xs.map Prod.snd)) (instF σ' tA) eA :=
                        evalPreterm_sound hΓ hre σ' hRN hRE hvalid A [] hrA (hmap.symm ▸ hA)
                      refine ⟨(u, w) :: xs, by simp [hmap], ⟨huBd, harg, hlkW, hnotMem', hvalid⟩, ?_⟩
                      rw [hdG, hvarW]
                      exact .push hsc0 hfresh hevA
                · simp [hcond] at hev
  · cases hev

/-- Executable symbolic evaluator for `eq E zero G l r A` premises. -/
def evalPretermEq (args : Kernel.Context)
    (regNames : Nat → Option Lean.Name) (regExprs : Nat → Option Spec.Expr) :
    Preterm → Option (List Spec.LocalDecl × Spec.Expr × Spec.Expr × Spec.Expr)
  | .app (.app (.app (.app (.app (.app (.term 43) _) (.term 0)) G) l) r) A => do
      let (xs, ΓS) ← evalPretermScope args regNames regExprs G
      let el ← evalPreterm regNames regExprs xs [] l
      let er ← evalPreterm regNames regExprs xs [] r
      let eA ← evalPreterm regNames regExprs xs [] A
      pure (ΓS, el, er, eA)
  | _ => none

/-- **One-line reflective extractor** for any `eq E zero G l r A` premise of any `natops.mm0` axiom. -/
theorem extract_eq_eval {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {id : Nat} {ax : TheoremDecl} (hax : leanNatOpsTheory.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig leanNatOpsTheory)} (hΓ : AllExpr Γ)
    {assign : BoundAssign leanNatOpsTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanNatOpsTheory ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {regNames : Nat → Option Lean.Name} {regExprs : Nat → Option Spec.Expr}
    (hRN : RegNameEnvValid ax assign σ' regNames) (hRE : RegExprEnvValid ax assign σ' regExprs)
    {p : Preterm} {tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity) Γ claimSort}
    (hprem : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) p claimSort tH ∧
      semClaimTerm E eqs (instF σ' tH))
    {ΓS : List Spec.LocalDecl} {el er eA : Spec.Expr}
    (hev : evalPretermEq (natOpsAxOf id).arguments regNames regExprs p = some (ΓS, el, er, eA)) :
    TDE0 E eqs ΓS el er eA := by
  have haxEq := natOps_ax_eq_axOf hax
  rw [← haxEq] at hev
  match p, hev with
  | .app (.app (.app (.app (.app (.app (.term 43) w) (.term 0)) G) l) r) A, hev =>
      simp only [evalPretermEq, Bind.bind, Option.bind, Pure.pure] at hev
      cases hG : evalPretermScope ax.arguments regNames regExprs G with
      | none => simp [hG] at hev
      | some sc =>
          rcases sc with ⟨us, ΓS0⟩
          simp only [hG] at hev
          cases hl : evalPreterm regNames regExprs us [] l with
          | none => simp [hl] at hev
          | some el0 =>
              cases hr' : evalPreterm regNames regExprs us [] r with
              | none => simp [hl, hr'] at hev
              | some er0 =>
                  cases hA : evalPreterm regNames regExprs us [] A with
                  | none => simp [hl, hr', hA] at hev
                  | some eA0 =>
                      simp only [hl, hr', hA, Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hev
                      obtain ⟨_, tn, tG, tl, tr, tA, _, hn, hrG, hrl, hrr, hrA, hEq⟩ :=
                        reads_eq σ' E eqs hprem.1
                      have h0 := reads_zero σ' hn
                      obtain ⟨xs, hmap, hvalid, hsc⟩ :=
                        evalPretermScope_sound hΓ hre σ' hRN hRE G hrG hG
                      have hsem := hEq.mp hprem.2
                      rw [h0] at hsem
                      obtain ⟨el₁, er₁, eA₁, hel₁, her₁, heA₁, hdef⟩ := hsem ΓS0 (pushVars (xs.map Prod.snd)) hsc
                      have hel := evalPreterm_sound hΓ hre σ' hRN hRE hvalid l [] hrl (hmap.symm ▸ hl)
                      have her := evalPreterm_sound hΓ hre σ' hRN hRE hvalid r [] hrr (hmap.symm ▸ hr')
                      have heA := evalPreterm_sound hΓ hre σ' hRN hRE hvalid A [] hrA (hmap.symm ▸ hA)
                      cases EvalExpr.unique hel₁ hel
                      cases EvalExpr.unique her₁ her
                      cases EvalExpr.unique heA₁ heA
                      exact hdef

/-- Convenience wrapper for `extract_eq_eval` taking an existential premise directly from `hps`. -/
theorem extract_eq_hyp {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {id : Nat} {ax : TheoremDecl} (hax : leanNatOpsTheory.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig leanNatOpsTheory)} (hΓ : AllExpr Γ)
    {assign : BoundAssign leanNatOpsTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanNatOpsTheory, Var Γ s) × Nat) × MM0Sort leanNatOpsTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanNatOpsTheory ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {regNames : Nat → Option Lean.Name} {regExprs : Nat → Option Spec.Expr}
    (hRN : RegNameEnvValid ax assign σ' regNames) (hRE : RegExprEnvValid ax assign σ' regExprs)
    {p : Preterm}
    (hprem : ∃ tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) (axFrame regEntries).arity) Γ claimSort,
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) p claimSort tH ∧
      semClaimTerm E eqs (instF σ' tH))
    {ΓS : List Spec.LocalDecl} {el er eA : Spec.Expr}
    (hev : evalPretermEq (natOpsAxOf id).arguments regNames regExprs p = some (ΓS, el, er, eA)) :
    TDE0 E eqs ΓS el er eA :=
  let ⟨_, hr, hs⟩ := hprem
  extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hr, hs⟩ hev

/-- Extract a closed regular `expr` value `e` from any premise `$ eq E zero empty (.var j) _ _ $`. -/
private theorem extract_regExpr_of_eq0 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {B : Frame (mm0Sig leanNatOpsTheory)} {rm : RegMap leanNatOpsTheory B}
    {Γ : Ctx (mm0Sig leanNatOpsTheory)} {env_v : VarEnv (mm0Sig leanNatOpsTheory) Γ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world B).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {w l r A : Preterm}
    {tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm rm env_v
      (.app (.app (.app (.app (.app (.app (.term 43) w) (.term 0)) (.term 15)) l) r) A) claimSort tH)
    (hsem : semClaimTerm E eqs (instF σ' tH)) :
    ∃ tl e, ReadsTerm rm env_v l exprSort tl ∧ EvalExpr (fun _ => none) (instF σ' tl) e := by
  obtain ⟨_, tn, tG, tl, _, _, _, hn, hG, hrl, _, _, hEq⟩ := reads_eq σ' E eqs hr
  have hsem' := hEq.mp hsem
  rw [reads_zero σ' hn, reads_empty σ' hG] at hsem'
  obtain ⟨el, _, _, hel, _, _, _⟩ := hsem' [] (fun _ => none) .empty
  exact ⟨tl, el, hrl, hel⟩

/-- Extract a regular `name` constant from `$ eq E zero empty (constant nm nil) _ _ $`. -/
private theorem extract_regName_of_eq0_lhs {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {B : Frame (mm0Sig leanNatOpsTheory)} {rm : RegMap leanNatOpsTheory B}
    {Γ : Ctx (mm0Sig leanNatOpsTheory)} {env_v : VarEnv (mm0Sig leanNatOpsTheory) Γ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world B).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {w nm r A : Preterm}
    {tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm rm env_v
      (.app (.app (.app (.app (.app (.app (.term 43) w) (.term 0)) (.term 15))
        (.app (.app (.term 18) nm) (.term 13))) r) A) claimSort tH)
    (hsem : semClaimTerm E eqs (instF σ' tH)) :
    ∃ tnm c, ReadsTerm rm env_v nm nameSort tnm ∧ denName (instF σ' tnm) = SemName.embed c := by
  obtain ⟨tl, el, hrl, hel⟩ := extract_regExpr_of_eq0 σ' hr hsem
  obtain ⟨tnm, _, hnm, _, hd⟩ := reads_constant σ' hrl
  rw [hd] at hel
  obtain ⟨c, hc, _⟩ := evalExpr_inv_const hel
  exact ⟨tnm, c, hnm, hc⟩

/-- Extract a regular `name` constant from the type slot of `$ eq E zero empty _ _ (constant nm nil) $`. -/
private theorem extract_regName_of_eq0_ty {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {B : Frame (mm0Sig leanNatOpsTheory)} {rm : RegMap leanNatOpsTheory B}
    {Γ : Ctx (mm0Sig leanNatOpsTheory)} {env_v : VarEnv (mm0Sig leanNatOpsTheory) Γ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world B).arity (emptyFrame (S_world leanNatOpsTheory)).arity)
    {w l r nm : Preterm}
    {tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanNatOpsTheory) B.arity) Γ claimSort}
    (hr : ReadsTerm rm env_v
      (.app (.app (.app (.app (.app (.app (.term 43) w) (.term 0)) (.term 15)) l) r)
        (.app (.app (.term 18) nm) (.term 13))) claimSort tH)
    (hsem : semClaimTerm E eqs (instF σ' tH)) :
    ∃ tnm c, ReadsTerm rm env_v nm nameSort tnm ∧ denName (instF σ' tnm) = SemName.embed c := by
  obtain ⟨_, tn, tG, _, _, tA, _, hn, hG, _, _, hrA, hEq⟩ := reads_eq σ' E eqs hr
  have hsem' := hEq.mp hsem
  rw [reads_zero σ' hn, reads_empty σ' hG] at hsem'
  obtain ⟨_, _, eA, _, _, heA, _⟩ := hsem' [] (fun _ => none) .empty
  obtain ⟨tnm, _, hnm, _, hd⟩ := reads_constant σ' hrA
  rw [hd] at heA
  obtain ⟨c, hc, _⟩ := evalExpr_inv_const heA
  exact ⟨tnm, c, hnm, hc⟩

/-- Invert `EvalExpr` on `mkFPi`. -/
private theorem evalExpr_inv_pi {Γ : Ctx (FSig leanNatOpsTheory)} {ρ : GScope Γ}
    {tA : FTerm Γ exprSort} {tb : FTerm (exprSort :: Γ) exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ (mkFPi tA tb) e) :
    ∃ eA eb, e = .forallE eA eb ∧ EvalExpr ρ tA eA ∧ EvalExpr (pushGScope ρ) tb eb := by
  generalize hu : mkFPi tA tb = u at h
  cases h with
  | var _ => cases hu
  | univ =>
      have h0 := congrArg (fun x => match x with | .op (.inl (.inl op)) _ => op.id | _ => 999) hu
      simp [mkFPi, mkFUniv, opPi, opUniv, mkMM0Op] at h0
  | constant _ =>
      have h0 := congrArg (fun x => match x with | .op (.inl (.inl op)) _ => op.id | _ => 999) hu
      simp [mkFPi, mkFConst, opPi, opConst, mkMM0Op] at h0
  | app _ _ =>
      have h0 := congrArg (fun x => match x with | .op (.inl (.inl op)) _ => op.id | _ => 999) hu
      simp [mkFPi, mkFApp, opPi, opApp, mkMM0Op] at h0
  | lam _ _ =>
      have h0 := congrArg (fun x => match x with | .op (.inl (.inl op)) _ => op.id | _ => 999) hu
      simp [mkFPi, mkFLam, opPi, opLam, mkMM0Op] at h0
  | pi hA hb =>
      rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨_, hargs⟩
      have h1 := eq_of_heq hargs
      have hAeq := (Args.cons.inj h1).1
      have hbeq := (Args.cons.inj (Args.cons.inj h1).2).1
      subst hAeq; subst hbeq
      exact ⟨_, _, rfl, hA, hb⟩
  | proj _ _ =>
      have h0 := congrArg (fun x => match x with | .op (.inl (.inl op)) _ => op.id | _ => 999) hu
      simp [mkFPi, mkFProj, opPi, opProj, mkMM0Op] at h0
  | extra hex =>
      have hge := natOps_extExpr.extra_id_ge hex
      have h0 := congrArg (fun x => match x with | .op (.inl (.inl op)) _ => op.id | _ => 999) hu
      simp only [mkFPi, opPi, mkMM0Op] at h0; omega

private theorem bwFn_false_false (o01 o10 o11 : Bool) : bwFn o01 o10 o11 false false = false := rfl

private theorem nat_land_eq_bitwise (m n : Nat) : Nat.land m n = Nat.bitwise Bool.and m n :=
  Nat.eq_of_testBit_eq fun i => by
    change (m &&& n).testBit i = _
    rw [Nat.testBit_and, Nat.testBit_bitwise rfl]

private theorem nat_lor_eq_bitwise (m n : Nat) : Nat.lor m n = Nat.bitwise Bool.or m n :=
  Nat.eq_of_testBit_eq fun i => by
    change (m ||| n).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_bitwise rfl]

private theorem nat_xor_eq_bitwise (m n : Nat) : Nat.xor m n = Nat.bitwise bne m n :=
  Nat.eq_of_testBit_eq fun i => by
    change (m ^^^ n).testBit i = _
    rw [Nat.testBit_xor, Nat.testBit_bitwise rfl]

/-! ## Section 2: Pure Binary Arithmetic Axioms (`188..219`, 32 Axioms) -/

theorem ax_188_bDivMod0 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 188 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, ha, hb, hq, hr, hC⟩ := reads_bDivMod σ' E eqs hreadC
  have hb0 := reads_b0 σ' hb; have hq0 := reads_b0 σ' hq
  obtain rfl := readsTerm_eq ha hr
  exact hgoal (hC.mpr ⟨by rw [hb0, hq0, Nat.div_zero], by rw [hb0, Nat.mod_zero]⟩)

theorem ax_189_bDivModPos (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 189 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨ta, tbp, tq, tr, ha, hbp, hq, hr, hC⟩ := reads_bDivMod σ' E eqs hreadC
  obtain ⟨tb, hb, hdenB⟩ := reads_bpos σ' hbp
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, tm, hbp0, hq0, hm0, hP0⟩ := reads_bMul σ' E eqs hpr0
  obtain ⟨_, _, _, hm1, hr1, ha1, hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain ⟨_, _, _, hr2, hdp2, hbp2, hP2⟩ := reads_bAdd σ' E eqs hpr2
  obtain ⟨td, hd, hdenD⟩ := reads_bpos σ' hdp2
  obtain rfl := readsTerm_eq hbp hbp0; obtain rfl := readsTerm_eq hbp hbp2
  obtain rfl := readsTerm_eq hq hq0; obtain rfl := readsTerm_eq hm0 hm1
  obtain rfl := readsTerm_eq hr hr1; obtain rfl := readsTerm_eq hr hr2
  obtain rfl := readsTerm_eq ha ha1
  have hmul := hP0.mp hs0; have hadd1 := hP1.mp hs1; have hadd2 := hP2.mp hs2
  have hbPos := denPos_pos (instF σ' tb)
  have hdPos := denPos_pos (instF σ' td)
  exact hgoal (hC.mpr (divMod_unique (by omega) hdPos hmul.symm hadd1.symm (by omega)))

theorem ax_190_bGcd0L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 190 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hg, hC⟩ := reads_bGcd σ' E eqs hreadC
  have ha0 := reads_b0 σ' ha
  obtain rfl := readsTerm_eq hb hg
  exact hgoal (hC.mpr (by rw [ha0, Nat.gcd_zero_left]))

theorem ax_191_bGcd0R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 191 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hg, hC⟩ := reads_bGcd σ' E eqs hreadC
  have hb0 := reads_b0 σ' hb
  obtain rfl := readsTerm_eq ha hg
  exact hgoal (hC.mpr (by rw [hb0, Nat.gcd_zero_right]))

theorem ax_192_bGcdBezoutL (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 192 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hap, hbp, hgp, hC⟩ := reads_bGcd σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hgp0, _, hap0, hP0⟩ := reads_bMul σ' E eqs hpr0
  obtain ⟨_, _, _, hgp1, _, hbp1, hP1⟩ := reads_bMul σ' E eqs hpr1
  obtain ⟨_, _, _, _, hap2, hua2, hP2⟩ := reads_bMul σ' E eqs hpr2
  obtain ⟨_, _, _, _, hbp3, hvb3, hP3⟩ := reads_bMul σ' E eqs hpr3
  obtain ⟨_, _, _, hvb4, hgp4, hua4, hP4⟩ := reads_bAdd σ' E eqs hpr4
  obtain rfl := readsTerm_eq hgp hgp0; obtain rfl := readsTerm_eq hgp hgp1
  obtain rfl := readsTerm_eq hgp hgp4; obtain rfl := readsTerm_eq hap hap0
  obtain rfl := readsTerm_eq hap hap2; obtain rfl := readsTerm_eq hbp hbp1
  obtain rfl := readsTerm_eq hbp hbp3; obtain rfl := readsTerm_eq hua2 hua4
  obtain rfl := readsTerm_eq hvb3 hvb4
  exact hgoal (hC.mpr (gcd_bezout_left (hP0.mp hs0).symm (hP1.mp hs1).symm
    (hP2.mp hs2).symm (hP3.mp hs3).symm (hP4.mp hs4).symm))

theorem ax_193_bGcdBezoutR (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 193 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hap, hbp, hgp, hC⟩ := reads_bGcd σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hgp0, _, hap0, hP0⟩ := reads_bMul σ' E eqs hpr0
  obtain ⟨_, _, _, hgp1, _, hbp1, hP1⟩ := reads_bMul σ' E eqs hpr1
  obtain ⟨_, _, _, _, hap2, hua2, hP2⟩ := reads_bMul σ' E eqs hpr2
  obtain ⟨_, _, _, _, hbp3, hvb3, hP3⟩ := reads_bMul σ' E eqs hpr3
  obtain ⟨_, _, _, hua4, hgp4, hvb4, hP4⟩ := reads_bAdd σ' E eqs hpr4
  obtain rfl := readsTerm_eq hgp hgp0; obtain rfl := readsTerm_eq hgp hgp1
  obtain rfl := readsTerm_eq hgp hgp4; obtain rfl := readsTerm_eq hap hap0
  obtain rfl := readsTerm_eq hap hap2; obtain rfl := readsTerm_eq hbp hbp1
  obtain rfl := readsTerm_eq hbp hbp3; obtain rfl := readsTerm_eq hua2 hua4
  obtain rfl := readsTerm_eq hvb3 hvb4
  exact hgoal (hC.mpr (gcd_bezout_right (hP0.mp hs0).symm (hP1.mp hs1).symm
    (hP2.mp hs2).symm (hP3.mp hs3).symm (hP4.mp hs4).symm))

theorem ax_194_bLog2_0 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 194 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, ha, hr, hC⟩ := reads_bLog2 σ' E eqs hreadC
  rw [reads_b0 σ' ha, reads_b0 σ' hr] at hC
  exact hgoal (hC.mpr (by decide))

theorem ax_195_bLog2_1 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 195 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, ha, hr, hC⟩ := reads_bLog2 σ' E eqs hreadC
  obtain ⟨_, hp1, hbp⟩ := reads_bpos σ' ha
  have h1 := reads_p1 σ' hp1; have hr0 := reads_b0 σ' hr
  exact hgoal (hC.mpr (by rw [hbp, h1, hr0]; decide))

theorem ax_196_bLog2_O (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 196 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, haO, hr1, hC⟩ := reads_bLog2 σ' E eqs hreadC
  obtain ⟨_, hpO, hbpO⟩ := reads_bpos σ' haO
  obtain ⟨ta, ha, hO⟩ := reads_pO σ' hpO
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hba0, hr0, hP0⟩ := reads_bLog2 σ' E eqs hpr0
  obtain ⟨_, ha0, hbp0⟩ := reads_bpos σ' hba0
  obtain ⟨_, _, hr0', hr1', hP1⟩ := reads_bSucc σ' E eqs hpr1
  obtain rfl := readsTerm_eq ha ha0; obtain rfl := readsTerm_eq hr0 hr0'
  obtain rfl := readsTerm_eq hr1 hr1'
  have hlog := hP0.mp hs0; have hsucc := hP1.mp hs1
  have hpos := denPos_pos (instF σ' ta)
  exact hgoal (hC.mpr (by rw [hbpO, hO, log2_two_mul hpos, ← hbp0, hlog, hsucc]))

theorem ax_197_bLog2_I (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 197 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, haI, hr1, hC⟩ := reads_bLog2 σ' E eqs hreadC
  obtain ⟨_, hpI, hbpI⟩ := reads_bpos σ' haI
  obtain ⟨ta, ha, hI⟩ := reads_pI σ' hpI
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hba0, hr0, hP0⟩ := reads_bLog2 σ' E eqs hpr0
  obtain ⟨_, ha0, hbp0⟩ := reads_bpos σ' hba0
  obtain ⟨_, _, hr0', hr1', hP1⟩ := reads_bSucc σ' E eqs hpr1
  obtain rfl := readsTerm_eq ha ha0; obtain rfl := readsTerm_eq hr0 hr0'
  obtain rfl := readsTerm_eq hr1 hr1'
  have hlog := hP0.mp hs0; have hsucc := hP1.mp hs1
  have hpos := denPos_pos (instF σ' ta)
  exact hgoal (hC.mpr (by rw [hbpI, hI, log2_two_mul_add_one hpos, ← hbp0, hlog, hsucc]))

theorem ax_198_bShr0L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 198 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, _, hc, hC⟩ := reads_bShr σ' E eqs hreadC
  rw [reads_b0 σ' ha, reads_b0 σ' hc] at hC
  exact hgoal (hC.mpr (Nat.zero_shiftRight _))

theorem ax_199_bShr0R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 199 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hc, hC⟩ := reads_bShr σ' E eqs hreadC
  have hb0 := reads_b0 σ' hb
  obtain rfl := readsTerm_eq ha hc
  exact hgoal (hC.mpr (by rw [hb0]; exact Nat.shiftRight_zero))

theorem ax_200_bShrHuge (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 200 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hap, he, hc, hC⟩ := reads_bShr σ' E eqs hreadC
  obtain ⟨ta, ha, hba⟩ := reads_bpos σ' hap
  have hc0 := reads_b0 σ' hc
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hap0, hk0, hP0⟩ := reads_bLog2 σ' E eqs hpr0
  obtain ⟨_, _, _, hk1, hdp1, he1, hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain ⟨td, hd, hbd⟩ := reads_bpos σ' hdp1
  obtain rfl := readsTerm_eq hap hap0; obtain rfl := readsTerm_eq hk0 hk1
  obtain rfl := readsTerm_eq he he1
  have hlog := hP0.mp hs0; have hadd := hP1.mp hs1
  have hdPos := denPos_pos (instF σ' td)
  exact hgoal (hC.mpr (by rw [hc0]; exact shr_huge hlog (by rw [← hbd]; exact hadd.symm) hdPos))

theorem ax_201_bShrStepO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 201 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, haO, hep, hr, hC⟩ := reads_bShr σ' E eqs hreadC
  obtain ⟨_, hpO, hbpO⟩ := reads_bpos σ' haO
  obtain ⟨_, ha, hO⟩ := reads_pO σ' hpO
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, he0, hep0, hP0⟩ := reads_bSucc σ' E eqs hpr0
  obtain ⟨_, _, _, hba1, he1, hr1, hP1⟩ := reads_bShr σ' E eqs hpr1
  obtain ⟨_, ha1, hba⟩ := reads_bpos σ' hba1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hep hep0
  obtain rfl := readsTerm_eq he0 he1; obtain rfl := readsTerm_eq hr hr1
  have hsucc := hP0.mp hs0; have hsh := hP1.mp hs1
  exact hgoal (hC.mpr (by rw [hbpO, hO, hsucc, shr_step_even, ← hba, hsh]))

theorem ax_202_bShrStepI (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 202 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, haI, hep, hr, hC⟩ := reads_bShr σ' E eqs hreadC
  obtain ⟨_, hpI, hbpI⟩ := reads_bpos σ' haI
  obtain ⟨_, ha, hI⟩ := reads_pI σ' hpI
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, he0, hep0, hP0⟩ := reads_bSucc σ' E eqs hpr0
  obtain ⟨_, _, _, hba1, he1, hr1, hP1⟩ := reads_bShr σ' E eqs hpr1
  obtain ⟨_, ha1, hba⟩ := reads_bpos σ' hba1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hep hep0
  obtain rfl := readsTerm_eq he0 he1; obtain rfl := readsTerm_eq hr hr1
  have hsucc := hP0.mp hs0; have hsh := hP1.mp hs1
  exact hgoal (hC.mpr (by rw [hbpI, hI, hsucc, shr_step_odd, ← hba, hsh]))

theorem ax_203_bBitStep0F (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 203 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hr, hb, ho, hC⟩ := reads_bBitStep σ' E eqs hreadC
  rw [reads_b0 σ' hr, reads_bf σ' hb, reads_b0 σ' ho] at hC
  exact hgoal (hC.mpr rfl)

theorem ax_204_bBitStep0T (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 204 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hr, hb, ho, hC⟩ := reads_bBitStep σ' E eqs hreadC
  obtain ⟨_, hp1, hbo⟩ := reads_bpos σ' ho
  rw [reads_b0 σ' hr, reads_bt σ' hb, hbo, reads_p1 σ' hp1] at hC
  exact hgoal (hC.mpr rfl)

theorem ax_205_bBitStepPF (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 205 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hr, hb, ho, hC⟩ := reads_bBitStep σ' E eqs hreadC
  obtain ⟨_, hp, hbr⟩ := reads_bpos σ' hr
  obtain ⟨_, hpO, hbo⟩ := reads_bpos σ' ho
  obtain ⟨_, hp', hO⟩ := reads_pO σ' hpO
  obtain rfl := readsTerm_eq hp hp'
  rw [reads_bf σ' hb, hbr, hbo, hO] at hC
  exact hgoal (hC.mpr (by simp))

theorem ax_206_bBitStepPT (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 206 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hr, hb, ho, hC⟩ := reads_bBitStep σ' E eqs hreadC
  obtain ⟨_, hp, hbr⟩ := reads_bpos σ' hr
  obtain ⟨_, hpI, hbo⟩ := reads_bpos σ' ho
  obtain ⟨_, hp', hI⟩ := reads_pI σ' hpI
  obtain rfl := readsTerm_eq hp hp'
  rw [reads_bt σ' hb, hbr, hbo, hI] at hC
  exact hgoal (hC.mpr (by simp))

theorem ax_207_bSelF (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 207 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hb, _, ho, hC⟩ := reads_bSel σ' E eqs hreadC
  rw [reads_bf σ' hb, reads_b0 σ' ho] at hC
  exact hgoal (hC.mpr rfl)

theorem ax_208_bSelT (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 208 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hb, hx, ho, hC⟩ := reads_bSel σ' E eqs hreadC
  have hbt := reads_bt σ' hb
  obtain rfl := readsTerm_eq hx ho
  rw [hbt] at hC
  exact hgoal (hC.mpr rfl)

theorem ax_209_bBw0L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 209 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, _, _, ha, hb, hr, hC⟩ := reads_bBitwise σ' E eqs hreadC
  have ha0 := reads_b0 σ' ha
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, ho1', hb', hr', hP0⟩ := reads_bSel σ' E eqs hpr0
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq hb hb'; obtain rfl := readsTerm_eq hr hr'
  have hsel := hP0.mp hs0
  refine hgoal (hC.mpr ?_)
  rw [ha0, bitwise_zero_left' (bwFn_false_false _ _ _)]
  exact hsel.symm

theorem ax_210_bBw0R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 210 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, ho2, _, ha, hb, hr, hC⟩ := reads_bBitwise σ' E eqs hreadC
  have hb0 := reads_b0 σ' hb
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, ho2', ha', hr', hP0⟩ := reads_bSel σ' E eqs hpr0
  obtain rfl := readsTerm_eq ho2 ho2'; obtain rfl := readsTerm_eq ha ha'; obtain rfl := readsTerm_eq hr hr'
  have hsel := hP0.mp hs0
  refine hgoal (hC.mpr ?_)
  rw [hb0, bitwise_zero_right' (bwFn_false_false _ _ _)]
  exact hsel.symm

theorem ax_211_bBw11 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 211 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, _, ho3, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpa, hba⟩ := reads_bpos σ' ha; have h1a := reads_p1 σ' hpa
  obtain ⟨_, hpb, hbb⟩ := reads_bpos σ' hb; have h1b := reads_p1 σ' hpb
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hz0, ho3', hout', hP0⟩ := reads_bBitStep σ' E eqs hpr0
  have hz := reads_b0 σ' hz0
  obtain rfl := readsTerm_eq ho3 ho3'; obtain rfl := readsTerm_eq hout hout'
  have hst := hP0.mp hs0
  refine hgoal (hC.mpr ?_)
  rw [hba, h1a, hbb, h1b, bitwise_pos_pos (bwFn_false_false _ _ _)]
  simp only [Nat.div_eq_of_lt (by omega : 1 < 2), bitwise_zero_left' (bwFn_false_false _ _ _),
    ite_self, Nat.mul_zero, Nat.zero_add, decide_true]
  rw [hst, hz, Nat.mul_zero, Nat.zero_add]; rfl

theorem ax_212_bBw1O (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 212 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, ho2, _, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpa, hba⟩ := reads_bpos σ' ha; have h1a := reads_p1 σ' hpa
  obtain ⟨_, hpbO, hbb⟩ := reads_bpos σ' hb; obtain ⟨tpb, hpb, hbO⟩ := reads_pO σ' hpbO
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ho1', hbb0, hr0, hP0⟩ := reads_bSel σ' E eqs hpr0
  obtain ⟨_, hpb0, hbb0d⟩ := reads_bpos σ' hbb0
  obtain ⟨_, _, _, hr1, ho2', hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq ho2 ho2'
  obtain rfl := readsTerm_eq hpb hpb0; obtain rfl := readsTerm_eq hr0 hr1
  obtain rfl := readsTerm_eq hout hout'
  have hsel := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, h1a, hbb, hbO, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hdiv1 : (1 : Nat) / 2 = 0 := by decide
  have hdiv2 : 2 * denPos (instF σ' tpb) / 2 = denPos (instF σ' tpb) := Nat.mul_div_right _ (by omega)
  have hmod1 : (1 : Nat) % 2 = 1 := by decide
  have hmod2 : 2 * denPos (instF σ' tpb) % 2 = 0 := Nat.mul_mod_right 2 _
  rw [hdiv1, hdiv2, hmod1, hmod2, bitwise_zero_left' (bwFn_false_false _ _ _)]
  rw [hst, hsel, hbb0d]; rfl

theorem ax_213_bBw1I (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 213 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, _, ho3, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpa, hba⟩ := reads_bpos σ' ha; have h1a := reads_p1 σ' hpa
  obtain ⟨_, hpbI, hbb⟩ := reads_bpos σ' hb; obtain ⟨tpb, hpb, hbI⟩ := reads_pI σ' hpbI
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ho1', hbb0, hr0, hP0⟩ := reads_bSel σ' E eqs hpr0
  obtain ⟨_, hpb0, hbb0d⟩ := reads_bpos σ' hbb0
  obtain ⟨_, _, _, hr1, ho3', hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq ho3 ho3'
  obtain rfl := readsTerm_eq hpb hpb0; obtain rfl := readsTerm_eq hr0 hr1
  obtain rfl := readsTerm_eq hout hout'
  have hsel := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, h1a, hbb, hbI, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hdiv1 : (1 : Nat) / 2 = 0 := by decide
  have hdiv2 : (2 * denPos (instF σ' tpb) + 1) / 2 = denPos (instF σ' tpb) := by omega
  have hmod1 : (1 : Nat) % 2 = 1 := by decide
  have hmod2 : (2 * denPos (instF σ' tpb) + 1) % 2 = 1 := by omega
  rw [hdiv1, hdiv2, hmod1, hmod2, bitwise_zero_left' (bwFn_false_false _ _ _)]
  rw [hst, hsel, hbb0d]; rfl

theorem ax_214_bBwO1 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 214 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, ho2, _, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpaO, hba⟩ := reads_bpos σ' ha; obtain ⟨tpa, hpa, haO⟩ := reads_pO σ' hpaO
  obtain ⟨_, hpb, hbb⟩ := reads_bpos σ' hb; have h1b := reads_p1 σ' hpb
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ho2', hba0, hr0, hP0⟩ := reads_bSel σ' E eqs hpr0
  obtain ⟨_, hpa0, hba0d⟩ := reads_bpos σ' hba0
  obtain ⟨_, _, _, hr1, ho1', hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq ho2 ho2'
  obtain rfl := readsTerm_eq hpa hpa0; obtain rfl := readsTerm_eq hr0 hr1
  obtain rfl := readsTerm_eq hout hout'
  have hsel := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, haO, hbb, h1b, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hdiv1 : (1 : Nat) / 2 = 0 := by decide
  have hdiv2 : 2 * denPos (instF σ' tpa) / 2 = denPos (instF σ' tpa) := Nat.mul_div_right _ (by omega)
  have hmod1 : (1 : Nat) % 2 = 1 := by decide
  have hmod2 : 2 * denPos (instF σ' tpa) % 2 = 0 := Nat.mul_mod_right 2 _
  rw [hdiv1, hdiv2, hmod1, hmod2, bitwise_zero_right' (bwFn_false_false _ _ _)]
  rw [hst, hsel, hba0d]; rfl

theorem ax_215_bBwI1 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 215 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, ho2, ho3, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpaI, hba⟩ := reads_bpos σ' ha; obtain ⟨tpa, hpa, haI⟩ := reads_pI σ' hpaI
  obtain ⟨_, hpb, hbb⟩ := reads_bpos σ' hb; have h1b := reads_p1 σ' hpb
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ho2', hba0, hr0, hP0⟩ := reads_bSel σ' E eqs hpr0
  obtain ⟨_, hpa0, hba0d⟩ := reads_bpos σ' hba0
  obtain ⟨_, _, _, hr1, ho3', hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  obtain rfl := readsTerm_eq ho2 ho2'; obtain rfl := readsTerm_eq ho3 ho3'
  obtain rfl := readsTerm_eq hpa hpa0; obtain rfl := readsTerm_eq hr0 hr1
  obtain rfl := readsTerm_eq hout hout'
  have hsel := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, haI, hbb, h1b, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hdiv1 : (1 : Nat) / 2 = 0 := by decide
  have hdiv2 : (2 * denPos (instF σ' tpa) + 1) / 2 = denPos (instF σ' tpa) := by omega
  have hmod1 : (1 : Nat) % 2 = 1 := by decide
  have hmod2 : (2 * denPos (instF σ' tpa) + 1) % 2 = 1 := by omega
  rw [hdiv1, hdiv2, hmod1, hmod2, bitwise_zero_right' (bwFn_false_false _ _ _)]
  rw [hst, hsel, hba0d]; rfl

theorem ax_216_bBwOO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 216 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, ho2, ho3, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpaO, hba⟩ := reads_bpos σ' ha; obtain ⟨tpa, hpa, haO⟩ := reads_pO σ' hpaO
  obtain ⟨_, hpbO, hbb⟩ := reads_bpos σ' hb; obtain ⟨tpb, hpb, hbO⟩ := reads_pO σ' hpbO
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, ho1', ho2', ho3', hba0, hbb0, hr0, hP0⟩ := reads_bBitwise σ' E eqs hpr0
  obtain ⟨_, hpa0, hba0d⟩ := reads_bpos σ' hba0
  obtain ⟨_, hpb0, hbb0d⟩ := reads_bpos σ' hbb0
  obtain ⟨_, _, _, hr1, hbf, hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  have hbf0 := reads_bf σ' hbf
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq ho2 ho2'; obtain rfl := readsTerm_eq ho3 ho3'
  obtain rfl := readsTerm_eq hpa hpa0; obtain rfl := readsTerm_eq hpb hpb0
  obtain rfl := readsTerm_eq hr0 hr1; obtain rfl := readsTerm_eq hout hout'
  have hbw := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, haO, hbb, hbO, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hd1 : 2 * denPos (instF σ' tpa) / 2 = denPos (instF σ' tpa) := Nat.mul_div_right _ (by omega)
  have hd2 : 2 * denPos (instF σ' tpb) / 2 = denPos (instF σ' tpb) := Nat.mul_div_right _ (by omega)
  have hm1 : 2 * denPos (instF σ' tpa) % 2 = 0 := Nat.mul_mod_right 2 _
  have hm2 : 2 * denPos (instF σ' tpb) % 2 = 0 := Nat.mul_mod_right 2 _
  rw [hd1, hd2, hm1, hm2, ← hba0d, ← hbb0d, hbw, hst, hbf0]; rfl

theorem ax_217_bBwOI (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 217 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, ho2, ho3, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpaO, hba⟩ := reads_bpos σ' ha; obtain ⟨tpa, hpa, haO⟩ := reads_pO σ' hpaO
  obtain ⟨_, hpbI, hbb⟩ := reads_bpos σ' hb; obtain ⟨tpb, hpb, hbI⟩ := reads_pI σ' hpbI
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, ho1', ho2', ho3', hba0, hbb0, hr0, hP0⟩ := reads_bBitwise σ' E eqs hpr0
  obtain ⟨_, hpa0, hba0d⟩ := reads_bpos σ' hba0
  obtain ⟨_, hpb0, hbb0d⟩ := reads_bpos σ' hbb0
  obtain ⟨_, _, _, hr1, ho1'', hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq ho1 ho1''
  obtain rfl := readsTerm_eq ho2 ho2'; obtain rfl := readsTerm_eq ho3 ho3'
  obtain rfl := readsTerm_eq hpa hpa0; obtain rfl := readsTerm_eq hpb hpb0
  obtain rfl := readsTerm_eq hr0 hr1; obtain rfl := readsTerm_eq hout hout'
  have hbw := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, haO, hbb, hbI, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hd1 : 2 * denPos (instF σ' tpa) / 2 = denPos (instF σ' tpa) := Nat.mul_div_right _ (by omega)
  have hd2 : (2 * denPos (instF σ' tpb) + 1) / 2 = denPos (instF σ' tpb) := by omega
  have hm1 : 2 * denPos (instF σ' tpa) % 2 = 0 := Nat.mul_mod_right 2 _
  have hm2 : (2 * denPos (instF σ' tpb) + 1) % 2 = 1 := by omega
  rw [hd1, hd2, hm1, hm2, ← hba0d, ← hbb0d, hbw, hst]; rfl

theorem ax_218_bBwIO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 218 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, ho2, ho3, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpaI, hba⟩ := reads_bpos σ' ha; obtain ⟨tpa, hpa, haI⟩ := reads_pI σ' hpaI
  obtain ⟨_, hpbO, hbb⟩ := reads_bpos σ' hb; obtain ⟨tpb, hpb, hbO⟩ := reads_pO σ' hpbO
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, ho1', ho2', ho3', hba0, hbb0, hr0, hP0⟩ := reads_bBitwise σ' E eqs hpr0
  obtain ⟨_, hpa0, hba0d⟩ := reads_bpos σ' hba0
  obtain ⟨_, hpb0, hbb0d⟩ := reads_bpos σ' hbb0
  obtain ⟨_, _, _, hr1, ho2'', hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq ho2 ho2'
  obtain rfl := readsTerm_eq ho2 ho2''; obtain rfl := readsTerm_eq ho3 ho3'
  obtain rfl := readsTerm_eq hpa hpa0; obtain rfl := readsTerm_eq hpb hpb0
  obtain rfl := readsTerm_eq hr0 hr1; obtain rfl := readsTerm_eq hout hout'
  have hbw := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, haI, hbb, hbO, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hd1 : (2 * denPos (instF σ' tpa) + 1) / 2 = denPos (instF σ' tpa) := by omega
  have hd2 : 2 * denPos (instF σ' tpb) / 2 = denPos (instF σ' tpb) := Nat.mul_div_right _ (by omega)
  have hm1 : (2 * denPos (instF σ' tpa) + 1) % 2 = 1 := by omega
  have hm2 : 2 * denPos (instF σ' tpb) % 2 = 0 := Nat.mul_mod_right 2 _
  rw [hd1, hd2, hm1, hm2, ← hba0d, ← hbb0d, hbw, hst]; rfl

theorem ax_219_bBwII (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 219 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, ho1, ho2, ho3, ha, hb, hout, hC⟩ := reads_bBitwise σ' E eqs hreadC
  obtain ⟨_, hpaI, hba⟩ := reads_bpos σ' ha; obtain ⟨tpa, hpa, haI⟩ := reads_pI σ' hpaI
  obtain ⟨_, hpbI, hbb⟩ := reads_bpos σ' hb; obtain ⟨tpb, hpb, hbI⟩ := reads_pI σ' hpbI
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, ho1', ho2', ho3', hba0, hbb0, hr0, hP0⟩ := reads_bBitwise σ' E eqs hpr0
  obtain ⟨_, hpa0, hba0d⟩ := reads_bpos σ' hba0
  obtain ⟨_, hpb0, hbb0d⟩ := reads_bpos σ' hbb0
  obtain ⟨_, _, _, hr1, ho3'', hout', hP1⟩ := reads_bBitStep σ' E eqs hpr1
  obtain rfl := readsTerm_eq ho1 ho1'; obtain rfl := readsTerm_eq ho2 ho2'
  obtain rfl := readsTerm_eq ho3 ho3'; obtain rfl := readsTerm_eq ho3 ho3''
  obtain rfl := readsTerm_eq hpa hpa0; obtain rfl := readsTerm_eq hpb hpb0
  obtain rfl := readsTerm_eq hr0 hr1; obtain rfl := readsTerm_eq hout hout'
  have hbw := hP0.mp hs0; have hst := hP1.mp hs1
  refine hgoal (hC.mpr ?_)
  rw [hba, haI, hbb, hbI, bitwise_pos_pos (bwFn_false_false _ _ _)]
  have hd1 : (2 * denPos (instF σ' tpa) + 1) / 2 = denPos (instF σ' tpa) := by omega
  have hd2 : (2 * denPos (instF σ' tpb) + 1) / 2 = denPos (instF σ' tpb) := by omega
  have hm1 : (2 * denPos (instF σ' tpa) + 1) % 2 = 1 := by omega
  have hm2 : (2 * denPos (instF σ' tpb) + 1) % 2 = 1 := by omega
  rw [hd1, hd2, hm1, hm2, ← hba0d, ← hbb0d, hbw, hst]; rfl

/-! ## Section 3: Self-Certifying Helper & Operation Family Axioms (`220..233`, 14 Axioms) -/

theorem ax_220_mkBoolCond (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 220 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, tb, tt, tf, tce, _, hnat, hbool, htrue, hfalse, hcondR, hC⟩ :=
    reads_isBoolCond σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, trueC, ht0, hdenTrue⟩ := extract_regName_of_eq0_lhs σ' hpr0 hs0
  obtain ⟨_, boolC, hb0, hdenBool⟩ := extract_regName_of_eq0_ty σ' hpr0 hs0
  obtain ⟨_, falseC, hf1, hdenFalse⟩ := extract_regName_of_eq0_lhs σ' hpr1 hs1
  obtain ⟨_, condE, hce2, hevCond0⟩ := extract_regExpr_of_eq0 σ' hpr2 hs2
  obtain rfl := readsTerm_eq htrue ht0; obtain rfl := readsTerm_eq hbool hb0
  obtain rfl := readsTerm_eq hfalse hf1; obtain rfl := readsTerm_eq hcondR hce2
  -- Extract `natC` from the 2nd pi domain in premise 2.
  obtain ⟨_, tn2, tG2, _, _, tA2, _, hn2, hG2, _, _, hrA2, hEq2⟩ := reads_eq σ' E eqs hpr2
  have hsem2 := hEq2.mp hs2
  rw [reads_zero σ' hn2, reads_empty σ' hG2] at hsem2
  obtain ⟨_, _, _, _, _, heA2, _⟩ := hsem2 [] (fun _ => none) .empty
  obtain ⟨_, tPi2, _, hrPi2, hdPi1⟩ := reads_pi σ' hrA2
  obtain ⟨_, _, _, _, hePi2⟩ := evalExpr_inv_pi (hdPi1 ▸ heA2)
  obtain ⟨tDom2, _, hrDom2, _, hdPi2⟩ := reads_pi σ' hrPi2
  obtain ⟨_, _, _, heDom2, _⟩ := evalExpr_inv_pi (hdPi2 ▸ hePi2)
  obtain ⟨tnat2, _, hrnat2, _, hdConst2⟩ := reads_constant σ' hrDom2
  obtain ⟨natC, hdenNat2, _⟩ := evalExpr_inv_const (hdConst2 ▸ heDom2)
  have hargNat : ax.arguments[4]? = some (.regular nameSortIdx ∅) := by rw [natOps_ax_arg_eq hax 4]; rfl
  have hnoneNat1 : VarEnv.cons 0 (exprSort : MM0Sort leanNatOpsTheory) (axEnv0 ax assign.bMap) 4 = none := by
    obtain ⟨_, _, _, hnone0, _⟩ := reg_entry_of_arg_no hre hargNat
    simp [VarEnv.cons, hnone0]
  have hdenNat : denName (instF σ' tn) = SemName.embed natC :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargNat hnoneNat1 hnat hrnat2).symm.trans hdenNat2
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with | 4 => some natC | 5 => some boolC | 6 => some trueC | 7 => some falseC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 8 => some condE | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 4, hj => cases hj; exact ⟨hargNat, _, hnat, hdenNat⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, hbool, hdenBool⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, htrue, hdenTrue⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hfalse, hdenFalse⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hcondR, hevCond0⟩
  have hT := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr0, hs0⟩ rfl
  have hF := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr1, hs1⟩ rfl
  have hcTy := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr2, hs2⟩ rfl
  have hTrue := extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨3, by decide⟩) rfl
  have hFalse := extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨4, by decide⟩) rfl
  have hevCondAll : ∀ (ρ : GScope Γ), EvalExpr ρ (instF σ' tce) condE := fun ρ => by
    obtain ⟨_, _, _, hnoneCe, _⟩ := reg_entry_of_arg_no hre (by rw [natOps_ax_arg_eq hax 8]; rfl)
    exact evalExpr_rvar_closed hΓ hre σ' (by rw [natOps_ax_arg_eq hax 8]; rfl) hnoneCe hcondR hcondR hevCond0 ρ
  exact hgoal (hC.mpr ⟨natC, boolC, trueC, falseC, condE, hdenNat, hdenBool, hdenTrue, hdenFalse,
    hevCondAll, mkBoolCond_family (SpecEnvWF.toEnvClosed hwf) hT hF hcTy hTrue hFalse⟩)

theorem ax_221_mkBoolBranch (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 221 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, tb, tt, tf, tr, tbr, _, hnat, hbool, htrue, hfalse, hRR, hbrR, hC⟩ :=
    reads_isBoolBranch σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, trueC, ht0, hdenTrue⟩ := extract_regName_of_eq0_lhs σ' hpr0 hs0
  obtain ⟨_, boolC, hb0, hdenBool⟩ := extract_regName_of_eq0_ty σ' hpr0 hs0
  obtain ⟨_, falseC, hf1, hdenFalse⟩ := extract_regName_of_eq0_lhs σ' hpr1 hs1
  obtain ⟨_, R, hR2, hevR0⟩ := extract_regExpr_of_eq0 σ' hpr2 hs2
  obtain ⟨_, br, hbr3, hevBr0⟩ := extract_regExpr_of_eq0 σ' hpr3 hs3
  obtain rfl := readsTerm_eq htrue ht0; obtain rfl := readsTerm_eq hbool hb0
  obtain rfl := readsTerm_eq hfalse hf1; obtain rfl := readsTerm_eq hRR hR2; obtain rfl := readsTerm_eq hbrR hbr3
  -- Extract `natC` from the 5-deep return type of `br` in premise 3.
  obtain ⟨_, tn3, tG3, _, _, tA3, _, hn3, hG3, _, _, hrA3, hEq3⟩ := reads_eq σ' E eqs hpr3
  have hsem3 := hEq3.mp hs3
  rw [reads_zero σ' hn3, reads_empty σ' hG3] at hsem3
  obtain ⟨_, _, _, _, _, heA3, _⟩ := hsem3 [] (fun _ => none) .empty
  obtain ⟨_, _, _, hrP1, hd1⟩ := reads_pi σ' hrA3; obtain ⟨_, _, _, _, he1⟩ := evalExpr_inv_pi (hd1 ▸ heA3)
  obtain ⟨_, _, _, hrP2, hd2⟩ := reads_pi σ' hrP1; obtain ⟨_, _, _, _, he2⟩ := evalExpr_inv_pi (hd2 ▸ he1)
  obtain ⟨_, _, _, hrP3, hd3⟩ := reads_pi σ' hrP2; obtain ⟨_, _, _, _, he3⟩ := evalExpr_inv_pi (hd3 ▸ he2)
  obtain ⟨_, _, _, hrP4, hd4⟩ := reads_pi σ' hrP3; obtain ⟨_, _, _, _, he4⟩ := evalExpr_inv_pi (hd4 ▸ he3)
  obtain ⟨_, _, _, hrRet, hd5⟩ := reads_pi σ' hrP4; obtain ⟨_, _, _, _, heRet⟩ := evalExpr_inv_pi (hd5 ▸ he4)
  obtain ⟨tnat5, _, hrnat5, _, hdConst5⟩ := reads_constant σ' hrRet
  obtain ⟨natC, hdenNat5, _⟩ := evalExpr_inv_const (hdConst5 ▸ heRet)
  have hargNat : ax.arguments[7]? = some (.regular nameSortIdx ∅) := by rw [natOps_ax_arg_eq hax 7]; rfl
  have hnoneNat5 : VarEnv.cons 4 (exprSort : MM0Sort leanNatOpsTheory) (VarEnv.cons 3 (exprSort : MM0Sort leanNatOpsTheory) (VarEnv.cons 2 (exprSort : MM0Sort leanNatOpsTheory)
      (VarEnv.cons 1 (exprSort : MM0Sort leanNatOpsTheory) (VarEnv.cons 0 (exprSort : MM0Sort leanNatOpsTheory) (axEnv0 ax assign.bMap))))) 7 = none := by
    obtain ⟨_, _, _, hnone0, _⟩ := reg_entry_of_arg_no hre hargNat
    simp [VarEnv.cons, hnone0]
  have hdenNat : denName (instF σ' tn) = SemName.embed natC :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargNat hnoneNat5 hnat hrnat5).symm.trans hdenNat5
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with | 7 => some natC | 8 => some boolC | 9 => some trueC | 10 => some falseC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 11 => some R | 12 => some br | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 7, hj => cases hj; exact ⟨hargNat, _, hnat, hdenNat⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hbool, hdenBool⟩
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, htrue, hdenTrue⟩
    | 10, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 10]; rfl, _, hfalse, hdenFalse⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 11, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 11]; rfl, _, hRR, hevR0⟩
    | 12, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 12]; rfl, _, hbrR, hevBr0⟩
  have hT := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr0, hs0⟩ rfl
  have hF := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr1, hs1⟩ rfl
  have hRTy := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr2, hs2⟩ rfl
  have hbrTy := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr3, hs3⟩ rfl
  have hTrue := extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨4, by decide⟩) rfl
  have hFalse := extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨5, by decide⟩) rfl
  have hevRAll : ∀ (ρ : GScope Γ), EvalExpr ρ (instF σ' tr) R := fun ρ => by
    obtain ⟨_, _, _, hnoneR, _⟩ := reg_entry_of_arg_no hre (by rw [natOps_ax_arg_eq hax 11]; rfl)
    exact evalExpr_rvar_closed hΓ hre σ' (by rw [natOps_ax_arg_eq hax 11]; rfl) hnoneR hRR hRR hevR0 ρ
  have hevBrAll : ∀ (ρ : GScope Γ), EvalExpr ρ (instF σ' tbr) br := fun ρ => by
    obtain ⟨_, _, _, hnoneBr, _⟩ := reg_entry_of_arg_no hre (by rw [natOps_ax_arg_eq hax 12]; rfl)
    exact evalExpr_rvar_closed hΓ hre σ' (by rw [natOps_ax_arg_eq hax 12]; rfl) hnoneBr hbrR hbrR hevBr0 ρ
  exact hgoal (hC.mpr ⟨natC, boolC, trueC, falseC, R, br, hdenNat, hdenBool, hdenTrue, hdenFalse,
    hevRAll, hevBrAll, mkBoolBranch_family (SpecEnvWF.toEnvClosed hwf) hT hF hRTy hbrTy hTrue hFalse⟩)

theorem ax_222_mkNatEagerId (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 222 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, teg, hw, hnat, hegR, hC⟩ := reads_isNatEager σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, _, _, _⟩ := hP0.mp hs0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, eagerE, heg3, hevEg0⟩ := extract_regExpr_of_eq0 σ' hpr3 hs3
  obtain rfl := readsTerm_eq hegR heg3
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with | 2 => some Spec.natName | 3 => some Spec.natZeroName | 4 => some Spec.natSuccName | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 5 => some eagerE | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 2, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 2]; rfl, _, hnat, hdenNat⟩
    | 3, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 3]; rfl, _, hzero0, hdenZero⟩
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hsucc0, hdenSucc⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, hegR, hevEg0⟩
  have heTy := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr3, hs3⟩ rfl
  have heEq := extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨4, by decide⟩) rfl
  have hevEgAll : ∀ (ρ : GScope Γ), EvalExpr ρ (instF σ' teg) eagerE := fun ρ => by
    obtain ⟨_, _, _, hnoneEg, _⟩ := reg_entry_of_arg_no hre (by rw [natOps_ax_arg_eq hax 5]; rfl)
    exact evalExpr_rvar_closed hΓ hre σ' (by rw [natOps_ax_arg_eq hax 5]; rfl) hnoneEg hegR hegR hevEg0 ρ
  exact hgoal (hC.mpr ⟨hdenNat, eagerE, hevEgAll,
    mkNatEagerId_family (SpecEnvWF.toEnvClosed hwf) heTy heEq⟩)

theorem ax_223_mkNatEagerBeq (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 223 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, teg, hw, hnat, hegR, hC⟩ := reads_isNatEager σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, hnat0, hbeq0, hbool0, htrue0, hfalse0, hP0⟩ := reads_isNatBeq σ' E eqs hpr0
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hnat1, hbool1, htrue1, hfalse1, hcond1, hP1⟩ := reads_isBoolCond σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw1
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat1
  obtain rfl := readsTerm_eq hbool0 hbool1; obtain rfl := readsTerm_eq htrue0 htrue1
  obtain rfl := readsTerm_eq hfalse0 hfalse1
  obtain ⟨hdenNat, beqC, boolC, trueC, falseC, hdenBeq, hdenBool, hdenTrue, hdenFalse, hbeqFam⟩ := hP0.mp hs0
  obtain ⟨natC1, boolC1, trueC1, falseC1, condE, hdn1, hdb1, hdt1, hdf1, hevCond, hcondFam⟩ := hP1.mp hs1
  have hEqN : natC1 = Spec.natName := SemName.embed_injective (hdn1.symm.trans hdenNat); subst natC1
  have hEqB : boolC1 = boolC := SemName.embed_injective (hdb1.symm.trans hdenBool); subst boolC1
  have hEqT : trueC1 = trueC := SemName.embed_injective (hdt1.symm.trans hdenTrue); subst trueC1
  have hEqF : falseC1 = falseC := SemName.embed_injective (hdf1.symm.trans hdenFalse); subst falseC1
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, eagerE, heg2, hevEg0⟩ := extract_regExpr_of_eq0 σ' hpr2 hs2
  obtain rfl := readsTerm_eq hegR heg2
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 2 => some Spec.natName | 3 => some beqC | 4 => some boolC
    | 5 => some trueC | 6 => some falseC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 7 => some condE | 8 => some eagerE | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 2, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 2]; rfl, _, hnat, hdenNat⟩
    | 3, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 3]; rfl, _, hbeq0, hdenBeq⟩
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hbool0, hdenBool⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, htrue0, hdenTrue⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hfalse0, hdenFalse⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hcond1, hevCond (fun _ => none)⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hegR, hevEg0⟩
  have heTy := extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr2, hs2⟩ rfl
  have heEq := extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨3, by decide⟩) rfl
  have hevEgAll : ∀ (ρ : GScope Γ), EvalExpr ρ (instF σ' teg) eagerE := fun ρ => by
    obtain ⟨_, _, _, hnoneEg, _⟩ := reg_entry_of_arg_no hre (by rw [natOps_ax_arg_eq hax 8]; rfl)
    exact evalExpr_rvar_closed hΓ hre σ' (by rw [natOps_ax_arg_eq hax 8]; rfl) hnoneEg hegR hegR hevEg0 ρ
  exact hgoal (hC.mpr ⟨hdenNat, eagerE, hevEgAll,
    mkNatEagerBeq_family (SpecEnvWF.toEnvClosed hwf) hbeqFam hcondFam heTy heEq⟩)

theorem ax_224_mkNatDiv (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 224 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hdivR, hC⟩ := reads_isNatDiv σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hadd3, hP3⟩ := reads_isNatAdd σ' E eqs hpr3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hw4, hnat4, hsub4, hP4⟩ := reads_isNatSub σ' E eqs hpr4
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw5, hnat5, hble5, hbool5, htrue5, hfalse5, hP5⟩ := reads_isNatBle σ' E eqs hpr5
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, hw6, hnat6, hbool6, htrue6, hfalse6, hR6, hbr6, hP6⟩ := reads_isBoolBranch σ' E eqs hpr6
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hw hw4; obtain rfl := readsTerm_eq hw hw5; obtain rfl := readsTerm_eq hw hw6
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat3
  obtain rfl := readsTerm_eq hnat hnat4; obtain rfl := readsTerm_eq hnat hnat5; obtain rfl := readsTerm_eq hnat hnat6
  obtain rfl := readsTerm_eq hbool5 hbool6; obtain rfl := readsTerm_eq htrue5 htrue6; obtain rfl := readsTerm_eq hfalse5 hfalse6
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP0.mp hs0
  obtain ⟨_, addC, hdenAdd, haddFam⟩ := hP3.mp hs3
  obtain ⟨_, subC, hdenSub, hsubFam⟩ := hP4.mp hs4
  obtain ⟨_, bleC, boolC, trueC, falseC, hdenBle, hdenBool, hdenTrue, hdenFalse, hbleFam⟩ := hP5.mp hs5
  obtain ⟨natC6, boolC6, trueC6, falseC6, R, br, hdn6, hdb6, hdt6, hdf6, hevR, hevBr, hbrFam⟩ := hP6.mp hs6
  have hEqN : natC6 = Spec.natName := SemName.embed_injective (hdn6.symm.trans hdenNat); subst natC6
  have hEqB : boolC6 = boolC := SemName.embed_injective (hdb6.symm.trans hdenBool); subst boolC6
  have hEqT : trueC6 = trueC := SemName.embed_injective (hdt6.symm.trans hdenTrue); subst trueC6
  have hEqF : falseC6 = falseC := SemName.embed_injective (hdf6.symm.trans hdenFalse); subst falseC6
  obtain ⟨_, hpr7, hs7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, ltP, hltPR, hevLtP⟩ := extract_regExpr_of_eq0 σ' hpr7 hs7
  obtain ⟨_, hpr8, hs8⟩ := hps ⟨8, by decide⟩
  obtain ⟨_, leP, hlePR, hevLeP⟩ := extract_regExpr_of_eq0 σ' hpr8 hs8
  obtain ⟨_, hpr9, hs9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, decLtR, hdecLtRR, hevDecLtR⟩ := extract_regExpr_of_eq0 σ' hpr9 hs9
  obtain ⟨_, hpr10, hs10⟩ := hps ⟨10, by decide⟩
  obtain ⟨_, decLeR, hdecLeRR, hevDecLeR⟩ := extract_regExpr_of_eq0 σ' hpr10 hs10
  obtain ⟨_, hpr11, hs11⟩ := hps ⟨11, by decide⟩
  obtain ⟨_, ltSucc, hltSuccR, hevLtSucc⟩ := extract_regExpr_of_eq0 σ' hpr11 hs11
  obtain ⟨_, hpr12, hs12⟩ := hps ⟨12, by decide⟩
  obtain ⟨_, fuelStep, hfsR, hevFs⟩ := extract_regExpr_of_eq0 σ' hpr12 hs12
  obtain ⟨_, hpr13, hs13⟩ := hps ⟨13, by decide⟩
  obtain ⟨_, go, hgoR, hevGo⟩ := extract_regExpr_of_eq0 σ' hpr13 hs13
  obtain ⟨_, hpr14, hs14⟩ := hps ⟨14, by decide⟩
  obtain ⟨_, divC, hdiv14, hdenDiv⟩ := extract_regName_of_eq0_lhs σ' hpr14 hs14
  obtain rfl := readsTerm_eq hdivR hdiv14
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 7 => some Spec.natName | 8 => some Spec.natZeroName | 9 => some Spec.natSuccName
    | 10 => some addC | 11 => some subC | 12 => some bleC
    | 13 => some boolC | 14 => some trueC | 15 => some falseC | 16 => some divC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with
    | 17 => some R | 18 => some br | 19 => some ltP | 20 => some leP
    | 21 => some decLtR | 22 => some decLeR | 23 => some ltSucc
    | 24 => some fuelStep | 25 => some go | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hnat, hdenNat⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hzero0, hdenZero⟩
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, hsucc0, hdenSucc⟩
    | 10, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 10]; rfl, _, hadd3, hdenAdd⟩
    | 11, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 11]; rfl, _, hsub4, hdenSub⟩
    | 12, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 12]; rfl, _, hble5, hdenBle⟩
    | 13, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 13]; rfl, _, hbool5, hdenBool⟩
    | 14, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 14]; rfl, _, htrue5, hdenTrue⟩
    | 15, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 15]; rfl, _, hfalse5, hdenFalse⟩
    | 16, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 16]; rfl, _, hdivR, hdenDiv⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 17, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 17]; rfl, _, hR6, hevR (fun _ => none)⟩
    | 18, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 18]; rfl, _, hbr6, hevBr (fun _ => none)⟩
    | 19, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 19]; rfl, _, hltPR, hevLtP⟩
    | 20, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 20]; rfl, _, hlePR, hevLeP⟩
    | 21, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 21]; rfl, _, hdecLtRR, hevDecLtR⟩
    | 22, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 22]; rfl, _, hdecLeRR, hevDecLeR⟩
    | 23, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 23]; rfl, _, hltSuccR, hevLtSucc⟩
    | 24, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 24]; rfl, _, hfsR, hevFs⟩
    | 25, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 25]; rfl, _, hgoR, hevGo⟩
  exact hgoal (hC.mpr ⟨hdenNat, divC, hdenDiv,
    mkNatDiv_family hlkNat (SpecEnvWF.toEnvClosed hwf)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨1, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
      haddFam hsubFam hbleFam hbrFam
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr7, hs7⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr8, hs8⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr9, hs9⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr10, hs10⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr11, hs11⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr12, hs12⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr13, hs13⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr14, hs14⟩ rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨15, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨16, by decide⟩) rfl)⟩)

theorem ax_225_mkNatModCore (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 225 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hmodR, hC⟩ := reads_isNatMod σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hsub3, hP3⟩ := reads_isNatSub σ' E eqs hpr3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw4, hnat4, hble4, hbool4, htrue4, hfalse4, hP4⟩ := reads_isNatBle σ' E eqs hpr4
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, hw5, hnat5, hbool5, htrue5, hfalse5, hR5, hbr5, hP5⟩ := reads_isBoolBranch σ' E eqs hpr5
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hw hw4; obtain rfl := readsTerm_eq hw hw5
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat3
  obtain rfl := readsTerm_eq hnat hnat4; obtain rfl := readsTerm_eq hnat hnat5
  obtain rfl := readsTerm_eq hbool4 hbool5; obtain rfl := readsTerm_eq htrue4 htrue5; obtain rfl := readsTerm_eq hfalse4 hfalse5
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP0.mp hs0
  obtain ⟨_, subC, hdenSub, hsubFam⟩ := hP3.mp hs3
  obtain ⟨_, bleC, boolC, trueC, falseC, hdenBle, hdenBool, hdenTrue, hdenFalse, hbleFam⟩ := hP4.mp hs4
  obtain ⟨natC5, boolC5, trueC5, falseC5, R, br, hdn5, hdb5, hdt5, hdf5, hevR, hevBr, hbrFam⟩ := hP5.mp hs5
  have hEqN : natC5 = Spec.natName := SemName.embed_injective (hdn5.symm.trans hdenNat); subst natC5
  have hEqB : boolC5 = boolC := SemName.embed_injective (hdb5.symm.trans hdenBool); subst boolC5
  have hEqT : trueC5 = trueC := SemName.embed_injective (hdt5.symm.trans hdenTrue); subst trueC5
  have hEqF : falseC5 = falseC := SemName.embed_injective (hdf5.symm.trans hdenFalse); subst falseC5
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, ltP, hltPR, hevLtP⟩ := extract_regExpr_of_eq0 σ' hpr6 hs6
  obtain ⟨_, hpr7, hs7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, leP, hlePR, hevLeP⟩ := extract_regExpr_of_eq0 σ' hpr7 hs7
  obtain ⟨_, hpr8, hs8⟩ := hps ⟨8, by decide⟩
  obtain ⟨_, decLtR, hdecLtRR, hevDecLtR⟩ := extract_regExpr_of_eq0 σ' hpr8 hs8
  obtain ⟨_, hpr9, hs9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, decLeR, hdecLeRR, hevDecLeR⟩ := extract_regExpr_of_eq0 σ' hpr9 hs9
  obtain ⟨_, hpr10, hs10⟩ := hps ⟨10, by decide⟩
  obtain ⟨_, ltSucc, hltSuccR, hevLtSucc⟩ := extract_regExpr_of_eq0 σ' hpr10 hs10
  obtain ⟨_, hpr11, hs11⟩ := hps ⟨11, by decide⟩
  obtain ⟨_, fuelStep, hfsR, hevFs⟩ := extract_regExpr_of_eq0 σ' hpr11 hs11
  obtain ⟨_, hpr12, hs12⟩ := hps ⟨12, by decide⟩
  obtain ⟨_, go, hgoR, hevGo⟩ := extract_regExpr_of_eq0 σ' hpr12 hs12
  obtain ⟨_, hpr13, hs13⟩ := hps ⟨13, by decide⟩
  obtain ⟨_, modC, hmod13, hdenMod⟩ := extract_regName_of_eq0_lhs σ' hpr13 hs13
  obtain rfl := readsTerm_eq hmodR hmod13
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 7 => some Spec.natName | 8 => some Spec.natZeroName | 9 => some Spec.natSuccName
    | 10 => some subC | 11 => some bleC | 12 => some boolC
    | 13 => some trueC | 14 => some falseC | 15 => some modC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with
    | 16 => some R | 17 => some br | 18 => some ltP | 19 => some leP
    | 20 => some decLtR | 21 => some decLeR | 22 => some ltSucc
    | 23 => some fuelStep | 24 => some go | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hnat, hdenNat⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hzero0, hdenZero⟩
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, hsucc0, hdenSucc⟩
    | 10, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 10]; rfl, _, hsub3, hdenSub⟩
    | 11, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 11]; rfl, _, hble4, hdenBle⟩
    | 12, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 12]; rfl, _, hbool4, hdenBool⟩
    | 13, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 13]; rfl, _, htrue4, hdenTrue⟩
    | 14, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 14]; rfl, _, hfalse4, hdenFalse⟩
    | 15, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 15]; rfl, _, hmodR, hdenMod⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 16, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 16]; rfl, _, hR5, hevR (fun _ => none)⟩
    | 17, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 17]; rfl, _, hbr5, hevBr (fun _ => none)⟩
    | 18, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 18]; rfl, _, hltPR, hevLtP⟩
    | 19, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 19]; rfl, _, hlePR, hevLeP⟩
    | 20, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 20]; rfl, _, hdecLtRR, hevDecLtR⟩
    | 21, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 21]; rfl, _, hdecLeRR, hevDecLeR⟩
    | 22, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 22]; rfl, _, hltSuccR, hevLtSucc⟩
    | 23, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 23]; rfl, _, hfsR, hevFs⟩
    | 24, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 24]; rfl, _, hgoR, hevGo⟩
  exact hgoal (hC.mpr ⟨hdenNat, modC, hdenMod,
    mkNatModCore_family hlkNat (SpecEnvWF.toEnvClosed hwf)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨1, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
      hsubFam hbleFam hbrFam
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr6, hs6⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr7, hs7⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr8, hs8⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr9, hs9⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr10, hs10⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr11, hs11⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr12, hs12⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr13, hs13⟩ rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨14, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨15, by decide⟩) rfl)⟩)

theorem ax_226_mkNatModWrap (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 226 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hmodR, hC⟩ := reads_isNatMod σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw3, hnat3, hble3, hbool3, htrue3, hfalse3, hP3⟩ := reads_isNatBle σ' E eqs hpr3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, hw4, hnat4, hbool4, htrue4, hfalse4, hR4, hbr4, hP4⟩ := reads_isBoolBranch σ' E eqs hpr4
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, _, _, hw5, hnat5, hcore5, hP5⟩ := reads_isNatMod σ' E eqs hpr5
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hw hw4; obtain rfl := readsTerm_eq hw hw5
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat3
  obtain rfl := readsTerm_eq hnat hnat4; obtain rfl := readsTerm_eq hnat hnat5
  obtain rfl := readsTerm_eq hbool3 hbool4; obtain rfl := readsTerm_eq htrue3 htrue4; obtain rfl := readsTerm_eq hfalse3 hfalse4
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP0.mp hs0
  obtain ⟨_, bleC, boolC, trueC, falseC, hdenBle, hdenBool, hdenTrue, hdenFalse, hbleFam⟩ := hP3.mp hs3
  obtain ⟨natC4, boolC4, trueC4, falseC4, R, br, hdn4, hdb4, hdt4, hdf4, hevR, hevBr, hbrFam⟩ := hP4.mp hs4
  obtain ⟨_, coreC, hdenCore, hcoreFam⟩ := hP5.mp hs5
  have hEqN : natC4 = Spec.natName := SemName.embed_injective (hdn4.symm.trans hdenNat); subst natC4
  have hEqB : boolC4 = boolC := SemName.embed_injective (hdb4.symm.trans hdenBool); subst boolC4
  have hEqT : trueC4 = trueC := SemName.embed_injective (hdt4.symm.trans hdenTrue); subst trueC4
  have hEqF : falseC4 = falseC := SemName.embed_injective (hdf4.symm.trans hdenFalse); subst falseC4
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, leP, hlePR, hevLeP⟩ := extract_regExpr_of_eq0 σ' hpr6 hs6
  obtain ⟨_, hpr7, hs7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, decLeR, hdecLeRR, hevDecLeR⟩ := extract_regExpr_of_eq0 σ' hpr7 hs7
  obtain ⟨_, hpr8, hs8⟩ := hps ⟨8, by decide⟩
  obtain ⟨_, modC, hmod8, hdenMod⟩ := extract_regName_of_eq0_lhs σ' hpr8 hs8
  obtain rfl := readsTerm_eq hmodR hmod8
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 4 => some Spec.natName | 5 => some Spec.natZeroName | 6 => some Spec.natSuccName
    | 7 => some bleC | 8 => some boolC | 9 => some trueC | 10 => some falseC
    | 11 => some coreC | 12 => some modC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 13 => some R | 14 => some br | 15 => some leP | 16 => some decLeR | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hnat, hdenNat⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, hzero0, hdenZero⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hsucc0, hdenSucc⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hble3, hdenBle⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hbool3, hdenBool⟩
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, htrue3, hdenTrue⟩
    | 10, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 10]; rfl, _, hfalse3, hdenFalse⟩
    | 11, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 11]; rfl, _, hcore5, hdenCore⟩
    | 12, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 12]; rfl, _, hmodR, hdenMod⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 13, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 13]; rfl, _, hR4, hevR (fun _ => none)⟩
    | 14, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 14]; rfl, _, hbr4, hevBr (fun _ => none)⟩
    | 15, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 15]; rfl, _, hlePR, hevLeP⟩
    | 16, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 16]; rfl, _, hdecLeRR, hevDecLeR⟩
  exact hgoal (hC.mpr ⟨hdenNat, modC, hdenMod,
    mkNatModWrap_family hlkNat (SpecEnvWF.toEnvClosed hwf)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨1, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
      hbleFam hbrFam hcoreFam
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr6, hs6⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr7, hs7⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr8, hs8⟩ rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨9, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨10, by decide⟩) rfl)⟩)

theorem ax_227_mkNatGcd (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 227 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hgcdR, hC⟩ := reads_isNatGcd σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hadd3, hP3⟩ := reads_isNatAdd σ' E eqs hpr3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hw4, hnat4, hmod4, hP4⟩ := reads_isNatMod σ' E eqs hpr4
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw5, hnat5, hbeq5, hbool5, htrue5, hfalse5, hP5⟩ := reads_isNatBeq σ' E eqs hpr5
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, hw6, hnat6, hbool6, htrue6, hfalse6, hR6, hbr6, hP6⟩ := reads_isBoolBranch σ' E eqs hpr6
  obtain ⟨_, hpr7, hs7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, _, _, hw7, hnat7, heg7, hP7⟩ := reads_isNatEager σ' E eqs hpr7
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hw hw4; obtain rfl := readsTerm_eq hw hw5
  obtain rfl := readsTerm_eq hw hw6; obtain rfl := readsTerm_eq hw hw7
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat3
  obtain rfl := readsTerm_eq hnat hnat4; obtain rfl := readsTerm_eq hnat hnat5
  obtain rfl := readsTerm_eq hnat hnat6; obtain rfl := readsTerm_eq hnat hnat7
  obtain rfl := readsTerm_eq hbool5 hbool6; obtain rfl := readsTerm_eq htrue5 htrue6; obtain rfl := readsTerm_eq hfalse5 hfalse6
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP0.mp hs0
  obtain ⟨_, addC, hdenAdd, haddFam⟩ := hP3.mp hs3
  obtain ⟨_, modC, hdenMod, hmodFam⟩ := hP4.mp hs4
  obtain ⟨_, beqC, boolC, trueC, falseC, hdenBeq, hdenBool, hdenTrue, hdenFalse, hbeqFam⟩ := hP5.mp hs5
  obtain ⟨natC6, boolC6, trueC6, falseC6, R, br, hdn6, hdb6, hdt6, hdf6, hevR, hevBr, hbrFam⟩ := hP6.mp hs6
  obtain ⟨_, eagerE, hevEg, hegFam⟩ := hP7.mp hs7
  have hEqN : natC6 = Spec.natName := SemName.embed_injective (hdn6.symm.trans hdenNat); subst natC6
  have hEqB : boolC6 = boolC := SemName.embed_injective (hdb6.symm.trans hdenBool); subst boolC6
  have hEqT : trueC6 = trueC := SemName.embed_injective (hdt6.symm.trans hdenTrue); subst trueC6
  have hEqF : falseC6 = falseC := SemName.embed_injective (hdf6.symm.trans hdenFalse); subst falseC6
  obtain ⟨_, hpr8, hs8⟩ := hps ⟨8, by decide⟩
  obtain ⟨_, ltP, hltPR, hevLtP⟩ := extract_regExpr_of_eq0 σ' hpr8 hs8
  obtain ⟨_, hpr9, hs9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, eqP, heqPR, hevEqP⟩ := extract_regExpr_of_eq0 σ' hpr9 hs9
  obtain ⟨_, hpr10, hs10⟩ := hps ⟨10, by decide⟩
  obtain ⟨_, decEqR, hdecEqRR, hevDecEqR⟩ := extract_regExpr_of_eq0 σ' hpr10 hs10
  obtain ⟨_, hpr11, hs11⟩ := hps ⟨11, by decide⟩
  obtain ⟨_, ltSucc, hltSuccR, hevLtSucc⟩ := extract_regExpr_of_eq0 σ' hpr11 hs11
  obtain ⟨_, hpr12, hs12⟩ := hps ⟨12, by decide⟩
  obtain ⟨_, fuelStep, hfsR, hevFs⟩ := extract_regExpr_of_eq0 σ' hpr12 hs12
  obtain ⟨_, hpr13, hs13⟩ := hps ⟨13, by decide⟩
  obtain ⟨_, go, hgoR, hevGo⟩ := extract_regExpr_of_eq0 σ' hpr13 hs13
  obtain ⟨_, hpr14, hs14⟩ := hps ⟨14, by decide⟩
  obtain ⟨_, gcdC, hgcd14, hdenGcd⟩ := extract_regName_of_eq0_lhs σ' hpr14 hs14
  obtain rfl := readsTerm_eq hgcdR hgcd14
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 6 => some Spec.natName | 7 => some Spec.natZeroName | 8 => some Spec.natSuccName
    | 9 => some addC | 10 => some modC | 11 => some beqC
    | 12 => some boolC | 13 => some trueC | 14 => some falseC | 15 => some gcdC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with
    | 16 => some R | 17 => some br | 18 => some eagerE | 19 => some ltP
    | 20 => some eqP | 21 => some decEqR | 22 => some ltSucc
    | 23 => some fuelStep | 24 => some go | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hnat, hdenNat⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hzero0, hdenZero⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hsucc0, hdenSucc⟩
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, hadd3, hdenAdd⟩
    | 10, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 10]; rfl, _, hmod4, hdenMod⟩
    | 11, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 11]; rfl, _, hbeq5, hdenBeq⟩
    | 12, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 12]; rfl, _, hbool5, hdenBool⟩
    | 13, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 13]; rfl, _, htrue5, hdenTrue⟩
    | 14, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 14]; rfl, _, hfalse5, hdenFalse⟩
    | 15, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 15]; rfl, _, hgcdR, hdenGcd⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 16, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 16]; rfl, _, hR6, hevR (fun _ => none)⟩
    | 17, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 17]; rfl, _, hbr6, hevBr (fun _ => none)⟩
    | 18, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 18]; rfl, _, heg7, hevEg (fun _ => none)⟩
    | 19, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 19]; rfl, _, hltPR, hevLtP⟩
    | 20, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 20]; rfl, _, heqPR, hevEqP⟩
    | 21, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 21]; rfl, _, hdecEqRR, hevDecEqR⟩
    | 22, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 22]; rfl, _, hltSuccR, hevLtSucc⟩
    | 23, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 23]; rfl, _, hfsR, hevFs⟩
    | 24, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 24]; rfl, _, hgoR, hevGo⟩
  exact hgoal (hC.mpr ⟨hdenNat, gcdC, hdenGcd,
    mkNatGcd_family hlkNat (SpecEnvWF.toEnvClosed hwf)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨1, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
      haddFam hmodFam hbeqFam hbrFam hegFam
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr8, hs8⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr9, hs9⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr10, hs10⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr11, hs11⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr12, hs12⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr13, hs13⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr14, hs14⟩ rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨15, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨16, by decide⟩) rfl)⟩)

theorem ax_228_mkNatLog2 (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 228 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hlogR, hC⟩ := reads_isNatLog2 σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hdiv3, hP3⟩ := reads_isNatDiv σ' E eqs hpr3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw4, hnat4, hble4, hbool4, htrue4, hfalse4, hP4⟩ := reads_isNatBle σ' E eqs hpr4
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw5, hnat5, hbool5, htrue5, hfalse5, hcond5, hP5⟩ := reads_isBoolCond σ' E eqs hpr5
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hw hw4; obtain rfl := readsTerm_eq hw hw5
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat3
  obtain rfl := readsTerm_eq hnat hnat4; obtain rfl := readsTerm_eq hnat hnat5
  obtain rfl := readsTerm_eq hbool4 hbool5; obtain rfl := readsTerm_eq htrue4 htrue5; obtain rfl := readsTerm_eq hfalse4 hfalse5
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP0.mp hs0
  obtain ⟨_, divC, hdenDiv, hdivFam⟩ := hP3.mp hs3
  obtain ⟨_, bleC, boolC, trueC, falseC, hdenBle, hdenBool, hdenTrue, hdenFalse, hbleFam⟩ := hP4.mp hs4
  obtain ⟨natC5, boolC5, trueC5, falseC5, condE, hdn5, hdb5, hdt5, hdf5, hevCond, hcondFam⟩ := hP5.mp hs5
  have hEqN : natC5 = Spec.natName := SemName.embed_injective (hdn5.symm.trans hdenNat); subst natC5
  have hEqB : boolC5 = boolC := SemName.embed_injective (hdb5.symm.trans hdenBool); subst boolC5
  have hEqT : trueC5 = trueC := SemName.embed_injective (hdt5.symm.trans hdenTrue); subst trueC5
  have hEqF : falseC5 = falseC := SemName.embed_injective (hdf5.symm.trans hdenFalse); subst falseC5
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, go, hgoR, hevGo⟩ := extract_regExpr_of_eq0 σ' hpr6 hs6
  obtain ⟨_, hpr7, hs7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, log2C, hlog7, hdenLog2⟩ := extract_regName_of_eq0_lhs σ' hpr7 hs7
  obtain rfl := readsTerm_eq hlogR hlog7
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 3 => some Spec.natName | 4 => some Spec.natZeroName | 5 => some Spec.natSuccName
    | 6 => some divC | 7 => some bleC | 8 => some boolC
    | 9 => some trueC | 10 => some falseC | 11 => some log2C | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 12 => some condE | 13 => some go | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 3, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 3]; rfl, _, hnat, hdenNat⟩
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hzero0, hdenZero⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, hsucc0, hdenSucc⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hdiv3, hdenDiv⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hble4, hdenBle⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hbool4, hdenBool⟩
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, htrue4, hdenTrue⟩
    | 10, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 10]; rfl, _, hfalse4, hdenFalse⟩
    | 11, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 11]; rfl, _, hlogR, hdenLog2⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 12, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 12]; rfl, _, hcond5, hevCond (fun _ => none)⟩
    | 13, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 13]; rfl, _, hgoR, hevGo⟩
  exact hgoal (hC.mpr ⟨hdenNat, log2C, hdenLog2,
    mkNatLog2_family hlkNat (SpecEnvWF.toEnvClosed hwf)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨1, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
      hdivFam hbleFam hcondFam
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr6, hs6⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr7, hs7⟩ rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨8, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨9, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨10, by decide⟩) rfl)⟩)

theorem ax_229_mkNatBitwise (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 229 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hnat, hboolR, htrueR, hfalseR, hbwR, hC⟩ :=
    reads_isNatBitwise σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hadd3, hP3⟩ := reads_isNatAdd σ' E eqs hpr3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hw4, hnat4, hdiv4, hP4⟩ := reads_isNatDiv σ' E eqs hpr4
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, _, _, hw5, hnat5, hmod5, hP5⟩ := reads_isNatMod σ' E eqs hpr5
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw6, hnat6, hbeq6, hbool6, htrue6, hfalse6, hP6⟩ := reads_isNatBeq σ' E eqs hpr6
  obtain ⟨_, hpr7, hs7⟩ := hps ⟨7, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw7, hnat7, hbool7, htrue7, hfalse7, hcond7, hP7⟩ := reads_isBoolCond σ' E eqs hpr7
  obtain ⟨_, hpr8, hs8⟩ := hps ⟨8, by decide⟩
  obtain ⟨_, _, _, _, _, _, _, hw8, hnat8, hbool8, htrue8, hfalse8, hR8, hbr8, hP8⟩ := reads_isBoolBranch σ' E eqs hpr8
  obtain ⟨_, hpr9, hs9⟩ := hps ⟨9, by decide⟩
  obtain ⟨_, _, _, hw9, hnat9, heg9, hP9⟩ := reads_isNatEager σ' E eqs hpr9
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hw hw4; obtain rfl := readsTerm_eq hw hw5
  obtain rfl := readsTerm_eq hw hw6; obtain rfl := readsTerm_eq hw hw7
  obtain rfl := readsTerm_eq hw hw8; obtain rfl := readsTerm_eq hw hw9
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat3
  obtain rfl := readsTerm_eq hnat hnat4; obtain rfl := readsTerm_eq hnat hnat5
  obtain rfl := readsTerm_eq hnat hnat6; obtain rfl := readsTerm_eq hnat hnat7
  obtain rfl := readsTerm_eq hnat hnat8; obtain rfl := readsTerm_eq hnat hnat9
  obtain rfl := readsTerm_eq hboolR hbool6; obtain rfl := readsTerm_eq hboolR hbool7; obtain rfl := readsTerm_eq hboolR hbool8
  obtain rfl := readsTerm_eq htrueR htrue6; obtain rfl := readsTerm_eq htrueR htrue7; obtain rfl := readsTerm_eq htrueR htrue8
  obtain rfl := readsTerm_eq hfalseR hfalse6; obtain rfl := readsTerm_eq hfalseR hfalse7; obtain rfl := readsTerm_eq hfalseR hfalse8
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP0.mp hs0
  obtain ⟨_, addC, hdenAdd, haddFam⟩ := hP3.mp hs3
  obtain ⟨_, divC, hdenDiv, hdivFam⟩ := hP4.mp hs4
  obtain ⟨_, modC, hdenMod, hmodFam⟩ := hP5.mp hs5
  obtain ⟨_, beqC, boolC, trueC, falseC, hdenBeq, hdenBool, hdenTrue, hdenFalse, hbeqFam⟩ := hP6.mp hs6
  obtain ⟨natC7, boolC7, trueC7, falseC7, condE, hdn7, hdb7, hdt7, hdf7, hevCond, hcondFam⟩ := hP7.mp hs7
  obtain ⟨natC8, boolC8, trueC8, falseC8, R, br, hdn8, hdb8, hdt8, hdf8, hevR, hevBr, hbrFam⟩ := hP8.mp hs8
  obtain ⟨_, eagerE, hevEg, hegFam⟩ := hP9.mp hs9
  have hEqN7 : natC7 = Spec.natName := SemName.embed_injective (hdn7.symm.trans hdenNat); subst natC7
  have hEqB7 : boolC7 = boolC := SemName.embed_injective (hdb7.symm.trans hdenBool); subst boolC7
  have hEqT7 : trueC7 = trueC := SemName.embed_injective (hdt7.symm.trans hdenTrue); subst trueC7
  have hEqF7 : falseC7 = falseC := SemName.embed_injective (hdf7.symm.trans hdenFalse); subst falseC7
  have hEqN8 : natC8 = Spec.natName := SemName.embed_injective (hdn8.symm.trans hdenNat); subst natC8
  have hEqB8 : boolC8 = boolC := SemName.embed_injective (hdb8.symm.trans hdenBool); subst boolC8
  have hEqT8 : trueC8 = trueC := SemName.embed_injective (hdt8.symm.trans hdenTrue); subst trueC8
  have hEqF8 : falseC8 = falseC := SemName.embed_injective (hdf8.symm.trans hdenFalse); subst falseC8
  obtain ⟨_, hpr10, hs10⟩ := hps ⟨10, by decide⟩
  obtain ⟨_, ltP, hltPR, hevLtP⟩ := extract_regExpr_of_eq0 σ' hpr10 hs10
  obtain ⟨_, hpr11, hs11⟩ := hps ⟨11, by decide⟩
  obtain ⟨_, eqP, heqPR, hevEqP⟩ := extract_regExpr_of_eq0 σ' hpr11 hs11
  obtain ⟨_, hpr12, hs12⟩ := hps ⟨12, by decide⟩
  obtain ⟨_, decEqR, hdecEqRR, hevDecEqR⟩ := extract_regExpr_of_eq0 σ' hpr12 hs12
  obtain ⟨_, hpr13, hs13⟩ := hps ⟨13, by decide⟩
  obtain ⟨_, ltSucc, hltSuccR, hevLtSucc⟩ := extract_regExpr_of_eq0 σ' hpr13 hs13
  obtain ⟨_, hpr14, hs14⟩ := hps ⟨14, by decide⟩
  obtain ⟨_, fuelStep, hfsR, hevFs⟩ := extract_regExpr_of_eq0 σ' hpr14 hs14
  obtain ⟨_, hpr15, hs15⟩ := hps ⟨15, by decide⟩
  obtain ⟨_, go, hgoR, hevGo⟩ := extract_regExpr_of_eq0 σ' hpr15 hs15
  obtain ⟨_, hpr16, hs16⟩ := hps ⟨16, by decide⟩
  obtain ⟨_, bwC, hbw16, hdenBw⟩ := extract_regName_of_eq0_lhs σ' hpr16 hs16
  obtain rfl := readsTerm_eq hbwR hbw16
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 8 => some Spec.natName | 9 => some Spec.natZeroName | 10 => some Spec.natSuccName
    | 11 => some addC | 12 => some divC | 13 => some modC | 14 => some beqC
    | 15 => some boolC | 16 => some trueC | 17 => some falseC | 18 => some bwC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with
    | 19 => some R | 20 => some br | 21 => some condE | 22 => some eagerE
    | 23 => some ltP | 24 => some eqP | 25 => some decEqR | 26 => some ltSucc
    | 27 => some fuelStep | 28 => some go | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hnat, hdenNat⟩
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, hzero0, hdenZero⟩
    | 10, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 10]; rfl, _, hsucc0, hdenSucc⟩
    | 11, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 11]; rfl, _, hadd3, hdenAdd⟩
    | 12, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 12]; rfl, _, hdiv4, hdenDiv⟩
    | 13, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 13]; rfl, _, hmod5, hdenMod⟩
    | 14, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 14]; rfl, _, hbeq6, hdenBeq⟩
    | 15, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 15]; rfl, _, hboolR, hdenBool⟩
    | 16, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 16]; rfl, _, htrueR, hdenTrue⟩
    | 17, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 17]; rfl, _, hfalseR, hdenFalse⟩
    | 18, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 18]; rfl, _, hbwR, hdenBw⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 19, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 19]; rfl, _, hR8, hevR (fun _ => none)⟩
    | 20, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 20]; rfl, _, hbr8, hevBr (fun _ => none)⟩
    | 21, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 21]; rfl, _, hcond7, hevCond (fun _ => none)⟩
    | 22, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 22]; rfl, _, heg9, hevEg (fun _ => none)⟩
    | 23, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 23]; rfl, _, hltPR, hevLtP⟩
    | 24, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 24]; rfl, _, heqPR, hevEqP⟩
    | 25, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 25]; rfl, _, hdecEqRR, hevDecEqR⟩
    | 26, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 26]; rfl, _, hltSuccR, hevLtSucc⟩
    | 27, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 27]; rfl, _, hfsR, hevFs⟩
    | 28, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 28]; rfl, _, hgoR, hevGo⟩
  exact hgoal (hC.mpr ⟨hdenNat, boolC, trueC, falseC, bwC, hdenBool, hdenTrue, hdenFalse, hdenBw,
    mkNatBitwise_family hlkNat (SpecEnvWF.toEnvClosed hwf)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨1, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
      haddFam hdivFam hmodFam hbeqFam hcondFam hbrFam hegFam
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr10, hs10⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr11, hs11⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr12, hs12⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr13, hs13⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr14, hs14⟩ rfl)
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr15, hs15⟩ rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨17, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨18, by decide⟩) rfl)⟩)

theorem ax_230_mkNatLand (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 230 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hopR, hC⟩ := reads_isNatLand σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, hnat0, hbool0, htrue0, hfalse0, hbw0, hP0⟩ := reads_isNatBitwise σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, boolC, trueC, falseC, bwC, hdenBool, hdenTrue, hdenFalse, hdenBw, hbwFam⟩ := hP0.mp hs0
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, g, hgR, hevG⟩ := extract_regExpr_of_eq0 σ' hpr1 hs1
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, opC, hop6, hdenOp⟩ := extract_regName_of_eq0_lhs σ' hpr6 hs6
  obtain rfl := readsTerm_eq hopR hop6
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 3 => some Spec.natName | 4 => some boolC | 5 => some trueC
    | 6 => some falseC | 7 => some bwC | 8 => some opC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 9 => some g | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 3, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 3]; rfl, _, hnat, hdenNat⟩
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hbool0, hdenBool⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, htrue0, hdenTrue⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hfalse0, hdenFalse⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hbw0, hdenBw⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hopR, hdenOp⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, hgR, hevG⟩
  obtain ⟨hopTy, hopEval⟩ := mkNatBitwiseOp_family (fn := Bool.and) (SpecEnvWF.toEnvClosed hwf) hbwFam rfl
    (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr1, hs1⟩ rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨3, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨4, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨5, by decide⟩) rfl)
    (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr6, hs6⟩ rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨7, by decide⟩) rfl)
  exact hgoal (hC.mpr ⟨hdenNat, opC, hdenOp, hopTy, fun U ΓL m n =>
    nat_land_eq_bitwise m n ▸ hopEval U ΓL m n⟩)

theorem ax_231_mkNatLor (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 231 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hopR, hC⟩ := reads_isNatLor σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, hnat0, hbool0, htrue0, hfalse0, hbw0, hP0⟩ := reads_isNatBitwise σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, boolC, trueC, falseC, bwC, hdenBool, hdenTrue, hdenFalse, hdenBw, hbwFam⟩ := hP0.mp hs0
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, g, hgR, hevG⟩ := extract_regExpr_of_eq0 σ' hpr1 hs1
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, opC, hop6, hdenOp⟩ := extract_regName_of_eq0_lhs σ' hpr6 hs6
  obtain rfl := readsTerm_eq hopR hop6
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 3 => some Spec.natName | 4 => some boolC | 5 => some trueC
    | 6 => some falseC | 7 => some bwC | 8 => some opC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 9 => some g | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 3, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 3]; rfl, _, hnat, hdenNat⟩
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hbool0, hdenBool⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, htrue0, hdenTrue⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hfalse0, hdenFalse⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hbw0, hdenBw⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hopR, hdenOp⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, hgR, hevG⟩
  obtain ⟨hopTy, hopEval⟩ := mkNatBitwiseOp_family (fn := Bool.or) (SpecEnvWF.toEnvClosed hwf) hbwFam rfl
    (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr1, hs1⟩ rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨3, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨4, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨5, by decide⟩) rfl)
    (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr6, hs6⟩ rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨7, by decide⟩) rfl)
  exact hgoal (hC.mpr ⟨hdenNat, opC, hdenOp, hopTy, fun U ΓL m n =>
    nat_lor_eq_bitwise m n ▸ hopEval U ΓL m n⟩)

theorem ax_232_mkNatXor (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 232 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hopR, hC⟩ := reads_isNatXor σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, hnat0, hbool0, htrue0, hfalse0, hbw0, hP0⟩ := reads_isNatBitwise σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, boolC, trueC, falseC, bwC, hdenBool, hdenTrue, hdenFalse, hdenBw, hbwFam⟩ := hP0.mp hs0
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, g, hgR, hevG⟩ := extract_regExpr_of_eq0 σ' hpr1 hs1
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, opC, hop6, hdenOp⟩ := extract_regName_of_eq0_lhs σ' hpr6 hs6
  obtain rfl := readsTerm_eq hopR hop6
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 3 => some Spec.natName | 4 => some boolC | 5 => some trueC
    | 6 => some falseC | 7 => some bwC | 8 => some opC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun j =>
    match j with | 9 => some g | _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 3, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 3]; rfl, _, hnat, hdenNat⟩
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hbool0, hdenBool⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, htrue0, hdenTrue⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hfalse0, hdenFalse⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hbw0, hdenBw⟩
    | 8, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 8]; rfl, _, hopR, hdenOp⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := by
    intro j e hj
    match j, hj with
    | 9, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 9]; rfl, _, hgR, hevG⟩
  obtain ⟨hopTy, hopEval⟩ := mkNatBitwiseOp_family (fn := fun x y => bne x y) (SpecEnvWF.toEnvClosed hwf) hbwFam rfl
    (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr1, hs1⟩ rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨3, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨4, by decide⟩) rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨5, by decide⟩) rfl)
    (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr6, hs6⟩ rfl)
    (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨7, by decide⟩) rfl)
  exact hgoal (hC.mpr ⟨hdenNat, opC, hdenOp, hopTy, fun U ΓL m n =>
    nat_xor_eq_bitwise m n ▸ hopEval U ΓL m n⟩)

theorem ax_233_mkNatShr (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt leanNatOpsTheory E eqs 233 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hshrR, hC⟩ := reads_isNatShr σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hdiv3, hP3⟩ := reads_isNatDiv σ' E eqs hpr3
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hnat hnat0; obtain rfl := readsTerm_eq hnat hnat3
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, _, _⟩ := hP0.mp hs0
  obtain ⟨_, divC, hdenDiv, hdivFam⟩ := hP3.mp hs3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, shrC, hshr4, hdenShr⟩ := extract_regName_of_eq0_lhs σ' hpr4 hs4
  obtain rfl := readsTerm_eq hshrR hshr4
  let regNames : Nat → Option Lean.Name := fun j =>
    match j with
    | 3 => some Spec.natName | 4 => some Spec.natZeroName | 5 => some Spec.natSuccName
    | 6 => some divC | 7 => some shrC | _ => none
  let regExprs : Nat → Option Spec.Expr := fun _ => none
  have hRN : RegNameEnvValid ax assign σ' regNames := by
    intro j c hj
    match j, hj with
    | 3, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 3]; rfl, _, hnat, hdenNat⟩
    | 4, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 4]; rfl, _, hzero0, hdenZero⟩
    | 5, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 5]; rfl, _, hsucc0, hdenSucc⟩
    | 6, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 6]; rfl, _, hdiv3, hdenDiv⟩
    | 7, hj => cases hj; exact ⟨by rw [natOps_ax_arg_eq hax 7]; rfl, _, hshrR, hdenShr⟩
  have hRE : RegExprEnvValid ax assign σ' regExprs := fun _ _ h => nomatch h
  exact hgoal (hC.mpr ⟨hdenNat, shrC, hdenShr,
    mkNatShr_family hlkNat (SpecEnvWF.toEnvClosed hwf)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨1, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨2, by decide⟩) rfl)
      hdivFam
      (extract_eq_eval hax hΓ hre σ' hRN hRE ⟨hpr4, hs4⟩ rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨5, by decide⟩) rfl)
      (extract_eq_hyp hax hΓ hre σ' hRN hRE (hps ⟨6, by decide⟩) rfl)⟩)

/-! ## Section 4: Compact Literal Evaluation Axioms (`234..241`, 8 Axioms) -/

theorem ax_234_natDivEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 234 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hopC, hlitA, hdopA⟩ := reads_app σ' hopA
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tq, hrq, hdq⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatDiv σ' E eqs hpr0
  obtain ⟨_, _, _, _, ha', hb', hq', _, hP1⟩ := reads_bDivMod σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrq hq'
  obtain ⟨hdenNat, divNm, hdenDiv, hfam⟩ := hP0.mp hs0
  obtain ⟨hqEq, _⟩ := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 divNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (denBnum (instF σ' ta) / denBnum (instF σ' tb)), natE,
    by rw [hdl, hdopA]; exact .app (.app (hevOp ρ divNm hdenDiv) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdq, ← hqEq]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_235_natModEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 235 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hopC, hlitA, hdopA⟩ := reads_app σ' hopA
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tr, hrr', hdr⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatMod σ' E eqs hpr0
  obtain ⟨_, _, _, _, ha', hb', _, hr', hP1⟩ := reads_bDivMod σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrr' hr'
  obtain ⟨hdenNat, modNm, hdenMod, hfam⟩ := hP0.mp hs0
  obtain ⟨_, hrEq⟩ := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 modNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (denBnum (instF σ' ta) % denBnum (instF σ' tb)), natE,
    by rw [hdl, hdopA]; exact .app (.app (hevOp ρ modNm hdenMod) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdr, ← hrEq]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_236_natGcdEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 236 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hopC, hlitA, hdopA⟩ := reads_app σ' hopA
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tg, hrg, hdg⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatGcd σ' E eqs hpr0
  obtain ⟨_, _, _, ha', hb', hg', hP1⟩ := reads_bGcd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrg hg'
  obtain ⟨hdenNat, gcdNm, hdenGcd, hfam⟩ := hP0.mp hs0
  have hgEq := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 gcdNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (Nat.gcd (denBnum (instF σ' ta)) (denBnum (instF σ' tb))), natE,
    by rw [hdl, hdopA]; exact .app (.app (hevOp ρ gcdNm hdenGcd) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdg, hgEq]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_237_natLog2Eq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 237 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopC, hlitA, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tr, hrr', hdr⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatLog2 σ' E eqs hpr0
  obtain ⟨_, _, ha', hr', hP1⟩ := reads_bLog2 σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrr' hr'
  obtain ⟨hdenNat, logNm, hdenLog, hfam⟩ := hP0.mp hs0
  have hrEq := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨.app (.const logNm []) (litE (denBnum (instF σ' ta))),
    litE (Nat.log2 (denBnum (instF σ' ta))), natE,
    by rw [hdl]; exact .app (hevOp ρ logNm hdenLog) (by rw [hda]; exact evalExpr_natLit _),
    by rw [hdr]; exact hrEq.symm ▸ evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta))⟩

theorem ax_238_natLandEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 238 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hopC, hlitA, hdopA⟩ := reads_app σ' hopA
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatLand σ' E eqs hpr0
  obtain ⟨_, _, _, _, _, _, ho1, ho2, ho3, ha', hb', hc', hP1⟩ := reads_bBitwise σ' E eqs hpr1
  have h1 := reads_bf σ' ho1; have h2 := reads_bf σ' ho2; have h3 := reads_bt σ' ho3
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, opNm, hdenOp, hfam⟩ := hP0.mp hs0
  have hbw := hP1.mp hs1
  rw [h1, h2, h3, bwFn_and, ← nat_land_eq_bitwise] at hbw
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 opNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (Nat.land (denBnum (instF σ' ta)) (denBnum (instF σ' tb))), natE,
    by rw [hdl, hdopA]; exact .app (.app (hevOp ρ opNm hdenOp) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, hbw]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_239_natLorEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 239 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hopC, hlitA, hdopA⟩ := reads_app σ' hopA
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatLor σ' E eqs hpr0
  obtain ⟨_, _, _, _, _, _, ho1, ho2, ho3, ha', hb', hc', hP1⟩ := reads_bBitwise σ' E eqs hpr1
  have h1 := reads_bt σ' ho1; have h2 := reads_bt σ' ho2; have h3 := reads_bt σ' ho3
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, opNm, hdenOp, hfam⟩ := hP0.mp hs0
  have hbw := hP1.mp hs1
  rw [h1, h2, h3, bwFn_or, ← nat_lor_eq_bitwise] at hbw
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 opNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (Nat.lor (denBnum (instF σ' ta)) (denBnum (instF σ' tb))), natE,
    by rw [hdl, hdopA]; exact .app (.app (hevOp ρ opNm hdenOp) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, hbw]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_240_natXorEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 240 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hopC, hlitA, hdopA⟩ := reads_app σ' hopA
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatXor σ' E eqs hpr0
  obtain ⟨_, _, _, _, _, _, ho1, ho2, ho3, ha', hb', hc', hP1⟩ := reads_bBitwise σ' E eqs hpr1
  have h1 := reads_bt σ' ho1; have h2 := reads_bt σ' ho2; have h3 := reads_bf σ' ho3
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, opNm, hdenOp, hfam⟩ := hP0.mp hs0
  have hbw := hP1.mp hs1
  rw [h1, h2, h3, bwFn_xor, ← nat_xor_eq_bitwise] at hbw
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 opNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (Nat.xor (denBnum (instF σ' ta)) (denBnum (instF σ' tb))), natE,
    by rw [hdl, hdopA]; exact .app (.app (hevOp ρ opNm hdenOp) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, hbw]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_241_natShrEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt leanNatOpsTheory E eqs 241 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatOpsAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hopA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hopC, hlitA, hdopA⟩ := reads_app σ' hopA
  obtain ⟨_, hrop, hevOp⟩ := reads_const0_eval σ' hopC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨_, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hop0, hP0⟩ := reads_isNatShr σ' E eqs hpr0
  obtain ⟨_, _, _, ha', hb', hc', hP1⟩ := reads_bShr σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrop hop0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, shrNm, hdenShr, hfam⟩ := hP0.mp hs0
  have hsh := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 shrNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (Nat.shiftRight (denBnum (instF σ' ta)) (denBnum (instF σ' tb))), natE,
    by rw [hdl, hdopA]; exact .app (.app (hevOp ρ shrNm hdenShr) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, hsh]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

/-- All 54 new axioms (`188..241`) of `natops.mm0` are sound in `leanNatOpsTheory`. -/
theorem natOps_axioms_sound (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    ∀ k : Fin 54, AxiomSoundAt leanNatOpsTheory E eqs (188 + k.val)
  | ⟨0, _⟩ => ax_188_bDivMod0 E eqs
  | ⟨1, _⟩ => ax_189_bDivModPos E eqs
  | ⟨2, _⟩ => ax_190_bGcd0L E eqs
  | ⟨3, _⟩ => ax_191_bGcd0R E eqs
  | ⟨4, _⟩ => ax_192_bGcdBezoutL E eqs
  | ⟨5, _⟩ => ax_193_bGcdBezoutR E eqs
  | ⟨6, _⟩ => ax_194_bLog2_0 E eqs
  | ⟨7, _⟩ => ax_195_bLog2_1 E eqs
  | ⟨8, _⟩ => ax_196_bLog2_O E eqs
  | ⟨9, _⟩ => ax_197_bLog2_I E eqs
  | ⟨10, _⟩ => ax_198_bShr0L E eqs
  | ⟨11, _⟩ => ax_199_bShr0R E eqs
  | ⟨12, _⟩ => ax_200_bShrHuge E eqs
  | ⟨13, _⟩ => ax_201_bShrStepO E eqs
  | ⟨14, _⟩ => ax_202_bShrStepI E eqs
  | ⟨15, _⟩ => ax_203_bBitStep0F E eqs
  | ⟨16, _⟩ => ax_204_bBitStep0T E eqs
  | ⟨17, _⟩ => ax_205_bBitStepPF E eqs
  | ⟨18, _⟩ => ax_206_bBitStepPT E eqs
  | ⟨19, _⟩ => ax_207_bSelF E eqs
  | ⟨20, _⟩ => ax_208_bSelT E eqs
  | ⟨21, _⟩ => ax_209_bBw0L E eqs
  | ⟨22, _⟩ => ax_210_bBw0R E eqs
  | ⟨23, _⟩ => ax_211_bBw11 E eqs
  | ⟨24, _⟩ => ax_212_bBw1O E eqs
  | ⟨25, _⟩ => ax_213_bBw1I E eqs
  | ⟨26, _⟩ => ax_214_bBwO1 E eqs
  | ⟨27, _⟩ => ax_215_bBwI1 E eqs
  | ⟨28, _⟩ => ax_216_bBwOO E eqs
  | ⟨29, _⟩ => ax_217_bBwOI E eqs
  | ⟨30, _⟩ => ax_218_bBwIO E eqs
  | ⟨31, _⟩ => ax_219_bBwII E eqs
  | ⟨32, _⟩ => ax_220_mkBoolCond E eqs hwf
  | ⟨33, _⟩ => ax_221_mkBoolBranch E eqs hwf
  | ⟨34, _⟩ => ax_222_mkNatEagerId E eqs hwf
  | ⟨35, _⟩ => ax_223_mkNatEagerBeq E eqs hwf
  | ⟨36, _⟩ => ax_224_mkNatDiv E eqs hwf
  | ⟨37, _⟩ => ax_225_mkNatModCore E eqs hwf
  | ⟨38, _⟩ => ax_226_mkNatModWrap E eqs hwf
  | ⟨39, _⟩ => ax_227_mkNatGcd E eqs hwf
  | ⟨40, _⟩ => ax_228_mkNatLog2 E eqs hwf
  | ⟨41, _⟩ => ax_229_mkNatBitwise E eqs hwf
  | ⟨42, _⟩ => ax_230_mkNatLand E eqs hwf
  | ⟨43, _⟩ => ax_231_mkNatLor E eqs hwf
  | ⟨44, _⟩ => ax_232_mkNatXor E eqs hwf
  | ⟨45, _⟩ => ax_233_mkNatShr E eqs hwf
  | ⟨46, _⟩ => ax_234_natDivEq E eqs
  | ⟨47, _⟩ => ax_235_natModEq E eqs
  | ⟨48, _⟩ => ax_236_natGcdEq E eqs
  | ⟨49, _⟩ => ax_237_natLog2Eq E eqs
  | ⟨50, _⟩ => ax_238_natLandEq E eqs
  | ⟨51, _⟩ => ax_239_natLorEq E eqs
  | ⟨52, _⟩ => ax_240_natXorEq E eqs
  | ⟨53, _⟩ => ax_241_natShrEq E eqs
  | ⟨k + 54, hk⟩ => absurd hk (by omega)

/-! ## Section 5: Unified `ProjRouteSound` & End-to-End Trust Theorem for `natops.mm0` -/

theorem leanNatOps_exprSort_dummyAllowed : DummyAllowedVal leanNatOpsTheory exprSortIdx := by
  refine ⟨{ pure := false, strict := false, provable := false, free := false }, ?_, rfl, rfl⟩
  decide

/-- **Unified `ProjRouteSound` instance for `natops.mm0` (`.compact maxNatLitInputDigits maxStrLen`)**:
reuses `LeanProjAxiomSoundness.all_axioms_sound` (`0..108`), `CompactNatLitSoundness.natLit_axioms_sound`
(`109..171`), `CompactStrLitSoundness.strLit_axioms_sound` (`172..187`), and `natOps_axioms_sound`
(`188..241`) — ZERO copied proofs of axioms `0..187`. -/
instance natOpsCompact_routeSound (maxStrLen : Nat) :
    ProjRouteSound leanNatOpsTheory (.compact maxNatLitInputDigits maxStrLen) where
  tableWF_eq := leanNatOpsTheory_tableWF
  exprSort_dummyAllowed := leanNatOps_exprSort_dummyAllowed
  evalNatLit _ {_} {_} σ' {_} {_} {_} {_} {_} hread := readsTerm_natLit_encodeBnum_eval σ' hread
  evalStrLit _ {_} {_} σ' {_} {_} {_} {_} {_} hread := readsTerm_strLit_encodeCPList_eval σ' hread
  allAxioms E eqs hwf id _ hfound := by
    by_cases h109 : id < 109
    · exact all_axioms_sound (T := leanNatOpsTheory) E eqs ⟨id, h109⟩
    · by_cases h172 : id < 172
      · have hk : id = 109 + (id - 109) := by omega
        rw [hk]
        exact natLit_axioms_sound (T := leanNatOpsTheory) E eqs hwf ⟨id - 109, by omega⟩
      · by_cases h188 : id < 188
        · have hk : id = 172 + (id - 172) := by omega
          rw [hk]
          exact strLit_axioms_sound (T := leanNatOpsTheory) E eqs hwf ⟨id - 172, by omega⟩
        · have h242 := leanNatOpsTheory_thm_lt hfound
          have hk : id = 188 + (id - 188) := by omega
          rw [hk]
          exact natOps_axioms_sound E eqs hwf ⟨id - 188, by omega⟩
  natInductHyp _ E eqs {_} hΓw Δ {_} {_} {_} hnat hzero hsucc hread :=
    semClaimTerm_weakenBy_natInduct (T := leanNatOpsTheory) hΓw Δ hnat hzero hsucc hread
  wconjHyp _ E eqs {_} _ Δ {_} {_} {_} {_} {_} hread :=
    semClaimTerm_weakenBy_wconj (T := leanNatOpsTheory) E eqs Δ hread

/-- **End-to-End Trust Theorem for `natops.mm0` (`.compact maxNatLitInputDigits maxStrLen`)**:
takes ONLY the statement builder result `built` and the formalized MMB replay `checked`
(ZERO external `SpecEnvWF`, `EnvClosed`, `Nodup`, or `structSound` premises!), and certifies:
1. Byte-verified `natops.mm0` specification (`leanNatOpsTheory_verified`),
2. Well-formed, duplicate-free prior history `prior` (`SpecEnvWF` & `EnvClosed`),
3. Direct `Spec.TypedHasType true .strictNeverZero` on `d.type`/`d.value` AND verbatim
   `rawType.asWritten`/`rawValue.asWritten` for every `let`-free declaration with arbitrary
   `Nat` and `String` literals, PLUS scoped `Spec.TypedHasType` for every `let` obligation. -/
theorem shipped_mmb_replay_compact_natOps_end_to_end
    {maxStrLen : Nat}
    {vOf : BlockMap}
    {earlier later : List (ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen))}
    {d : ArenaProjDeclM (.compact maxNatLitInputDigits maxStrLen)}
    {ss : List (PublicProjDeclStatementM (.compact maxNatLitInputDigits maxStrLen))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildProjDeclStatementsWith (.compact maxNatLitInputDigits maxStrLen) vOf (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanNatOpsTheory 242 file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? leanNatOpsBytes leanNatOpsDecls = some leanNatOpsTheory ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactLitDeclValid (.compact maxNatLitInputDigits maxStrLen)
        (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d :=
  shipped_mmb_replay_compact_asWritten_end_to_end_generic
    (T := leanNatOpsTheory) leanNatOpsTheory_extends_leanStrLit.2.1 leanNatOpsTheory_verified axLevels built checked

/-! ## Section 6: Formal Lean Negative Controls -/

private def pretermHeadIdxNO : Preterm → Option Nat
  | .term idx => some idx
  | .app f _ => pretermHeadIdxNO f
  | _ => none

private theorem licensedWorldFactWith_head_lt_84 {mode : LitMode} {E : Spec.Env}
    {eqs : Spec.Equation → Prop} {f : Preterm}
    (h : LicensedWorldFactWith mode E eqs f) :
    ∃ k < 84, pretermHeadIdxNO f = some k := by
  rcases h with
    ⟨_, ci, _, _, hpt⟩ | ⟨c, ci, v, _, _, _, hpt⟩ | ⟨df, _, _, hpt⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ΔC, BC, _, _, _, _, hpt⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
  · unfold projHasApartWith at hpt
    cases hA : projExprApartWith mode ci.type with
    | none => simp [hA] at hpt
    | some _ => simp [hA] at hpt; subst hpt; exact ⟨40, by decide, rfl⟩
  · unfold projEquationApartWith at hpt
    cases hl : projExprApartWith mode (.const c (VLevel.params ci.uvars)) with
    | none => simp [hl] at hpt
    | some _ =>
        cases hr : projExprApartWith mode v with
        | none => simp [hl, hr] at hpt
        | some _ =>
            cases hT : projExprApartWith mode ci.type with
            | none => simp [hl, hr, hT] at hpt
            | some _ => simp [hl, hr, hT] at hpt; subst hpt; exact ⟨41, by decide, rfl⟩
  · unfold projEquationApartWith at hpt
    cases hl : projExprApartWith mode df.lhs with
    | none => simp [hl] at hpt
    | some _ =>
        cases hr : projExprApartWith mode df.rhs with
        | none => simp [hl, hr] at hpt
        | some _ =>
            cases hT : projExprApartWith mode df.type with
            | none => simp [hl, hr, hT] at hpt
            | some _ => simp [hl, hr, hT] at hpt; subst hpt; exact ⟨41, by decide, rfl⟩
  · unfold projStructInfoApartWith at hpt
    cases hC : projExprApartWith mode (Spec.Expr.forallTel ΔC BC) with
    | none => simp [hC] at hpt
    | some _ => simp [hC] at hpt; subst hpt; exact ⟨52, by decide, rfl⟩
  · subst heq; exact ⟨53, by decide, rfl⟩
  · subst heq; exact ⟨75, by decide, rfl⟩

private theorem pretermHeadIdxNO_projOp (tid : Nat) (args : List Preterm) :
    pretermHeadIdxNO (projOp tid args) = some tid := by
  unfold projOp
  suffices ∀ (acc : Preterm) (xs : List Preterm),
      pretermHeadIdxNO (xs.foldl .app acc) = pretermHeadIdxNO acc from
    this (.term tid) args
  intro acc xs
  induction xs generalizing acc with
  | nil => rfl
  | cons a tl ih => exact ih (.app acc a)

private theorem licensedWorldHypWith_not_natOps_cert {mode : LitMode} {E : Spec.Env}
    {eqs : Spec.Equation → Prop} {tid : Nat} (hge : 93 ≤ tid) (args : List Preterm) :
    ¬ LicensedWorldHypWith mode E eqs (projOp tid args) := by
  intro h
  generalize hf : projOp tid args = f at h
  cases h with
  | leaf hl =>
      obtain ⟨k, hlt, hk⟩ := licensedWorldFactWith_head_lt_84 hl
      rw [← hf, pretermHeadIdxNO_projOp] at hk
      have := Option.some.inj hk; omega
  | conj _ _ _ =>
      have h0 := congrArg pretermHeadIdxNO hf
      rw [pretermHeadIdxNO_projOp, pretermHeadIdxNO_projOp] at h0
      simp only [wconjTermIdx, Option.some.injEq] at h0; omega

/-- **Negative control (all `natops.mm0` certificates `93..113` refused as world hypotheses):**
NO `isBoolCond`, `isBoolBranch`, `isNatEager`, `isNatDiv`, `isNatMod`, `isNatGcd`, `isNatLog2`,
`isNatBitwise`, `isNatLand`, `isNatLor`, `isNatXor`, or `isNatShr` claim is EVER licensed by
`LicensedProjApartWith`. -/
theorem forged_natOps_cert_not_licensed {mode : LitMode} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {hs : List Preterm} (hlic : LicensedProjApartWith mode E eqs hs)
    {tid : Nat} (hge : 93 ≤ tid) (args : List Preterm) :
    projOp tid args ∉ hs :=
  fun hmem => licensedWorldHypWith_not_natOps_cert hge args (hlic _ hmem)

/-- **Negative control (forged `natops.mm0` certificate nested inside a `wconj` tree refused):**
wrapping any forged `is*` claim (`tid ≥ 93`) inside `wconj` is ALSO strictly refused by
`LicensedProjApartWith`. -/
theorem forged_wconj_natOps_cert_not_licensed {mode : LitMode} {E : Spec.Env}
    {eqs : Spec.Equation → Prop} {hs : List Preterm} (hlic : LicensedProjApartWith mode E eqs hs)
    (h0 : Preterm) {tid : Nat} (hge : 93 ≤ tid) (args : List Preterm) :
    projOp wconjTermIdx [h0, projOp tid args] ∉ hs := by
  intro hmem
  have h := hlic _ hmem
  generalize hf : projOp wconjTermIdx [h0, projOp tid args] = f at h
  cases h with
  | leaf hl =>
      obtain ⟨k, hlt, hk⟩ := licensedWorldFactWith_head_lt_84 hl
      rw [← hf, pretermHeadIdxNO_projOp] at hk
      have := Option.some.inj hk; simp [wconjTermIdx] at this; omega
  | conj _ _ hr =>
      simp only [projOp, List.foldl] at hf
      have hEq : projOp tid args = _ := (Preterm.app.inj hf).2
      exact licensedWorldHypWith_not_natOps_cert hge args (hEq ▸ hr)

/-- **Negative control (`bShrHuge` off-by-one boundary):** when `e = Nat.log2 a` (not strictly
greater than `Nat.log2 a`) for any `a > 0`, `a >>> e = 1 ≠ 0`, proving the strict inequality
`Nat.log2 a < e` in `bShrHuge` (`bAdd k (bpos d) e`) is tight and necessary. -/
theorem shr_log2_boundary_nonzero {a : Nat} (ha : 0 < a) :
    Nat.shiftRight a (Nat.log2 a) = 1 := by
  change a >>> Nat.log2 a = 1
  rw [Nat.shiftRight_eq_div_pow]
  have hlo : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (Nat.ne_of_gt ha)
  have hhi : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt (Nat.ne_of_gt ha)).mp (Nat.lt_succ_self _)
  have h2 : 2 ^ (Nat.log2 a + 1) = 2 * 2 ^ Nat.log2 a := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ Nat.log2 a := Nat.pow_pos (by decide)
  exact Nat.le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega)))
    ((Nat.le_div_iff_mul_le hpos).mpr (by omega))

/-- **Negative control (Euclidean remainder bound tight):** `a = b * q + r` with `r = b` violates
`q = a / b ∧ r = a % b` whenever `b > 0` (`bDivModPos`'s `bAdd r (bpos d) (bpos b)` is essential). -/
theorem div_mod_rem_eq_divisor_false {b q : Nat} (hb : 0 < b) :
    ¬ (q = (b * q + b) / b ∧ b = (b * q + b) % b) := by
  rintro ⟨_, hmod⟩
  have hlt : (b * q + b) % b < b := Nat.mod_lt _ hb
  omega

end Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness
