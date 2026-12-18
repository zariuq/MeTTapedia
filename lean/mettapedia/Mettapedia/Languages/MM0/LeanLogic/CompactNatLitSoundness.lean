module

public import Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics

/-!
# Soundness of `natlit.mm0` (`109..171`), Unified `.compact` End-to-End Trust Theorem, and Negative Controls

Extends the 109 inherited proofs of `LeanProjAxiomSoundness.all_axioms_sound` (ZERO copied
proofs of axioms `0..108`) with the 63 new axioms (`109..171`) of byte-certified
`NatLitSpecTables.leanNatLitTheory`:

1. **Literal structural axioms (`109..111`)**: `instNatLit`, `substNatLit`, `alphaNatLit`.
2. **Pure binary arithmetic (`112..147`)**: all 36 axioms for `pSucc`, `bSucc`, `pAdd`, `pAddC`,
   `bAdd`, `pMul`, `bMul`, `pPow`, `bPow`, `bShl`.
3. **Literal typing & constructor conversion (`148..150`)**: `natLitRefl`, `natLitZero`, `natLitSucc`.
4. **Self-certifying operation families (`151..171`)**: all 8 `mkNat*` rules (deriving
   `IsNat*Family` from open defining equations for ANY constant name, using
   `SpecEnvWF.toEnvClosed` to discharge `EnvClosed`) and all 13 `nat*Eq` elimination rules.
5. **Unified `ProjRouteSound leanNatLitTheory (.compactNat maxNatLitInputDigits)` instance**:
   instantiates `LeanProjConservativity.shipped_mmb_replay_route_end_to_end` and
   `ProjLetSoundness.shipped_mmb_replay_route_let_end_to_end`, yielding
   `shipped_mmb_replay_natLit_asWritten_end_to_end` with ZERO external `SpecEnvWF`/`EnvClosed`
   premises and direct `Spec.TypedHasType` on verbatim `rawValue.asWritten`/`rawType.asWritten`
   for every `let`-free declaration containing arbitrary `Nat` literals.
6. **Formal Lean negative controls (`badAddEnv`)**: proves that `Nat.add a b := a` satisfies
   `[x : Nat] ⊢ Nat.add x 0 ≡ x : Nat` and `[] ⊢ Nat.add 100 300 ≡ 100 : Nat`, that assuming
   `IsNatAddFamily badAddEnv (fun _ => False) `Nat.add` collapses `0 ≡ 1 : Nat`, and that forged
   `isNat*` facts are never licensed by `LicensedProjApartWith`.

## Explicit Trust Boundaries

1. **Machine-level stock `mm0-c` boundary**: verifies the formalized MM0 kernel and MMB proof
   machine (`ProofEncoding.readExport?`); does not verify stock `mm0-c`'s C source code.
2. **Model boundary**: certifies `Spec.TypedDefEq` / `Spec.TypedHasType` without constructing
   a set-theoretic model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec.NatLitArith (natE zeroE succC succE litE app2 binTy)
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (ArenaInductBlock)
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
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics (SemName)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
open Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity
open Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics

/-! ## Section 1: Certified Unpacking & Name/Scope Helpers for any `[NatLitExtBase T]` -/

/-- Certified lookup of axiom `id` in `NatLitSpecTables.leanNatLitTheory`. -/
def natLitAxOf (id : Nat) : TheoremDecl :=
  (leanNatLitTheory.theoremSignature id).getD ⟨[], [], .var 0⟩

theorem leanNatLitTheory_thm_lt {id : Nat} {ax : TheoremDecl}
    (hfound : leanNatLitTheory.theoremSignature id = some ax) : id < 172 := by
  have hmem : (id, ax) ∈ leanNatLitTheory.theorems := by
    unfold Theory.theoremSignature at hfound
    exact list_lookup_mem hfound
  exact leanNatLit_sort_profile.2.2.1 _ hmem

theorem leanNatLitTheory_thm_isSome (id : Fin 172) :
    (leanNatLitTheory.theoremSignature id.val).isSome = true :=
  List.all_eq_true.mp leanNatLit_sort_profile.2.2.2 id.val (List.mem_range.mpr id.isLt)

section GenericNatLitSoundness

variable {T : Theory} [B_nl : NatLitExtBase T]

theorem natLit_ax_eq_axOf {id : Nat} {ax : TheoremDecl}
    (hax : T.theoremSignature id = some ax)
    (hlt : id < 172 := by decide) : ax = natLitAxOf id := by
  have h' : leanNatLitTheory.theoremSignature id = some ax :=
    (B_nl.natLit_thm_ext id hlt).symm.trans hax
  unfold natLitAxOf; rw [h']; rfl

theorem natLit_ax_arg_eq {id : Nat} {ax : TheoremDecl}
    (hax : T.theoremSignature id = some ax) (j : Nat)
    (hlt : id < 172 := by decide) :
    ax.arguments[j]? = (natLitAxOf id).arguments[j]? :=
  congrArg (fun d => d.arguments[j]?) (natLit_ax_eq_axOf hax hlt)

theorem natLit_ax_bound_mem {id : Nat} {ax : TheoremDecl}
    (hax : T.theoremSignature id = some ax)
    {u : Nat} (hu : u ∈ boundPositions (natLitAxOf id).arguments := by decide)
    (hlt : id < 172 := by decide) :
    u ∈ boundPositions ax.arguments := by
  rw [natLit_ax_eq_axOf hax hlt]; exact hu

private theorem fin_forall_cast_nl {α : Type} {P : α → Prop} {l₁ l₂ : List α} (h : l₁ = l₂)
    (hf : ∀ i : Fin l₁.length, P l₁[i]) : ∀ i : Fin l₂.length, P l₂[i] := by
  subst h; exact hf

variable [E_nl : ProjExtExpr T] [C_nl : ProjExtClaims T]

/-- Unpacker for any axiom `id < 172` of any `[NatLitExtBase T]`. -/
theorem unpackNatLitAxId {E : Spec.Env} {eqs : Spec.Equation → Prop} {id : Nat} {ax : TheoremDecl}
    (hax : T.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig T)} {assign : BoundAssign T ax Γ}
    {hHead : MM0Head T}
    (ok : (axiomRule? T ax Γ assign.bMap hHead).isSome = true)
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok).frame).arity
           (emptyFrame (S_world T)).arity)
    (hprems : ∀ p ∈ (liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).premises,
      semJudgment E eqs (p.instantiate σ))
    (hlt : id < 172 := by decide) :
    ∃ (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T))
      (_ : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
      (σ' : OSLF.Binding.ContextualFamily.Assignment
              (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
      (tC : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort),
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (natLitAxOf id).conclusion claimSort tC ∧
      (∀ i : Fin (natLitAxOf id).hypotheses.length,
        ∃ tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort,
          ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (natLitAxOf id).hypotheses[i] claimSort tH ∧
          semClaimTerm E eqs (instF σ' tH)) ∧
      (semClaimTerm E eqs (instF σ' tC) →
        semJudgment E eqs ((liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ)) := by
  obtain ⟨regEntries, hre, σ', tC, hreadC, hps, hgoal⟩ := unpackAx ok σ hprems
  have heq : ax = natLitAxOf id := natLit_ax_eq_axOf hax hlt
  have hconcl : ax.conclusion = (natLitAxOf id).conclusion := congrArg TheoremDecl.conclusion heq
  have hhyps : ax.hypotheses = (natLitAxOf id).hypotheses := congrArg TheoremDecl.hypotheses heq
  rw [hconcl] at hreadC
  exact ⟨regEntries, hre, σ', tC, hreadC,
    fin_forall_cast_nl (P := fun h => ∃ tH,
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) h claimSort tH ∧
      semClaimTerm E eqs (instF σ' tH)) hhyps hps, hgoal⟩

omit B_nl E_nl C_nl in
private theorem var_mem_ctx_nl {Γ : Ctx (mm0Sig T)} :
    ∀ {s : MM0Sort T}, Var Γ s → s ∈ Γ
  | _, .zero => List.mem_cons_self
  | _, .succ v => List.mem_cons_of_mem _ (var_mem_ctx_nl v)

omit B_nl E_nl C_nl in
private theorem reg_entry_of_arg_nl {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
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

omit E_nl C_nl in
/-- A `name`-sorted regular variable has identical `denName` at any binder depth `Δ` (0, 1, or 2)
when `Γ` is `AllExpr`. -/
theorem denName_rvar_eq_of_arg {ax : TheoremDecl} {Γ Δ : Ctx (mm0Sig T)}
    (hΓ : AllExpr Γ)
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {j : Nat} (harg : ax.arguments[j]? = some (.regular nameSortIdx ∅))
    {env₁ : VarEnv (mm0Sig T) Δ} (hnone₁ : env₁ j = none)
    {t₀ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ nameSort}
    {t₁ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Δ nameSort}
    (hr₀ : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) nameSort t₀)
    (hr₁ : ReadsTerm (axRegMap ax assign.bMap regEntries) env₁ (.var j) nameSort t₁) :
    denName (instF σ' t₁) = denName (instF σ' t₀) := by
  obtain ⟨k, _, _, hnone0, hreg⟩ := reg_entry_of_arg_nl hre harg
  obtain ⟨hs₀, r₀, heq₀, _⟩ := inst_reads_rvar hr₀ hnone0 hreg σ'
  obtain ⟨hs₁, r₁, heq₁, _⟩ := inst_reads_rvar hr₁ hnone₁ hreg σ'
  have hAllK : AllExpr ((axFrame regEntries).arity k).1 := by
    intro s hs
    obtain ⟨⟨⟨s', v⟩, _⟩, _, rfl⟩ := List.mem_map.mp hs
    exact hΓ s' (var_mem_ctx_nl v)
  have hcast : ∀ {s : MM0Sort T} (hs : s = nameSort)
      (v : FTerm ((axFrame regEntries).arity k).1 s)
      (r0 : Ren (FSig T) ((axFrame regEntries).arity k).1 Γ)
      (r1 : Ren (FSig T) ((axFrame regEntries).arity k).1 Δ),
      denName (hs ▸ rename (S := FSig T) r1 v) =
      denName (hs ▸ rename (S := FSig T) r0 v) := by
    intro s hs v r0 r1; subst hs
    exact (denName_rename hAllK r1 v).trans (denName_rename hAllK r0 v).symm
  exact (congrArg denName heq₁).trans ((hcast hs₀ (σ' k) r₀ r₁).trans (congrArg denName heq₀).symm)

omit C_nl in
/-- Helper: evaluate `(constant c nil)` at any scope `ρ`. -/
theorem eval_const0 {Γ : Ctx (FSig T)} {ρ : GScope Γ}
    {t : FTerm Γ exprSort} {tc : FTerm Γ nameSort} {tls : FTerm Γ levelsSort} {c : Lean.Name}
    (ht : t = mkFConst tc tls) (hc : denName tc = SemName.embed c) (hls : denLevels tls = []) :
    EvalExpr ρ t (.const c []) := by
  rw [ht, ← hls]; exact .constant hc

omit C_nl in
/-- Helper: unpack `ReadsTerm` for `(constant (.var j) nil)` into `EvalExpr` at any `ρ`. -/
theorem reads_const0_eval {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)
    {nm : Preterm} {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Δ exprSort}
    (hr : ReadsTerm rm env_v (.app (.app (.term 18) nm) (.term 13)) exprSort t) :
    ∃ tnm, ReadsTerm rm env_v nm nameSort tnm ∧
      ∀ (ρ : GScope Δ) (c : Lean.Name), denName (instF σ' tnm) = SemName.embed c →
        EvalExpr ρ (instF σ' t) (.const c []) := by
  obtain ⟨tnm, tls, hnm, hls, hd⟩ := reads_constant σ' hr
  have hnil := reads_nil σ' hls
  exact ⟨tnm, hnm, fun ρ c hc => eval_const0 hd hc hnil⟩

omit C_nl in
/-- Helper: `ReadsTerm` for `pi x (constant natN nil) (constant natN nil)` evaluates to `Nat → Nat`. -/
private theorem reads_natToNat_eval {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    (hΓ : AllExpr Γ)
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {u j : Nat} (hne : j ≠ u) (harg : ax.arguments[j]? = some (.regular nameSortIdx ∅))
    {tnat : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ nameSort}
    (hnatR : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) nameSort tnat)
    (hnatDen : denName (instF σ' tnat) = SemName.embed Spec.natName)
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ exprSort}
    (hr : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.term 21) (.var u)) (.app (.app (.term 18) (.var j)) (.term 13)))
        (.app (.app (.term 18) (.var j)) (.term 13))) exprSort t)
    (ρ : GScope Γ) :
    EvalExpr ρ (instF σ' t) (.forallE natE natE) := by
  obtain ⟨tA, tB, hA, hB, hdPi⟩ := reads_pi σ' hr
  obtain ⟨tn1, hrn1, hev1⟩ := reads_const0_eval σ' hA
  obtain ⟨tn2, hrn2, hev2⟩ := reads_const0_eval σ' hB
  obtain rfl := readsTerm_eq hnatR hrn1
  have hnone1 : VarEnv.cons u exprSort (axEnv0 ax assign.bMap) j = none := by
    have ⟨_, _, _, hnone0, _⟩ := reg_entry_of_arg_nl hre harg
    simp [VarEnv.cons, hne, hnone0]
  have hden2 : denName (instF σ' tn2) = SemName.embed Spec.natName :=
    (denName_rvar_eq_of_arg hΓ hre σ' harg hnone1 hnatR hrn2).trans hnatDen
  rw [hdPi]
  exact .pi (hev1 ρ Spec.natName hnatDen) (hev2 (pushGScope ρ) Spec.natName hden2)

omit C_nl in
/-- Helper: `ReadsTerm` for `pi x (constant natN nil) (pi y (constant natN nil) (constant retN nil))`
evaluates to `binTy (.const retC [])`. -/
private theorem reads_natBinTy_eval {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    (hΓ : AllExpr Γ)
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {u1 u2 jNat jRet : Nat}
    (hneN1 : jNat ≠ u1) (hneR1 : jRet ≠ u1) (hneR2 : jRet ≠ u2)
    (hargN : ax.arguments[jNat]? = some (.regular nameSortIdx ∅))
    (hargR : ax.arguments[jRet]? = some (.regular nameSortIdx ∅))
    {tnat tret : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ nameSort}
    (hnatR : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var jNat) nameSort tnat)
    (hretR : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var jRet) nameSort tret)
    (hnatDen : denName (instF σ' tnat) = SemName.embed Spec.natName)
    {retC : Lean.Name} (hretDen : denName (instF σ' tret) = SemName.embed retC)
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ exprSort}
    (hr : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.term 21) (.var u1)) (.app (.app (.term 18) (.var jNat)) (.term 13)))
        (.app (.app (.app (.term 21) (.var u2)) (.app (.app (.term 18) (.var jNat)) (.term 13)))
          (.app (.app (.term 18) (.var jRet)) (.term 13)))) exprSort t)
    (ρ : GScope Γ) :
    EvalExpr ρ (instF σ' t) (binTy (.const retC [])) := by
  obtain ⟨tA1, tPi2, hA1, hPi2, hdPi1⟩ := reads_pi σ' hr
  obtain ⟨tA2, tRet, hA2, hRet, hdPi2⟩ := reads_pi σ' hPi2
  obtain ⟨tn1, hrn1, hev1⟩ := reads_const0_eval σ' hA1
  obtain ⟨tn2, hrn2, hev2⟩ := reads_const0_eval σ' hA2
  obtain ⟨tr3, hrr3, hev3⟩ := reads_const0_eval σ' hRet
  obtain rfl := readsTerm_eq hnatR hrn1
  have hnoneN1 : VarEnv.cons u1 exprSort (axEnv0 ax assign.bMap) jNat = none := by
    have ⟨_, _, _, hnone0, _⟩ := reg_entry_of_arg_nl hre hargN
    simp [VarEnv.cons, hneN1, hnone0]
  have hnoneR2 : VarEnv.cons u2 exprSort (VarEnv.cons u1 exprSort (axEnv0 ax assign.bMap)) jRet = none := by
    have ⟨_, _, _, hnone0, _⟩ := reg_entry_of_arg_nl hre hargR
    simp [VarEnv.cons, hneR1, hneR2, hnone0]
  have hden2 : denName (instF σ' tn2) = SemName.embed Spec.natName :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargN hnoneN1 hnatR hrn2).trans hnatDen
  have hden3 : denName (instF σ' tr3) = SemName.embed retC :=
    (denName_rvar_eq_of_arg hΓ hre σ' hargR hnoneR2 hretR hrr3).trans hretDen
  rw [hdPi1]
  refine .pi (hev1 ρ Spec.natName hnatDen) ?_
  exact hdPi2.symm ▸ .pi (hev2 (pushGScope ρ) Spec.natName hden2) (hev3 (pushGScope (pushGScope ρ)) retC hden3)

/-- Helper: extract a `U = 0, Γ = []` `Spec.TypedDefEq` from a semantic `eq` premise. -/
theorem extract_eq0 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Γ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)
    {w l r A : Preterm} {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ claimSort}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 43) w) (.term 0)) (.term 15)) l) r) A) claimSort t)
    (hsem : semClaimTerm E eqs (instF σ' t)) :
    ∃ tl tr tA, ReadsTerm rm env_v l exprSort tl ∧ ReadsTerm rm env_v r exprSort tr ∧ ReadsTerm rm env_v A exprSort tA ∧
      ∀ {el er eA : Spec.Expr},
        EvalExpr (fun _ => none) (instF σ' tl) el →
        EvalExpr (fun _ => none) (instF σ' tr) er →
        EvalExpr (fun _ => none) (instF σ' tA) eA →
        Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] el er eA := by
  obtain ⟨_, tn, tG, tl, tr, tA, _, hn, hG, hl, hr', hA, hEq⟩ := reads_eq σ' E eqs hr
  have h0 := reads_zero σ' hn
  have hE := reads_empty σ' hG
  have hsem' := hEq.mp hsem
  rw [h0, hE] at hsem'
  obtain ⟨el₀, er₀, eA₀, hel₀, her₀, heA₀, hdef⟩ := hsem' [] (fun _ => none) .empty
  refine ⟨tl, tr, tA, hl, hr', hA, fun hel her heA => ?_⟩
  cases EvalExpr.unique hel₀ hel; cases EvalExpr.unique her₀ her; cases EvalExpr.unique heA₀ heA
  exact hdef

/-- Helper: extract a `U = 0, Γ = [.cdecl natE]` `Spec.TypedDefEq` from an `eq` premise
over `push empty x (constant natN nil)`. -/
private theorem extract_eq1 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)} {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {u : Nat} (hu : u ∈ boundPositions ax.arguments) (hargU : ax.arguments[u]? = some (.bound exprSortIdx))
    {w natN l r A : Preterm} {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort}
    (hr : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.app (.app (.term 43) w) (.term 0))
        (.app (.app (.app (.term 16) (.term 15)) (.var u)) (.app (.app (.term 18) natN) (.term 13)))) l) r) A) claimSort t)
    (hsem : semClaimTerm E eqs (instF σ' t)) :
    ∃ (wx : Var Γ exprSort) (tnat : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ nameSort)
      (tl tr tA : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ exprSort),
      assign.bMap.lookup u = some ⟨exprSort, wx⟩ ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) natN nameSort tnat ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) l exprSort tl ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) r exprSort tr ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) A exprSort tA ∧
      (denName (instF σ' tnat) = SemName.embed Spec.natName →
        ∀ {el er eA : Spec.Expr},
          EvalExpr (pushVar wx (fun _ => none)) (instF σ' tl) el →
          EvalExpr (pushVar wx (fun _ => none)) (instF σ' tr) er →
          EvalExpr (pushVar wx (fun _ => none)) (instF σ' tA) eA →
          Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE] el er eA) := by
  obtain ⟨_, tn, tG, tl, tr, tA, _, hn, hG, hl, hr', hA, hEq⟩ := reads_eq σ' E eqs hr
  have h0 := reads_zero σ' hn
  obtain ⟨tE, tx, tN, hE, hx, hN, hdG⟩ := reads_push σ' hG
  have hEmp := reads_empty σ' hE
  obtain ⟨wx, hlkX, hvarX⟩ := bvar_depth0_inst σ' hu hargU hx
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hN
  refine ⟨wx, tnat, tl, tr, tA, hlkX, hrnat, hl, hr', hA, fun hden el er eA hel her heA => ?_⟩
  have hsem' := hEq.mp hsem
  rw [h0, hdG, hEmp, hvarX] at hsem'
  have hsc : ReadsScope (mkFPush mkFEmpty (.var wx) (instF σ' tN)) [.cdecl natE] (pushVar wx (fun _ => none)) :=
    .push .empty rfl (hevNat (fun _ => none) Spec.natName hden)
  obtain ⟨el₀, er₀, eA₀, hel₀, her₀, heA₀, hdef⟩ := hsem' [.cdecl natE] (pushVar wx (fun _ => none)) hsc
  cases EvalExpr.unique hel₀ hel; cases EvalExpr.unique her₀ her; cases EvalExpr.unique heA₀ heA
  exact hdef

/-- Helper: extract a `U = 0, Γ = [.cdecl natE, .cdecl natE]` `Spec.TypedDefEq` from an `eq` premise
over `push (push empty x (constant natN nil)) y (constant natN nil)` with distinct `{x y}`. -/
private theorem extract_eq2 {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)} {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {u1 u2 : Nat} (hneU : u2 ≠ u1)
    (hu1 : u1 ∈ boundPositions ax.arguments) (hargU1 : ax.arguments[u1]? = some (.bound exprSortIdx))
    (hu2 : u2 ∈ boundPositions ax.arguments) (hargU2 : ax.arguments[u2]? = some (.bound exprSortIdx))
    {w natN l r A : Preterm} {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort}
    (hr : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.app (.app (.term 43) w) (.term 0))
        (.app (.app (.app (.term 16)
          (.app (.app (.app (.term 16) (.term 15)) (.var u1)) (.app (.app (.term 18) natN) (.term 13))))
          (.var u2)) (.app (.app (.term 18) natN) (.term 13)))) l) r) A) claimSort t)
    (hsem : semClaimTerm E eqs (instF σ' t)) :
    ∃ (wx wy : Var Γ exprSort)
      (tnat : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ nameSort)
      (tl tr tA : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ exprSort),
      assign.bMap.lookup u1 = some ⟨exprSort, wx⟩ ∧
      assign.bMap.lookup u2 = some ⟨exprSort, wy⟩ ∧
      sameVar (S := FSig T) wy wx = false ∧
      sameVar (S := FSig T) wx wy = false ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) natN nameSort tnat ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) l exprSort tl ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) r exprSort tr ∧
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) A exprSort tA ∧
      (denName (instF σ' tnat) = SemName.embed Spec.natName →
        ∀ {el er eA : Spec.Expr},
          EvalExpr (pushVar wy (pushVar wx (fun _ => none))) (instF σ' tl) el →
          EvalExpr (pushVar wy (pushVar wx (fun _ => none))) (instF σ' tr) er →
          EvalExpr (pushVar wy (pushVar wx (fun _ => none))) (instF σ' tA) eA →
          Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE] el er eA) := by
  obtain ⟨_, tn, tG, tl, tr, tA, _, hn, hG, hl, hr', hA, hEq⟩ := reads_eq σ' E eqs hr
  have h0 := reads_zero σ' hn
  obtain ⟨tG1, ty, tN2, hG1, hy, hN2, hdG2⟩ := reads_push σ' hG
  obtain ⟨tE, tx, tN1, hE, hx, hN1, hdG1⟩ := reads_push σ' hG1
  have hEmp := reads_empty σ' hE
  obtain ⟨wx, hlkX, hvarX⟩ := bvar_depth0_inst σ' hu1 hargU1 hx
  obtain ⟨wy, hlkY, hvarY⟩ := bvar_depth0_inst σ' hu2 hargU2 hy
  obtain ⟨tnat1, hrnat1, hevNat1⟩ := reads_const0_eval σ' hN1
  obtain ⟨tnat2, hrnat2, hevNat2⟩ := reads_const0_eval σ' hN2
  obtain rfl := readsTerm_eq hrnat1 hrnat2
  have hneYX : sameVar (S := FSig T) wy wx = false := by
    refine (sameVar_fsig_eq wy wx).trans ?_
    cases hsv : sameVar wy wx with
    | false => rfl
    | true => exact absurd (assign.inj u2 u1 exprSort exprSort wy wx hlkY hlkX hsv) hneU
  have hneXY : sameVar (S := FSig T) wx wy = false := by
    refine (sameVar_fsig_eq wx wy).trans ?_
    cases hsv : sameVar wx wy with
    | false => rfl
    | true => exact absurd (assign.inj u1 u2 exprSort exprSort wx wy hlkX hlkY hsv) hneU.symm
  refine ⟨wx, wy, tnat1, tl, tr, tA, hlkX, hlkY, hneYX, hneXY, hrnat1, hl, hr', hA,
    fun hden el er eA hel her heA => ?_⟩
  have hsem' := hEq.mp hsem
  rw [h0, hdG2, hdG1, hEmp, hvarX, hvarY] at hsem'
  have hsc1 : ReadsScope (mkFPush mkFEmpty (.var wx) (instF σ' tN1)) [.cdecl natE] (pushVar wx (fun _ => none)) :=
    .push .empty rfl (hevNat1 (fun _ => none) Spec.natName hden)
  have hfresh : pushVar wx (fun _ => none) wy = none := by simp [pushVar, hneYX]
  have hsc2 : ReadsScope (mkFPush (mkFPush mkFEmpty (.var wx) (instF σ' tN1)) (.var wy) (instF σ' tN2))
      [.cdecl natE, .cdecl natE] (pushVar wy (pushVar wx (fun _ => none))) :=
    .push hsc1 hfresh (hevNat2 (pushVar wx (fun _ => none)) Spec.natName hden)
  obtain ⟨el₀, er₀, eA₀, hel₀, her₀, heA₀, hdef⟩ :=
    hsem' [.cdecl natE, .cdecl natE] (pushVar wy (pushVar wx (fun _ => none))) hsc2
  cases EvalExpr.unique hel₀ hel; cases EvalExpr.unique her₀ her; cases EvalExpr.unique heA₀ heA
  exact hdef

omit C_nl in
/-- Helper: in `pushVar wx (fun _ => none)`, `.var wx` evaluates to `.bvar 0`. -/
private theorem eval_bvar0_push1 {Γ : Ctx (FSig T)} (wx : Var Γ exprSort) :
    EvalExpr (pushVar wx (fun _ => none)) (.var wx) (.bvar 0) :=
  .var (by simp [pushVar, sameVar_self (S := FSig T) wx])

omit C_nl in
/-- Helper: in `pushVar wy (pushVar wx (fun _ => none))`, `.var wy` evaluates to `.bvar 0`. -/
private theorem eval_bvar0_push2 {Γ : Ctx (FSig T)} (wx wy : Var Γ exprSort) :
    EvalExpr (pushVar wy (pushVar wx (fun _ => none))) (.var wy) (.bvar 0) :=
  .var (by simp [pushVar, sameVar_self (S := FSig T) wy])

omit C_nl in
/-- Helper: in `pushVar wy (pushVar wx (fun _ => none))`, `.var wx` evaluates to `.bvar 1`
when `sameVar wx wy = false`. -/
private theorem eval_bvar1_push2 {Γ : Ctx (FSig T)} {wx wy : Var Γ exprSort}
    (hneXY : sameVar (S := FSig T) wx wy = false) :
    EvalExpr (pushVar wy (pushVar wx (fun _ => none))) (.var wx) (.bvar 1) :=
  .var (by simp [pushVar, hneXY, sameVar_self (S := FSig T) wx])

omit E_nl C_nl in
/-- Helper: `weaken` on `mkFNatLit tk` equals `mkFNatLit (weaken tk)`. -/
private theorem weaken_mkFNatLit {Γ : Ctx (FSig T)} (tk : FTerm Γ bnumSort) :
    OSLF.Binding.weaken (S := FSig T) (t := exprSort) (mkFNatLit tk) =
      mkFNatLit (OSLF.Binding.weaken (S := FSig T) (t := exprSort) tk) := by
  simp only [OSLF.Binding.weaken, mkFNatLit, rename, OSLF.Binding.renameArgs, OSLF.Binding.liftRen]; rfl

/-! ## Section 2: Literal Structural Axioms (`109..111`) -/

variable [S_nl : NatLitExtSemantics T]

theorem ax_109_instNatLit (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 109 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, _, ha, hb, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨tk1, hk1, hd1⟩ := reads_natLit σ' ha
  obtain ⟨tk2, hk2, hd2⟩ := reads_natLit σ' hb
  obtain rfl := readsTerm_eq hk1 hk2
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hd1] at he
  have hEq : e = .lit (.natVal (denBnum (instF σ' tk1))) :=
    EvalExpr.unique he (evalExpr_natLit (instF σ' tk1))
  subst hEq; rw [hd2]
  exact evalExpr_natLit (instF σ' tk1)

omit S_nl in
theorem ax_110_substNatLit (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 110 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, _, hl, hr, hC⟩ := reads_subst σ' E eqs hreadC
  obtain ⟨tk1, hk1, hd1⟩ := reads_natLit σ' hl
  obtain ⟨tk0, hk0, hd0⟩ := reads_natLit σ' hr
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (natLit_ax_bound_mem hax (u := 0))
    (by rw [natLit_ax_arg_eq hax 0]; rfl)
  obtain ⟨_, _, hwkK, _⟩ := rvar_depth1_link hre σ' (ms := bnumSort)
    (by rw [natLit_ax_arg_eq hax 2]; rfl) hx hk0 hk1
  have hkEq := hwkK (by decide) (natLit_ax_bound_mem hax (u := 0))
  refine hgoal (hC.mpr ?_)
  exact hd0.trans ((subst0_weaken _ _).symm.trans
    (congrArg (subst0 _) ((hd1.trans (congrArg mkFNatLit hkEq)).trans (weaken_mkFNatLit _).symm).symm))

omit S_nl in
theorem ax_111_alphaNatLit (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 111 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, ha, hb, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨tk1, hk1, hd1⟩ := reads_natLit σ' ha
  obtain ⟨tk2, hk2, hd2⟩ := reads_natLit σ' hb
  obtain rfl := readsTerm_eq hk1 hk2
  exact hgoal (hC.mpr (hd1.trans hd2.symm))

/-! ## Section 3: Pure Binary Arithmetic Axioms (`112..147`, 36 axioms) -/

theorem ax_112_pSucc1 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 112 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, hp, hq, hC⟩ := reads_pSucc σ' E eqs hreadC
  have h1 := reads_p1 σ' hp
  obtain ⟨_, hp1, hO⟩ := reads_pO σ' hq
  have h1' := reads_p1 σ' hp1
  exact hgoal (hC.mpr (by omega))

theorem ax_113_pSuccO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 113 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, hp, hq, hC⟩ := reads_pSucc σ' E eqs hreadC
  obtain ⟨_, hp1, hO⟩ := reads_pO σ' hp
  obtain ⟨_, hp2, hI⟩ := reads_pI σ' hq
  obtain rfl := readsTerm_eq hp1 hp2
  exact hgoal (hC.mpr (by omega))

theorem ax_114_pSuccI (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 114 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, hp, hq, hC⟩ := reads_pSucc σ' E eqs hreadC
  obtain ⟨_, hp1, hI⟩ := reads_pI σ' hp
  obtain ⟨_, hq1, hO⟩ := reads_pO σ' hq
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, hp', hq', hP1⟩ := reads_pSucc σ' E eqs hr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'
  have h1 := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_115_bSucc0 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 115 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, ha, hb, hC⟩ := reads_bSucc σ' E eqs hreadC
  have h0 := reads_b0 σ' ha
  obtain ⟨_, hp1, hbp⟩ := reads_bpos σ' hb
  have h1 := reads_p1 σ' hp1
  exact hgoal (hC.mpr (by omega))

theorem ax_116_bSuccPos (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 116 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, ha, hb, hC⟩ := reads_bSucc σ' E eqs hreadC
  obtain ⟨_, hp, hbp⟩ := reads_bpos σ' ha
  obtain ⟨_, hq, hbq⟩ := reads_bpos σ' hb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, hp', hq', hP1⟩ := reads_pSucc σ' E eqs hr1
  obtain rfl := readsTerm_eq hp hp'; obtain rfl := readsTerm_eq hq hq'
  have h1 := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_117_pAdd1L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 117 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAdd σ' E eqs hreadC
  have h1 := reads_p1 σ' hp
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, hq', hr', hP1⟩ := reads_pSucc σ' E eqs hr1
  obtain rfl := readsTerm_eq hq hq'; obtain rfl := readsTerm_eq hr hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_118_pAdd1R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 118 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAdd σ' E eqs hreadC
  have h1 := reads_p1 σ' hq
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, hp', hr', hP1⟩ := reads_pSucc σ' E eqs hr1
  obtain rfl := readsTerm_eq hp hp'; obtain rfl := readsTerm_eq hr hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_119_pAddOO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 119 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAdd σ' E eqs hreadC
  obtain ⟨_, hp1, hOp⟩ := reads_pO σ' hp
  obtain ⟨_, hq1, hOq⟩ := reads_pO σ' hq
  obtain ⟨_, hr1, hOr⟩ := reads_pO σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_120_pAddOI (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 120 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAdd σ' E eqs hreadC
  obtain ⟨_, hp1, hOp⟩ := reads_pO σ' hp
  obtain ⟨_, hq1, hIq⟩ := reads_pI σ' hq
  obtain ⟨_, hr1, hIr⟩ := reads_pI σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_121_pAddIO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 121 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAdd σ' E eqs hreadC
  obtain ⟨_, hp1, hIp⟩ := reads_pI σ' hp
  obtain ⟨_, hq1, hOq⟩ := reads_pO σ' hq
  obtain ⟨_, hr1, hIr⟩ := reads_pI σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_122_pAddII (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 122 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAdd σ' E eqs hreadC
  obtain ⟨_, hp1, hIp⟩ := reads_pI σ' hp
  obtain ⟨_, hq1, hIq⟩ := reads_pI σ' hq
  obtain ⟨_, hr1, hOr⟩ := reads_pO σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAddC σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_123_pAddC1L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 123 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAddC σ' E eqs hreadC
  have h1 := reads_p1 σ' hp
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hq', hs', hP1⟩ := reads_pSucc σ' E eqs hpr1
  obtain ⟨_, _, hs'', hr', hP2⟩ := reads_pSucc σ' E eqs hpr2
  obtain rfl := readsTerm_eq hq hq'; obtain rfl := readsTerm_eq hs' hs''; obtain rfl := readsTerm_eq hr hr'
  have h1' := hP1.mp hs1; have h2' := hP2.mp hs2
  exact hgoal (hC.mpr (by omega))

theorem ax_124_pAddC1R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 124 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAddC σ' E eqs hreadC
  have h1 := reads_p1 σ' hq
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hp', hs', hP1⟩ := reads_pSucc σ' E eqs hpr1
  obtain ⟨_, _, hs'', hr', hP2⟩ := reads_pSucc σ' E eqs hpr2
  obtain rfl := readsTerm_eq hp hp'; obtain rfl := readsTerm_eq hs' hs''; obtain rfl := readsTerm_eq hr hr'
  have h1' := hP1.mp hs1; have h2' := hP2.mp hs2
  exact hgoal (hC.mpr (by omega))

theorem ax_125_pAddCOO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 125 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAddC σ' E eqs hreadC
  obtain ⟨_, hp1, hOp⟩ := reads_pO σ' hp
  obtain ⟨_, hq1, hOq⟩ := reads_pO σ' hq
  obtain ⟨_, hr1, hIr⟩ := reads_pI σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_126_pAddCOI (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 126 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAddC σ' E eqs hreadC
  obtain ⟨_, hp1, hOp⟩ := reads_pO σ' hp
  obtain ⟨_, hq1, hIq⟩ := reads_pI σ' hq
  obtain ⟨_, hr1, hOr⟩ := reads_pO σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAddC σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_127_pAddCIO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 127 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAddC σ' E eqs hreadC
  obtain ⟨_, hp1, hIp⟩ := reads_pI σ' hp
  obtain ⟨_, hq1, hOq⟩ := reads_pO σ' hq
  obtain ⟨_, hr1, hOr⟩ := reads_pO σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAddC σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_128_pAddCII (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 128 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pAddC σ' E eqs hreadC
  obtain ⟨_, hp1, hIp⟩ := reads_pI σ' hp
  obtain ⟨_, hq1, hIq⟩ := reads_pI σ' hq
  obtain ⟨_, hr1, hIr⟩ := reads_pI σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAddC σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq1 hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_129_bAdd0L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 129 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hc, hC⟩ := reads_bAdd σ' E eqs hreadC
  have h0 := reads_b0 σ' ha
  obtain rfl := readsTerm_eq hb hc
  exact hgoal (hC.mpr (by omega))

theorem ax_130_bAdd0R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 130 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hc, hC⟩ := reads_bAdd σ' E eqs hreadC
  have h0 := reads_b0 σ' hb
  obtain rfl := readsTerm_eq ha hc
  exact hgoal (hC.mpr (by omega))

theorem ax_131_bAddPos (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 131 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hc, hC⟩ := reads_bAdd σ' E eqs hreadC
  obtain ⟨_, hp, hbp⟩ := reads_bpos σ' ha
  obtain ⟨_, hq, hbq⟩ := reads_bpos σ' hb
  obtain ⟨_, hr, hbr⟩ := reads_bpos σ' hc
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp hp'; obtain rfl := readsTerm_eq hq hq'; obtain rfl := readsTerm_eq hr hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by omega))

theorem ax_132_pMul1 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 132 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pMul σ' E eqs hreadC
  have h1 := reads_p1 σ' hp
  obtain rfl := readsTerm_eq hq hr
  exact hgoal (hC.mpr (by rw [h1, Nat.one_mul]))

theorem ax_133_pMulO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 133 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hr, hC⟩ := reads_pMul σ' E eqs hreadC
  obtain ⟨_, hp1, hOp⟩ := reads_pO σ' hp
  obtain ⟨_, hr1, hOr⟩ := reads_pO σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pMul σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq hq'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by rw [hOr, hOp, hs, Nat.mul_assoc]))

theorem ax_134_pMulI (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 134 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hp, hq, hs, hC⟩ := reads_pMul σ' E eqs hreadC
  obtain ⟨_, hp1, hIp⟩ := reads_pI σ' hp
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pMul σ' E eqs hpr1
  obtain ⟨_, _, _, hOr, hq'', hs', hP2⟩ := reads_pAdd σ' E eqs hpr2
  obtain ⟨_, hr'', hdOr⟩ := reads_pO σ' hOr
  obtain rfl := readsTerm_eq hp1 hp'; obtain rfl := readsTerm_eq hq hq'; obtain rfl := readsTerm_eq hq hq''
  obtain rfl := readsTerm_eq hr' hr''; obtain rfl := readsTerm_eq hs hs'
  have h1 := hP1.mp hs1; have h2 := hP2.mp hs2
  exact hgoal (hC.mpr (by rw [h2, hdOr, h1, hIp, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]))

theorem ax_135_bMul0L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 135 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, _, hc, hC⟩ := reads_bMul σ' E eqs hreadC
  have h0a := reads_b0 σ' ha; have h0c := reads_b0 σ' hc
  exact hgoal (hC.mpr (by rw [h0a, h0c, Nat.zero_mul]))

theorem ax_136_bMul0R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 136 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, _, hb, hc, hC⟩ := reads_bMul σ' E eqs hreadC
  have h0b := reads_b0 σ' hb; have h0c := reads_b0 σ' hc
  exact hgoal (hC.mpr (by rw [h0b, h0c, Nat.mul_zero]))

theorem ax_137_bMulPos (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 137 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hc, hC⟩ := reads_bMul σ' E eqs hreadC
  obtain ⟨_, hp, hbp⟩ := reads_bpos σ' ha
  obtain ⟨_, hq, hbq⟩ := reads_bpos σ' hb
  obtain ⟨_, hr, hbr⟩ := reads_bpos σ' hc
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hp', hq', hr', hP1⟩ := reads_pMul σ' E eqs hpr1
  obtain rfl := readsTerm_eq hp hp'; obtain rfl := readsTerm_eq hq hq'; obtain rfl := readsTerm_eq hr hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by rw [hbr, hbp, hbq, hs]))

theorem ax_138_pPow1 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 138 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, he, hr, hC⟩ := reads_pPow σ' E eqs hreadC
  have h1 := reads_p1 σ' he
  obtain rfl := readsTerm_eq ha hr
  exact hgoal (hC.mpr (by rw [h1]; change denPos _ = denPos _ ^ 1; rw [Nat.pow_one]))

theorem ax_139_pPowO (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 139 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, he, hs, hC⟩ := reads_pPow σ' E eqs hreadC
  obtain ⟨_, he1, hOe⟩ := reads_pO σ' he
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ha', he', hr', hP1⟩ := reads_pPow σ' E eqs hpr1
  obtain ⟨_, _, _, hr1, hr2, hs', hP2⟩ := reads_pMul σ' E eqs hpr2
  obtain rfl := readsTerm_eq ha ha'; obtain rfl := readsTerm_eq he1 he'
  obtain rfl := readsTerm_eq hr' hr1; obtain rfl := readsTerm_eq hr' hr2; obtain rfl := readsTerm_eq hs hs'
  have h1 := hP1.mp hs1; have h2 := hP2.mp hs2
  exact hgoal (hC.mpr (by
    rw [h2, h1, hOe]; change denPos _ ^ denPos _ * denPos _ ^ denPos _ = denPos _ ^ _; rw [Nat.two_mul, Nat.pow_add]))

theorem ax_140_pPowI (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 140 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, he, ht, hC⟩ := reads_pPow σ' E eqs hreadC
  obtain ⟨_, he1, hIe⟩ := reads_pI σ' he
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, ha', he', hr', hP1⟩ := reads_pPow σ' E eqs hpr1
  obtain ⟨_, _, _, hr1, hr2, hs', hP2⟩ := reads_pMul σ' E eqs hpr2
  obtain ⟨_, _, _, hs'', ha'', ht', hP3⟩ := reads_pMul σ' E eqs hpr3
  obtain rfl := readsTerm_eq ha ha'; obtain rfl := readsTerm_eq ha ha''; obtain rfl := readsTerm_eq he1 he'
  obtain rfl := readsTerm_eq hr' hr1; obtain rfl := readsTerm_eq hr' hr2
  obtain rfl := readsTerm_eq hs' hs''; obtain rfl := readsTerm_eq ht ht'
  have h1 := hP1.mp hs1; have h2 := hP2.mp hs2; have h3 := hP3.mp hs3
  exact hgoal (hC.mpr (by
    rw [h3, h2, h1, hIe]; change denPos _ ^ denPos _ * denPos _ ^ denPos _ * denPos _ = denPos _ ^ _; rw [Nat.pow_succ, Nat.two_mul, Nat.pow_add]))

theorem ax_141_bPow0R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 141 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, _, he, hr, hC⟩ := reads_bPow σ' E eqs hreadC
  have h0 := reads_b0 σ' he
  obtain ⟨_, hp1, hbr⟩ := reads_bpos σ' hr
  have h1 := reads_p1 σ' hp1
  exact hgoal (hC.mpr (by rw [hbr, h1, h0]; change 1 = _ ^ 0; rw [Nat.pow_zero]))

theorem ax_142_bPow0L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 142 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, he, hr, hC⟩ := reads_bPow σ' E eqs hreadC
  have h0a := reads_b0 σ' ha
  obtain ⟨tp, _, hbe⟩ := reads_bpos σ' he
  have h0r := reads_b0 σ' hr
  have hpos := denPos_pos (instF σ' tp)
  exact hgoal (hC.mpr (by rw [h0r, h0a, hbe]; change 0 = 0 ^ _; rw [Nat.zero_pow (by omega)]))

theorem ax_143_bPow1L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 143 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, _, hr, hC⟩ := reads_bPow σ' E eqs hreadC
  obtain ⟨_, hp1, hba⟩ := reads_bpos σ' ha
  obtain ⟨_, hp2, hbr⟩ := reads_bpos σ' hr
  have h1a := reads_p1 σ' hp1; have h1r := reads_p1 σ' hp2
  exact hgoal (hC.mpr (by rw [hbr, h1r, hba, h1a]; change 1 = 1 ^ _; rw [Nat.one_pow]))

theorem ax_144_bPowPos (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 144 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, he, hr, hC⟩ := reads_bPow σ' E eqs hreadC
  obtain ⟨_, ha1, hba⟩ := reads_bpos σ' ha
  obtain ⟨_, he1, hbe⟩ := reads_bpos σ' he
  obtain ⟨_, hr1, hbr⟩ := reads_bpos σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, ha', he', hr', hP1⟩ := reads_pPow σ' E eqs hpr1
  obtain rfl := readsTerm_eq ha1 ha'; obtain rfl := readsTerm_eq he1 he'; obtain rfl := readsTerm_eq hr1 hr'
  have hs := hP1.mp hs1
  exact hgoal (hC.mpr (by rw [hbr, hba, hbe, hs]))

theorem ax_145_bShl0L (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 145 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, _, hr, hC⟩ := reads_bShl σ' E eqs hreadC
  have h0a := reads_b0 σ' ha; have h0r := reads_b0 σ' hr
  exact hgoal (hC.mpr (by rw [h0r, h0a]; exact (Nat.zero_shiftLeft _).symm))

theorem ax_146_bShl0R (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 146 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, he, hr, hC⟩ := reads_bShl σ' E eqs hreadC
  have h0e := reads_b0 σ' he
  obtain rfl := readsTerm_eq ha hr
  exact hgoal (hC.mpr (by rw [h0e]; exact Nat.shiftLeft_zero.symm))

theorem ax_147_bShlStep (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 147 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, he, hr, hC⟩ := reads_bShl σ' E eqs hreadC
  obtain ⟨tp, hp, hba⟩ := reads_bpos σ' ha
  obtain ⟨_, hr1, hbr⟩ := reads_bpos σ' hr
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨te1, _, he1, he', hP1⟩ := reads_bSucc σ' E eqs hpr1
  obtain ⟨_, _, _, ha2, he1', hr2, hP2⟩ := reads_bShl σ' E eqs hpr2
  obtain ⟨_, hOp, hba2⟩ := reads_bpos σ' ha2
  obtain ⟨_, hp', hdOp⟩ := reads_pO σ' hOp
  obtain ⟨_, hr2', hbr2⟩ := reads_bpos σ' hr2
  obtain rfl := readsTerm_eq hp hp'; obtain rfl := readsTerm_eq he he'
  obtain rfl := readsTerm_eq he1 he1'; obtain rfl := readsTerm_eq hr1 hr2'
  have h1 := hP1.mp hs1; have h2 := hP2.mp hs2
  exact hgoal (hC.mpr (by
    rw [hbr, ← hbr2, h2, hba2, hdOp, hba, h1]
    change (2 * denPos (instF σ' tp)) <<< denBnum (instF σ' te1) =
      denPos (instF σ' tp) <<< (denBnum (instF σ' te1) + 1)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ]
    rw [Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]))

/-! ## Section 4: Literal Typing & Constructor Conversion (`148..150`) -/

theorem ax_148_natLitRefl (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 148 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, tG, hl, hr, hA, hw, hn, hG, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨tk1, hk1, hdl⟩ := reads_natLit σ' hrl
  obtain ⟨tk2, hk2, hdr⟩ := reads_natLit σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain rfl := readsTerm_eq hk1 hk2
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, _, _, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0
  obtain ⟨hdenNat, _, _, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  have hLitCtor := Spec.NatLitArith.lit_ctor rfl hlkNat
    (natZero_typed (eqs := eqs) hlkZero (denNum (instF σ' tn)) ΓL)
    (natSucc_typed (eqs := eqs) hlkSucc (denNum (instF σ' tn)) ΓL)
    (denBnum (instF σ' tk1))
  exact ⟨litE (denBnum (instF σ' tk1)), litE (denBnum (instF σ' tk1)), natE,
    by rw [hdl]; exact evalExpr_natLit (instF σ' tk1),
    by rw [hdr]; exact evalExpr_natLit (instF σ' tk1),
    hevNat ρ Spec.natName hdenNat,
    .trans hLitCtor (.symm hLitCtor)⟩

theorem ax_149_natLitZero (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 149 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, tG, hl, hr, hA, hw, hn, hG, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨tk, hk, hdl⟩ := reads_natLit σ' hrl
  have h0 := reads_b0 σ' hk
  obtain ⟨tzero, hrzero, hevZero⟩ := reads_const0_eval σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, _, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrzero hzero0
  obtain ⟨hdenNat, hdenZero, _, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨litE 0, zeroE, natE,
    by rw [hdl, ← h0]; exact evalExpr_natLit (instF σ' tk),
    hevZero ρ Spec.natZeroName hdenZero,
    hevNat ρ Spec.natName hdenNat,
    Spec.NatLitArith.lit_ctor rfl hlkNat
      (natZero_typed (eqs := eqs) hlkZero (denNum (instF σ' tn)) ΓL)
      (natSucc_typed (eqs := eqs) hlkSucc (denNum (instF σ' tn)) ΓL) 0⟩

theorem ax_150_natLitSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 150 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, tG, hl, hr, hA, hw, hn, hG, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨tk1, hk1, hdl⟩ := reads_natLit σ' hrl
  obtain ⟨_, _, hsucc, hlitk, hdr⟩ := reads_app σ' hrr
  obtain ⟨tsucc, hrsucc, hevSucc⟩ := reads_const0_eval σ' hsucc
  obtain ⟨tk, hk, hdk⟩ := reads_natLit σ' hlitk
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, _, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain ⟨_, _, hk', hk1', hP1⟩ := reads_bSucc σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrsucc hsucc0
  obtain rfl := readsTerm_eq hk hk'; obtain rfl := readsTerm_eq hk1 hk1'
  obtain ⟨hdenNat, _, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  have hsuccEq := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨litE (denBnum (instF σ' tk) + 1), succE (litE (denBnum (instF σ' tk))), natE,
    by rw [hdl, ← hsuccEq]; exact evalExpr_natLit (instF σ' tk1),
    by rw [hdr]; exact .app (hevSucc ρ Spec.natSuccName hdenSucc) (by rw [hdk]; exact evalExpr_natLit (instF σ' tk)),
    hevNat ρ Spec.natName hdenNat,
    Spec.NatLitArith.lit_ctor rfl hlkNat
      (natZero_typed (eqs := eqs) hlkZero (denNum (instF σ' tn)) ΓL)
      (natSucc_typed (eqs := eqs) hlkSucc (denNum (instF σ' tn)) ΓL) (denBnum (instF σ' tk) + 1)⟩

/-! ## Section 5: Self-Certifying Operation Families (`151..171`, 21 axioms) -/

theorem ax_151_mkNatAdd (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 151 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hadd, hC⟩ := reads_isNatAdd σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  -- Premise 3: `addN : Nat → Nat → Nat`
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, haddL3, haddR3, hty3, hex3⟩ := extract_eq0 σ' hpr3 hs3
  obtain ⟨tadd3, hadd3, hevAdd3⟩ := reads_const0_eval σ' haddL3
  obtain ⟨_, hadd3', hevAdd3'⟩ := reads_const0_eval σ' haddR3
  obtain rfl := readsTerm_eq hadd hadd3; obtain rfl := readsTerm_eq hadd hadd3'
  -- Premise 4: `[x : Nat] ⊢ addN x zero ≡ x : Nat`
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨wx4, tnat4, tl4, tr4, tA4, hlkX4, hrnat4, hrl4, hrr4, hrA4, hex4⟩ :=
    extract_eq1 σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hpr4 hs4
  obtain rfl := readsTerm_eq hnat hrnat4
  -- Premise 5: `[x : Nat, y : Nat] ⊢ addN x (succ y) ≡ succ (addN x y) : Nat`
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨wx5, wy5, tnat5, tl5, tr5, tA5, hlkX5, hlkY5, _, hneXY, hrnat5, hrl5, hrr5, hrA5, hex5⟩ :=
    extract_eq2 σ' (by decide)
      (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl)
      (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hpr5 hs5
  obtain rfl := readsTerm_eq hnat hrnat5
  -- Read the name `addC` from `haddL3` via premise 3's witness (any well-typed `const` must denote `.embed addC`!).
  obtain ⟨_, _, _, _, _, _, _, hn3, hG3, hrl3', _, _, hEq3⟩ := reads_eq σ' E eqs hpr3
  have hsem3 := hEq3.mp hs3
  rw [reads_zero σ' hn3, reads_empty σ' hG3] at hsem3
  obtain ⟨el3, _, _, hel3, _, _, _⟩ := hsem3 [] (fun _ => none) .empty
  obtain rfl := readsTerm_eq haddL3 hrl3'
  obtain ⟨tadd3'', _, hadd3'', _, hdConst3⟩ := reads_constant σ' haddL3
  obtain rfl := readsTerm_eq hadd hadd3''
  rw [hdConst3] at hel3
  obtain ⟨addC, hdenAdd, _⟩ := evalExpr_inv_const hel3
  have hcTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const addC []) (.const addC []) (binTy natE) :=
    hex3 (hevAdd3 _ addC hdenAdd) (hevAdd3' _ addC hdenAdd)
      (reads_natBinTy_eval hΓ hre σ' (by decide) (by decide) (by decide)
        (by rw [natLit_ax_arg_eq hax 3]; rfl) (by rw [natLit_ax_arg_eq hax 3]; rfl)
        hnat hnat hdenNat hdenNat hty3 _)
  -- Decode premise 4 LHS, RHS, Type
  obtain ⟨_, _, haddX4, hz4, hdl4⟩ := reads_app σ' hrl4
  obtain ⟨_, _, hadd4, hx4, hdax4⟩ := reads_app σ' haddX4
  obtain ⟨_, hradd4, hevAdd4⟩ := reads_const0_eval σ' hadd4
  obtain ⟨_, hrz4, hevZ4⟩ := reads_const0_eval σ' hz4
  obtain ⟨_, hrA4', hevA4⟩ := reads_const0_eval σ' hrA4
  obtain rfl := readsTerm_eq hadd hradd4; obtain rfl := readsTerm_eq hzero0 hrz4; obtain rfl := readsTerm_eq hnat hrA4'
  obtain ⟨wx4', hlkX4', hvarX4⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0))
    (by rw [natLit_ax_arg_eq hax 0]; rfl) hx4
  obtain ⟨wx4'', hlkX4'', hvarR4⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0))
    (by rw [natLit_ax_arg_eq hax 0]; rfl) hrr4
  have hwx4a : wx4' = wx4 := by rw [hlkX4] at hlkX4'; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX4')).2).symm
  have hwx4b : wx4'' = wx4 := by rw [hlkX4] at hlkX4''; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX4'')).2).symm
  subst wx4'; subst wx4''
  have h0Eq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 addC (.bvar 0) zeroE) (.bvar 0) natE :=
    hex4 hdenNat
      (by rw [hdl4, hdax4, hvarX4]; exact .app (.app (hevAdd4 _ addC hdenAdd) (eval_bvar0_push1 wx4)) (hevZ4 _ Spec.natZeroName hdenZero))
      (by rw [hvarR4]; exact eval_bvar0_push1 wx4)
      (hevA4 _ Spec.natName hdenNat)
  -- Decode premise 5 LHS, RHS, Type
  obtain ⟨_, _, haddX5, hsy5, hdl5⟩ := reads_app σ' hrl5
  obtain ⟨_, _, hadd5, hx5, hdax5⟩ := reads_app σ' haddX5
  obtain ⟨_, _, hs5a, hy5, hdsy5⟩ := reads_app σ' hsy5
  obtain ⟨_, _, hs5b, haddXY5, hdr5⟩ := reads_app σ' hrr5
  obtain ⟨_, _, haddX5', hy5', hdaxy5⟩ := reads_app σ' haddXY5
  obtain ⟨_, _, hadd5', hx5', hdax5'⟩ := reads_app σ' haddX5'
  obtain ⟨_, hradd5, hevAdd5⟩ := reads_const0_eval σ' hadd5
  obtain ⟨_, hradd5', hevAdd5'⟩ := reads_const0_eval σ' hadd5'
  obtain ⟨_, hrs5a, hevS5a⟩ := reads_const0_eval σ' hs5a
  obtain ⟨_, hrs5b, hevS5b⟩ := reads_const0_eval σ' hs5b
  obtain ⟨_, hrA5', hevA5⟩ := reads_const0_eval σ' hrA5
  obtain rfl := readsTerm_eq hadd hradd5; obtain rfl := readsTerm_eq hadd hradd5'
  obtain rfl := readsTerm_eq hsucc0 hrs5a; obtain rfl := readsTerm_eq hsucc0 hrs5b; obtain rfl := readsTerm_eq hnat hrA5'
  obtain ⟨wx5a, hlkX5a, hvarX5a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx5
  obtain ⟨wx5b, hlkX5b, hvarX5b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx5'
  obtain ⟨wy5a, hlkY5a, hvarY5a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy5
  obtain ⟨wy5b, hlkY5b, hvarY5b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy5'
  have hwx5a : wx5a = wx5 := by rw [hlkX5] at hlkX5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5a)).2).symm
  subst wx5a
  have hwx5b : wx5b = wx5 := by rw [hlkX5] at hlkX5b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5b)).2).symm
  subst wx5b
  have hwy5a : wy5a = wy5 := by rw [hlkY5] at hlkY5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY5a)).2).symm
  subst wy5a
  have hwy5b : wy5b = wy5 := by rw [hlkY5] at hlkY5b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY5b)).2).symm
  subst wy5b
  have hSEq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 addC (.bvar 1) (succE (.bvar 0))) (succE (app2 addC (.bvar 1) (.bvar 0))) natE :=
    hex5 hdenNat
      (by rw [hdl5, hdax5, hdsy5, hvarX5a, hvarY5a]
          exact .app (.app (hevAdd5 _ addC hdenAdd) (eval_bvar1_push2 hneXY))
            (.app (hevS5a _ Spec.natSuccName hdenSucc) (eval_bvar0_push2 wx5 wy5)))
      (by rw [hdr5, hdaxy5, hdax5', hvarX5b, hvarY5b]
          exact .app (hevS5b _ Spec.natSuccName hdenSucc)
            (.app (.app (hevAdd5' _ addC hdenAdd) (eval_bvar1_push2 hneXY)) (eval_bvar0_push2 wx5 wy5)))
      (hevA5 _ Spec.natName hdenNat)
  exact hgoal (hC.mpr ⟨hdenNat, addC, hdenAdd,
    mkNatAdd_family hlkNat (SpecEnvWF.toEnvClosed hwf) (natZero_typed hlkZero 0 []) (natSucc_typed hlkSucc 0 []) hcTy h0Eq hSEq⟩)

theorem ax_152_natAddEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 152 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, haddA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, haddC, hlitA, hdaddA⟩ := reads_app σ' haddA
  obtain ⟨tadd, hradd, hevAdd⟩ := reads_const0_eval σ' haddC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hadd0, hP0⟩ := reads_isNatAdd σ' E eqs hpr0
  obtain ⟨_, _, _, ha', hb', hc', hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hradd hadd0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, addNm, hdenAdd, hfam⟩ := hP0.mp hs0
  have hsum := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 addNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (denBnum (instF σ' ta) + denBnum (instF σ' tb)), natE,
    by rw [hdl, hdaddA]; exact .app (.app (hevAdd ρ addNm hdenAdd) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, ← hsum]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_153_mkNatPred (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 153 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hpred, hC⟩ := reads_isNatPred σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  -- Premise 3: `predN : Nat → Nat`
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hpL3, hpR3, hty3, hex3⟩ := extract_eq0 σ' hpr3 hs3
  obtain ⟨_, hp3, hevP3⟩ := reads_const0_eval σ' hpL3
  obtain ⟨_, hp3', hevP3'⟩ := reads_const0_eval σ' hpR3
  obtain rfl := readsTerm_eq hpred hp3; obtain rfl := readsTerm_eq hpred hp3'
  obtain ⟨_, _, _, _, _, _, _, hn3, hG3, hrl3', _, _, hEq3⟩ := reads_eq σ' E eqs hpr3
  have hsem3 := hEq3.mp hs3
  rw [reads_zero σ' hn3, reads_empty σ' hG3] at hsem3
  obtain ⟨el3, _, _, hel3, _, _, _⟩ := hsem3 [] (fun _ => none) .empty
  obtain rfl := readsTerm_eq hpL3 hrl3'
  obtain ⟨_, _, hp3'', _, hdConst3⟩ := reads_constant σ' hpL3
  obtain rfl := readsTerm_eq hpred hp3''
  rw [hdConst3] at hel3
  obtain ⟨predC, hdenPred, _⟩ := evalExpr_inv_const hel3
  have hcTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const predC []) (.const predC []) (.forallE natE natE) :=
    hex3 (hevP3 _ predC hdenPred) (hevP3' _ predC hdenPred)
      (reads_natToNat_eval hΓ hre σ' (by decide) (by rw [natLit_ax_arg_eq hax 2]; rfl) hnat hdenNat hty3 _)
  -- Premise 4: `[] ⊢ predN zero ≡ 0 : Nat`
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hrl4, hrr4, hrA4, hex4⟩ := extract_eq0 σ' hpr4 hs4
  obtain ⟨_, _, hp4, hz4, hdl4⟩ := reads_app σ' hrl4
  obtain ⟨_, hrp4, hevP4⟩ := reads_const0_eval σ' hp4
  obtain ⟨_, hrz4, hevZ4⟩ := reads_const0_eval σ' hz4
  obtain ⟨tk4, hk4, hdr4⟩ := reads_natLit σ' hrr4
  have h0_4 := reads_b0 σ' hk4
  obtain ⟨_, hrA4', hevA4⟩ := reads_const0_eval σ' hrA4
  obtain rfl := readsTerm_eq hpred hrp4; obtain rfl := readsTerm_eq hzero0 hrz4; obtain rfl := readsTerm_eq hnat hrA4'
  have h0Eq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.app (.const predC []) zeroE) (litE 0) natE :=
    hex4 (by rw [hdl4]; exact .app (hevP4 _ predC hdenPred) (hevZ4 _ Spec.natZeroName hdenZero))
      (by rw [hdr4, ← h0_4]; exact evalExpr_natLit _)
      (hevA4 _ Spec.natName hdenNat)
  -- Premise 5: `[x : Nat] ⊢ predN (succ x) ≡ x : Nat`
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨wx5, tnat5, _, _, _, hlkX5, hrnat5, hrl5, hrr5, hrA5, hex5⟩ :=
    extract_eq1 σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hpr5 hs5
  obtain rfl := readsTerm_eq hnat hrnat5
  obtain ⟨_, _, hp5, hsx5, hdl5⟩ := reads_app σ' hrl5
  obtain ⟨_, _, hs5a, hx5, hdsx5⟩ := reads_app σ' hsx5
  obtain ⟨_, hrp5, hevP5⟩ := reads_const0_eval σ' hp5
  obtain ⟨_, hrs5a, hevS5a⟩ := reads_const0_eval σ' hs5a
  obtain ⟨_, hrA5', hevA5⟩ := reads_const0_eval σ' hrA5
  obtain rfl := readsTerm_eq hpred hrp5; obtain rfl := readsTerm_eq hsucc0 hrs5a; obtain rfl := readsTerm_eq hnat hrA5'
  obtain ⟨wx5a, hlkX5a, hvarX5a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx5
  obtain ⟨wx5b, hlkX5b, hvarX5b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hrr5
  have hwx5a : wx5a = wx5 := by rw [hlkX5] at hlkX5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5a)).2).symm
  subst wx5a
  have hwx5b : wx5b = wx5 := by rw [hlkX5] at hlkX5b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5b)).2).symm
  subst wx5b
  have h1Eq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (.app (.const predC []) (succE (.bvar 0))) (.bvar 0) natE :=
    hex5 hdenNat
      (by rw [hdl5, hdsx5, hvarX5a]; exact .app (hevP5 _ predC hdenPred) (.app (hevS5a _ Spec.natSuccName hdenSucc) (eval_bvar0_push1 wx5)))
      (by rw [hvarX5b]; exact eval_bvar0_push1 wx5)
      (hevA5 _ Spec.natName hdenNat)
  exact hgoal (hC.mpr ⟨hdenNat, predC, hdenPred,
    mkNatPred_family hlkNat (SpecEnvWF.toEnvClosed hwf) (natZero_typed hlkZero 0 []) (natSucc_typed hlkSucc 0 []) hcTy h0Eq h1Eq⟩)

theorem ax_154_natPred0 (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 154 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hpC, hlit0, hdl⟩ := reads_app σ' hrl
  obtain ⟨tpred, hrpred, hevPred⟩ := reads_const0_eval σ' hpC
  obtain ⟨tk1, hk1, hdk1⟩ := reads_natLit σ' hlit0
  obtain ⟨tk2, hk2, hdk2⟩ := reads_natLit σ' hrr
  have h0_1 := reads_b0 σ' hk1; have h0_2 := reads_b0 σ' hk2
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hpred0, hP0⟩ := reads_isNatPred σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrpred hpred0
  obtain ⟨hdenNat, predNm, hdenPred, hfam⟩ := hP0.mp hs0
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨.app (.const predNm []) (litE 0), litE 0, natE,
    by rw [hdl]; exact .app (hevPred ρ predNm hdenPred) (by rw [hdk1, ← h0_1]; exact evalExpr_natLit _),
    by rw [hdk2, ← h0_2]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL 0⟩

theorem ax_155_natPredSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 155 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hpC, hlit1, hdl⟩ := reads_app σ' hrl
  obtain ⟨tpred, hrpred, hevPred⟩ := reads_const0_eval σ' hpC
  obtain ⟨tk1, hk1, hdk1⟩ := reads_natLit σ' hlit1
  obtain ⟨tk, hk, hdk⟩ := reads_natLit σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hpred0, hP0⟩ := reads_isNatPred σ' E eqs hpr0
  obtain ⟨_, _, hk', hk1', hP1⟩ := reads_bSucc σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrpred hpred0
  obtain rfl := readsTerm_eq hk hk'; obtain rfl := readsTerm_eq hk1 hk1'
  obtain ⟨hdenNat, predNm, hdenPred, hfam⟩ := hP0.mp hs0
  have hsucc := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨.app (.const predNm []) (litE (denBnum (instF σ' tk) + 1)), litE (denBnum (instF σ' tk)), natE,
    by rw [hdl]; exact .app (hevPred ρ predNm hdenPred) (by rw [hdk1, ← hsucc]; exact evalExpr_natLit _),
    by rw [hdk]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' tk) + 1)⟩

theorem ax_156_mkNatSub (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 156 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hsub, hC⟩ := reads_isNatSub σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hpred3, hP3⟩ := reads_isNatPred σ' E eqs hpr3
  obtain rfl := readsTerm_eq hw hw3; obtain rfl := readsTerm_eq hnat hnat3
  obtain ⟨_, predC, hdenPred, hpredFam⟩ := hP3.mp hs3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hsubL4, hsubR4, hty4, hex4⟩ := extract_eq0 σ' hpr4 hs4
  obtain ⟨_, hs4a, hevSub4⟩ := reads_const0_eval σ' hsubL4
  obtain ⟨_, hs4b, hevSub4'⟩ := reads_const0_eval σ' hsubR4
  obtain rfl := readsTerm_eq hsub hs4a; obtain rfl := readsTerm_eq hsub hs4b
  obtain ⟨_, _, _, _, _, _, _, hn4, hG4, hrl4', _, _, hEq4⟩ := reads_eq σ' E eqs hpr4
  have hsem4 := hEq4.mp hs4
  rw [reads_zero σ' hn4, reads_empty σ' hG4] at hsem4
  obtain ⟨el4, _, _, hel4, _, _, _⟩ := hsem4 [] (fun _ => none) .empty
  obtain rfl := readsTerm_eq hsubL4 hrl4'
  obtain ⟨_, _, hs4c, _, hdConst4⟩ := reads_constant σ' hsubL4
  obtain rfl := readsTerm_eq hsub hs4c
  rw [hdConst4] at hel4
  obtain ⟨subC, hdenSub, _⟩ := evalExpr_inv_const hel4
  have hcTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const subC []) (.const subC []) (binTy natE) :=
    hex4 (hevSub4 _ subC hdenSub) (hevSub4' _ subC hdenSub)
      (reads_natBinTy_eval hΓ hre σ' (by decide) (by decide) (by decide)
        (by rw [natLit_ax_arg_eq hax 3]; rfl) (by rw [natLit_ax_arg_eq hax 3]; rfl)
        hnat hnat hdenNat hdenNat hty4 _)
  -- Premise 5: `[x : Nat] ⊢ subN x zero ≡ x : Nat`
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨wx5, tnat5, _, _, _, hlkX5, hrnat5, hrl5, hrr5, hrA5, hex5⟩ :=
    extract_eq1 σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hpr5 hs5
  obtain rfl := readsTerm_eq hnat hrnat5
  obtain ⟨_, _, hsubX5, hz5, hdl5⟩ := reads_app σ' hrl5
  obtain ⟨_, _, hsub5, hx5, hdsx5⟩ := reads_app σ' hsubX5
  obtain ⟨_, hrsub5, hevSub5⟩ := reads_const0_eval σ' hsub5
  obtain ⟨_, hrz5, hevZ5⟩ := reads_const0_eval σ' hz5
  obtain ⟨_, hrA5', hevA5⟩ := reads_const0_eval σ' hrA5
  obtain rfl := readsTerm_eq hsub hrsub5; obtain rfl := readsTerm_eq hzero0 hrz5; obtain rfl := readsTerm_eq hnat hrA5'
  obtain ⟨wx5a, hlkX5a, hvarX5a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx5
  obtain ⟨wx5b, hlkX5b, hvarX5b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hrr5
  have hwx5a : wx5a = wx5 := by rw [hlkX5] at hlkX5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5a)).2).symm
  subst wx5a
  have hwx5b : wx5b = wx5 := by rw [hlkX5] at hlkX5b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5b)).2).symm
  subst wx5b
  have h0Eq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 subC (.bvar 0) zeroE) (.bvar 0) natE :=
    hex5 hdenNat
      (by rw [hdl5, hdsx5, hvarX5a]; exact .app (.app (hevSub5 _ subC hdenSub) (eval_bvar0_push1 wx5)) (hevZ5 _ Spec.natZeroName hdenZero))
      (by rw [hvarX5b]; exact eval_bvar0_push1 wx5)
      (hevA5 _ Spec.natName hdenNat)
  -- Premise 6: `[x : Nat, y : Nat] ⊢ subN x (succ y) ≡ predN (subN x y) : Nat`
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨wx6, wy6, tnat6, _, _, _, hlkX6, hlkY6, _, hneXY, hrnat6, hrl6, hrr6, hrA6, hex6⟩ :=
    extract_eq2 σ' (by decide)
      (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl)
      (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hpr6 hs6
  obtain rfl := readsTerm_eq hnat hrnat6
  obtain ⟨_, _, hsubX6, hsy6, hdl6⟩ := reads_app σ' hrl6
  obtain ⟨_, _, hsub6, hx6, hdsx6⟩ := reads_app σ' hsubX6
  obtain ⟨_, _, hs6a, hy6, hdsy6⟩ := reads_app σ' hsy6
  obtain ⟨_, _, hp6, hsubXY6, hdr6⟩ := reads_app σ' hrr6
  obtain ⟨_, _, hsubX6', hy6', hdsxy6⟩ := reads_app σ' hsubXY6
  obtain ⟨_, _, hsub6', hx6', hdsx6'⟩ := reads_app σ' hsubX6'
  obtain ⟨_, hrsub6, hevSub6⟩ := reads_const0_eval σ' hsub6
  obtain ⟨_, hrsub6', hevSub6'⟩ := reads_const0_eval σ' hsub6'
  obtain ⟨_, hrs6a, hevS6a⟩ := reads_const0_eval σ' hs6a
  obtain ⟨_, hrp6, hevP6⟩ := reads_const0_eval σ' hp6
  obtain ⟨_, hrA6', hevA6⟩ := reads_const0_eval σ' hrA6
  obtain rfl := readsTerm_eq hsub hrsub6; obtain rfl := readsTerm_eq hsub hrsub6'
  obtain rfl := readsTerm_eq hsucc0 hrs6a; obtain rfl := readsTerm_eq hpred3 hrp6; obtain rfl := readsTerm_eq hnat hrA6'
  obtain ⟨wx6a, hlkX6a, hvarX6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6
  obtain ⟨wx6b, hlkX6b, hvarX6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6'
  obtain ⟨wy6a, hlkY6a, hvarY6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6
  obtain ⟨wy6b, hlkY6b, hvarY6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6'
  have hwx6a : wx6a = wx6 := by rw [hlkX6] at hlkX6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6a)).2).symm
  subst wx6a
  have hwx6b : wx6b = wx6 := by rw [hlkX6] at hlkX6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6b)).2).symm
  subst wx6b
  have hwy6a : wy6a = wy6 := by rw [hlkY6] at hlkY6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6a)).2).symm
  subst wy6a
  have hwy6b : wy6b = wy6 := by rw [hlkY6] at hlkY6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6b)).2).symm
  subst wy6b
  have hSEq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 subC (.bvar 1) (succE (.bvar 0))) (.app (.const predC []) (app2 subC (.bvar 1) (.bvar 0))) natE :=
    hex6 hdenNat
      (by rw [hdl6, hdsx6, hdsy6, hvarX6a, hvarY6a]
          exact .app (.app (hevSub6 _ subC hdenSub) (eval_bvar1_push2 hneXY))
            (.app (hevS6a _ Spec.natSuccName hdenSucc) (eval_bvar0_push2 wx6 wy6)))
      (by rw [hdr6, hdsxy6, hdsx6', hvarX6b, hvarY6b]
          exact .app (hevP6 _ predC hdenPred)
            (.app (.app (hevSub6' _ subC hdenSub) (eval_bvar1_push2 hneXY)) (eval_bvar0_push2 wx6 wy6)))
      (hevA6 _ Spec.natName hdenNat)
  exact hgoal (hC.mpr ⟨hdenNat, subC, hdenSub,
    mkNatSub_family hlkNat (SpecEnvWF.toEnvClosed hwf) (natZero_typed hlkZero 0 []) (natSucc_typed hlkSucc 0 [])
      hpredFam hcTy h0Eq hSEq⟩)

theorem ax_157_natSubGeEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 157 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hsubA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hsubC, hlitA, hdsubA⟩ := reads_app σ' hsubA
  obtain ⟨tsub, hrsub, hevSub⟩ := reads_const0_eval σ' hsubC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hsub0, hP0⟩ := reads_isNatSub σ' E eqs hpr0
  obtain ⟨_, _, _, hb', hc', ha', hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrsub hsub0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, subNm, hdenSub, hfam⟩ := hP0.mp hs0
  have hsum := hP1.mp hs1
  have hsubEq : denBnum (instF σ' ta) - denBnum (instF σ' tb) = denBnum (instF σ' tc) := by omega
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 subNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (denBnum (instF σ' ta) - denBnum (instF σ' tb)), natE,
    by rw [hdl, hdsubA]; exact .app (.app (hevSub ρ subNm hdenSub) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, hsubEq]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_158_natSubLtEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 158 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hsubA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hsubC, hlitA, hdsubA⟩ := reads_app σ' hsubA
  obtain ⟨tsub, hrsub, hevSub⟩ := reads_const0_eval σ' hsubC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  have h0c := reads_b0 σ' hrc
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hsub0, hP0⟩ := reads_isNatSub σ' E eqs hpr0
  obtain ⟨_, _, _, ha', _, hb', hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrsub hsub0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'
  obtain ⟨hdenNat, subNm, hdenSub, hfam⟩ := hP0.mp hs0
  have hsum := hP1.mp hs1
  have hsubEq : denBnum (instF σ' ta) - denBnum (instF σ' tb) = 0 := by omega
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 subNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (denBnum (instF σ' ta) - denBnum (instF σ' tb)), natE,
    by rw [hdl, hdsubA]; exact .app (.app (hevSub ρ subNm hdenSub) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, hsubEq, ← h0c]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_159_mkNatMul (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 159 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hmul, hC⟩ := reads_isNatMul σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hadd3, hP3⟩ := reads_isNatAdd σ' E eqs hpr3
  obtain rfl := readsTerm_eq hw hw3; obtain rfl := readsTerm_eq hnat hnat3
  obtain ⟨_, addC, hdenAdd, haddFam⟩ := hP3.mp hs3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hmulL4, hmulR4, hty4, hex4⟩ := extract_eq0 σ' hpr4 hs4
  obtain ⟨_, hm4a, hevMul4⟩ := reads_const0_eval σ' hmulL4
  obtain ⟨_, hm4b, hevMul4'⟩ := reads_const0_eval σ' hmulR4
  obtain rfl := readsTerm_eq hmul hm4a; obtain rfl := readsTerm_eq hmul hm4b
  obtain ⟨_, _, _, _, _, _, _, hn4, hG4, hrl4', _, _, hEq4⟩ := reads_eq σ' E eqs hpr4
  have hsem4 := hEq4.mp hs4
  rw [reads_zero σ' hn4, reads_empty σ' hG4] at hsem4
  obtain ⟨el4, _, _, hel4, _, _, _⟩ := hsem4 [] (fun _ => none) .empty
  obtain rfl := readsTerm_eq hmulL4 hrl4'
  obtain ⟨_, _, hm4c, _, hdConst4⟩ := reads_constant σ' hmulL4
  obtain rfl := readsTerm_eq hmul hm4c
  rw [hdConst4] at hel4
  obtain ⟨mulC, hdenMul, _⟩ := evalExpr_inv_const hel4
  have hcTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const mulC []) (.const mulC []) (binTy natE) :=
    hex4 (hevMul4 _ mulC hdenMul) (hevMul4' _ mulC hdenMul)
      (reads_natBinTy_eval hΓ hre σ' (by decide) (by decide) (by decide)
        (by rw [natLit_ax_arg_eq hax 3]; rfl) (by rw [natLit_ax_arg_eq hax 3]; rfl)
        hnat hnat hdenNat hdenNat hty4 _)
  -- Premise 5: `[x : Nat] ⊢ mulN x zero ≡ 0 : Nat`
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨wx5, tnat5, _, _, _, hlkX5, hrnat5, hrl5, hrr5, hrA5, hex5⟩ :=
    extract_eq1 σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hpr5 hs5
  obtain rfl := readsTerm_eq hnat hrnat5
  obtain ⟨_, _, hmulX5, hz5, hdl5⟩ := reads_app σ' hrl5
  obtain ⟨_, _, hmul5, hx5, hdmx5⟩ := reads_app σ' hmulX5
  obtain ⟨_, hrmul5, hevMul5⟩ := reads_const0_eval σ' hmul5
  obtain ⟨_, hrz5, hevZ5⟩ := reads_const0_eval σ' hz5
  obtain ⟨tk5, hk5, hdr5⟩ := reads_natLit σ' hrr5
  have h0_5 := reads_b0 σ' hk5
  obtain ⟨_, hrA5', hevA5⟩ := reads_const0_eval σ' hrA5
  obtain rfl := readsTerm_eq hmul hrmul5; obtain rfl := readsTerm_eq hzero0 hrz5; obtain rfl := readsTerm_eq hnat hrA5'
  obtain ⟨wx5a, hlkX5a, hvarX5a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx5
  have hwx5a : wx5a = wx5 := by rw [hlkX5] at hlkX5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5a)).2).symm
  subst wx5a
  have h0Eq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 mulC (.bvar 0) zeroE) (litE 0) natE :=
    hex5 hdenNat
      (by rw [hdl5, hdmx5, hvarX5a]; exact .app (.app (hevMul5 _ mulC hdenMul) (eval_bvar0_push1 wx5)) (hevZ5 _ Spec.natZeroName hdenZero))
      (by rw [hdr5, ← h0_5]; exact evalExpr_natLit _)
      (hevA5 _ Spec.natName hdenNat)
  -- Premise 6: `[x : Nat, y : Nat] ⊢ mulN x (succ y) ≡ addN (mulN x y) x : Nat`
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨wx6, wy6, tnat6, _, _, _, hlkX6, hlkY6, _, hneXY, hrnat6, hrl6, hrr6, hrA6, hex6⟩ :=
    extract_eq2 σ' (by decide)
      (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl)
      (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hpr6 hs6
  obtain rfl := readsTerm_eq hnat hrnat6
  obtain ⟨_, _, hmulX6, hsy6, hdl6⟩ := reads_app σ' hrl6
  obtain ⟨_, _, hmul6, hx6, hdmx6⟩ := reads_app σ' hmulX6
  obtain ⟨_, _, hs6a, hy6, hdsy6⟩ := reads_app σ' hsy6
  obtain ⟨_, _, haddM6, hx6'', hdr6⟩ := reads_app σ' hrr6
  obtain ⟨_, _, hadd6, hmulXY6, hdadd6⟩ := reads_app σ' haddM6
  obtain ⟨_, _, hmulX6', hy6', hdmxy6⟩ := reads_app σ' hmulXY6
  obtain ⟨_, _, hmul6', hx6', hdmx6'⟩ := reads_app σ' hmulX6'
  obtain ⟨_, hrmul6, hevMul6⟩ := reads_const0_eval σ' hmul6
  obtain ⟨_, hrmul6', hevMul6'⟩ := reads_const0_eval σ' hmul6'
  obtain ⟨_, hrs6a, hevS6a⟩ := reads_const0_eval σ' hs6a
  obtain ⟨_, hradd6, hevAdd6⟩ := reads_const0_eval σ' hadd6
  obtain ⟨_, hrA6', hevA6⟩ := reads_const0_eval σ' hrA6
  obtain rfl := readsTerm_eq hmul hrmul6; obtain rfl := readsTerm_eq hmul hrmul6'
  obtain rfl := readsTerm_eq hsucc0 hrs6a; obtain rfl := readsTerm_eq hadd3 hradd6; obtain rfl := readsTerm_eq hnat hrA6'
  obtain ⟨wx6a, hlkX6a, hvarX6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6
  obtain ⟨wx6b, hlkX6b, hvarX6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6'
  obtain ⟨wx6c, hlkX6c, hvarX6c⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6''
  obtain ⟨wy6a, hlkY6a, hvarY6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6
  obtain ⟨wy6b, hlkY6b, hvarY6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6'
  have hwx6a : wx6a = wx6 := by rw [hlkX6] at hlkX6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6a)).2).symm
  subst wx6a
  have hwx6b : wx6b = wx6 := by rw [hlkX6] at hlkX6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6b)).2).symm
  subst wx6b
  have hwx6c : wx6c = wx6 := by rw [hlkX6] at hlkX6c; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6c)).2).symm
  subst wx6c
  have hwy6a : wy6a = wy6 := by rw [hlkY6] at hlkY6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6a)).2).symm
  subst wy6a
  have hwy6b : wy6b = wy6 := by rw [hlkY6] at hlkY6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6b)).2).symm
  subst wy6b
  have hSEq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 mulC (.bvar 1) (succE (.bvar 0))) (app2 addC (app2 mulC (.bvar 1) (.bvar 0)) (.bvar 1)) natE :=
    hex6 hdenNat
      (by rw [hdl6, hdmx6, hdsy6, hvarX6a, hvarY6a]
          exact .app (.app (hevMul6 _ mulC hdenMul) (eval_bvar1_push2 hneXY))
            (.app (hevS6a _ Spec.natSuccName hdenSucc) (eval_bvar0_push2 wx6 wy6)))
      (by rw [hdr6, hdadd6, hdmxy6, hdmx6', hvarX6b, hvarX6c, hvarY6b]
          exact .app (.app (hevAdd6 _ addC hdenAdd)
            (.app (.app (hevMul6' _ mulC hdenMul) (eval_bvar1_push2 hneXY)) (eval_bvar0_push2 wx6 wy6)))
            (eval_bvar1_push2 hneXY))
      (hevA6 _ Spec.natName hdenNat)
  exact hgoal (hC.mpr ⟨hdenNat, mulC, hdenMul,
    mkNatMul_family hlkNat (SpecEnvWF.toEnvClosed hwf) (natZero_typed hlkZero 0 []) (natSucc_typed hlkSucc 0 [])
      haddFam hcTy h0Eq hSEq⟩)

theorem ax_160_natMulEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 160 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hmulA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hmulC, hlitA, hdmulA⟩ := reads_app σ' hmulA
  obtain ⟨tmul, hrmul, hevMul⟩ := reads_const0_eval σ' hmulC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hmul0, hP0⟩ := reads_isNatMul σ' E eqs hpr0
  obtain ⟨_, _, _, ha', hb', hc', hP1⟩ := reads_bMul σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrmul hmul0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, mulNm, hdenMul, hfam⟩ := hP0.mp hs0
  have hprod := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 mulNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (denBnum (instF σ' ta) * denBnum (instF σ' tb)), natE,
    by rw [hdl, hdmulA]; exact .app (.app (hevMul ρ mulNm hdenMul) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, ← hprod]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_161_mkNatPow (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 161 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hpow, hC⟩ := reads_isNatPow σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hmul3, hP3⟩ := reads_isNatMul σ' E eqs hpr3
  obtain rfl := readsTerm_eq hw hw3; obtain rfl := readsTerm_eq hnat hnat3
  obtain ⟨_, mulC, hdenMul, hmulFam⟩ := hP3.mp hs3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hpowL4, hpowR4, hty4, hex4⟩ := extract_eq0 σ' hpr4 hs4
  obtain ⟨_, hp4a, hevPow4⟩ := reads_const0_eval σ' hpowL4
  obtain ⟨_, hp4b, hevPow4'⟩ := reads_const0_eval σ' hpowR4
  obtain rfl := readsTerm_eq hpow hp4a; obtain rfl := readsTerm_eq hpow hp4b
  obtain ⟨_, _, _, _, _, _, _, hn4, hG4, hrl4', _, _, hEq4⟩ := reads_eq σ' E eqs hpr4
  have hsem4 := hEq4.mp hs4
  rw [reads_zero σ' hn4, reads_empty σ' hG4] at hsem4
  obtain ⟨el4, _, _, hel4, _, _, _⟩ := hsem4 [] (fun _ => none) .empty
  obtain rfl := readsTerm_eq hpowL4 hrl4'
  obtain ⟨_, _, hp4c, _, hdConst4⟩ := reads_constant σ' hpowL4
  obtain rfl := readsTerm_eq hpow hp4c
  rw [hdConst4] at hel4
  obtain ⟨powC, hdenPow, _⟩ := evalExpr_inv_const hel4
  have hcTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const powC []) (.const powC []) (binTy natE) :=
    hex4 (hevPow4 _ powC hdenPow) (hevPow4' _ powC hdenPow)
      (reads_natBinTy_eval hΓ hre σ' (by decide) (by decide) (by decide)
        (by rw [natLit_ax_arg_eq hax 3]; rfl) (by rw [natLit_ax_arg_eq hax 3]; rfl)
        hnat hnat hdenNat hdenNat hty4 _)
  -- Premise 5: `[x : Nat] ⊢ powN x zero ≡ 1 : Nat`
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨wx5, tnat5, _, _, _, hlkX5, hrnat5, hrl5, hrr5, hrA5, hex5⟩ :=
    extract_eq1 σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hpr5 hs5
  obtain rfl := readsTerm_eq hnat hrnat5
  obtain ⟨_, _, hpowX5, hz5, hdl5⟩ := reads_app σ' hrl5
  obtain ⟨_, _, hpow5, hx5, hdpx5⟩ := reads_app σ' hpowX5
  obtain ⟨_, hrpow5, hevPow5⟩ := reads_const0_eval σ' hpow5
  obtain ⟨_, hrz5, hevZ5⟩ := reads_const0_eval σ' hz5
  obtain ⟨tk5, hk5, hdr5⟩ := reads_natLit σ' hrr5
  obtain ⟨_, hp1_5, hbpos5⟩ := reads_bpos σ' hk5
  have h1_5 := reads_p1 σ' hp1_5
  obtain ⟨_, hrA5', hevA5⟩ := reads_const0_eval σ' hrA5
  obtain rfl := readsTerm_eq hpow hrpow5; obtain rfl := readsTerm_eq hzero0 hrz5; obtain rfl := readsTerm_eq hnat hrA5'
  obtain ⟨wx5a, hlkX5a, hvarX5a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx5
  have hwx5a : wx5a = wx5 := by rw [hlkX5] at hlkX5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5a)).2).symm
  subst wx5a
  have h0Eq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 powC (.bvar 0) zeroE) (litE 1) natE :=
    hex5 hdenNat
      (by rw [hdl5, hdpx5, hvarX5a]; exact .app (.app (hevPow5 _ powC hdenPow) (eval_bvar0_push1 wx5)) (hevZ5 _ Spec.natZeroName hdenZero))
      (by rw [hdr5, ← h1_5, ← hbpos5]; exact evalExpr_natLit _)
      (hevA5 _ Spec.natName hdenNat)
  -- Premise 6: `[x : Nat, y : Nat] ⊢ powN x (succ y) ≡ mulN (powN x y) x : Nat`
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨wx6, wy6, tnat6, _, _, _, hlkX6, hlkY6, _, hneXY, hrnat6, hrl6, hrr6, hrA6, hex6⟩ :=
    extract_eq2 σ' (by decide)
      (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl)
      (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hpr6 hs6
  obtain rfl := readsTerm_eq hnat hrnat6
  obtain ⟨_, _, hpowX6, hsy6, hdl6⟩ := reads_app σ' hrl6
  obtain ⟨_, _, hpow6, hx6, hdpx6⟩ := reads_app σ' hpowX6
  obtain ⟨_, _, hs6a, hy6, hdsy6⟩ := reads_app σ' hsy6
  obtain ⟨_, _, hmulP6, hx6'', hdr6⟩ := reads_app σ' hrr6
  obtain ⟨_, _, hmul6, hpowXY6, hdmul6⟩ := reads_app σ' hmulP6
  obtain ⟨_, _, hpowX6', hy6', hdpxy6⟩ := reads_app σ' hpowXY6
  obtain ⟨_, _, hpow6', hx6', hdpx6'⟩ := reads_app σ' hpowX6'
  obtain ⟨_, hrpow6, hevPow6⟩ := reads_const0_eval σ' hpow6
  obtain ⟨_, hrpow6', hevPow6'⟩ := reads_const0_eval σ' hpow6'
  obtain ⟨_, hrs6a, hevS6a⟩ := reads_const0_eval σ' hs6a
  obtain ⟨_, hrmul6, hevMul6⟩ := reads_const0_eval σ' hmul6
  obtain ⟨_, hrA6', hevA6⟩ := reads_const0_eval σ' hrA6
  obtain rfl := readsTerm_eq hpow hrpow6; obtain rfl := readsTerm_eq hpow hrpow6'
  obtain rfl := readsTerm_eq hsucc0 hrs6a; obtain rfl := readsTerm_eq hmul3 hrmul6; obtain rfl := readsTerm_eq hnat hrA6'
  obtain ⟨wx6a, hlkX6a, hvarX6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6
  obtain ⟨wx6b, hlkX6b, hvarX6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6'
  obtain ⟨wx6c, hlkX6c, hvarX6c⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6''
  obtain ⟨wy6a, hlkY6a, hvarY6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6
  obtain ⟨wy6b, hlkY6b, hvarY6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6'
  have hwx6a : wx6a = wx6 := by rw [hlkX6] at hlkX6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6a)).2).symm
  subst wx6a
  have hwx6b : wx6b = wx6 := by rw [hlkX6] at hlkX6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6b)).2).symm
  subst wx6b
  have hwx6c : wx6c = wx6 := by rw [hlkX6] at hlkX6c; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6c)).2).symm
  subst wx6c
  have hwy6a : wy6a = wy6 := by rw [hlkY6] at hlkY6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6a)).2).symm
  subst wy6a
  have hwy6b : wy6b = wy6 := by rw [hlkY6] at hlkY6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6b)).2).symm
  subst wy6b
  have hSEq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 powC (.bvar 1) (succE (.bvar 0))) (app2 mulC (app2 powC (.bvar 1) (.bvar 0)) (.bvar 1)) natE :=
    hex6 hdenNat
      (by rw [hdl6, hdpx6, hdsy6, hvarX6a, hvarY6a]
          exact .app (.app (hevPow6 _ powC hdenPow) (eval_bvar1_push2 hneXY))
            (.app (hevS6a _ Spec.natSuccName hdenSucc) (eval_bvar0_push2 wx6 wy6)))
      (by rw [hdr6, hdmul6, hdpxy6, hdpx6', hvarX6b, hvarX6c, hvarY6b]
          exact .app (.app (hevMul6 _ mulC hdenMul)
            (.app (.app (hevPow6' _ powC hdenPow) (eval_bvar1_push2 hneXY)) (eval_bvar0_push2 wx6 wy6)))
            (eval_bvar1_push2 hneXY))
      (hevA6 _ Spec.natName hdenNat)
  exact hgoal (hC.mpr ⟨hdenNat, powC, hdenPow,
    mkNatPow_family hlkNat (SpecEnvWF.toEnvClosed hwf) (natZero_typed hlkZero 0 []) (natSucc_typed hlkSucc 0 [])
      hmulFam hcTy h0Eq hSEq⟩)

theorem ax_162_natPowEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 162 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hpowA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hpowC, hlitA, hdpowA⟩ := reads_app σ' hpowA
  obtain ⟨tpow, hrpow, hevPow⟩ := reads_const0_eval σ' hpowC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hpow0, hP0⟩ := reads_isNatPow σ' E eqs hpr0
  obtain ⟨_, _, _, ha', hb', hc', hP1⟩ := reads_bPow σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrpow hpow0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, powNm, hdenPow, hfam⟩ := hP0.mp hs0
  have hpowEq := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 powNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (Nat.pow (denBnum (instF σ' ta)) (denBnum (instF σ' tb))), natE,
    by rw [hdl, hdpowA]; exact .app (.app (hevPow ρ powNm hdenPow) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, ← hpowEq]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

theorem ax_163_mkNatShl (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 163 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, hw, hnat, hshl, hC⟩ := reads_isNatShl σ' E eqs hreadC
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  obtain ⟨_, hpr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hw3, hnat3, hmul3, hP3⟩ := reads_isNatMul σ' E eqs hpr3
  obtain rfl := readsTerm_eq hw hw3; obtain rfl := readsTerm_eq hnat hnat3
  obtain ⟨_, mulC, hdenMul, hmulFam⟩ := hP3.mp hs3
  obtain ⟨_, hpr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, hshlL4, hshlR4, hty4, hex4⟩ := extract_eq0 σ' hpr4 hs4
  obtain ⟨_, hs4a, hevShl4⟩ := reads_const0_eval σ' hshlL4
  obtain ⟨_, hs4b, hevShl4'⟩ := reads_const0_eval σ' hshlR4
  obtain rfl := readsTerm_eq hshl hs4a; obtain rfl := readsTerm_eq hshl hs4b
  obtain ⟨_, _, _, _, _, _, _, hn4, hG4, hrl4', _, _, hEq4⟩ := reads_eq σ' E eqs hpr4
  have hsem4 := hEq4.mp hs4
  rw [reads_zero σ' hn4, reads_empty σ' hG4] at hsem4
  obtain ⟨el4, _, _, hel4, _, _, _⟩ := hsem4 [] (fun _ => none) .empty
  obtain rfl := readsTerm_eq hshlL4 hrl4'
  obtain ⟨_, _, hs4c, _, hdConst4⟩ := reads_constant σ' hshlL4
  obtain rfl := readsTerm_eq hshl hs4c
  rw [hdConst4] at hel4
  obtain ⟨shlC, hdenShl, _⟩ := evalExpr_inv_const hel4
  have hcTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const shlC []) (.const shlC []) (binTy natE) :=
    hex4 (hevShl4 _ shlC hdenShl) (hevShl4' _ shlC hdenShl)
      (reads_natBinTy_eval hΓ hre σ' (by decide) (by decide) (by decide)
        (by rw [natLit_ax_arg_eq hax 3]; rfl) (by rw [natLit_ax_arg_eq hax 3]; rfl)
        hnat hnat hdenNat hdenNat hty4 _)
  -- Premise 5: `[x : Nat] ⊢ shlN x zero ≡ x : Nat`
  obtain ⟨_, hpr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨wx5, tnat5, _, _, _, hlkX5, hrnat5, hrl5, hrr5, hrA5, hex5⟩ :=
    extract_eq1 σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hpr5 hs5
  obtain rfl := readsTerm_eq hnat hrnat5
  obtain ⟨_, _, hshlX5, hz5, hdl5⟩ := reads_app σ' hrl5
  obtain ⟨_, _, hshl5, hx5, hdsx5⟩ := reads_app σ' hshlX5
  obtain ⟨_, hrshl5, hevShl5⟩ := reads_const0_eval σ' hshl5
  obtain ⟨_, hrz5, hevZ5⟩ := reads_const0_eval σ' hz5
  obtain ⟨_, hrA5', hevA5⟩ := reads_const0_eval σ' hrA5
  obtain rfl := readsTerm_eq hshl hrshl5; obtain rfl := readsTerm_eq hzero0 hrz5; obtain rfl := readsTerm_eq hnat hrA5'
  obtain ⟨wx5a, hlkX5a, hvarX5a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx5
  obtain ⟨wx5b, hlkX5b, hvarX5b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hrr5
  have hwx5a : wx5a = wx5 := by rw [hlkX5] at hlkX5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5a)).2).symm
  subst wx5a
  have hwx5b : wx5b = wx5 := by rw [hlkX5] at hlkX5b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX5b)).2).symm
  subst wx5b
  have h0Eq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 shlC (.bvar 0) zeroE) (.bvar 0) natE :=
    hex5 hdenNat
      (by rw [hdl5, hdsx5, hvarX5a]; exact .app (.app (hevShl5 _ shlC hdenShl) (eval_bvar0_push1 wx5)) (hevZ5 _ Spec.natZeroName hdenZero))
      (by rw [hvarX5b]; exact eval_bvar0_push1 wx5)
      (hevA5 _ Spec.natName hdenNat)
  -- Premise 6: `[x : Nat, y : Nat] ⊢ shlN x (succ y) ≡ shlN (mulN 2 x) y : Nat`
  obtain ⟨_, hpr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨wx6, wy6, tnat6, _, _, _, hlkX6, hlkY6, _, hneXY, hrnat6, hrl6, hrr6, hrA6, hex6⟩ :=
    extract_eq2 σ' (by decide)
      (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl)
      (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hpr6 hs6
  obtain rfl := readsTerm_eq hnat hrnat6
  obtain ⟨_, _, hshlX6, hsy6, hdl6⟩ := reads_app σ' hrl6
  obtain ⟨_, _, hshl6, hx6, hdsx6⟩ := reads_app σ' hshlX6
  obtain ⟨_, _, hs6a, hy6, hdsy6⟩ := reads_app σ' hsy6
  obtain ⟨_, _, hshlM6, hy6', hdr6⟩ := reads_app σ' hrr6
  obtain ⟨_, _, hshl6', hmul2X6, hdsM6⟩ := reads_app σ' hshlM6
  obtain ⟨_, _, hmul2_6, hx6', hdm2X6⟩ := reads_app σ' hmul2X6
  obtain ⟨_, _, hmul6, hlit2_6, hdm2_6⟩ := reads_app σ' hmul2_6
  obtain ⟨tk2, hk2, hdl2⟩ := reads_natLit σ' hlit2_6
  obtain ⟨_, hO2, hbpos2⟩ := reads_bpos σ' hk2
  obtain ⟨_, hp1_2, hOp2⟩ := reads_pO σ' hO2
  have h1_2 := reads_p1 σ' hp1_2
  have hval2 : denBnum (instF σ' tk2) = 2 := by omega
  obtain ⟨_, hrshl6, hevShl6⟩ := reads_const0_eval σ' hshl6
  obtain ⟨_, hrshl6', hevShl6'⟩ := reads_const0_eval σ' hshl6'
  obtain ⟨_, hrs6a, hevS6a⟩ := reads_const0_eval σ' hs6a
  obtain ⟨_, hrmul6, hevMul6⟩ := reads_const0_eval σ' hmul6
  obtain ⟨_, hrA6', hevA6⟩ := reads_const0_eval σ' hrA6
  obtain rfl := readsTerm_eq hshl hrshl6; obtain rfl := readsTerm_eq hshl hrshl6'
  obtain rfl := readsTerm_eq hsucc0 hrs6a; obtain rfl := readsTerm_eq hmul3 hrmul6; obtain rfl := readsTerm_eq hnat hrA6'
  obtain ⟨wx6a, hlkX6a, hvarX6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6
  obtain ⟨wx6b, hlkX6b, hvarX6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl) hx6'
  obtain ⟨wy6a, hlkY6a, hvarY6a⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6
  obtain ⟨wy6b, hlkY6b, hvarY6b⟩ := bvar_depth0_inst σ' (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl) hy6'
  have hwx6a : wx6a = wx6 := by rw [hlkX6] at hlkX6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6a)).2).symm
  subst wx6a
  have hwx6b : wx6b = wx6 := by rw [hlkX6] at hlkX6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6b)).2).symm
  subst wx6b
  have hwy6a : wy6a = wy6 := by rw [hlkY6] at hlkY6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6a)).2).symm
  subst wy6a
  have hwy6b : wy6b = wy6 := by rw [hlkY6] at hlkY6b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY6b)).2).symm
  subst wy6b
  have hSEq : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 shlC (.bvar 1) (succE (.bvar 0))) (app2 shlC (app2 mulC (litE 2) (.bvar 1)) (.bvar 0)) natE :=
    hex6 hdenNat
      (by rw [hdl6, hdsx6, hdsy6, hvarX6a, hvarY6a]
          exact .app (.app (hevShl6 _ shlC hdenShl) (eval_bvar1_push2 hneXY))
            (.app (hevS6a _ Spec.natSuccName hdenSucc) (eval_bvar0_push2 wx6 wy6)))
      (by rw [hdr6, hdsM6, hdm2X6, hdm2_6, hvarX6b, hvarY6b]
          exact .app (.app (hevShl6' _ shlC hdenShl)
            (.app (.app (hevMul6 _ mulC hdenMul) (by rw [hdl2, ← hval2]; exact evalExpr_natLit _))
              (eval_bvar1_push2 hneXY)))
            (eval_bvar0_push2 wx6 wy6))
      (hevA6 _ Spec.natName hdenNat)
  exact hgoal (hC.mpr ⟨hdenNat, shlC, hdenShl,
    mkNatShl_family hlkNat (SpecEnvWF.toEnvClosed hwf) (natZero_typed hlkZero 0 []) (natSucc_typed hlkSucc 0 [])
      hmulFam hcTy h0Eq hSEq⟩)

theorem ax_164_natShlEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 164 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hshlA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hshlC, hlitA, hdshlA⟩ := reads_app σ' hshlA
  obtain ⟨tshl, hrshl, hevShl⟩ := reads_const0_eval σ' hshlC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tc, hrc, hdc⟩ := reads_natLit σ' hrr
  obtain ⟨tnat, hrnat, hevNat⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hw0, hnat0, hshl0, hP0⟩ := reads_isNatShl σ' E eqs hpr0
  obtain ⟨_, _, _, ha', hb', hc', hP1⟩ := reads_bShl σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrnat hnat0; obtain rfl := readsTerm_eq hrshl hshl0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'; obtain rfl := readsTerm_eq hrc hc'
  obtain ⟨hdenNat, shlNm, hdenShl, hfam⟩ := hP0.mp hs0
  have hshlEq := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  exact ⟨app2 shlNm (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))),
    litE (Nat.shiftLeft (denBnum (instF σ' ta)) (denBnum (instF σ' tb))), natE,
    by rw [hdl, hdshlA]; exact .app (.app (hevShl ρ shlNm hdenShl) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    by rw [hdc, ← hshlEq]; exact evalExpr_natLit _,
    hevNat ρ Spec.natName hdenNat,
    hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))⟩

/-- Shared helper for `mkNatBeq` (165) and `mkNatBle` (169), differing only in `(0, y+1)` result. -/
private theorem mkNatCmp_ax_helper {E : Spec.Env} {eqs : Spec.Equation → Prop} (hwf : SpecEnvWF E eqs)
    {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)} (hΓ : AllExpr Γ) {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    (h0b : 0 ∈ boundPositions ax.arguments) (harg0 : ax.arguments[0]? = some (.bound exprSortIdx))
    (h1b : 1 ∈ boundPositions ax.arguments) (harg1 : ax.arguments[1]? = some (.bound exprSortIdx))
    (hargNat : ax.arguments[3]? = some (.regular nameSortIdx ∅))
    (hargBool : ax.arguments[7]? = some (.regular nameSortIdx ∅))
    {tw : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ worldSort}
    {tnat tcmp tbool ttrue tfalse : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ nameSort}
    (hw : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var 2) worldSort tw)
    (hnat : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var 3) nameSort tnat)
    (hcmp : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var 6) nameSort tcmp)
    (hbool : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var 7) nameSort tbool)
    (htrue : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var 8) nameSort ttrue)
    (hfalse : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var 9) nameSort tfalse)
    {b01 : Bool} {p : Nat → Nat → Bool}
    (hp00 : p 0 0 = true) (hp01 : ∀ n, p 0 (n + 1) = b01)
    (hp10 : ∀ m, p (m + 1) 0 = false) (hp11 : ∀ m n, p (m + 1) (n + 1) = p m n)
    {tH0 tH3 tH4 tH5 tH6 tH7 : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort}
    (hr0 : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.term 75) (.var 2)) (.var 3)) (.var 4)) (.var 5)) claimSort tH0)
    (hs0 : semClaimTerm E eqs (instF σ' tH0))
    (hr3 : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.app (.app (.term 43) (.var 2)) (.term 0)) (.term 15))
        (.app (.app (.term 18) (.var 6)) (.term 13)))
        (.app (.app (.term 18) (.var 6)) (.term 13)))
        (.app (.app (.app (.term 21) (.var 0)) (.app (.app (.term 18) (.var 3)) (.term 13)))
          (.app (.app (.app (.term 21) (.var 1)) (.app (.app (.term 18) (.var 3)) (.term 13)))
            (.app (.app (.term 18) (.var 7)) (.term 13))))) claimSort tH3)
    (hs3 : semClaimTerm E eqs (instF σ' tH3))
    (hr4 : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.app (.app (.term 43) (.var 2)) (.term 0)) (.term 15))
        (.app (.app (.term 19) (.app (.app (.term 19) (.app (.app (.term 18) (.var 6)) (.term 13)))
          (.app (.app (.term 18) (.var 4)) (.term 13)))) (.app (.app (.term 18) (.var 4)) (.term 13))))
        (.app (.app (.term 18) (.var 8)) (.term 13)))
        (.app (.app (.term 18) (.var 7)) (.term 13))) claimSort tH4)
    (hs4 : semClaimTerm E eqs (instF σ' tH4))
    (hr5 : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.app (.app (.term 43) (.var 2)) (.term 0))
        (.app (.app (.app (.term 16) (.term 15)) (.var 1)) (.app (.app (.term 18) (.var 3)) (.term 13))))
        (.app (.app (.term 19) (.app (.app (.term 19) (.app (.app (.term 18) (.var 6)) (.term 13)))
          (.app (.app (.term 18) (.var 4)) (.term 13))))
          (.app (.app (.term 19) (.app (.app (.term 18) (.var 5)) (.term 13))) (.var 1))))
        (.app (.app (.term 18) (.var (if b01 then 8 else 9))) (.term 13)))
        (.app (.app (.term 18) (.var 7)) (.term 13))) claimSort tH5)
    (hs5 : semClaimTerm E eqs (instF σ' tH5))
    (hr6 : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.app (.app (.term 43) (.var 2)) (.term 0))
        (.app (.app (.app (.term 16) (.term 15)) (.var 0)) (.app (.app (.term 18) (.var 3)) (.term 13))))
        (.app (.app (.term 19) (.app (.app (.term 19) (.app (.app (.term 18) (.var 6)) (.term 13)))
          (.app (.app (.term 19) (.app (.app (.term 18) (.var 5)) (.term 13))) (.var 0))))
          (.app (.app (.term 18) (.var 4)) (.term 13))))
        (.app (.app (.term 18) (.var 9)) (.term 13)))
        (.app (.app (.term 18) (.var 7)) (.term 13))) claimSort tH6)
    (hs6 : semClaimTerm E eqs (instF σ' tH6))
    (hr7 : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      (.app (.app (.app (.app (.app (.app (.term 43) (.var 2)) (.term 0))
        (.app (.app (.app (.term 16)
          (.app (.app (.app (.term 16) (.term 15)) (.var 0)) (.app (.app (.term 18) (.var 3)) (.term 13))))
          (.var 1)) (.app (.app (.term 18) (.var 3)) (.term 13))))
        (.app (.app (.term 19) (.app (.app (.term 19) (.app (.app (.term 18) (.var 6)) (.term 13)))
          (.app (.app (.term 19) (.app (.app (.term 18) (.var 5)) (.term 13))) (.var 0))))
          (.app (.app (.term 19) (.app (.app (.term 18) (.var 5)) (.term 13))) (.var 1))))
        (.app (.app (.term 19) (.app (.app (.term 19) (.app (.app (.term 18) (.var 6)) (.term 13))) (.var 0))) (.var 1)))
        (.app (.app (.term 18) (.var 7)) (.term 13))) claimSort tH7)
    (hs7 : semClaimTerm E eqs (instF σ' tH7)) :
    denName (instF σ' tnat) = SemName.embed Spec.natName ∧
    ∃ cmpC boolC trueC falseC : Lean.Name,
      denName (instF σ' tcmp) = SemName.embed cmpC ∧
      denName (instF σ' tbool) = SemName.embed boolC ∧
      denName (instF σ' ttrue) = SemName.embed trueC ∧
      denName (instF σ' tfalse) = SemName.embed falseC ∧
      Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] (.const cmpC []) (.const cmpC []) (binTy (.const boolC [])) ∧
      ∀ (U : Nat) (ΓL : List Spec.LocalDecl) (m n : Nat),
        Spec.TypedDefEq true .strictNeverZero E eqs U .safe ΓL
          (app2 cmpC (litE m) (litE n)) (.const (if p m n then trueC else falseC) []) (.const boolC []) := by
  obtain ⟨_, _, _, _, hw0, hnat0, hzero0, hsucc0, hP0⟩ := reads_natInduct σ' E eqs hr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hnat hnat0
  obtain ⟨hdenNat, hdenZero, hdenSucc, hlkNat, hlkZero, hlkSucc⟩ := hP0.mp hs0
  -- Extract `cmpC`, `boolC`, `trueC`, `falseC` from premises 3, 4, 6
  obtain ⟨_, _, _, _, _, _, _, hn3, hG3, hrl3', _, _, hEq3⟩ := reads_eq σ' E eqs hr3
  have hsem3 := hEq3.mp hs3; rw [reads_zero σ' hn3, reads_empty σ' hG3] at hsem3
  obtain ⟨_, _, _, hel3, _, _, _⟩ := hsem3 [] (fun _ => none) .empty
  obtain ⟨_, _, hc3, _, hdC3⟩ := reads_constant σ' hrl3'
  obtain rfl := readsTerm_eq hcmp hc3; rw [hdC3] at hel3
  obtain ⟨cmpC, hdenCmp, _⟩ := evalExpr_inv_const hel3
  obtain ⟨_, _, _, _, _, _, _, hn4, hG4, _, hrr4', hrA4', hEq4⟩ := reads_eq σ' E eqs hr4
  have hsem4 := hEq4.mp hs4; rw [reads_zero σ' hn4, reads_empty σ' hG4] at hsem4
  obtain ⟨_, _, _, _, her4, heA4, _⟩ := hsem4 [] (fun _ => none) .empty
  obtain ⟨_, _, htr4, _, hdT4⟩ := reads_constant σ' hrr4'
  obtain ⟨_, _, hbl4, _, hdB4⟩ := reads_constant σ' hrA4'
  obtain rfl := readsTerm_eq htrue htr4; obtain rfl := readsTerm_eq hbool hbl4
  rw [hdT4] at her4; rw [hdB4] at heA4
  obtain ⟨trueC, hdenTrue, _⟩ := evalExpr_inv_const her4
  obtain ⟨boolC, hdenBool, _⟩ := evalExpr_inv_const heA4
  obtain ⟨wx6, tnat6, _, tr6, _, hlkX6, hrnat6, hrl6, hrr6, hrA6, hex6⟩ :=
    extract_eq1 σ' h0b harg0 hr6 hs6
  obtain rfl := readsTerm_eq hnat hrnat6
  -- Extract `falseC` from premise 6
  obtain ⟨_, _, _, _, _, _, _, hn6, hG6, _, hrr6', _, hEq6⟩ := reads_eq σ' E eqs hr6
  have hsem6 := hEq6.mp hs6
  obtain ⟨tE6, tx6, tN6, hE6, hx6, hN6, hdG6⟩ := reads_push σ' hG6
  obtain ⟨_, hlkX6', hvarX6'⟩ := bvar_depth0_inst σ' h0b harg0 hx6
  obtain ⟨tn6, hrn6, hevN6⟩ := reads_const0_eval σ' hN6
  obtain rfl := readsTerm_eq hnat hrn6
  rw [reads_zero σ' hn6, hdG6, reads_empty σ' hE6, hvarX6'] at hsem6
  obtain ⟨_, _, _, _, her6, _, _⟩ := hsem6 [.cdecl natE] (pushVar _ (fun _ => none))
    (.push .empty rfl (hevN6 (fun _ => none) Spec.natName hdenNat))
  obtain ⟨_, _, hfl6, _, hdF6⟩ := reads_constant σ' hrr6'
  obtain rfl := readsTerm_eq hfalse hfl6
  rw [hdF6] at her6
  obtain ⟨falseC, hdenFalse, _⟩ := evalExpr_inv_const her6
  -- Build `hcTy` from premise 3
  obtain ⟨_, _, _, hcL3, hcR3, hty3, hex3⟩ := extract_eq0 σ' hr3 hs3
  obtain ⟨_, hcL3', hevC3⟩ := reads_const0_eval σ' hcL3
  obtain ⟨_, hcR3', hevC3'⟩ := reads_const0_eval σ' hcR3
  obtain rfl := readsTerm_eq hcmp hcL3'; obtain rfl := readsTerm_eq hcmp hcR3'
  have hcTy : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const cmpC []) (.const cmpC []) (binTy (.const boolC [])) :=
    hex3 (hevC3 _ cmpC hdenCmp) (hevC3' _ cmpC hdenCmp)
      (reads_natBinTy_eval hΓ hre σ' (by decide) (by decide) (by decide) hargNat hargBool
        hnat hbool hdenNat hdenBool hty3 _)
  -- Build `h00` from premise 4
  obtain ⟨_, _, _, hrl4, hrr4, hrA4, hex4⟩ := extract_eq0 σ' hr4 hs4
  obtain ⟨_, _, hcZ4, hz4b, hdl4⟩ := reads_app σ' hrl4
  obtain ⟨_, _, hc4, hz4a, hdcZ4⟩ := reads_app σ' hcZ4
  obtain ⟨_, hrc4, hevC4⟩ := reads_const0_eval σ' hc4
  obtain ⟨_, hrz4a, hevZ4a⟩ := reads_const0_eval σ' hz4a
  obtain ⟨_, hrz4b, hevZ4b⟩ := reads_const0_eval σ' hz4b
  obtain ⟨_, hrtr4, hevTr4⟩ := reads_const0_eval σ' hrr4
  obtain ⟨_, hrbl4, hevBl4⟩ := reads_const0_eval σ' hrA4
  obtain rfl := readsTerm_eq hcmp hrc4; obtain rfl := readsTerm_eq hzero0 hrz4a; obtain rfl := readsTerm_eq hzero0 hrz4b
  obtain rfl := readsTerm_eq htrue hrtr4; obtain rfl := readsTerm_eq hbool hrbl4
  have h00 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (app2 cmpC zeroE zeroE) (.const trueC []) (.const boolC []) :=
    hex4 (by rw [hdl4, hdcZ4]; exact .app (.app (hevC4 _ cmpC hdenCmp) (hevZ4a _ Spec.natZeroName hdenZero)) (hevZ4b _ Spec.natZeroName hdenZero))
      (hevTr4 _ trueC hdenTrue) (hevBl4 _ boolC hdenBool)
  -- Build `h01` from premise 5
  obtain ⟨wy5, tnat5, _, _, _, hlkY5, hrnat5, hrl5, hrr5, hrA5, hex5⟩ :=
    extract_eq1 σ' h1b harg1 hr5 hs5
  obtain rfl := readsTerm_eq hnat hrnat5
  obtain ⟨_, _, hcZ5, hsy5, hdl5⟩ := reads_app σ' hrl5
  obtain ⟨_, _, hc5, hz5, hdcZ5⟩ := reads_app σ' hcZ5
  obtain ⟨_, _, hs5a, hy5, hdsy5⟩ := reads_app σ' hsy5
  obtain ⟨_, hrc5, hevC5⟩ := reads_const0_eval σ' hc5
  obtain ⟨_, hrz5, hevZ5⟩ := reads_const0_eval σ' hz5
  obtain ⟨_, hrs5a, hevS5a⟩ := reads_const0_eval σ' hs5a
  obtain ⟨trres5, hrres5, hevRes5⟩ := reads_const0_eval σ' hrr5
  obtain ⟨_, hrbl5, hevBl5⟩ := reads_const0_eval σ' hrA5
  obtain rfl := readsTerm_eq hcmp hrc5; obtain rfl := readsTerm_eq hzero0 hrz5
  obtain rfl := readsTerm_eq hsucc0 hrs5a; obtain rfl := readsTerm_eq hbool hrbl5
  obtain ⟨wy5a, hlkY5a, hvarY5a⟩ := bvar_depth0_inst σ' h1b harg1 hy5
  have hwy5a : wy5a = wy5 := by rw [hlkY5] at hlkY5a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY5a)).2).symm
  subst wy5a
  have hdenRes5 : denName (instF σ' trres5) = SemName.embed (if b01 then trueC else falseC) := by
    cases b01
    · obtain rfl := readsTerm_eq hfalse hrres5; exact hdenFalse
    · obtain rfl := readsTerm_eq htrue hrres5; exact hdenTrue
  have h01 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 cmpC zeroE (succE (.bvar 0))) (.const (if b01 then trueC else falseC) []) (.const boolC []) :=
    hex5 hdenNat
      (by rw [hdl5, hdcZ5, hdsy5, hvarY5a]
          exact .app (.app (hevC5 _ cmpC hdenCmp) (hevZ5 _ Spec.natZeroName hdenZero))
            (.app (hevS5a _ Spec.natSuccName hdenSucc) (eval_bvar0_push1 wy5)))
      (hevRes5 _ (if b01 then trueC else falseC) hdenRes5)
      (hevBl5 _ boolC hdenBool)
  -- Build `h10` from premise 6
  obtain ⟨_, _, hcS6, hz6, hdl6⟩ := reads_app σ' hrl6
  obtain ⟨_, _, hc6, hsx6, hdcS6⟩ := reads_app σ' hcS6
  obtain ⟨_, _, hs6a, hx6a, hdsx6⟩ := reads_app σ' hsx6
  obtain ⟨_, hrc6, hevC6⟩ := reads_const0_eval σ' hc6
  obtain ⟨_, hrz6, hevZ6⟩ := reads_const0_eval σ' hz6
  obtain ⟨_, hrs6a, hevS6a⟩ := reads_const0_eval σ' hs6a
  obtain ⟨_, hrfl6, hevFl6⟩ := reads_const0_eval σ' hrr6
  obtain ⟨_, hrbl6, hevBl6⟩ := reads_const0_eval σ' hrA6
  obtain rfl := readsTerm_eq hcmp hrc6; obtain rfl := readsTerm_eq hzero0 hrz6
  obtain rfl := readsTerm_eq hsucc0 hrs6a; obtain rfl := readsTerm_eq hfalse hrfl6; obtain rfl := readsTerm_eq hbool hrbl6
  obtain ⟨wx6a, hlkX6a, hvarX6a⟩ := bvar_depth0_inst σ' h0b harg0 hx6a
  have hwx6a : wx6a = wx6 := by rw [hlkX6] at hlkX6a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX6a)).2).symm
  subst wx6a
  have h10 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE]
      (app2 cmpC (succE (.bvar 0)) zeroE) (.const falseC []) (.const boolC []) :=
    hex6 hdenNat
      (by rw [hdl6, hdcS6, hdsx6, hvarX6a]
          exact .app (.app (hevC6 _ cmpC hdenCmp) (.app (hevS6a _ Spec.natSuccName hdenSucc) (eval_bvar0_push1 wx6)))
            (hevZ6 _ Spec.natZeroName hdenZero))
      (hevFl6 _ falseC hdenFalse)
      (hevBl6 _ boolC hdenBool)
  -- Build `h11` from premise 7
  obtain ⟨wx7, wy7, tnat7, _, _, _, hlkX7, hlkY7, _, hneXY, hrnat7, hrl7, hrr7, hrA7, hex7⟩ :=
    extract_eq2 σ' (by decide) h0b harg0 h1b harg1 hr7 hs7
  obtain rfl := readsTerm_eq hnat hrnat7
  obtain ⟨_, _, hcS7, hsy7, hdl7⟩ := reads_app σ' hrl7
  obtain ⟨_, _, hc7, hsx7, hdcS7⟩ := reads_app σ' hcS7
  obtain ⟨_, _, hs7a, hx7, hdsx7⟩ := reads_app σ' hsx7
  obtain ⟨_, _, hs7b, hy7, hdsy7⟩ := reads_app σ' hsy7
  obtain ⟨_, _, hcX7, hy7', hdr7⟩ := reads_app σ' hrr7
  obtain ⟨_, _, hc7', hx7', hdcX7⟩ := reads_app σ' hcX7
  obtain ⟨_, hrc7, hevC7⟩ := reads_const0_eval σ' hc7
  obtain ⟨_, hrc7', hevC7'⟩ := reads_const0_eval σ' hc7'
  obtain ⟨_, hrs7a, hevS7a⟩ := reads_const0_eval σ' hs7a
  obtain ⟨_, hrs7b, hevS7b⟩ := reads_const0_eval σ' hs7b
  obtain ⟨_, hrbl7, hevBl7⟩ := reads_const0_eval σ' hrA7
  obtain rfl := readsTerm_eq hcmp hrc7; obtain rfl := readsTerm_eq hcmp hrc7'
  obtain rfl := readsTerm_eq hsucc0 hrs7a; obtain rfl := readsTerm_eq hsucc0 hrs7b; obtain rfl := readsTerm_eq hbool hrbl7
  obtain ⟨wx7a, hlkX7a, hvarX7a⟩ := bvar_depth0_inst σ' h0b harg0 hx7
  obtain ⟨wx7b, hlkX7b, hvarX7b⟩ := bvar_depth0_inst σ' h0b harg0 hx7'
  obtain ⟨wy7a, hlkY7a, hvarY7a⟩ := bvar_depth0_inst σ' h1b harg1 hy7
  obtain ⟨wy7b, hlkY7b, hvarY7b⟩ := bvar_depth0_inst σ' h1b harg1 hy7'
  have hwx7a : wx7a = wx7 := by rw [hlkX7] at hlkX7a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX7a)).2).symm
  subst wx7a
  have hwx7b : wx7b = wx7 := by rw [hlkX7] at hlkX7b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkX7b)).2).symm
  subst wx7b
  have hwy7a : wy7a = wy7 := by rw [hlkY7] at hlkY7a; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY7a)).2).symm
  subst wy7a
  have hwy7b : wy7b = wy7 := by rw [hlkY7] at hlkY7b; exact (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hlkY7b)).2).symm
  subst wy7b
  have h11 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [.cdecl natE, .cdecl natE]
      (app2 cmpC (succE (.bvar 1)) (succE (.bvar 0))) (app2 cmpC (.bvar 1) (.bvar 0)) (.const boolC []) :=
    hex7 hdenNat
      (by rw [hdl7, hdcS7, hdsx7, hdsy7, hvarX7a, hvarY7a]
          exact .app (.app (hevC7 _ cmpC hdenCmp) (.app (hevS7a _ Spec.natSuccName hdenSucc) (eval_bvar1_push2 hneXY)))
            (.app (hevS7b _ Spec.natSuccName hdenSucc) (eval_bvar0_push2 wx7 wy7)))
      (by rw [hdr7, hdcX7, hvarX7b, hvarY7b]
          exact .app (.app (hevC7' _ cmpC hdenCmp) (eval_bvar1_push2 hneXY)) (eval_bvar0_push2 wx7 wy7))
      (hevBl7 _ boolC hdenBool)
  exact ⟨hdenNat, cmpC, boolC, trueC, falseC, hdenCmp, hdenBool, hdenTrue, hdenFalse,
    mkNatCmp_family hp00 hp01 hp10 hp11 hlkNat (SpecEnvWF.toEnvClosed hwf)
      (natZero_typed hlkZero 0 []) (natSucc_typed hlkSucc 0 []) hcTy h00 h01 h10 h11⟩

theorem ax_165_mkNatBeq (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 165 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hnat, hbeq, hbool, htrue, hfalse, hC⟩ := reads_isNatBeq σ' E eqs hreadC
  obtain ⟨_, hr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, hr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, hr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, hr7, hs7⟩ := hps ⟨7, by decide⟩
  exact hgoal (hC.mpr (mkNatCmp_ax_helper hwf hΓ hre σ'
    (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl)
    (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl)
    (by rw [natLit_ax_arg_eq hax 3]; rfl) (by rw [natLit_ax_arg_eq hax 7]; rfl)
    hw hnat hbeq hbool htrue hfalse (b01 := false) (p := Nat.beq)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    hr0 hs0 hr3 hs3 hr4 hs4 hr5 hs5 hr6 hs6 hr7 hs7))

theorem ax_166_natBeqEq (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 166 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hbeqA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hbeqC, hlitA, hdbeqA⟩ := reads_app σ' hbeqA
  obtain ⟨tbeq, hrbeq, hevBeq⟩ := reads_const0_eval σ' hbeqC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain rfl := readsTerm_eq hra hrb
  obtain ⟨ttrue, hrtrue, hevTrue⟩ := reads_const0_eval σ' hrr
  obtain ⟨tbool, hrbool, hevBool⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, _, hbeq0, hbool0, htrue0, _, hP0⟩ := reads_isNatBeq σ' E eqs hpr0
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrbeq hbeq0
  obtain rfl := readsTerm_eq hrbool hbool0; obtain rfl := readsTerm_eq hrtrue htrue0
  obtain ⟨_, bq, bl, tr, fl, hdenBq, hdenBl, hdenTr, _, hfam⟩ := hP0.mp hs0
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  have heq := hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' ta))
  simp only [Nat.beq_refl, ↓reduceIte] at heq
  exact ⟨app2 bq (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' ta))), .const tr [], .const bl [],
    by rw [hdl, hdbeqA]; exact .app (.app (hevBeq ρ bq hdenBq) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    hevTrue ρ tr hdenTr, hevBool ρ bl hdenBl, heq⟩

theorem ax_167_natBeqLt (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 167 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hbeqA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hbeqC, hlitA, hdbeqA⟩ := reads_app σ' hbeqA
  obtain ⟨tbeq, hrbeq, hevBeq⟩ := reads_const0_eval σ' hbeqC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tfalse, hrfalse, hevFalse⟩ := reads_const0_eval σ' hrr
  obtain ⟨tbool, hrbool, hevBool⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, _, hbeq0, hbool0, _, hfalse0, hP0⟩ := reads_isNatBeq σ' E eqs hpr0
  obtain ⟨_, _, _, ha', hd', hb', hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain ⟨td, _, hbd⟩ := reads_bpos σ' hd'
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrbeq hbeq0
  obtain rfl := readsTerm_eq hrbool hbool0; obtain rfl := readsTerm_eq hrfalse hfalse0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'
  obtain ⟨_, bq, bl, tr, fl, hdenBq, hdenBl, _, hdenFl, hfam⟩ := hP0.mp hs0
  have hsum := hP1.mp hs1; have hpos := denPos_pos (instF σ' td)
  have hne : Nat.beq (denBnum (instF σ' ta)) (denBnum (instF σ' tb)) = false := by
    cases h : Nat.beq (denBnum (instF σ' ta)) (denBnum (instF σ' tb)) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h; omega
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  have heq := hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at heq
  exact ⟨app2 bq (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))), .const fl [], .const bl [],
    by rw [hdl, hdbeqA]; exact .app (.app (hevBeq ρ bq hdenBq) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    hevFalse ρ fl hdenFl, hevBool ρ bl hdenBl, heq⟩

theorem ax_168_natBeqGt (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 168 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hbeqA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hbeqC, hlitA, hdbeqA⟩ := reads_app σ' hbeqA
  obtain ⟨tbeq, hrbeq, hevBeq⟩ := reads_const0_eval σ' hbeqC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tfalse, hrfalse, hevFalse⟩ := reads_const0_eval σ' hrr
  obtain ⟨tbool, hrbool, hevBool⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, _, hbeq0, hbool0, _, hfalse0, hP0⟩ := reads_isNatBeq σ' E eqs hpr0
  obtain ⟨_, _, _, hb', hd', ha', hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain ⟨td, _, hbd⟩ := reads_bpos σ' hd'
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrbeq hbeq0
  obtain rfl := readsTerm_eq hrbool hbool0; obtain rfl := readsTerm_eq hrfalse hfalse0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'
  obtain ⟨_, bq, bl, tr, fl, hdenBq, hdenBl, _, hdenFl, hfam⟩ := hP0.mp hs0
  have hsum := hP1.mp hs1; have hpos := denPos_pos (instF σ' td)
  have hne : Nat.beq (denBnum (instF σ' ta)) (denBnum (instF σ' tb)) = false := by
    cases h : Nat.beq (denBnum (instF σ' ta)) (denBnum (instF σ' tb)) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h; omega
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  have heq := hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at heq
  exact ⟨app2 bq (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))), .const fl [], .const bl [],
    by rw [hdl, hdbeqA]; exact .app (.app (hevBeq ρ bq hdenBq) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    hevFalse ρ fl hdenFl, hevBool ρ bl hdenBl, heq⟩

theorem ax_169_mkNatBle (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    AxiomSoundAt T E eqs 169 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hnat, hble, hbool, htrue, hfalse, hC⟩ := reads_isNatBle σ' E eqs hreadC
  obtain ⟨_, hr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hr4, hs4⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, hr5, hs5⟩ := hps ⟨5, by decide⟩
  obtain ⟨_, hr6, hs6⟩ := hps ⟨6, by decide⟩
  obtain ⟨_, hr7, hs7⟩ := hps ⟨7, by decide⟩
  exact hgoal (hC.mpr (mkNatCmp_ax_helper hwf hΓ hre σ'
    (natLit_ax_bound_mem hax (u := 0)) (by rw [natLit_ax_arg_eq hax 0]; rfl)
    (natLit_ax_bound_mem hax (u := 1)) (by rw [natLit_ax_arg_eq hax 1]; rfl)
    (by rw [natLit_ax_arg_eq hax 3]; rfl) (by rw [natLit_ax_arg_eq hax 7]; rfl)
    hw hnat hble hbool htrue hfalse (b01 := true) (p := Nat.ble)
    rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    hr0 hs0 hr3 hs3 hr4 hs4 hr5 hs5 hr6 hs6 hr7 hs7))

theorem ax_170_natBleLe (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 170 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hbleA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hbleC, hlitA, hdbleA⟩ := reads_app σ' hbleA
  obtain ⟨tble, hrble, hevBle⟩ := reads_const0_eval σ' hbleC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨ttrue, hrtrue, hevTrue⟩ := reads_const0_eval σ' hrr
  obtain ⟨tbool, hrbool, hevBool⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, _, hble0, hbool0, htrue0, _, hP0⟩ := reads_isNatBle σ' E eqs hpr0
  obtain ⟨_, _, _, ha', _, hb', hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrble hble0
  obtain rfl := readsTerm_eq hrbool hbool0; obtain rfl := readsTerm_eq hrtrue htrue0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'
  obtain ⟨_, bp, bl, tr, fl, hdenBp, hdenBl, hdenTr, _, hfam⟩ := hP0.mp hs0
  have hsum := hP1.mp hs1
  have hle : Nat.ble (denBnum (instF σ' ta)) (denBnum (instF σ' tb)) = true :=
    Nat.ble_eq.mpr (by omega)
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  have heq := hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))
  simp only [hle, ↓reduceIte] at heq
  exact ⟨app2 bp (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))), .const tr [], .const bl [],
    by rw [hdl, hdbleA]; exact .app (.app (hevBle ρ bp hdenBp) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    hevTrue ρ tr hdenTr, hevBool ρ bl hdenBl, heq⟩

theorem ax_171_natBleGt (E : Spec.Env) (eqs : Spec.Equation → Prop) :
    AxiomSoundAt T E eqs 171 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackNatLitAxId hax ok σ hprems
  obtain ⟨_, tn, _, _, _, _, hw, _, _, hrl, hrr, hrA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hbleA, hlitB, hdl⟩ := reads_app σ' hrl
  obtain ⟨_, _, hbleC, hlitA, hdbleA⟩ := reads_app σ' hbleA
  obtain ⟨tble, hrble, hevBle⟩ := reads_const0_eval σ' hbleC
  obtain ⟨ta, hra, hda⟩ := reads_natLit σ' hlitA
  obtain ⟨tb, hrb, hdb⟩ := reads_natLit σ' hlitB
  obtain ⟨tfalse, hrfalse, hevFalse⟩ := reads_const0_eval σ' hrr
  obtain ⟨tbool, hrbool, hevBool⟩ := reads_const0_eval σ' hrA
  obtain ⟨_, hpr0, hs0⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hpr1, hs1⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw0, _, hble0, hbool0, _, hfalse0, hP0⟩ := reads_isNatBle σ' E eqs hpr0
  obtain ⟨_, _, _, hb', hd', ha', hP1⟩ := reads_bAdd σ' E eqs hpr1
  obtain ⟨td, _, hbd⟩ := reads_bpos σ' hd'
  obtain rfl := readsTerm_eq hw hw0; obtain rfl := readsTerm_eq hrble hble0
  obtain rfl := readsTerm_eq hrbool hbool0; obtain rfl := readsTerm_eq hrfalse hfalse0
  obtain rfl := readsTerm_eq hra ha'; obtain rfl := readsTerm_eq hrb hb'
  obtain ⟨_, bp, bl, tr, fl, hdenBp, hdenBl, _, hdenFl, hfam⟩ := hP0.mp hs0
  have hsum := hP1.mp hs1; have hpos := denPos_pos (instF σ' td)
  have hgt : Nat.ble (denBnum (instF σ' ta)) (denBnum (instF σ' tb)) = false := by
    cases h : Nat.ble (denBnum (instF σ' ta)) (denBnum (instF σ' tb)) with
    | false => rfl
    | true => have := Nat.ble_eq.mp h; omega
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  have heq := hfam.2 (denNum (instF σ' tn)) ΓL (denBnum (instF σ' ta)) (denBnum (instF σ' tb))
  simp only [hgt, Bool.false_eq_true, ↓reduceIte] at heq
  exact ⟨app2 bp (litE (denBnum (instF σ' ta))) (litE (denBnum (instF σ' tb))), .const fl [], .const bl [],
    by rw [hdl, hdbleA]; exact .app (.app (hevBle ρ bp hdenBp) (by rw [hda]; exact evalExpr_natLit _))
        (by rw [hdb]; exact evalExpr_natLit _),
    hevFalse ρ fl hdenFl, hevBool ρ bl hdenBl, heq⟩

/-- All 63 new axioms (`109..171`) of `natlit.mm0` are sound. -/
theorem natLit_axioms_sound (E : Spec.Env) (eqs : Spec.Equation → Prop) (hwf : SpecEnvWF E eqs) :
    ∀ k : Fin 63, AxiomSoundAt T E eqs (109 + k.val)
  | ⟨0, _⟩ => ax_109_instNatLit E eqs | ⟨1, _⟩ => ax_110_substNatLit E eqs | ⟨2, _⟩ => ax_111_alphaNatLit E eqs
  | ⟨3, _⟩ => ax_112_pSucc1 E eqs | ⟨4, _⟩ => ax_113_pSuccO E eqs | ⟨5, _⟩ => ax_114_pSuccI E eqs
  | ⟨6, _⟩ => ax_115_bSucc0 E eqs | ⟨7, _⟩ => ax_116_bSuccPos E eqs
  | ⟨8, _⟩ => ax_117_pAdd1L E eqs | ⟨9, _⟩ => ax_118_pAdd1R E eqs
  | ⟨10, _⟩ => ax_119_pAddOO E eqs | ⟨11, _⟩ => ax_120_pAddOI E eqs
  | ⟨12, _⟩ => ax_121_pAddIO E eqs | ⟨13, _⟩ => ax_122_pAddII E eqs
  | ⟨14, _⟩ => ax_123_pAddC1L E eqs | ⟨15, _⟩ => ax_124_pAddC1R E eqs
  | ⟨16, _⟩ => ax_125_pAddCOO E eqs | ⟨17, _⟩ => ax_126_pAddCOI E eqs
  | ⟨18, _⟩ => ax_127_pAddCIO E eqs | ⟨19, _⟩ => ax_128_pAddCII E eqs
  | ⟨20, _⟩ => ax_129_bAdd0L E eqs | ⟨21, _⟩ => ax_130_bAdd0R E eqs | ⟨22, _⟩ => ax_131_bAddPos E eqs
  | ⟨23, _⟩ => ax_132_pMul1 E eqs | ⟨24, _⟩ => ax_133_pMulO E eqs | ⟨25, _⟩ => ax_134_pMulI E eqs
  | ⟨26, _⟩ => ax_135_bMul0L E eqs | ⟨27, _⟩ => ax_136_bMul0R E eqs | ⟨28, _⟩ => ax_137_bMulPos E eqs
  | ⟨29, _⟩ => ax_138_pPow1 E eqs | ⟨30, _⟩ => ax_139_pPowO E eqs | ⟨31, _⟩ => ax_140_pPowI E eqs
  | ⟨32, _⟩ => ax_141_bPow0R E eqs | ⟨33, _⟩ => ax_142_bPow0L E eqs | ⟨34, _⟩ => ax_143_bPow1L E eqs
  | ⟨35, _⟩ => ax_144_bPowPos E eqs
  | ⟨36, _⟩ => ax_145_bShl0L E eqs | ⟨37, _⟩ => ax_146_bShl0R E eqs | ⟨38, _⟩ => ax_147_bShlStep E eqs
  | ⟨39, _⟩ => ax_148_natLitRefl E eqs | ⟨40, _⟩ => ax_149_natLitZero E eqs | ⟨41, _⟩ => ax_150_natLitSucc E eqs
  | ⟨42, _⟩ => ax_151_mkNatAdd E eqs hwf | ⟨43, _⟩ => ax_152_natAddEq E eqs
  | ⟨44, _⟩ => ax_153_mkNatPred E eqs hwf | ⟨45, _⟩ => ax_154_natPred0 E eqs | ⟨46, _⟩ => ax_155_natPredSucc E eqs
  | ⟨47, _⟩ => ax_156_mkNatSub E eqs hwf | ⟨48, _⟩ => ax_157_natSubGeEq E eqs | ⟨49, _⟩ => ax_158_natSubLtEq E eqs
  | ⟨50, _⟩ => ax_159_mkNatMul E eqs hwf | ⟨51, _⟩ => ax_160_natMulEq E eqs
  | ⟨52, _⟩ => ax_161_mkNatPow E eqs hwf | ⟨53, _⟩ => ax_162_natPowEq E eqs
  | ⟨54, _⟩ => ax_163_mkNatShl E eqs hwf | ⟨55, _⟩ => ax_164_natShlEq E eqs
  | ⟨56, _⟩ => ax_165_mkNatBeq E eqs hwf | ⟨57, _⟩ => ax_166_natBeqEq E eqs
  | ⟨58, _⟩ => ax_167_natBeqLt E eqs | ⟨59, _⟩ => ax_168_natBeqGt E eqs
  | ⟨60, _⟩ => ax_169_mkNatBle E eqs hwf | ⟨61, _⟩ => ax_170_natBleLe E eqs | ⟨62, _⟩ => ax_171_natBleGt E eqs
  | ⟨k + 63, hk⟩ => absurd hk (by omega)

theorem semClaimTerm_weakenBy_natInduct {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {Γ_w : Ctx (FSig T)} (hΓw : AllExpr Γ_w) (Δ : Ctx (FSig T))
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    {t : GTerm Γ_w claimSort}
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (hzero : E.lookup Spec.natZeroName = some Spec.natZeroInfo)
    (hsucc : E.lookup Spec.natSuccName = some Spec.natSuccInfo)
    (hread : ReadsTerm rm_w env_w natLitNatInductApart claimSort t) :
    semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t)) := by
  unfold natLitNatInductApart projOp natInductTermIdx at hread
  simp only [List.foldl] at hread
  obtain ⟨_, tnat, tzero, tsucc, _, hrnat, hrzero, hrsucc, rfl⟩ :=
    reads_op4 (T := T) (tid := 75)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := nameSort)
      (sr := claimSort) termSig_natLit (hr := hread)
  simp only [freezeTerm, freezeArgs, rename, OSLF.Binding.renameArgs, OSLF.Binding.liftRen]
  refine (semClaimTerm_natLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).mpr ?_
  simp only [semNatLitExtraClaim, ↓reduceDIte]
  have hdnNat : denName (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tnat)) = SemName.embed Spec.natName :=
    (denName_rename hΓw _ (freezeTerm tnat)).trans
      ((congrArg denName (instF_world_eq_freeze tnat).symm).trans (reads_encodeName_den (σ_world T) hrnat))
  have hdnZero : denName (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tzero)) = SemName.embed Spec.natZeroName :=
    (denName_rename hΓw _ (freezeTerm tzero)).trans
      ((congrArg denName (instF_world_eq_freeze tzero).symm).trans (reads_encodeName_den (σ_world T) hrzero))
  have hdnSucc : denName (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tsucc)) = SemName.embed Spec.natSuccName :=
    (denName_rename hΓw _ (freezeTerm tsucc)).trans
      ((congrArg denName (instF_world_eq_freeze tsucc).symm).trans (reads_encodeName_den (σ_world T) hrsucc))
  exact ⟨hdnNat, hdnZero, hdnSucc, hnat, hzero, hsucc⟩

end GenericNatLitSoundness

/-! ## Section 6: Unified `ProjRouteSound leanNatLitTheory (.compactNat maxNatLitInputDigits)` -/

theorem leanNatLit_exprSort_dummyAllowed : DummyAllowedVal leanNatLitTheory exprSortIdx := by
  refine ⟨{ pure := false, strict := false, provable := false, free := false }, ?_, rfl, rfl⟩
  decide

/-- **Unified `ProjRouteSound` instance for `natlit.mm0` (`.compactNat maxNatLitInputDigits`)**:
reuses `LeanProjAxiomSoundness.all_axioms_sound` for `0..108` (ZERO copied proofs) and
`natLit_axioms_sound` for `109..171`. -/
instance natLitCompact_routeSound : ProjRouteSound leanNatLitTheory (.compactNat maxNatLitInputDigits) where
  tableWF_eq := leanNatLitTheory_tableWF
  exprSort_dummyAllowed := leanNatLit_exprSort_dummyAllowed
  evalNatLit _ {_} {_} σ' {_} {_} {_} {_} {_} hread := readsTerm_natLit_encodeBnum_eval σ' hread
  evalStrLit h := by cases h
  allAxioms E eqs hwf id _ hfound := by
    by_cases hlt : id < 109
    · exact all_axioms_sound (T := leanNatLitTheory) E eqs ⟨id, hlt⟩
    · have hlt172 := leanNatLitTheory_thm_lt hfound
      have hk : id = 109 + (id - 109) := by omega
      rw [hk]
      exact natLit_axioms_sound E eqs hwf ⟨id - 109, by omega⟩
  natInductHyp _ E eqs {_} hΓw Δ {_} {_} {_} hnat hzero hsucc hread :=
    semClaimTerm_weakenBy_natInduct hΓw Δ hnat hzero hsucc hread
  wconjHyp h := by cases h

/-! ## Section 7: `Preterm.HasType` in `leanNatLitTheory` and End-to-End As-Written Trust Theorem -/

private theorem nlHasType_num {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType leanNatLitTheory.termSignature ctx (num n) [] numSortIdx := by
  induction n with
  | zero => exact .term (by decide : leanNatLitTheory.termSignature 0 = some ⟨[], numSortIdx, ∅⟩)
  | succ n ih =>
      exact .regular (.term (by decide : leanNatLitTheory.termSignature 1 =
        some ⟨[.regular numSortIdx ∅], numSortIdx, ∅⟩)) ih

private theorem nlHasType_word {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType leanNatLitTheory.termSignature ctx (word n) [] wordSortIdx := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [word]
          exact .term (by decide : leanNatLitTheory.termSignature 2 = some ⟨[], wordSortIdx, ∅⟩)
      | succ k =>
          rw [word]
          have hsub := ih ((k + 1) / 2) (by omega)
          split
          · exact .regular (.term (by decide : leanNatLitTheory.termSignature 3 =
              some ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩)) hsub
          · exact .regular (.term (by decide : leanNatLitTheory.termSignature 4 =
              some ⟨[.regular wordSortIdx ∅], wordSortIdx, ∅⟩)) hsub

private theorem nlHasType_encodeName {ctx : Kernel.Context} (n : Lean.Name) :
    Preterm.HasType leanNatLitTheory.termSignature ctx (encodeName n) [] nameSortIdx := by
  induction n with
  | anonymous => exact .term (by decide : leanNatLitTheory.termSignature 5 = some ⟨[], nameSortIdx, ∅⟩)
  | str p _ ih =>
      exact .regular (.regular (.term (by decide : leanNatLitTheory.termSignature 6 =
        some ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩)) ih)
        (nlHasType_word _)
  | num p _ ih =>
      exact .regular (.regular (.term (by decide : leanNatLitTheory.termSignature 7 =
        some ⟨[.regular nameSortIdx ∅, .regular wordSortIdx ∅], nameSortIdx, ∅⟩)) ih)
        (nlHasType_word _)

private theorem nlHasType_level {ctx : Kernel.Context} (l : VLevel) :
    Preterm.HasType leanNatLitTheory.termSignature ctx (level l) [] levelSortIdx := by
  induction l with
  | zero => exact .term (by decide : leanNatLitTheory.termSignature 8 = some ⟨[], levelSortIdx, ∅⟩)
  | param i =>
      exact .regular (.term (by decide : leanNatLitTheory.termSignature 9 =
        some ⟨[.regular numSortIdx ∅], levelSortIdx, ∅⟩)) (nlHasType_num i)
  | succ l ih =>
      exact .regular (.term (by decide : leanNatLitTheory.termSignature 10 =
        some ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩)) ih
  | max _ _ iha ihb =>
      exact .regular (.regular (.term (by decide : leanNatLitTheory.termSignature 11 =
        some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)) iha) ihb
  | imax _ _ iha ihb =>
      exact .regular (.regular (.term (by decide : leanNatLitTheory.termSignature 12 =
        some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)) iha) ihb

private theorem nlHasType_levels {ctx : Kernel.Context} (ls : List VLevel) :
    Preterm.HasType leanNatLitTheory.termSignature ctx (levels ls) [] levelsSortIdx := by
  induction ls with
  | nil => exact .term (by decide : leanNatLitTheory.termSignature 13 = some ⟨[], levelsSortIdx, ∅⟩)
  | cons l _ ih =>
      exact .regular (.regular (.term (by decide : leanNatLitTheory.termSignature 14 =
        some ⟨[.regular levelSortIdx ∅, .regular levelsSortIdx ∅], levelsSortIdx, ∅⟩))
        (nlHasType_level l)) ih

private theorem nlHasType_encodePos {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType leanNatLitTheory.termSignature ctx (encodePos n) [] posSortIdx := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold encodePos
      split
      · exact .term (by decide : leanNatLitTheory.termSignature 59 = some ⟨[], posSortIdx, ∅⟩)
      · rename_i hgt
        split
        · exact .regular (.term (by decide : leanNatLitTheory.termSignature 60 =
            some ⟨[.regular posSortIdx ∅], posSortIdx, ∅⟩)) (ih (n / 2) (by omega))
        · exact .regular (.term (by decide : leanNatLitTheory.termSignature 61 =
            some ⟨[.regular posSortIdx ∅], posSortIdx, ∅⟩)) (ih (n / 2) (by omega))

private theorem nlHasType_encodeBnum {ctx : Kernel.Context} (n : Nat) :
    Preterm.HasType leanNatLitTheory.termSignature ctx (encodeBnum n) [] bnumSortIdx := by
  unfold encodeBnum
  split
  · exact .term (by decide : leanNatLitTheory.termSignature 62 = some ⟨[], bnumSortIdx, ∅⟩)
  · exact .regular (.term (by decide : leanNatLitTheory.termSignature 63 =
      some ⟨[.regular posSortIdx ∅], bnumSortIdx, ∅⟩)) (nlHasType_encodePos n)

private theorem nlHasType_world (base : Nat) :
    Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) world [] worldSortIdx :=
  .var (binder := .regular worldSortIdx ∅) (pubCtx_zero base)

private theorem nlApartTerm_hasType {base : Nat} :
    ∀ {e : Spec.Expr} {σ : Nat → Preterm} {d next n : Nat} {t : Preterm},
      (∀ i, i < d → Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) (σ i) [] exprSortIdx) →
      e.ClosedN d →
      1 ≤ next →
      next + specBinderCount e ≤ base + 1 →
      projApartTermWith (.compactNat maxNatLitInputDigits) σ next e = some (t, n) →
      Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) t [] exprSortIdx
  | .bvar i, _, _, _, _, _, hσ, hcl, _, _, h => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; exact hσ i hcl
  | .sort l, _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.term (by decide : leanNatLitTheory.termSignature 17 =
        some ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩)) (nlHasType_level l)
  | .const c ls, _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTermWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.regular (.term (by decide : leanNatLitTheory.termSignature 18 =
        some ⟨[.regular nameSortIdx ∅, .regular levelsSortIdx ∅], exprSortIdx, ∅⟩))
        (nlHasType_encodeName c)) (nlHasType_levels ls)
  | .app f a, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hf : projApartTermWith (.compactNat maxNatLitInputDigits) σ next f with
      | none => simp [hf] at h
      | some pf =>
          cases ha : projApartTermWith (.compactNat maxNatLitInputDigits) σ next a with
          | none => simp [hf, ha] at h
          | some pa =>
              simp only [hf, ha, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              exact .regular (.regular (.term (by decide : leanNatLitTheory.termSignature 19 =
                some ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩))
                (nlApartTerm_hasType hσ hcl.1 h1 (by simp [specBinderCount] at hbd; omega) hf))
                (nlApartTerm_hasType hσ hcl.2 h1 (by simp [specBinderCount] at hbd; omega) ha)
  | .lam A b, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hA : projApartTermWith (.compactNat maxNatLitInputDigits) σ (next + 1) A with
      | none => simp [hA] at h
      | some pA =>
          cases hb : projApartTermWith (.compactNat maxNatLitInputDigits) (bind (.var next) σ) (next + 1) b with
          | none => simp [hA, hb] at h
          | some pb =>
              simp only [hA, hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hnextLe : next ≤ base := by simp [specBinderCount] at hbd; omega
              have hxB := pubCtx_bound h1 hnextLe
              have hσ' : ∀ i, i < d + 1 →
                  Preterm.HasType leanNatLitTheory.termSignature (pubCtx base)
                    (bind (.var next) σ i) [] exprSortIdx := fun i hi => by
                cases i with
                | zero => exact .var (binder := .bound exprSortIdx) hxB
                | succ j => exact hσ j (by omega)
              exact .regular (.regular (.bound (.term (by decide : leanNatLitTheory.termSignature 20 =
                some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}],
                  exprSortIdx, ∅⟩)) hxB)
                (nlApartTerm_hasType hσ hcl.1 (by omega) (by simp [specBinderCount] at hbd; omega) hA))
                (nlApartTerm_hasType hσ' hcl.2 (by omega) (by simp [specBinderCount] at hbd; omega) hb)
  | .forallE A b, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hA : projApartTermWith (.compactNat maxNatLitInputDigits) σ (next + 1) A with
      | none => simp [hA] at h
      | some pA =>
          cases hb : projApartTermWith (.compactNat maxNatLitInputDigits) (bind (.var next) σ) (next + 1) b with
          | none => simp [hA, hb] at h
          | some pb =>
              simp only [hA, hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have hnextLe : next ≤ base := by simp [specBinderCount] at hbd; omega
              have hxB := pubCtx_bound h1 hnextLe
              have hσ' : ∀ i, i < d + 1 →
                  Preterm.HasType leanNatLitTheory.termSignature (pubCtx base)
                    (bind (.var next) σ i) [] exprSortIdx := fun i hi => by
                cases i with
                | zero => exact .var (binder := .bound exprSortIdx) hxB
                | succ j => exact hσ j (by omega)
              exact .regular (.regular (.bound (.term (by decide : leanNatLitTheory.termSignature 21 =
                some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}],
                  exprSortIdx, ∅⟩)) hxB)
                (nlApartTerm_hasType hσ hcl.1 (by omega) (by simp [specBinderCount] at hbd; omega) hA))
                (nlApartTerm_hasType hσ' hcl.2 (by omega) (by simp [specBinderCount] at hbd; omega) hb)
  | .proj tn i s, σ, d, next, _, _, hσ, hcl, h1, hbd, h => by
      simp only [projApartTermWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hs : projApartTermWith (.compactNat maxNatLitInputDigits) σ next s with
      | none => simp [hs] at h
      | some ps =>
          rcases ps with ⟨ts, n1⟩
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact .regular (.regular (.regular (.term (by decide : leanNatLitTheory.termSignature 45 =
            some ⟨[.regular nameSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅],
              exprSortIdx, ∅⟩)) (nlHasType_encodeName tn)) (nlHasType_num i))
            (nlApartTerm_hasType (e := s) hσ hcl h1 (by simpa [specBinderCount] using hbd) hs)
  | .letE _ _ _, _, _, _, _, _, _, _, _, _, h => by simp [projApartTermWith] at h
  | .lit (.natVal n), _, _, _, _, _, _, _, _, _, h => by
      simp only [projApartTermWith, LitMode.allowsCompactNat, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .regular (.term (by decide : leanNatLitTheory.termSignature 64 =
        some ⟨[.regular bnumSortIdx ∅], exprSortIdx, ∅⟩)) (nlHasType_encodeBnum n)
  | .lit (.strVal _), _, _, _, _, _, _, _, _, _, h => by simp [projApartTermWith, LitMode.allowsCompactStr] at h

private theorem nlExprApart_hasType {base : Nat} {e : Spec.Expr} {t : Preterm}
    (hcl : e.ClosedN 0) (hbd : specBinderCount e ≤ base)
    (h : projExprApartWith (.compactNat maxNatLitInputDigits) e = some t) :
    Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) t [] exprSortIdx := by
  unfold projExprApartWith at h
  obtain ⟨⟨t', n'⟩, hpa, rfl⟩ := Option.map_eq_some_iff.mp h
  exact nlApartTerm_hasType (d := 0) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
    hcl le_rfl (by omega) hpa

private theorem nlScopeApartAux_hasType {base H next : Nat} :
    ∀ {Γ : List Spec.Expr} {tG : Preterm} {n : Nat},
      SpecCtxClosed Γ →
      1 ≤ next →
      H + Γ.length < next →
      next + projScopeBinderCount Γ ≤ base + 1 →
      projScopeApartAuxWith (.compactNat maxNatLitInputDigits) H next Γ = some (tG, n) →
      Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) tG [] scopeSortIdx
  | [], _, _, _, _, _, _, h => by
      simp only [projScopeApartAuxWith, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .term (by decide : leanNatLitTheory.termSignature 15 = some ⟨[], scopeSortIdx, ∅⟩)
  | A :: Γ, _, _, hΓ, h1, hlt, hbd, h => by
      simp only [projScopeApartAuxWith, Bind.bind, Option.bind, Pure.pure] at h
      cases hG : projScopeApartAuxWith (.compactNat maxNatLitInputDigits) H next Γ with
      | none => simp [hG] at h
      | some pG =>
          cases hA : projApartTermWith (.compactNat maxNatLitInputDigits) (projScopeVarSubst H Γ.length) next A with
          | none => simp [hG, hA] at h
          | some pA =>
              simp only [hG, hA, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              have htG := nlScopeApartAux_hasType (base := base) hΓ.2 h1 (by simp at hlt; omega)
                (by simp only [projScopeBinderCount] at hbd; omega) hG
              have hvarLe : H + Γ.length + 1 ≤ base := by
                simp only [List.length_cons] at hlt
                simp only [projScopeBinderCount] at hbd
                omega
              have htVar : Preterm.HasType leanNatLitTheory.termSignature (pubCtx base)
                  (.var (H + Γ.length + 1)) [] exprSortIdx :=
                .var (binder := .bound exprSortIdx) (pubCtx_bound (by omega) hvarLe)
              have hσ : ∀ i, i < Γ.length →
                  Preterm.HasType leanNatLitTheory.termSignature (pubCtx base)
                    (projScopeVarSubst H Γ.length i) [] exprSortIdx := fun i hi =>
                .var (binder := .bound exprSortIdx) (pubCtx_bound (by omega) (by omega))
              have htA := nlApartTerm_hasType hσ hΓ.1 h1
                (by simp only [projScopeBinderCount] at hbd; omega) hA
              exact .regular (.regular (.regular (.term (by decide : leanNatLitTheory.termSignature 16 =
                some ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                  scopeSortIdx, ∅⟩)) htG) htVar) htA

private theorem nlJudgmentApart_hasType {base U : Nat} {l r A : Spec.Expr} {pt : Preterm}
    (hl : l.ClosedN 0) (hr : r.ClosedN 0) (hA : A.ClosedN 0)
    (hbl : specBinderCount l ≤ base) (hbr : specBinderCount r ≤ base)
    (hbA : specBinderCount A ≤ base)
    (h : projJudgmentApartWith (.compactNat maxNatLitInputDigits) U l r A = some pt) :
    Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) pt [] claimSortIdx := by
  simp only [projJudgmentApartWith, Bind.bind, Option.bind, Pure.pure] at h
  cases htl : projExprApartWith (.compactNat maxNatLitInputDigits) l with
  | none => simp [htl] at h
  | some tl =>
      cases htr : projExprApartWith (.compactNat maxNatLitInputDigits) r with
      | none => simp [htl, htr] at h
      | some tr =>
          cases htA : projExprApartWith (.compactNat maxNatLitInputDigits) A with
          | none => simp [htl, htr, htA] at h
          | some tA =>
              simp only [htl, htr, htA, Option.some.injEq] at h; subst h
              exact .regular (.regular (.regular (.regular (.regular (.regular
                (.term (by decide : leanNatLitTheory.termSignature 43 =
                  some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
                    .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                    claimSortIdx, ∅⟩))
                (nlHasType_world base))
                (nlHasType_num U))
                (.term (by decide : leanNatLitTheory.termSignature 15 = some ⟨[], scopeSortIdx, ∅⟩)))
                (nlExprApart_hasType hl hbl htl))
                (nlExprApart_hasType hr hbr htr))
                (nlExprApart_hasType hA hbA htA)

private theorem nlJudgmentApartInScope_hasType {base U H : Nat}
    {Γ : List Spec.Expr} {l r A : Spec.Expr} {pt : Preterm}
    (hΓ : SpecCtxClosed Γ)
    (hl : l.ClosedN Γ.length) (hr : r.ClosedN Γ.length) (hA : A.ClosedN Γ.length)
    (hbd : projScopeJudgmentBound H Γ l r A ≤ base)
    (h : projJudgmentApartInScopeWith (.compactNat maxNatLitInputDigits) U H Γ l r A = some pt) :
    Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) pt [] claimSortIdx := by
  simp only [projJudgmentApartInScopeWith, projScopeApartWith, projExprApartInScopeWith,
    Bind.bind, Option.bind, Pure.pure] at h
  cases hG : projScopeApartAuxWith (.compactNat maxNatLitInputDigits) H (H + Γ.length + 1) Γ with
  | none => simp [hG] at h
  | some pG =>
      cases hl' : projApartTermWith (.compactNat maxNatLitInputDigits) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) l with
      | none => simp [hG, hl'] at h
      | some pl =>
          cases hr' : projApartTermWith (.compactNat maxNatLitInputDigits) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) r with
          | none => simp [hG, hl', hr'] at h
          | some pr =>
              cases hA' : projApartTermWith (.compactNat maxNatLitInputDigits) (projScopeVarSubst H Γ.length) (H + Γ.length + 1) A with
              | none => simp [hG, hl', hr', hA'] at h
              | some pA =>
                  simp only [hG, hl', hr', hA', Option.map_some, Option.some.injEq] at h; subst h
                  unfold projScopeJudgmentBound at hbd
                  have hσ : ∀ i, i < Γ.length →
                      Preterm.HasType leanNatLitTheory.termSignature (pubCtx base)
                        (projScopeVarSubst H Γ.length i) [] exprSortIdx := fun i hi =>
                    .var (binder := .bound exprSortIdx) (pubCtx_bound (by omega) (by omega))
                  exact .regular (.regular (.regular (.regular (.regular (.regular
                    (.term (by decide : leanNatLitTheory.termSignature 43 =
                      some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅, .regular scopeSortIdx ∅,
                        .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
                        claimSortIdx, ∅⟩))
                    (nlHasType_world base))
                    (nlHasType_num U))
                    (nlScopeApartAux_hasType hΓ (by omega) (by omega) (by omega) hG))
                    (nlApartTerm_hasType hσ hl (by omega) (by omega) hl'))
                    (nlApartTerm_hasType hσ hr (by omega) (by omega) hr'))
                    (nlApartTerm_hasType hσ hA (by omega) (by omega) hA')

private theorem foldl_max_ge_nl {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ xs.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: xs, init => by
      have ih := foldl_max_ge_nl f xs (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | htl
      · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
      · exact ih.2 y htl

private theorem collectCitedProjRevWith_subset {mode : LitMode} (needed : List Lean.Name) :
    ∀ (xs : List ProjAdmittedEntry) {e : ProjAdmittedEntry},
      e ∈ collectCitedProjRevWith mode needed xs → e ∈ xs
  | [], _, h => by simp [collectCitedProjRevWith] at h
  | a :: rest, e, h => by
      simp only [collectCitedProjRevWith] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (collectCitedProjRevWith_subset _ rest htl)
      · exact List.mem_cons_of_mem _ (collectCitedProjRevWith_subset _ rest h)

private theorem checkProjDeclWorldFactsWith_compact_of_subset {hist cited : List ProjAdmittedEntry}
    (hsub : ∀ e ∈ cited, e ∈ hist) :
    checkProjDeclWorldFactsWith (.compactNat maxNatLitInputDigits) hist
      (cited.flatMap (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits))) = true :=
  checkProjDeclWorldFactsWith_of_subset hsub

private theorem nlEntry_facts_hasType {base : Nat} {e : ProjAdmittedEntry}
    (hsc : projEntryScoped e = true)
    (hst : ∀ r ∈ e.structInfos, r.DeclaredIn e.constInfos)
    (hbd : e.binderBound ≤ base) :
    ∀ f ∈ e.factsWith (.compactNat maxNatLitInputDigits),
      Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) f [] claimSortIdx := by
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
    (foldl_max_ge_nl (fun df : Spec.Equation =>
      max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))
      e.equations b1).1
  have hb2_le_bd : b2 ≤ e.binderBound :=
    (foldl_max_ge_nl (fun r : StructInfoRecord => specBinderCount r.ctorTy) e.structInfos b2).1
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
    have hge2 := (foldl_max_ge_nl (fun df : Spec.Equation =>
      max (specBinderCount df.lhs) (max (specBinderCount df.rhs) (specBinderCount df.type)))
      e.equations b1).2 df hdf
    have hall := Nat.le_trans hge2 hb2_le_bd
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) hall,
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hall),
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hall)⟩
  have hb3 : ∀ r ∈ e.structInfos, specBinderCount r.ctorTy ≤ e.binderBound := fun r hr =>
    (foldl_max_ge_nl (fun r : StructInfoRecord => specBinderCount r.ctorTy) e.structInfos b2).2 r hr
  simp only [projEntryScoped, Bool.and_eq_true, List.all_eq_true] at hsc
  intro f hf
  unfold ProjAdmittedEntry.factsWith at hf
  simp only [List.mem_append] at hf
  rcases hf with (((hHas | hDelta) | hExtra) | hStruct) | hNatFact
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hHas
    split at hres
    · simp only [projHasApartWith, Bind.bind, Option.bind, Pure.pure] at hres
      cases htA : projExprApartWith (.compactNat maxNatLitInputDigits) ci.type with
      | none => simp [htA] at hres
      | some tA =>
          simp only [htA, Option.some.injEq] at hres; subst hres
          have hciSc := hsc.1 ci hci
          simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff] at hciSc
          exact .regular (.regular (.regular (.regular
            (.term (by decide : leanNatLitTheory.termSignature 40 =
              some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular numSortIdx ∅,
                .regular exprSortIdx ∅], claimSortIdx, ∅⟩))
            (nlHasType_world base))
            (nlHasType_encodeName ci.name))
            (nlHasType_num ci.uvars))
            (nlExprApart_hasType hciSc.1.1 (Nat.le_trans (hb1 ci hci).1 hbd) htA)
    · cases hres
  · obtain ⟨ci, hci, hres⟩ := List.mem_filterMap.mp hDelta
    split at hres
    · cases hv : ci.deltaValue? with
      | none => simp [hv] at hres
      | some v =>
          simp only [hv, projEquationApartWith, Bind.bind, Option.bind, Pure.pure] at hres
          cases htl : projExprApartWith (.compactNat maxNatLitInputDigits) (.const ci.name (VLevel.params ci.uvars)) with
          | none => simp [htl] at hres
          | some tl =>
              cases htr : projExprApartWith (.compactNat maxNatLitInputDigits) v with
              | none => simp [htl, htr] at hres
              | some tr =>
                  cases htT : projExprApartWith (.compactNat maxNatLitInputDigits) ci.type with
                  | none => simp [htl, htr, htT] at hres
                  | some tT =>
                      simp only [htl, htr, htT, Option.some.injEq] at hres; subst hres
                      have hciSc := hsc.1 ci hci
                      simp only [hv, specScopedAt, Bool.and_eq_true, specClosedN_iff] at hciSc
                      exact .regular (.regular (.regular (.regular (.regular
                        (.term (by decide : leanNatLitTheory.termSignature 41 =
                          some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅,
                            .regular exprSortIdx ∅, .regular exprSortIdx ∅,
                            .regular exprSortIdx ∅], claimSortIdx, ∅⟩))
                        (nlHasType_world base))
                        (nlHasType_num ci.uvars))
                        (nlExprApart_hasType
                          (show (Spec.Expr.const ci.name (VLevel.params ci.uvars)).ClosedN 0 from trivial)
                          (Nat.zero_le _) htl))
                        (nlExprApart_hasType hciSc.2.1 (Nat.le_trans ((hb1 ci hci).2 v hv) hbd) htr))
                        (nlExprApart_hasType hciSc.1.1 (Nat.le_trans (hb1 ci hci).1 hbd) htT)
    · cases hres
  · obtain ⟨df, hdf, hres⟩ := List.mem_filterMap.mp hExtra
    split at hres
    · simp only [projEquationApartWith, Bind.bind, Option.bind, Pure.pure] at hres
      cases htl : projExprApartWith (.compactNat maxNatLitInputDigits) df.lhs with
      | none => simp [htl] at hres
      | some tl =>
          cases htr : projExprApartWith (.compactNat maxNatLitInputDigits) df.rhs with
          | none => simp [htl, htr] at hres
          | some tr =>
              cases htT : projExprApartWith (.compactNat maxNatLitInputDigits) df.type with
              | none => simp [htl, htr, htT] at hres
              | some tT =>
                  simp only [htl, htr, htT, Option.some.injEq] at hres; subst hres
                  have hdfSc := hsc.2 df hdf
                  simp only [specScopedAt, Bool.and_eq_true, specClosedN_iff] at hdfSc
                  have hbdEq := hb2 df hdf
                  exact .regular (.regular (.regular (.regular (.regular
                    (.term (by decide : leanNatLitTheory.termSignature 41 =
                      some ⟨[.regular worldSortIdx ∅, .regular numSortIdx ∅,
                        .regular exprSortIdx ∅, .regular exprSortIdx ∅,
                        .regular exprSortIdx ∅], claimSortIdx, ∅⟩))
                    (nlHasType_world base))
                    (nlHasType_num df.uvars))
                    (nlExprApart_hasType hdfSc.1.1.1 (Nat.le_trans hbdEq.1 hbd) htl))
                    (nlExprApart_hasType hdfSc.1.2.1 (Nat.le_trans hbdEq.2.1 hbd) htr))
                    (nlExprApart_hasType hdfSc.2.1 (Nat.le_trans hbdEq.2.2 hbd) htT)
    · cases hres
  · obtain ⟨r, hr, hrf⟩ := List.mem_flatMap.mp hStruct
    unfold StructInfoRecord.factsWith at hrf
    simp only [List.mem_append] at hrf
    rcases hrf with hSI | hSEI
    · cases hsf : r.structInfoFactWith? (.compactNat maxNatLitInputDigits) with
      | none => simp [hsf] at hSI
      | some f' =>
          simp only [hsf, List.mem_singleton] at hSI; subst hSI
          simp only [StructInfoRecord.structInfoFactWith?, projStructInfoApartWith,
            Bind.bind, Option.bind, Pure.pure] at hsf
          cases htC : projExprApartWith (.compactNat maxNatLitInputDigits) r.ctorTy with
          | none => simp [htC] at hsf
          | some tC =>
              simp only [htC, Option.some.injEq] at hsf; subst hsf
              obtain ⟨_, ⟨_, _, _, _, _, hCtorMem⟩⟩ := hst r hr
              have hCtorSc := hsc.1 _ hCtorMem
              simp only [specScopedAt, Spec.ConstInfo.type, Bool.and_eq_true, specClosedN_iff] at hCtorSc
              exact .regular (.regular (.regular (.regular (.regular (.regular (.regular (.regular
                (.regular
                (.term (by decide : leanNatLitTheory.termSignature 52 =
                  some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
                    .regular numSortIdx ∅, .regular numSortIdx ∅, .regular numSortIdx ∅,
                    .regular numSortIdx ∅, .regular exprSortIdx ∅, .regular levelSortIdx ∅],
                    claimSortIdx, ∅⟩))
                (nlHasType_world base))
                (nlHasType_encodeName r.tn))
                (nlHasType_encodeName r.ctor))
                (nlHasType_num r.nL))
                (nlHasType_num r.nP))
                (nlHasType_num r.nI))
                (nlHasType_num r.nF))
                (nlExprApart_hasType hCtorSc.1.1 (Nat.le_trans (hb3 r hr) hbd) htC))
                (nlHasType_level r.lT)
    · cases hsef : r.structEtaInfoFact? with
      | none => simp [hsef] at hSEI
      | some f' =>
          simp only [hsef, List.mem_singleton] at hSEI; subst hSEI
          unfold StructInfoRecord.structEtaInfoFact? at hsef
          split at hsef
          · cases hsef
            exact .regular (.regular (.regular (.regular (.regular (.regular
              (.term (by decide : leanNatLitTheory.termSignature 53 =
                some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
                  .regular numSortIdx ∅, .regular numSortIdx ∅, .regular numSortIdx ∅],
                  claimSortIdx, ∅⟩))
              (nlHasType_world base))
              (nlHasType_encodeName r.tn))
              (nlHasType_encodeName r.ctor))
              (nlHasType_num r.nL))
              (nlHasType_num r.nP))
              (nlHasType_num r.nF)
          · cases hsef
  · split at hNatFact
    · simp only [List.mem_singleton] at hNatFact; subst hNatFact
      exact .regular (.regular (.regular (.regular
        (.term (by decide : leanNatLitTheory.termSignature 75 =
          some ⟨[.regular worldSortIdx ∅, .regular nameSortIdx ∅, .regular nameSortIdx ∅,
            .regular nameSortIdx ∅], claimSortIdx, ∅⟩))
        (nlHasType_world base))
        (nlHasType_encodeName Spec.natName))
        (nlHasType_encodeName Spec.natZeroName))
        (nlHasType_encodeName Spec.natSuccName)
    · cases hNatFact

private theorem nlApartTerm_isSome_of_targetOk :
    ∀ {e : Spec.Expr} (σ : Nat → Preterm) (next : Nat),
      specNoLetNoStr e = true →
      (projApartTermWith (.compactNat maxNatLitInputDigits) σ next e).isSome = true
  | .bvar _, _, _, _ => rfl
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f a, σ, next, h => by
      simp only [specNoLetNoStr, Bool.and_eq_true] at h
      obtain ⟨pf, hf⟩ := Option.isSome_iff_exists.mp (nlApartTerm_isSome_of_targetOk σ next h.1)
      obtain ⟨pa, ha⟩ := Option.isSome_iff_exists.mp (nlApartTerm_isSome_of_targetOk σ next h.2)
      simp [projApartTermWith, hf, ha]
  | .lam A b, σ, next, h => by
      simp only [specNoLetNoStr, Bool.and_eq_true] at h
      obtain ⟨pA, hA⟩ := Option.isSome_iff_exists.mp (nlApartTerm_isSome_of_targetOk σ (next + 1) h.1)
      obtain ⟨pb, hb⟩ := Option.isSome_iff_exists.mp (nlApartTerm_isSome_of_targetOk (bind (.var next) σ) (next + 1) h.2)
      simp [projApartTermWith, hA, hb]
  | .forallE A b, σ, next, h => by
      simp only [specNoLetNoStr, Bool.and_eq_true] at h
      obtain ⟨pA, hA⟩ := Option.isSome_iff_exists.mp (nlApartTerm_isSome_of_targetOk σ (next + 1) h.1)
      obtain ⟨pb, hb⟩ := Option.isSome_iff_exists.mp (nlApartTerm_isSome_of_targetOk (bind (.var next) σ) (next + 1) h.2)
      simp [projApartTermWith, hA, hb]
  | .proj _ _ s, σ, next, h => by
      simp only [specNoLetNoStr] at h
      obtain ⟨ps, hs⟩ := Option.isSome_iff_exists.mp (nlApartTerm_isSome_of_targetOk σ next h)
      simp [projApartTermWith, hs]
  | .letE _ _ _, _, _, h => by simp [specNoLetNoStr] at h
  | .lit (.natVal _), _, _, _ => rfl
  | .lit (.strVal _), _, _, h => by simp [specNoLetNoStr] at h

private theorem mem_mapM_zipIdx_nl {α β ε : Type} {f : α × Nat → Except ε β} :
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
              · obtain ⟨idx, y', hy', hfy'⟩ := mem_mapM_zipIdx_nl hrest x htl
                exact ⟨idx, y', List.mem_cons_of_mem _ hy', hfy'⟩

/-- Compact-mode declaration validity: every main judgment AND every `let` obligation holds in
`Spec.TypedHasType true .strictNeverZero`, AND whenever a declaration has no `letE` bindings,
its checked expressions ARE verbatim `rawType.asWritten` and `rawValue.asWritten` (with
arbitrary `Nat` literals kept verbatim, zero inversion lemma needed). -/
def CompactNatLitDeclValid (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (d : ArenaProjDeclM (.compactNat maxNatLitInputDigits)) : Prop :=
  (∀ ob ∈ d.letObligations,
    Spec.TypedHasType true .strictNeverZero E eqs ob.uvars .safe
      (ob.ctx.map Spec.LocalDecl.cdecl) ob.val ob.type) ∧
  match d with
  | .thm t =>
      Spec.TypedHasType true .strictNeverZero E eqs t.levelParams.length .safe [] t.type (.sort .zero) ∧
      Spec.TypedHasType true .strictNeverZero E eqs t.levelParams.length .safe [] t.value t.type ∧
      (specNoLetNoStr t.rawType.asWritten = true → t.type = t.rawType.asWritten) ∧
      (specNoLetNoStr t.rawValue.asWritten = true → t.value = t.rawValue.asWritten)
  | .defn dfn =>
      Spec.TypedHasType true .strictNeverZero E eqs dfn.levelParams.length .safe [] dfn.value dfn.type ∧
      (specNoLetNoStr dfn.rawType.asWritten = true → dfn.type = dfn.rawType.asWritten) ∧
      (specNoLetNoStr dfn.rawValue.asWritten = true → dfn.value = dfn.rawValue.asWritten)
  | .axm a =>
      (∃ ℓ : VLevel, Spec.TypedHasType true .strictNeverZero E eqs a.levelParams.length .safe [] a.type (.sort ℓ)) ∧
      (specNoLetNoStr a.rawType.asWritten = true → a.type = a.rawType.asWritten)
  | .induct _ => True
  | .quot _ => True

private theorem compact_asWritten_eq {U : Nat} {target : Spec.Expr}
    (raw : SpecRawExprM (.compactNat maxNatLitInputDigits) U target)
    (hnoLet : specNoLetNoStr raw.asWritten = true) :
    target = raw.asWritten := by
  have h1 : raw.asWritten = raw.expr := raw.expand_eq
  exact raw.zeta_eq.symm.trans (by rw [← h1]; exact specZeta_of_noLetNoStr hnoLet)

/-- Public MM0 `TheoremDecl`s emitted for a single `PublicProjDeclStatementM mode` given
producer-chosen universe levels for axioms. -/
def projDeclTheoremDeclsWithLevelsM {mode : LitMode} (s : PublicProjDeclStatementM mode)
    (axLevels : Lean.Name → VLevel) : List TheoremDecl :=
  match s.claim with
  | .inductBlock _ _ | .quotBlock _ => []
  | .value concl =>
      (s.letClaims.map fun lc => ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩) ++
      (match s.formation? with
       | some fc => [⟨pubCtx fc.bound, fc.facts, fc.conclusion⟩]
       | none => []) ++
      [⟨pubCtx s.bound, s.facts, concl⟩]
  | .axiomSort a =>
      (s.letClaims.map fun lc => ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩) ++
      (match projAxiomFormationWith? a (axLevels a.name) with
       | some concl => [⟨pubCtx s.bound, s.facts, concl⟩]
       | none => [])

/-- Ordered list of all public MM0 `TheoremDecl`s for a list of `PublicProjDeclStatementM mode`. -/
def publicProjDeclTheoremDeclsWithLevelsM {mode : LitMode}
    (stmts : List (PublicProjDeclStatementM mode))
    (axLevels : Lean.Name → VLevel) : List TheoremDecl :=
  stmts.flatMap (projDeclTheoremDeclsWithLevelsM · axLevels)

/-- **Unified End-to-End Trust Theorem for `natlit.mm0` (`.compactNat maxNatLitInputDigits`)**:
takes ONLY the statement builder result `built` and the formalized MMB replay `checked`
(ZERO external `SpecEnvWF`, `EnvClosed`, `Nodup`, or `structSound` premises!), and certifies:
1. Byte-verified `natlit.mm0` specification (`leanNatLitTheory_verified`),
2. Well-formed, duplicate-free prior history `prior` (`SpecEnvWF` & `EnvClosed`),
3. Direct `Spec.TypedHasType true .strictNeverZero` on `d.type`/`d.value` AND verbatim
   `rawType.asWritten`/`rawValue.asWritten` for every `let`-free declaration with arbitrary
   `Nat` literals, PLUS scoped `Spec.TypedHasType` for every `let` obligation. -/
theorem shipped_mmb_replay_natLit_asWritten_end_to_end
    {vOf : BlockMap}
    {earlier later : List (ArenaProjDeclM (.compactNat maxNatLitInputDigits))}
    {d : ArenaProjDeclM (.compactNat maxNatLitInputDigits)}
    {ss : List (PublicProjDeclStatementM (.compactNat maxNatLitInputDigits))}
    {file : ByteArray}
    {result : Tables × List Decode.DecodedStatement}
    (axLevels : Lean.Name → VLevel)
    (built : buildProjDeclStatementsWith (.compactNat maxNatLitInputDigits) vOf (earlier ++ d :: later) = .ok ss)
    (checked : ProofEncoding.readExport? leanNatLitTheory natLitRuleNames.size file
      (publicProjDeclTheoremDeclsWithLevelsM ss axLevels) = some result) :
    specVerifyBytes? leanNatLitBytes leanNatLitDecls = some leanNatLitTheory ∧
    ∃ prior : List ProjAdmittedEntry,
      prior = earlier.filterMap (ProjAdmittedEntry.ofDeclWithBlocks vOf) ∧
      ((prior.flatMap ProjAdmittedEntry.constInfos).map Spec.ConstInfo.name).Nodup ∧
      SpecEnvWF (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      Spec.EnvClosed (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) ∧
      CompactNatLitDeclValid (specEnvOfProjHistory prior) (specEqsOfProjHistory prior) d := by
  obtain ⟨prior, s, hPrior, hInv, hmk, hsMem, _⟩ := buildProjDeclStatementsWith_split built
  have hwf := hInv.toSpecEnvWF
  have hCitedFactsOk : ∀ (cited : List ProjAdmittedEntry) (base : Nat),
      (∀ e ∈ cited, e ∈ prior) →
      (∀ e ∈ cited, e.binderBound ≤ base) →
      checkProjDeclWorldFactsWith (.compactNat maxNatLitInputDigits) prior
        (cited.flatMap (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits))) = true ∧
      ∀ f ∈ cited.flatMap (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits)),
        Preterm.HasType leanNatLitTheory.termSignature (pubCtx base) f [] claimSortIdx := by
    intro cited base hsub hbd
    refine ⟨checkProjDeclWorldFactsWith_compact_of_subset hsub, fun f hf => ?_⟩
    obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
    exact nlEntry_facts_hasType (hInv.entriesScoped e (hsub e he))
      (hInv.structSound e (hsub e he)) (hbd e he) f hfe
  have hLetClaimsTyped : ∀ (U : Nat) (lbl : String) (lcs : List (ProjLetClaimM (.compactNat maxNatLitInputDigits))),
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
    obtain ⟨idx, lc, hlcMem, hmkLc⟩ := mem_mapM_zipIdx_nl hlcs ob hob
    simp only [mkProjLetClaimWith, Bind.bind, Except.bind, Pure.pure, Except.pure,
      MonadExcept.throw, MonadExceptOf.throw, throwThe] at hmkLc
    cases hconcl : projLetClaimConclusionWith U (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob with
    | none => simp [hconcl] at hmkLc
    | some pt =>
        simp only [hconcl] at hmkLc
        cases hpk : packWorldFacts (.compactNat maxNatLitInputDigits)
            ((citedProjLetAdmittedWith prior ob).flatMap
              (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits))) with
        | error _ => simp [hpk] at hmkLc
        | ok pfacts =>
            simp only [hpk, Except.ok.injEq] at hmkLc; subst hmkLc
            have hpEq := packWorldFacts_eq_of_noWConj (by rfl) hpk
            subst hpEq
            have hsub : ∀ e ∈ citedProjLetAdmittedWith prior ob, e ∈ prior := fun e he =>
              List.mem_reverse.mp (collectCitedProjRevWith_subset _ prior.reverse (List.mem_reverse.mp he))
            have hfb_le : ∀ e ∈ citedProjLetAdmittedWith prior ob,
                e.binderBound ≤ projLetFactsBound (citedProjLetAdmittedWith prior ob) :=
              (foldl_max_ge_nl ProjAdmittedEntry.binderBound (citedProjLetAdmittedWith prior ob) 0).2
            have hbound_ge : projLetFactsBound (citedProjLetAdmittedWith prior ob) ≤
                projLetClaimBound (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob := by
              unfold projLetClaimBound projScopeJudgmentBound; omega
            obtain ⟨hlic, hht⟩ := hCitedFactsOk (citedProjLetAdmittedWith prior ob)
              (projLetClaimBound (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob)
              hsub (fun e he => Nat.le_trans (hfb_le e he) hbound_ge)
            have hct := nlJudgmentApartInScope_hasType ob.ctxClosed ob.valClosed ob.valClosed
              ob.typeClosed le_rfl hconcl
            have hH : projLetFactsBound (citedProjLetAdmittedWith prior ob) + ob.ctx.length ≤
                projLetClaimBound (projLetFactsBound (citedProjLetAdmittedWith prior ob)) ob := by
              unfold projLetClaimBound projScopeJudgmentBound; omega
            exact shipped_mmb_replay_route_let_core (T := leanNatLitTheory) (mode := .compactNat maxNatLitInputDigits)
              hInv.nodup hInv.structSound hwf checked (hmemAll _ hlcMem) hlic hht hct hH
              ob.ctxClosed ob.valClosed ob.valClosed ob.typeClosed hconcl
  have hCollectUvars : ∀ (U : Nat) (Δ : SpecZetaCtx) (hΔc : SpecZetaCtxClosed Δ)
      (hΔl : SpecZetaCtxLevelWF U Δ) (hΔn : SpecZetaCtxTargetOk (.compactNat maxNatLitInputDigits) Δ)
      (e : Spec.Expr) (hcl : e.ClosedN Δ.length) (hlw : e.LevelWF U)
      (hnl : (LitMode.compactNat maxNatLitInputDigits).allowsLit e = true)
      (ob : ProjLetObligationM (.compactNat maxNatLitInputDigits)),
      ob ∈ collectSpecLetObligationsM (.compactNat maxNatLitInputDigits) U Δ hΔc hΔl hΔn e hcl hlw hnl →
      ob.uvars = U := by
    intro U Δ hΔc hΔl hΔn e
    induction e generalizing Δ with
    | bvar _ => intro _ _ _ _ h; simp [collectSpecLetObligationsM] at h
    | sort _ => intro _ _ _ _ h; simp [collectSpecLetObligationsM] at h
    | const _ _ => intro _ _ _ _ h; simp [collectSpecLetObligationsM] at h
    | lit l =>
        intro _ _ hnl _ h
        cases l with
        | natVal _ => simp [collectSpecLetObligationsM] at h
        | strVal _ => cases hnl
    | app f a ihf iha =>
        intro hcl hlw hnl ob h
        simp only [collectSpecLetObligationsM, List.mem_append] at h
        rcases h with hL | hR
        · exact ihf Δ hΔc hΔl hΔn hcl.1 hlw.1 ((Bool.and_eq_true _ _).mp hnl).1 ob hL
        · exact iha Δ hΔc hΔl hΔn hcl.2 hlw.2 ((Bool.and_eq_true _ _).mp hnl).2 ob hR
    | lam A b ihA ihb =>
        intro hcl hlw hnl ob h
        simp only [collectSpecLetObligationsM, List.mem_append] at h
        rcases h with hL | hR
        · exact ihA Δ hΔc hΔl hΔn hcl.1 hlw.1 ((Bool.and_eq_true _ _).mp hnl).1 ob hL
        · exact ihb (.vlam (specZetaEnv Δ A) :: Δ) _ _ _ hcl.2 hlw.2 ((Bool.and_eq_true _ _).mp hnl).2 ob hR
    | forallE A b ihA ihb =>
        intro hcl hlw hnl ob h
        simp only [collectSpecLetObligationsM, List.mem_append] at h
        rcases h with hL | hR
        · exact ihA Δ hΔc hΔl hΔn hcl.1 hlw.1 ((Bool.and_eq_true _ _).mp hnl).1 ob hL
        · exact ihb (.vlam (specZetaEnv Δ A) :: Δ) _ _ _ hcl.2 hlw.2 ((Bool.and_eq_true _ _).mp hnl).2 ob hR
    | letE ty val body ihty ihval ihbody =>
        intro hcl hlw hnl ob h
        have hnl1 := (Bool.and_eq_true _ _).mp hnl
        have hnl2 := (Bool.and_eq_true _ _).mp hnl1.1
        simp only [collectSpecLetObligationsM, List.mem_append, List.mem_singleton] at h
        rcases h with ((hTy | hVal) | rfl) | hBody
        · exact ihty Δ hΔc hΔl hΔn hcl.1 hlw.1 hnl2.1 ob hTy
        · exact ihval Δ hΔc hΔl hΔn hcl.2.1 hlw.2.1 hnl2.2 ob hVal
        · rfl
        · exact ihbody (.vlet (specZetaEnv Δ ty) (specZetaEnv Δ val) :: Δ) _ _ _ hcl.2.2 hlw.2.2 hnl1.2 ob hBody
    | proj _ _ s ihs =>
        intro hcl hlw hnl ob h
        exact ihs Δ hΔc hΔl hΔn hcl hlw hnl ob h
  refine ⟨leanNatLitTheory_verified, prior, hPrior, hInv.nodup, hwf, (SpecEnvWF.toEnvClosed hwf), ?_⟩
  cases d with
  | induct _ => exact ⟨(fun _ h => nomatch h), trivial⟩
  | quot _ => exact ⟨(fun _ h => nomatch h), trivial⟩
  | thm t =>
      simp only [mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure,
        MonadExcept.throw, MonadExceptOf.throw, throwThe] at hmk
      cases hlbl : projMM0LabelWith (.compactNat maxNatLitInputDigits) t.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hconcl : projJudgmentApartWith (.compactNat maxNatLitInputDigits) t.levelParams.length t.value t.value t.type with
          | none => simp [hconcl] at hmk
          | some concl =>
              cases hform : projJudgmentApartWith (.compactNat maxNatLitInputDigits) t.levelParams.length t.type t.type (.sort .zero) with
              | none => simp [hconcl, hform] at hmk
              | some formConcl =>
                  cases hlcs : ((ArenaProjDeclM.thm t).letObligations.zipIdx.mapM fun (ob, i) =>
                      mkProjLetClaimWith prior t.levelParams.length lbl i ob) with
                  | error _ => simp [hconcl, hform, hlcs] at hmk
                  | ok lcs =>
                      simp only [hconcl, hform, hlcs] at hmk
                      cases hpkV : packWorldFacts (.compactNat maxNatLitInputDigits)
                          ((citedProjAdmittedWith prior (.thm t)).flatMap
                            (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits))) with
                      | error _ => simp [hpkV] at hmk
                      | ok vfacts =>
                          simp only [hpkV] at hmk
                          cases hpkF : packWorldFacts (.compactNat maxNatLitInputDigits)
                              ((citedProjTypeAdmittedWith prior (.thm t)).flatMap
                                (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits))) with
                          | error _ => simp [hpkF] at hmk
                          | ok ffacts =>
                              have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevelsM s axLevels,
                                  td ∈ publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                                fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                              simp only [hpkF, Except.ok.injEq] at hmk
                              rw [← hmk] at hInExp
                              have hvEq := packWorldFacts_eq_of_noWConj (by rfl) hpkV; subst hvEq
                              have hfEq := packWorldFacts_eq_of_noWConj (by rfl) hpkF; subst hfEq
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
                                List.mem_reverse.mp (collectCitedProjRevWith_subset _ prior.reverse (List.mem_reverse.mp he))
                              have hfBd := foldl_max_ge_nl ProjAdmittedEntry.binderBound
                                (citedProjTypeAdmittedWith prior (.thm t)) (specBinderCount t.type)
                              obtain ⟨hfLic, hfHt⟩ := hCitedFactsOk _ _ hfSub hfBd.2
                              have hfCt := nlJudgmentApart_hasType t.typeClosed t.typeClosed
                                (show (Spec.Expr.sort .zero).ClosedN 0 from trivial)
                                hfBd.1 hfBd.1 (Nat.zero_le _) hform
                              have hfMem : (⟨pubCtx _, _, formConcl⟩ : TheoremDecl) ∈
                                  publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                                hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevelsM]
                                  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
                              have hForm := shipped_mmb_replay_route_core (T := leanNatLitTheory)
                                (mode := .compactNat maxNatLitInputDigits) (A := .sort .zero)
                                hInv.nodup hInv.structSound hwf checked hfMem hfLic hfHt hfCt
                                t.typeClosed t.typeClosed trivial hform
                              have hvSub : ∀ e ∈ citedProjAdmittedWith prior (.thm t), e ∈ prior := fun e he =>
                                List.mem_reverse.mp (collectCitedProjRevWith_subset _ prior.reverse (List.mem_reverse.mp he))
                              have hvBd := foldl_max_ge_nl ProjAdmittedEntry.binderBound
                                (citedProjAdmittedWith prior (.thm t)) (projDeclBinderBase (.thm t))
                              obtain ⟨hvLic, hvHt⟩ := hCitedFactsOk _ _ hvSub hvBd.2
                              have hbv : specBinderCount t.value ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hvBd.1
                              have hbt : specBinderCount t.type ≤ _ := Nat.le_trans (Nat.le_max_right _ _) hvBd.1
                              have hvCt := nlJudgmentApart_hasType t.valueClosed t.valueClosed t.typeClosed
                                hbv hbv hbt hconcl
                              have hvMem : (⟨pubCtx _, _, concl⟩ : TheoremDecl) ∈
                                  publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                                hInExp _ (by
                                  simp only [projDeclTheoremDeclsWithLevelsM]
                                  exact List.mem_append_right _ List.mem_cons_self)
                              have hVal := shipped_mmb_replay_route_core (T := leanNatLitTheory)
                                (mode := .compactNat maxNatLitInputDigits)
                                hInv.nodup hInv.structSound hwf checked hvMem hvLic hvHt hvCt
                                t.valueClosed t.valueClosed t.typeClosed hconcl
                              exact ⟨hLetTyped, hForm, hVal, compact_asWritten_eq t.rawType, compact_asWritten_eq t.rawValue⟩
  | defn dfn =>
      simp only [mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure,
        MonadExcept.throw, MonadExceptOf.throw, throwThe] at hmk
      cases hlbl : projMM0LabelWith (.compactNat maxNatLitInputDigits) dfn.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hconcl : projJudgmentApartWith (.compactNat maxNatLitInputDigits) dfn.levelParams.length dfn.value dfn.value dfn.type with
          | none => simp [hconcl] at hmk
          | some concl =>
              cases hlcs : ((ArenaProjDeclM.defn dfn).letObligations.zipIdx.mapM fun (ob, i) =>
                  mkProjLetClaimWith prior dfn.levelParams.length lbl i ob) with
              | error _ => simp [hconcl, hlcs] at hmk
              | ok lcs =>
                  simp only [hconcl, hlcs] at hmk
                  cases hpkV : packWorldFacts (.compactNat maxNatLitInputDigits)
                      ((citedProjAdmittedWith prior (.defn dfn)).flatMap
                        (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits))) with
                  | error _ => simp [hpkV] at hmk
                  | ok vfacts =>
                      have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevelsM s axLevels,
                          td ∈ publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                        fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                      simp only [hpkV, Except.ok.injEq] at hmk
                      rw [← hmk] at hInExp
                      have hvEq := packWorldFacts_eq_of_noWConj (by rfl) hpkV; subst hvEq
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
                        List.mem_reverse.mp (collectCitedProjRevWith_subset _ prior.reverse (List.mem_reverse.mp he))
                      have hvBd := foldl_max_ge_nl ProjAdmittedEntry.binderBound
                        (citedProjAdmittedWith prior (.defn dfn)) (projDeclBinderBase (.defn dfn))
                      obtain ⟨hvLic, hvHt⟩ := hCitedFactsOk _ _ hvSub hvBd.2
                      have hbv : specBinderCount dfn.value ≤ _ := Nat.le_trans (Nat.le_max_left _ _) hvBd.1
                      have hbt : specBinderCount dfn.type ≤ _ := Nat.le_trans (Nat.le_max_right _ _) hvBd.1
                      have hvCt := nlJudgmentApart_hasType dfn.valueClosed dfn.valueClosed dfn.typeClosed
                        hbv hbv hbt hconcl
                      have hvMem : (⟨pubCtx _, _, concl⟩ : TheoremDecl) ∈
                          publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                        hInExp _ (by
                          simp only [projDeclTheoremDeclsWithLevelsM]
                          exact List.mem_append_right _ List.mem_cons_self)
                      have hVal := shipped_mmb_replay_route_core (T := leanNatLitTheory)
                        (mode := .compactNat maxNatLitInputDigits)
                        hInv.nodup hInv.structSound hwf checked hvMem hvLic hvHt hvCt
                        dfn.valueClosed dfn.valueClosed dfn.typeClosed hconcl
                      exact ⟨hLetTyped, hVal, compact_asWritten_eq dfn.rawType, compact_asWritten_eq dfn.rawValue⟩
  | axm a =>
      simp only [mkPublicProjDeclStatementWith, Bind.bind, Except.bind, Pure.pure, Except.pure] at hmk
      cases hlbl : projMM0LabelWith (.compactNat maxNatLitInputDigits) a.name with
      | error _ => simp [hlbl] at hmk
      | ok lbl =>
          simp only [hlbl] at hmk
          cases hlcs : ((ArenaProjDeclM.axm a).letObligations.zipIdx.mapM fun (ob, i) =>
              mkProjLetClaimWith prior a.levelParams.length lbl i ob) with
          | error _ => simp [hlcs] at hmk
          | ok lcs =>
              simp only [hlcs] at hmk
              cases hpkA : packWorldFacts (.compactNat maxNatLitInputDigits)
                  ((citedProjAdmittedWith prior (.axm a)).flatMap
                    (ProjAdmittedEntry.factsWith (.compactNat maxNatLitInputDigits))) with
              | error _ => simp [hpkA] at hmk
              | ok afacts =>
                  have hInExp : ∀ td ∈ projDeclTheoremDeclsWithLevelsM s axLevels,
                      td ∈ publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                    fun td htd => List.mem_flatMap.mpr ⟨s, hsMem, htd⟩
                  simp only [hpkA, Except.ok.injEq] at hmk
                  rw [← hmk] at hInExp
                  have haEq := packWorldFacts_eq_of_noWConj (by rfl) hpkA; subst haEq
                  have hUvars : ∀ ob ∈ (ArenaProjDeclM.axm a).letObligations, ob.uvars = a.levelParams.length := fun ob hob =>
                    hCollectUvars _ [] trivial trivial trivial _ _ _ _ ob hob
                  have hLetTyped := hLetClaimsTyped a.levelParams.length lbl lcs hlcs
                    (fun lc hlc => hInExp _ (by
                      simp only [projDeclTheoremDeclsWithLevelsM]
                      exact List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩)))
                    hUvars
                  have hTypeTargetOk : specNoLetNoStr a.type = true := by
                    rw [← a.rawType.zeta_eq]
                    exact specZetaEnv_targetOk (mode := .compactNat maxNatLitInputDigits) (Δ := []) trivial a.rawType.noLit
                  obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.mp
                    (nlApartTerm_isSome_of_targetOk (fun _ => .var 1) 1 hTypeTargetOk)
                  have hconcl : projAxiomFormationWith? a (axLevels a.name) =
                      some (op .eq [world, num a.levelParams.length, op .empty [],
                        pa.1, pa.1, op .univ [level (axLevels a.name)]]) := by
                    simp [projAxiomFormationWith?, projJudgmentApartWith, projExprApartWith, projApartTermWith, hpa]
                  have haSub : ∀ e ∈ citedProjAdmittedWith prior (.axm a), e ∈ prior := fun e he =>
                    List.mem_reverse.mp (collectCitedProjRevWith_subset _ prior.reverse (List.mem_reverse.mp he))
                  have haBd := foldl_max_ge_nl ProjAdmittedEntry.binderBound
                    (citedProjAdmittedWith prior (.axm a)) (projDeclBinderBase (.axm a))
                  obtain ⟨haLic, haHt⟩ := hCitedFactsOk _ _ haSub haBd.2
                  have haCt := nlJudgmentApart_hasType a.typeClosed a.typeClosed
                    (show (Spec.Expr.sort (axLevels a.name)).ClosedN 0 from trivial)
                    haBd.1 haBd.1 (Nat.zero_le _) hconcl
                  have haMem : (⟨pubCtx _, _, op .eq [world, num a.levelParams.length, op .empty [],
                      pa.1, pa.1, op .univ [level (axLevels a.name)]]⟩ : TheoremDecl) ∈
                      publicProjDeclTheoremDeclsWithLevelsM ss axLevels :=
                    hInExp _ (by
                      simp only [projDeclTheoremDeclsWithLevelsM, hconcl]
                      exact List.mem_append_right _ List.mem_cons_self)
                  have hForm := shipped_mmb_replay_route_core (T := leanNatLitTheory)
                    (mode := .compactNat maxNatLitInputDigits) (A := .sort (axLevels a.name))
                    hInv.nodup hInv.structSound hwf checked haMem haLic haHt haCt
                    a.typeClosed a.typeClosed trivial hconcl
                  exact ⟨hLetTyped, ⟨axLevels a.name, hForm⟩, compact_asWritten_eq a.rawType⟩

/-! ## Section 8: Formal Lean Negative Controls (`badAddEnv` & Unlicensed `isNat*` World Facts) -/

/-- Environment defining Prelude `Nat`, `Nat.zero`, `Nat.succ` and a faulty `Nat.add a b := a`
(satisfies ONLY the zero equation `Nat.add x 0 ≡ x`, NOT the successor equation). -/
def badAddInfo : Spec.ConstInfo :=
  .defnInfo `Nat.add 0 (binTy natE) (.lam natE (.lam natE (.bvar 1))) .safe

def badAddEnv : Spec.Env :=
  (((Spec.Env.empty.extend Spec.natInductInfo).extend Spec.natZeroInfo).extend Spec.natSuccInfo).extend badAddInfo

theorem badAddEnv_lookup_nat : badAddEnv.lookup Spec.natName = some Spec.natInductInfo := by
  simp [badAddEnv, Spec.Env.extend, Spec.ConstInfo.name, Spec.natName, Spec.natZeroName, Spec.natSuccName,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, badAddInfo]

theorem badAddEnv_lookup_zero : badAddEnv.lookup Spec.natZeroName = some Spec.natZeroInfo := by
  simp [badAddEnv, Spec.Env.extend, Spec.ConstInfo.name, Spec.natName, Spec.natZeroName, Spec.natSuccName,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, badAddInfo]

theorem badAddEnv_lookup_succ : badAddEnv.lookup Spec.natSuccName = some Spec.natSuccInfo := by
  simp [badAddEnv, Spec.Env.extend, Spec.ConstInfo.name, Spec.natName, Spec.natZeroName, Spec.natSuccName,
    Spec.natInductInfo, Spec.natZeroInfo, Spec.natSuccInfo, badAddInfo]

theorem badAddEnv_lookup_add : badAddEnv.lookup `Nat.add = some badAddInfo := by
  simp [badAddEnv, Spec.Env.extend, Spec.ConstInfo.name, badAddInfo]

theorem badAddEnv_closed : Spec.EnvClosed badAddEnv (fun _ => False) where
  type_closed {c ci} h := by
    simp only [badAddEnv, Spec.Env.extend] at h
    split at h
    · cases h; trivial
    · split at h
      · cases h; trivial
      · split at h
        · cases h; trivial
        · split at h
          · cases h; trivial
          · cases h
  value_closed {c ci v} h hv := by
    simp only [badAddEnv, Spec.Env.extend] at h
    split at h
    · cases h; cases hv; trivial
    · split at h
      · cases h; cases hv
      · split at h
        · cases h; cases hv
        · split at h
          · cases h; cases hv
          · cases h
  eqn_closed h := False.elim h

/-- Positive half of `badAddEnv`: `Nat.add a b := a` DOES satisfy `Nat.add x y ≡ x` for all `x, y : Nat`,
and in particular both `[x : Nat] ⊢ Nat.add x 0 ≡ x : Nat` and `[] ⊢ Nat.add 100 300 ≡ 100 : Nat`. -/
theorem badAdd_eval_first {Γ : List Spec.LocalDecl} {a b : Spec.Expr}
    (ha : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe Γ a a natE)
    (hb : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe Γ b b natE) :
    Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe Γ (app2 `Nat.add a b) a natE := by
  have hDelta : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe Γ
      (.const `Nat.add []) (.lam natE (.lam natE (.bvar 1))) (binTy natE) :=
    .delta (ls := []) badAddEnv_lookup_add ⟨fun h => (by cases h), fun h => (by cases h)⟩
      rfl (by decide) (by decide) (fun _ h => nomatch h) rfl
  have hNatTy : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe Γ
      natE natE (.sort (.succ .zero)) :=
    .constDF (ls := []) (ls' := []) badAddEnv_lookup_nat ⟨fun h => (by cases h), fun h => (by cases h)⟩
      (by decide) (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil
  have hStep1 : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe Γ
      (.app (.lam natE (.lam natE (.bvar 1))) a) (.lam natE (a.liftN 1 0)) (.forallE natE natE) := by
    have hBody : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe (.cdecl natE :: Γ)
        (.lam natE (.bvar 1)) (.lam natE (.bvar 1)) (.forallE natE natE) :=
      .lamDF (hNatTy.weak badAddEnv_closed (.cdecl natE)) (.bvar (.succ .zeroC))
    exact .beta hBody ha
  have hStep2 : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe Γ
      (.app (.lam natE (a.liftN 1 0)) b) a natE := by
    have hLift := ha.weak badAddEnv_closed (.cdecl natE)
    have hBeta := Spec.TypedDefEq.beta hLift hb
    simpa [Spec.Expr.lift, Spec.Expr.inst_lift_self] using hBeta
  exact .trans (.appDF (.trans (.appDF hDelta ha) hStep1) hb) hStep2

theorem badAdd_zero_eq :
    Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe [.cdecl natE]
      (app2 `Nat.add (.bvar 0) zeroE) (.bvar 0) natE :=
  badAdd_eval_first (.bvar .zeroC) (natZero_typed badAddEnv_lookup_zero 0 [.cdecl natE])

theorem badAdd_lit_100_300_eq_100 :
    Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe []
      (app2 `Nat.add (litE 100) (litE 300)) (litE 100) natE := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero badAddEnv (fun _ => False) 0 .safe :=
    ⟨rfl, badAddEnv_lookup_nat, badAddEnv_closed,
      natZero_typed badAddEnv_lookup_zero 0 [], natSucc_typed badAddEnv_lookup_succ 0 []⟩
  exact badAdd_eval_first (S.litT [] 100) (S.litT [] 300)

/-- Negative control on `badAddEnv`: assuming `IsNatAddFamily badAddEnv (fun _ => False) `Nat.add`
immediately collapses `0 ≡ 1 : Nat` (`zeroE ≡ succE zeroE : natE`). -/
theorem badAdd_isNatAdd_implies_zero_eq_one
    (h : IsNatAddFamily badAddEnv (fun _ => False) `Nat.add) :
    Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe []
      zeroE (succE zeroE) natE := by
  have S : Spec.NatLitArith.Setting true .strictNeverZero badAddEnv (fun _ => False) 0 .safe :=
    ⟨rfl, badAddEnv_lookup_nat, badAddEnv_closed,
      natZero_typed badAddEnv_lookup_zero 0 [], natSucc_typed badAddEnv_lookup_succ 0 []⟩
  have h1 : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe []
      (app2 `Nat.add (litE 0) (litE 1)) (litE 1) natE := h.2 0 [] 0 1
  have h0 : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe []
      (app2 `Nat.add (litE 0) (litE 1)) (litE 0) natE :=
    badAdd_eval_first (S.litT [] 0) (S.litT [] 1)
  have h01 : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe []
      (litE 0) (litE 1) natE := .trans (.symm h0) h1
  have hLit0 := S.lit [] 0
  have hLit1 := S.lit [] 1
  have hSucc0 : Spec.TypedDefEq true .strictNeverZero badAddEnv (fun _ => False) 0 .safe []
      (succE (litE 0)) (succE zeroE) natE :=
    .appDF (natSucc_typed badAddEnv_lookup_succ 0 []) hLit0
  exact .trans (.symm hLit0) (.trans h01 (.trans hLit1 hSucc0))

private def pretermHeadIdx : Preterm → Option Nat
  | .term idx => some idx
  | .app f _ => pretermHeadIdx f
  | _ => none

private theorem licensedProjApartWith_head_in {mode : LitMode} {E : Spec.Env}
    {eqs : Spec.Equation → Prop} {hs : List Preterm}
    (h : LicensedProjApartWith mode E eqs hs) :
    ∀ f ∈ hs, pretermHeadIdx f ∈ [some 40, some 41, some 52, some 53, some 75, some 84] := by
  intro f hf
  cases h f hf with
  | conj _ _ _ =>
      simp [pretermHeadIdx, projOp, StrLitSpecTables.wconjTermIdx]
  | leaf hleaf =>
      rcases hleaf with
        ⟨_, ci, _, _, hpt⟩ | ⟨c, ci, v, _, _, _, hpt⟩ | ⟨df, _, _, hpt⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ΔC, BC, _, _, _, _, hpt⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · unfold projHasApartWith at hpt
        cases hA : projExprApartWith mode ci.type with
        | none => simp [hA] at hpt
        | some _ => simp [hA] at hpt; subst hpt; simp [pretermHeadIdx, op]; decide
      · unfold projEquationApartWith at hpt
        cases hl : projExprApartWith mode (.const c (VLevel.params ci.uvars)) with
        | none => simp [hl] at hpt
        | some _ =>
            cases hr : projExprApartWith mode v with
            | none => simp [hl, hr] at hpt
            | some _ =>
                cases hT : projExprApartWith mode ci.type with
                | none => simp [hl, hr, hT] at hpt
                | some _ => simp [hl, hr, hT] at hpt; subst hpt; simp [pretermHeadIdx, op]; decide
      · unfold projEquationApartWith at hpt
        cases hl : projExprApartWith mode df.lhs with
        | none => simp [hl] at hpt
        | some _ =>
            cases hr : projExprApartWith mode df.rhs with
            | none => simp [hl, hr] at hpt
            | some _ =>
                cases hT : projExprApartWith mode df.type with
                | none => simp [hl, hr, hT] at hpt
                | some _ => simp [hl, hr, hT] at hpt; subst hpt; simp [pretermHeadIdx, op]; decide
      · unfold projStructInfoApartWith at hpt
        cases hC : projExprApartWith mode (Spec.Expr.forallTel ΔC BC) with
        | none => simp [hC] at hpt
        | some _ => simp [hC] at hpt; subst hpt; simp [pretermHeadIdx, projOp, structInfoTermIdx]
      · subst heq; simp [projStructEtaInfoApart, projOp, structEtaInfoTermIdx, pretermHeadIdx]
      · subst heq; simp [natLitNatInductApart, projOp, natInductTermIdx, pretermHeadIdx]

/-- **Unconditional world-license negative control**: `isNatAdd` is NEVER a licensed world
hypothesis in `LicensedProjApartWith` — it MUST be derived via `mkNatAdd` from open equations. -/
theorem forged_isNatAdd_not_licensed (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (natN addN : Lean.Name) :
    ¬ LicensedProjApartWith (.compactNat maxNatLitInputDigits) E eqs
      [projOp isNatAddTermIdx [world, encodeName natN, encodeName addN]] := by
  intro h
  have hmem := licensedProjApartWith_head_in h _ List.mem_cons_self
  simp [pretermHeadIdx, projOp, isNatAddTermIdx] at hmem

/-- **Unconditional world-license negative control**: `isNatPred` is NEVER licensed as a world fact. -/
theorem forged_isNatPred_not_licensed (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (natN predN : Lean.Name) :
    ¬ LicensedProjApartWith (.compactNat maxNatLitInputDigits) E eqs
      [projOp isNatPredTermIdx [world, encodeName natN, encodeName predN]] := by
  intro h
  have hmem := licensedProjApartWith_head_in h _ List.mem_cons_self
  simp [pretermHeadIdx, projOp, isNatPredTermIdx] at hmem

/-- **Unconditional world-license negative control**: `isNatBeq` is NEVER licensed as a world fact. -/
theorem forged_isNatBeq_not_licensed (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (natN beqN boolN trueN falseN : Lean.Name) :
    ¬ LicensedProjApartWith (.compactNat maxNatLitInputDigits) E eqs
      [projOp isNatBeqTermIdx [world, encodeName natN, encodeName beqN, encodeName boolN, encodeName trueN, encodeName falseN]] := by
  intro h
  have hmem := licensedProjApartWith_head_in h _ List.mem_cons_self
  simp [pretermHeadIdx, projOp, isNatBeqTermIdx] at hmem

end Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness
