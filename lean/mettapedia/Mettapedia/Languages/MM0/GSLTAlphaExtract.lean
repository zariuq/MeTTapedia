module

public import Mettapedia.Languages.MM0.GSLTCompleteness
public import Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps

/-!
# Constructive extraction from MM0-presentation `DerivFrom` trees to `AlphaDeriv`

For any well-formed, definition-free MM0 table `T` whose term-binder sorts are non-strict
and non-free (`tableWF T = true`, `binderSortsNonFree T = true`), this module lifts
`GSLTCompleteness.holds_complete_aux` from `Prop`-valued `Presentation.Holds` / `DerivesAlpha`
to a **fully computable, `Type`-valued** extractor:

* `AlphaDeriv T ctx hyps e`: proof-relevant (`Type`-valued) syntactic MM0 derivation tree up to
  binder alpha-conversion (`AlphaEq`) and allowed dummy introduction/elimination.
* `derivFromToAlphaDeriv`: converts any closed `DerivFrom` tree over
  `withHypotheses (mm0Presentation T) B hypsJ` into an `AlphaDeriv` tree, using `encodeTerm`
  and computable variable/regular-frame inversions (zero `Classical.choice`).
* `derivFromToAlphaDeriv_encoded`: when no specific target preterm is prescribed, encodes the
  conclusion judgment via `encodeTerm` into a fresh binder-apart preterm reading to the same
  GSLT judgment and extracts an `AlphaDeriv` tree for it.
* `ctxRegOf` / `ctxVarOf`: computable inverses of `ctxRegularFrame` and `ctxBoundData` for any
  ground-regular well-formed MM0 context `ctx`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.GSLTAlphaExtract

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub
  rename_id rename_comp bind_id bind_rename rename_bind bind_comp sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator
  instantiate instantiateArgs instantiate_rename instantiate_generator instantiate_identity
  instantiate_comp argsToSub_instantiateArgs Judgment Operator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps (DerivFrom)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness

/-! ## Section 1: Proof-relevant `AlphaDeriv` (`Type`-valued twin of `DerivesAlpha`) -/

mutual

/-- Proof-relevant (`Type`-valued) syntactic MM0 derivation tree up to binder alpha-equivalence
and non-strict, non-free dummy introduction/elimination. -/
inductive AlphaDeriv (T : Theory) : Context → List Preterm → Preterm → Type where
  | hyp {ctx : Context} {hyps : List Preterm} (idx : Nat) (hlt : idx < hyps.length) :
      AlphaDeriv T ctx hyps (hyps[idx]'hlt)
  | app {ctx : Context} {hyps : List Preterm}
      (index : Nat) {decl : TheoremDecl} (args : List Preterm) (inst : TheoremInstance) :
      T.theoremSignature index = some decl →
      TheoremDecl.Instantiates T.termSignature ctx decl args inst →
      AlphaDerivList T ctx hyps inst.hypotheses →
      AlphaDeriv T ctx hyps inst.conclusion
  | alpha {ctx : Context} {hyps : List Preterm} {e₁ e₂ : Preterm} :
      AlphaEq T ctx e₁ e₂ →
      AlphaDeriv T ctx hyps e₁ →
      AlphaDeriv T ctx hyps e₂
  | dummy {ctx : Context} {hyps : List Preterm} (s : Nat) {e : Preterm} :
      DummyAllowedVal T s →
      Preterm.VarsBelow ctx.length e →
      AlphaDeriv T (ctx ++ [Binder.bound s]) hyps e →
      AlphaDeriv T ctx hyps e

inductive AlphaDerivList (T : Theory) : Context → List Preterm → List Preterm → Type where
  | nil {ctx : Context} {hyps : List Preterm} :
      AlphaDerivList T ctx hyps []
  | cons {ctx : Context} {hyps : List Preterm} {e : Preterm} {es : List Preterm} :
      AlphaDeriv T ctx hyps e →
      AlphaDerivList T ctx hyps es →
      AlphaDerivList T ctx hyps (e :: es)

end

/-- Peel a list of allowed dummy variables from an `AlphaDeriv` tree. -/
def AlphaDeriv.dummies {T : Theory} {ctx : Context} {hyps : List Preterm} {e : Preterm} :
    (ds : List Nat) →
    (∀ d ∈ ds, DummyAllowedVal T d) →
    Preterm.VarsBelow ctx.length e →
    AlphaDeriv T (ctx ++ ds.map Binder.bound) hyps e →
    AlphaDeriv T ctx hyps e
  | [], _, _, h => by simpa using h
  | d :: ds, hdum, hvb, h =>
      have h1 : DummyAllowedVal T d := hdum d List.mem_cons_self
      have hrest : ∀ x ∈ ds, DummyAllowedVal T x := fun x hx => hdum x (List.mem_cons_of_mem _ hx)
      have hvb' : Preterm.VarsBelow (ctx ++ [Binder.bound d]).length e :=
        varsBelow_mono (by simp) hvb
      have hctx : ctx ++ (d :: ds).map Binder.bound =
          (ctx ++ [Binder.bound d]) ++ ds.map Binder.bound := by
        simp [List.append_assoc]
      .dummy d h1 hvb (AlphaDeriv.dummies ds hrest hvb' (hctx ▸ h))

/-- Every `AlphaDeriv` tree forgets to `DerivesAlpha`. -/
theorem AlphaDeriv.toDerivesAlpha {T : Theory} {ctx : Context} {hyps : List Preterm} {e : Preterm}
    (d : AlphaDeriv T ctx hyps e) : DerivesAlpha T ctx hyps e := by
  induction d using AlphaDeriv.rec
      (motive_2 := fun ctx hyps es _ => DerivesAlphaList T ctx hyps es) with
  | hyp idx hlt => exact .hypothesis (List.getElem_mem hlt)
  | app _ _ _ hf hi _ ih => exact .theoremApp hf hi ih
  | alpha hα _ ih => exact .alphaConv hα ih
  | dummy _ hall hvb _ ih => exact .dummy hall hvb ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

/-! ## Section 2: Computable dummy-context extension and `ctx` inverse maps -/

/-- Local helper: equality of `Sigma` variables gives `sameVar = true`. -/
theorem sameVar_of_sigma_eq_aux {S : Signature} {Γ : Ctx S}
    {s₁ s₂ : S.Srt} {v₁ : Var Γ s₁} {v₂ : Var Γ s₂}
    (h : (⟨s₁, v₁⟩ : Σ s : S.Srt, Var Γ s) = ⟨s₂, v₂⟩) : sameVar v₁ v₂ = true := by
  cases h; exact sameVar_self v₁

/-- Local helper: invert `ReadsTerm` on `.var y` producing `.var v`. -/
theorem readsTerm_inv_bvar_var_aux {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {y : Nat} {s : MM0Sort T} {v : Var Γ s}
    (h : ReadsTerm regMap env (.var y) s (.var v)) : env y = some ⟨s, v⟩ := by
  generalize he : Preterm.var y = e at h
  generalize ht : (Term.var v : Term (signature (mm0Sig T) B.arity) Γ s) = t at h
  cases h with
  | bvar hv => cases he; cases ht; exact hv
  | rvar _ _ _ => cases ht
  | term _ _ _ _ => cases ht

/-- Accumulator helper for `appendDummyData` (zero casts, pure structural recursion on `ds`). -/
def appendDummyDataAcc {T : Theory} {Γ : Ctx (mm0Sig T)} :
    (ds : List Nat) → (∀ d ∈ ds, DummyAllowedVal T d) →
    (ctxLen : Nat) → (Δ : Ctx (mm0Sig T)) →
    VarEnv (mm0Sig T) (Δ ++ Γ) → (∀ s : MM0Sort T, Var (Δ ++ Γ) s → Nat) →
    Σ (Δ' : Ctx (mm0Sig T)), VarEnv (mm0Sig T) (Δ' ++ Γ) × (∀ s : MM0Sort T, Var (Δ' ++ Γ) s → Nat)
  | [], _, _, Δ, env, varOf => ⟨Δ, env, varOf⟩
  | d :: rest, hall, ctxLen, Δ, env, varOf =>
      have hd : DummyAllowedVal T d := hall d List.mem_cons_self
      have hdOk : (T.sortSignature d).isSome = true := by
        obtain ⟨info, hinfo, _, _⟩ := hd; simp [hinfo]
      let ms : (mm0Sig T).Srt := ⟨d, hdOk⟩
      let env1 : VarEnv (mm0Sig T) ((ms :: Δ) ++ Γ) :=
        VarEnv.cons (S := mm0Sig T) ctxLen ms env
      let varOf1 : ∀ s : MM0Sort T, Var ((ms :: Δ) ++ Γ) s → Nat := fun s v =>
        match v with
        | .zero => ctxLen
        | .succ v' => varOf s v'
      appendDummyDataAcc rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        (ctxLen + 1) (ms :: Δ) env1 varOf1

/-- Computably extend `(Γ, env, varOf)` by a list of allowed dummy sorts `ds` appended to `ctx`. -/
def appendDummyData {T : Theory} {Γ : Ctx (mm0Sig T)} (ctxLen : Nat)
    (env : VarEnv (mm0Sig T) Γ) (varOf : ∀ s : MM0Sort T, Var Γ s → Nat)
    (ds : List Nat) (hall : ∀ d ∈ ds, DummyAllowedVal T d) :
    Σ (Δ : Ctx (mm0Sig T)), VarEnv (mm0Sig T) (Δ ++ Γ) × (∀ s : MM0Sort T, Var (Δ ++ Γ) s → Nat) :=
  appendDummyDataAcc ds hall ctxLen [] env varOf

theorem appendDummyDataAcc_spec {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env₀ : VarEnv (mm0Sig T) Γ} {ctx₀Len : Nat} :
    ∀ (ds : List Nat) (hds : ∀ d ∈ ds, DummyAllowedVal T d)
      (ctx : Context) (Δ : Ctx (mm0Sig T))
      (env : VarEnv (mm0Sig T) (Δ ++ Γ)) (varOf : ∀ s : MM0Sort T, Var (Δ ++ Γ) s → Nat),
      ctx₀Len ≤ ctx.length →
      Context.WellFormed T.sortSignature ctx →
      CtxReading T ctx (Δ ++ Γ) env B regMap →
      (∀ s v, env (varOf s v) = some ⟨s, v⟩) →
      (∀ e s t, Preterm.VarsBelow ctx₀Len e → ReadsTerm regMap env₀ e s t →
        ReadsTerm regMap env e s
          (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ) t)) →
      let res := appendDummyDataAcc ds hds ctx.length Δ env varOf
      Context.WellFormed T.sortSignature (ctx ++ ds.map Binder.bound) ∧
      CtxReading T (ctx ++ ds.map Binder.bound) (res.1 ++ Γ) res.2.1 B regMap ∧
      (∀ s v, res.2.1 (res.2.2 s v) = some ⟨s, v⟩) ∧
      (∀ e s t, Preterm.VarsBelow ctx₀Len e → ReadsTerm regMap env₀ e s t →
        ReadsTerm regMap res.2.1 e s
          (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) res.1) t))
  | [], _, ctx, Δ, env, varOf, _, hwf, hcr, hvar, hweak => by
      dsimp only [appendDummyDataAcc]
      exact ⟨by simpa using hwf, by simpa using hcr, hvar, hweak⟩
  | d :: rest, hds, ctx, Δ, env, varOf, hle0, hwf, hcr, hvar, hweak => by
      have hd : DummyAllowedVal T d := hds d List.mem_cons_self
      obtain ⟨info, hinfo, hns, _⟩ := hd
      have hdOk : (T.sortSignature d).isSome = true := by simp [hinfo]
      let ms : (mm0Sig T).Srt := ⟨d, hdOk⟩
      let ctx1 := ctx ++ [Binder.bound d]
      have hlen1 : ctx1.length = ctx.length + 1 := by simp [ctx1]
      have hwf1 : Context.WellFormed T.sortSignature ctx1 :=
        context_wf_append_bound hwf hinfo hns
      have hcr1 : CtxReading T ctx1 ((ms :: Δ) ++ Γ)
          (VarEnv.cons (S := mm0Sig T) ctx.length ms env) B regMap :=
        ctxReading_append_bound hwf hcr ms rfl
      let varOf1 : ∀ s : MM0Sort T, Var ((ms :: Δ) ++ Γ) s → Nat := fun s v =>
        match v with
        | .zero => ctx.length
        | .succ v' => varOf s v'
      have hvar1 : ∀ s v, VarEnv.cons (S := mm0Sig T) ctx.length ms env (varOf1 s v) = some ⟨s, v⟩ := by
        intro s v
        cases v with
        | zero =>
            change VarEnv.cons (S := mm0Sig T) ctx.length ms env ctx.length = some ⟨ms, .zero⟩
            simp [VarEnv.cons]
        | succ v' =>
            have hlt : varOf s v' < ctx.length :=
              (List.getElem?_eq_some_iff.mp (hcr.env_some_bound (varOf s v') s v' (hvar s v'))).1
            have hne : varOf s v' ≠ ctx.length := by omega
            change VarEnv.cons (S := mm0Sig T) ctx.length ms env (varOf s v') = some ⟨s, .succ v'⟩
            simp [VarEnv.cons, hne, hvar s v']
      have hweak1 : ∀ e s t, Preterm.VarsBelow ctx₀Len e → ReadsTerm regMap env₀ e s t →
          ReadsTerm regMap (VarEnv.cons (S := mm0Sig T) ctx.length ms env) e s
            (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) (ms :: Δ)) t) := by
        intro e s t hvb hread
        have h1 := hweak e s t hvb hread
        have h2 := h1.append_bound hcr (varsBelow_mono hle0 hvb) ms
        have hcomp := rename_comp (S := signature (mm0Sig T) B.arity)
          (weakenBy (S := mm0Sig T) Δ) (fun _ v => Var.succ (t := ms) v) t
        exact hcomp ▸ h2
      have hrec := appendDummyDataAcc_spec rest (fun x hx => hds x (List.mem_cons_of_mem _ hx))
        ctx1 (ms :: Δ) (VarEnv.cons (S := mm0Sig T) ctx.length ms env) varOf1
        (by omega) hwf1 hcr1 hvar1 hweak1
      have hctxEq : ctx ++ (d :: rest).map Binder.bound = ctx1 ++ rest.map Binder.bound := by
        simp [ctx1, List.append_assoc]
      have hrec' := hlen1 ▸ hrec
      dsimp only [appendDummyDataAcc]
      exact ⟨hctxEq.symm ▸ hrec'.1, hctxEq.symm ▸ hrec'.2.1, hrec'.2.2.1, hrec'.2.2.2⟩

/-- Specification of `appendDummyData`: well-formedness, `CtxReading`, inverse `varOf`,
and `ReadsTerm` weakening by `weakenBy Δ`. -/
theorem appendDummyData_spec {T : Theory} {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (ds : List Nat) (hds : ∀ d ∈ ds, DummyAllowedVal T d)
    (ctx : Context) (Γ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Γ)
    (varOf : ∀ s : MM0Sort T, Var Γ s → Nat)
    (hwf : Context.WellFormed T.sortSignature ctx)
    (hcr : CtxReading T ctx Γ env B regMap)
    (hvar : ∀ s v, env (varOf s v) = some ⟨s, v⟩) :
    let res := appendDummyData ctx.length env varOf ds hds
    Context.WellFormed T.sortSignature (ctx ++ ds.map Binder.bound) ∧
    CtxReading T (ctx ++ ds.map Binder.bound) (res.1 ++ Γ) res.2.1 B regMap ∧
    (∀ s v, res.2.1 (res.2.2 s v) = some ⟨s, v⟩) ∧
    (∀ e s t, Preterm.VarsBelow ctx.length e → ReadsTerm regMap env e s t →
      ReadsTerm regMap res.2.1 e s
        (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) res.1) t)) :=
  appendDummyDataAcc_spec (env₀ := env) (ctx₀Len := ctx.length)
    ds hds ctx [] env varOf (Nat.le_refl _) hwf hcr hvar
    (fun _ _ t _ hr => (rename_id (S := signature (mm0Sig T) B.arity) t).symm ▸ hr)

/-- Computable inverse of `ctxBoundDataGo`: returns `Option (∀ s, Var Γ s → Nat)` by plain
structural recursion on `ps`, avoiding dependent-match proof transport. -/
def ctxBoundVarOfList (T : Theory) (ctx : Context) :
    (ps : List Nat) → (Γ : Ctx (mm0Sig T)) → (∀ s : MM0Sort T, Var Γ s → Nat)
  | [], [] => fun _ v => nomatch v
  | [], _ :: _ => fun _ _ => 0
  | _, [] => fun _ v => nomatch v
  | i :: rest, _ :: Γ' => fun s v =>
      match v with
      | .zero => i
      | .succ v' => ctxBoundVarOfList T ctx rest Γ' s v'

theorem ctxBoundVarOfList_spec (T : Theory) (ctx : Context) :
    ∀ (ps : List Nat) (_ : ps.Nodup) (Γ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Γ),
      ctxBoundDataGo T ctx ps = some ⟨Γ, env⟩ →
      ∀ (s : MM0Sort T) (v : Var Γ s),
        env (ctxBoundVarOfList T ctx ps Γ s v) = some ⟨s, v⟩ ∧
        ctxBoundVarOfList T ctx ps Γ s v ∈ ps
  | [], _, Γ, env, h => by
      simp only [ctxBoundDataGo, Option.some.injEq] at h
      cases h; intro _ v; exact nomatch v
  | i :: rest, hnd, Γ, env, h => by
      obtain ⟨hni, hndRest⟩ := List.nodup_cons.mp hnd
      cases hget : ctx[i]? with
      | none => simp [ctxBoundDataGo, hget] at h
      | some b =>
          cases hms : mkSort? T b.sort with
          | none => simp [ctxBoundDataGo, hget, hms] at h
          | some s0 =>
              cases hrec : ctxBoundDataGo T ctx rest with
              | none => simp [ctxBoundDataGo, hget, hrec] at h
              | some p =>
                  rcases p with ⟨Γ', env'⟩
                  have hEq : (⟨(s0 : (mm0Sig T).Srt) :: Γ', VarEnv.cons i s0 env'⟩ :
                      Σ Γ : Ctx (mm0Sig T), VarEnv (mm0Sig T) Γ) = ⟨Γ, env⟩ := by
                    simpa [ctxBoundDataGo, hget, hms, hrec] using h
                  cases hEq
                  intro s' v
                  cases v with
                  | zero =>
                      exact ⟨by change VarEnv.cons i s0 env' i = some ⟨s0, .zero⟩; simp [VarEnv.cons],
                        List.mem_cons_self⟩
                  | succ v' =>
                      obtain ⟨hih1, hih2⟩ := ctxBoundVarOfList_spec T ctx rest hndRest Γ' env' hrec s' v'
                      have hne : ctxBoundVarOfList T ctx rest Γ' s' v' ≠ i :=
                        fun heq => hni (heq ▸ hih2)
                      exact ⟨by
                        change VarEnv.cons i s0 env' (ctxBoundVarOfList T ctx rest Γ' s' v') = some ⟨s', .succ v'⟩
                        simp [VarEnv.cons, hne, hih1],
                        List.mem_cons_of_mem _ hih2⟩

/-- Computable inverse of `ctxBoundData`. -/
def ctxVarOf (T : Theory) (ctx : Context) {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    (_ : ctxBoundData T ctx = some ⟨Γ, env⟩) : ∀ s : MM0Sort T, Var Γ s → Nat :=
  ctxBoundVarOfList T ctx (boundPositions ctx).reverse Γ

theorem ctxVarOf_spec (T : Theory) (ctx : Context) {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    (h : ctxBoundData T ctx = some ⟨Γ, env⟩) (s : MM0Sort T) (v : Var Γ s) :
    env (ctxVarOf T ctx h s v) = some ⟨s, v⟩ :=
  (ctxBoundVarOfList_spec T ctx (boundPositions ctx).reverse
    (List.nodup_reverse.mpr ((List.nodup_range).filter _)) Γ env h s v).1

/-- Helper matching `ctxRegularFrame`'s `mapM` entries. -/
def ctxRegEntryFn (T : Theory) (ctx : Context) (j : Nat) :
    Option (Nat × MetaArity (mm0Sig T) × List Nat) := do
  let b : Binder ← ctx[j]?
  match b with
  | Binder.bound _ => none
  | Binder.regular s deps => do
      let ms ← mkSort? T s
      let depIdxs := boundDeps ctx deps
      let bs ← positionsSorts? T ctx depIdxs
      pure (j, (bs, ms), depIdxs)

/-- Computable inverse `regOf : B.Names → Nat` for `ctxRegularFrame`. -/
def ctxRegOf (T : Theory) (ctx : Context) {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (h : ctxRegularFrame T ctx = some ⟨B, regMap⟩) : B.Names → Nat :=
  match hm : (regularPositions ctx).mapM (ctxRegEntryFn T ctx) with
  | none => False.elim (by
      unfold ctxRegularFrame at h
      change (match (regularPositions ctx).mapM (ctxRegEntryFn T ctx) with
        | none => none
        | some entries => some (Sigma.mk (⟨Fin entries.length, fun k => (entries.get k).2.1⟩ : Frame (mm0Sig T))
            (fun j => match entries.findFinIdx? (fun e => e.1 == j) with
              | none => none | some k => some ⟨k, (entries.get k).2.2⟩))) = some ⟨B, regMap⟩ at h
      rw [hm] at h; cases h)
  | some entries =>
      have hBEq : (⟨Fin entries.length, fun k => (entries.get k).2.1⟩ : Frame (mm0Sig T)) = B := by
        unfold ctxRegularFrame at h
        change (match (regularPositions ctx).mapM (ctxRegEntryFn T ctx) with
          | none => none
          | some entries => some (Sigma.mk (⟨Fin entries.length, fun k => (entries.get k).2.1⟩ : Frame (mm0Sig T))
              (fun j => match entries.findFinIdx? (fun e => e.1 == j) with
                | none => none | some k => some ⟨k, (entries.get k).2.2⟩))) = some ⟨B, regMap⟩ at h
        rw [hm] at h
        exact congrArg Sigma.fst (Option.some.inj h)
      fun k => (entries.get (cast (congrArg Frame.Names hBEq).symm k)).1

theorem ctxRegOf_spec {T : Theory} {ctx : Context} (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (h : ctxRegularFrame T ctx = some ⟨B, regMap⟩) :
    (∀ k : B.Names, (B.arity k).1 = []) ∧
    (∀ k : B.Names, ctxRegOf T ctx h k < ctx.length ∧
      ctx[ctxRegOf T ctx h k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (ctxRegOf T ctx h k) = some ⟨k, []⟩) := by
  have hbij := regBijective_of_ctxRegularFrame h
  obtain ⟨hGround, regEx, hregEx⟩ := ground_regOf_exists hground hcr hbij
  refine ⟨hGround, fun k => ?_⟩
  have h1 : ∀ entries, (regularPositions ctx).mapM (ctxRegEntryFn T ctx) = some entries →
      (entries.map Prod.fst).Nodup ∧
      ∀ idx : Fin entries.length,
        entries.findFinIdx? (fun e => e.1 == (entries.get idx).1) = some idx ∧
        ∃ s deps, ctx[(entries.get idx).1]? = some (.regular s deps) ∧
          (entries.get idx).2.2 = boundDeps ctx deps ∧
          (entries.get idx).2.1.2.val = s := by
    intro entries hm
    have hfst : entries.map Prod.fst = regularPositions ctx := by
      have hgo : ∀ (ps : List Nat) (es : List (Nat × MetaArity (mm0Sig T) × List Nat)),
          ps.mapM (ctxRegEntryFn T ctx) = some es → es.map Prod.fst = ps := by
        intro ps
        induction ps with
        | nil => intro es hes; cases hes; rfl
        | cons p ps ih =>
            intro es hes
            rw [List.mapM_cons] at hes
            simp only [Bind.bind, Option.bind] at hes
            cases hp : ctxRegEntryFn T ctx p with
            | none => simp [hp] at hes
            | some e0 =>
                simp only [hp] at hes
                cases htl : ps.mapM (ctxRegEntryFn T ctx) with
                | none => simp [htl] at hes
                | some tl =>
                    simp only [htl, Pure.pure, Option.some.injEq] at hes
                    subst es
                    have hf0 : e0.1 = p := by
                      unfold ctxRegEntryFn at hp
                      cases hget : ctx[p]? with
                      | none => simp [hget] at hp
                      | some b =>
                          rw [hget] at hp
                          cases b with
                          | bound _ => simp at hp
                          | regular s deps =>
                              simp only [Bind.bind, Option.bind] at hp
                              cases hms : mkSort? T s with
                              | none => simp [hms] at hp
                              | some ms =>
                                  simp only [hms] at hp
                                  cases hbs : positionsSorts? T ctx (boundDeps ctx deps) with
                                  | none => simp [hbs] at hp
                                  | some bs => simp [hbs, Pure.pure] at hp; cases hp; rfl
                    simp [hf0, ih tl htl]
      exact hgo (regularPositions ctx) entries hm
    have hnd : (entries.map Prod.fst).Nodup := by
      rw [hfst]; exact (List.nodup_range).filter _
    refine ⟨hnd, fun idx => ?_⟩
    have hfind : entries.findFinIdx? (fun e => e.1 == (entries.get idx).1) = some idx := by
      rw [List.findFinIdx?_eq_some_iff]
      refine ⟨by simp, fun j hj => ?_⟩
      by_contra hne
      simp only [beq_iff_eq] at hne
      have hget1 : (entries.map Prod.fst)[j]'(by simp) = (entries.map Prod.fst)[idx.val]'(by simp) := by
        simpa [List.get_eq_getElem] using hne
      have hjeq := (List.Nodup.getElem_inj_iff hnd).mp hget1
      omega
    have hmemE : entries.get idx ∈ entries := List.get_mem entries idx
    have hfn : ctxRegEntryFn T ctx (entries.get idx).1 = some (entries.get idx) := by
      have hgo : ∀ (ps : List Nat) (es : List (Nat × MetaArity (mm0Sig T) × List Nat)),
          ps.mapM (ctxRegEntryFn T ctx) = some es →
          ∀ e ∈ es, ctxRegEntryFn T ctx e.1 = some e := by
        intro ps
        induction ps with
        | nil => intro es hes e he; cases hes; cases he
        | cons p ps ih =>
            intro es hes e he
            rw [List.mapM_cons] at hes
            simp only [Bind.bind, Option.bind] at hes
            cases hp : ctxRegEntryFn T ctx p with
            | none => simp [hp] at hes
            | some e0 =>
                simp only [hp] at hes
                cases htl : ps.mapM (ctxRegEntryFn T ctx) with
                | none => simp [htl] at hes
                | some tl =>
                    simp only [htl, Pure.pure, Option.some.injEq] at hes
                    subst es
                    rcases List.mem_cons.mp he with rfl | htlMem
                    · have hf0 : e.1 = p := by
                        unfold ctxRegEntryFn at hp
                        cases hget : ctx[p]? with
                        | none => simp [hget] at hp
                        | some b =>
                            rw [hget] at hp
                            cases b with
                            | bound _ => simp at hp
                            | regular s deps =>
                                simp only [Bind.bind, Option.bind] at hp
                                cases hms : mkSort? T s with
                                | none => simp [hms] at hp
                                | some ms =>
                                    simp only [hms] at hp
                                    cases hbs : positionsSorts? T ctx (boundDeps ctx deps) with
                                    | none => simp [hbs] at hp
                                    | some bs => simp [hbs, Pure.pure] at hp; cases hp; rfl
                      rw [hf0]; exact hp
                    · exact ih tl htl e htlMem
      exact hgo (regularPositions ctx) entries hm _ hmemE
    unfold ctxRegEntryFn at hfn
    cases hget : ctx[(entries.get idx).1]? with
    | none => simp only [hget, Bind.bind, Option.bind] at hfn; cases hfn
    | some b =>
        simp only [hget, Bind.bind, Option.bind] at hfn
        cases b with
        | bound _ => cases hfn
        | regular s deps =>
            cases hms : mkSort? T s with
            | none => simp only [hms] at hfn; cases hfn
            | some ms =>
                simp only [hms] at hfn
                cases hbs : positionsSorts? T ctx (boundDeps ctx deps) with
                | none => simp only [hbs] at hfn; cases hfn
                | some bs =>
                    simp only [hbs, Pure.pure, Option.some.injEq] at hfn
                    refine ⟨hfind, s, deps, rfl, ?_, ?_⟩
                    · exact congrArg (fun x => x.2.2) hfn.symm
                    · exact (congrArg (fun x => x.2.1.2.val) hfn.symm).trans (mkSort?_eq_some hms)
  cases hm : (regularPositions ctx).mapM (ctxRegEntryFn T ctx) with
  | none =>
      exfalso
      unfold ctxRegularFrame at h
      change (match (regularPositions ctx).mapM (ctxRegEntryFn T ctx) with
        | none => none
        | some entries => some (Sigma.mk (⟨Fin entries.length, fun k => (entries.get k).2.1⟩ : Frame (mm0Sig T))
            (fun j => match entries.findFinIdx? (fun e => e.1 == j) with
              | none => none | some k => some ⟨k, (entries.get k).2.2⟩))) = some ⟨B, regMap⟩ at h
      rw [hm] at h; cases h
  | some entries =>
      obtain ⟨_, hall⟩ := h1 entries hm
      have hEqFull : (⟨⟨Fin entries.length, fun k => (entries.get k).2.1⟩,
          fun j => match entries.findFinIdx? (fun e => e.1 == j) with
            | none => none | some k => some ⟨k, (entries.get k).2.2⟩⟩ :
          Σ B : Frame (mm0Sig T), RegMap T B) = ⟨B, regMap⟩ := by
        unfold ctxRegularFrame at h
        change (match (regularPositions ctx).mapM (ctxRegEntryFn T ctx) with
          | none => none
          | some entries => some (Sigma.mk (⟨Fin entries.length, fun k => (entries.get k).2.1⟩ : Frame (mm0Sig T))
              (fun j => match entries.findFinIdx? (fun e => e.1 == j) with
                | none => none | some k => some ⟨k, (entries.get k).2.2⟩))) = some ⟨B, regMap⟩ at h
        rw [hm] at h; exact Option.some.inj h
      cases hEqFull
      have hval : ctxRegOf T ctx h k = (entries.get k).1 := by
        have hfnEq : ctxRegOf T ctx h = fun k => (entries.get k).1 := by
          unfold ctxRegOf
          split
          · rename_i hm'; rw [hm] at hm'; cases hm'
          · rename_i entries' hm'
            have he : entries' = entries := Option.some.inj (hm'.symm.trans hm)
            subst he; rfl
        exact congrFun hfnEq k
      rw [hval]
      obtain ⟨hfind, s, deps, hget, hdepsEq, hsEq⟩ := hall k
      have hdepsEmpty : deps = ∅ := hground _ (List.mem_of_getElem? hget) s deps rfl
      subst hdepsEmpty
      have hbdEmpty : (entries.get k).2.2 = [] := hdepsEq.trans (by simp [boundDeps])
      refine ⟨(List.getElem?_eq_some_iff.mp hget).1, ?_, ?_⟩
      · change ctx[(entries.get k).1]? = some (.regular (entries.get k).2.1.2.val ∅)
        rw [hsEq]; exact hget
      · change (match entries.findFinIdx? (fun e => e.1 == (entries.get k).1) with
          | none => none
          | some k' => some (Sigma.mk k' (entries.get k').2.2)) = some (Sigma.mk k [])
        rw [hfind]; dsimp only; rw [hbdEmpty]

/-! ## Section 3: Computable axiom-argument encoding and substitution -/

/-- Computably substitute `args` into a preterm `p` whose variables are `< args.length`. -/
def subPreterm (args : List Preterm) :
    (p : Preterm) → Preterm.VarsBelow args.length p →
    Σ p' : Preterm, PLift (Preterm.Substitutes (Substitution.ofList args) p p')
  | .term tid, _ => ⟨.term tid, ⟨.term tid⟩⟩
  | .app f a, hp =>
      let r1 := subPreterm args f hp.1
      let r2 := subPreterm args a hp.2
      Sigma.mk (.app r1.1 r2.1) ⟨.app r1.2.down r2.2.down⟩
  | .var i, hp =>
      ⟨args[i]'hp, ⟨.var (by simp [Substitution.ofList, List.getElem?_eq_getElem hp])⟩⟩

/-- Computably substitute `args` into a list of preterms. -/
def subPretermList (args : List Preterm) :
    (ps : List Preterm) → (∀ p ∈ ps, Preterm.VarsBelow args.length p) →
    Σ ps' : List Preterm, PLift (List.Forall₂ (Preterm.Substitutes (Substitution.ofList args)) ps ps')
  | [], _ => ⟨[], ⟨.nil⟩⟩
  | p :: ps, hall =>
      let r1 := subPreterm args p (hall p List.mem_cons_self)
      let r2 := subPretermList args ps (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      Sigma.mk (r1.1 :: r2.1) ⟨.cons r1.2.down r2.2.down⟩

/-- Computably encode the argument list of an axiom `ax` starting from formal position `pos`,
returning `(argsRem, dsRem)` and all fitting/occurrence/`ReadsTerm` invariants. -/
def buildAxiomArgs {T : Theory} (hbnf : binderSortsNonFree T = true)
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    {ax : TheoremDecl} {ΔΓ Γ_ext : Ctx (mm0Sig T)}
    (assign : BoundAssign T ax ΔΓ)
    (r : Ren (mm0Sig T) ΔΓ Γ_ext)
    (invExt : ∀ s' : MM0Sort T, Var Γ_ext s' → Nat)
    (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var ΔΓ s) × Nat) × MM0Sort T))
    (hregFst : regEntries.map Prod.fst = regularPositions ax.arguments)
    (hregSpec : ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (Binder.regular s deps) ∧
      e.2.2.val = s ∧
      e.2.1 = allowedVarsIdx (S := mm0Sig T)
        ((boundPositions ax.arguments).filterMap fun u =>
          if u ∈ deps then none else assign.bMap.lookup u))
    (σF : Assignment
      (⟨Fin regEntries.length,
        fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩ :
        Frame (mm0Sig T)).arity B.arity)
    (ctx_ext : Context)
    (hregExt : ∀ m : B.Names, regOf m < ctx_ext.length ∧
      ctx_ext[regOf m]? = some (Binder.regular (B.arity m).2.val ∅) ∧
      regMap (regOf m) = some ⟨m, []⟩)
    (hinvExtCtx : ∀ (s' : MM0Sort T) (v : Var Γ_ext s'),
      ctx_ext[invExt s' v]? = some (Binder.bound s'.val) ∧ invExt s' v < ctx_ext.length) :
    (pos : Nat) → (rem : Context) → (ctxCur : Context) →
    ax.arguments.drop pos = rem →
    Context.WellFormed T.sortSignature ctxCur →
    ctx_ext.length ≤ ctxCur.length →
    (∀ i < ctx_ext.length, ctxCur[i]? = ctx_ext[i]?) →
    let F : Frame (mm0Sig T) :=
      ⟨Fin regEntries.length,
       fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
    let boundImg : Nat → Option Nat := fun u =>
      (assign.bMap.lookup u).map fun ⟨s', v⟩ => invExt s' (r s' v)
    let varOfK : ∀ (k : Fin regEntries.length) (s' : MM0Sort T),
        Var ((regEntries.get k).2.1.map fun p => p.1.1) s' → Nat :=
      fun k s' v => invExt s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v))
    Σ (argsRem : List Preterm) (dsRem : List Nat),
      PLift (
        argsRem.length = rem.length ∧
        (∀ d ∈ dsRem, DummyAllowedVal T d) ∧
        List.Forall₂ (Preterm.FitsBinder T.termSignature (ctxCur ++ dsRem.map Binder.bound))
          argsRem rem ∧
        (∀ off u s0, off < rem.length → u = pos + off → rem[off]? = some (Binder.bound s0) →
          ∃ y, boundImg u = some y ∧ argsRem[off]? = some (.var y)) ∧
        (∀ off j k, off < rem.length → j = pos + off →
          regEntries.findFinIdx? (fun e => e.1 == j) = some k →
          ∃ a_j, argsRem[off]? = some a_j ∧
            (∀ y, Preterm.Occurs y a_j →
              (∃ s' v, y = varOfK k s' v) ∨ (∃ m, y = regOf m) ∨
              (ctx_ext.length ≤ y ∧ y < ctxCur.length + dsRem.length)) ∧
            (∀ {Γ' : Ctx (mm0Sig T)} (env' : VarEnv (mm0Sig T) Γ')
              (ρ' : Ren (mm0Sig T) (F.arity k).1 Γ'),
              (∀ (s' : MM0Sort T) (v : Var (F.arity k).1 s'),
                env' (varOfK k s' v) = some ⟨s', ρ' s' v⟩) →
              (∀ m : B.Names, env' (regOf m) = none) →
              ReadsTerm regMap env' a_j (F.arity k).2
                (rename (S := signature (mm0Sig T) B.arity) ρ' (σF k)))))
  | _, [], _, _, _, _, _ =>
      ⟨[], [], ⟨rfl, (fun _ h => by cases h), .nil,
        (fun _ _ _ h => by simp at h), (fun _ _ _ h => by simp at h)⟩⟩
  | pos, .bound s0 :: rem, ctxCur, hdrop, hwfCur, hleCur, hprefCur =>
      have hdropNext : ax.arguments.drop (pos + 1) = rem := by
        have := congrArg List.tail hdrop; simpa [List.tail_drop] using this
      have haxPos : ax.arguments[pos]? = some (.bound s0) := by
        have := congrArg (fun l => l[0]?) hdrop; simpa using this
      have hposMem : pos ∈ boundPositions ax.arguments :=
        (mem_boundPositions_iff ax.arguments pos).mpr ⟨s0, haxPos⟩
      match hlk0 : assign.bMap.lookup pos with
      | none => False.elim (by
          obtain ⟨ms0, v0, hlk, _⟩ := assign.covers pos hposMem
          rw [hlk0] at hlk; cases hlk)
      | some ⟨ms0, v0⟩ =>
          have hs0 : ms0.val = s0 := by
            obtain ⟨ms1, v1, hlk, hs1⟩ := assign.covers pos hposMem
            rw [hlk0] at hlk
            have hEq := Option.some.inj hlk
            cases hEq
            exact (by simpa [haxPos, Binder.sort] using hs1 : s0 = ms0.val).symm
          let y0 := invExt ms0 (r ms0 v0)
          let ⟨argsRest, dsRest, ⟨hlenRest, hdsAllowRest, hfitsRest, hbdRest, hregRest⟩⟩ :=
            buildAxiomArgs hbnf hGroundArity regOf assign r invExt regEntries hregFst hregSpec
              σF ctx_ext hregExt hinvExtCtx (pos + 1) rem ctxCur hdropNext hwfCur hleCur hprefCur
          have hy0Ctx : ctxCur[y0]? = some (Binder.bound s0) := by
            obtain ⟨hc, hlt⟩ := hinvExtCtx ms0 (r ms0 v0)
            rw [hprefCur y0 hlt, hc, hs0]
          Sigma.mk (.var y0 :: argsRest) (Sigma.mk dsRest ⟨
            congrArg Nat.succ hlenRest,
            hdsAllowRest,
            .cons (.bound (by
              have hy0Lt : y0 < ctxCur.length := (List.getElem?_eq_some_iff.mp hy0Ctx).1
              rw [List.getElem?_append_left hy0Lt]; exact hy0Ctx)) hfitsRest,
            fun off u s' hoff hu hrem => by
              cases off with
              | zero =>
                  simp only [Nat.add_zero] at hu; subst hu
                  exact ⟨y0, by simp [hlk0, y0], rfl⟩
              | succ off =>
                  exact hbdRest off u s' (by simpa using hoff) (by omega) hrem,
            fun off j k hoff hj hfindK => by
              cases off with
              | zero =>
                  simp only [Nat.add_zero] at hj; subst hj
                  exfalso
                  have hsat := eq_of_beq (List.findFinIdx?_eq_some_iff.mp hfindK).1
                  obtain ⟨sr, ds, hregAx, _, _⟩ := hregSpec (regEntries.get k) (List.get_mem regEntries k)
                  change regEntries[k.val].1 = j at hsat
                  rw [List.get_eq_getElem, hsat, haxPos] at hregAx
                  cases hregAx
              | succ off =>
                  exact hregRest off j k (by simpa using hoff) (by omega) hfindK⟩)
  | pos, .regular s0 deps0 :: rem, ctxCur, hdrop, hwfCur, hleCur, hprefCur =>
      have hdropNext : ax.arguments.drop (pos + 1) = rem := by
        have := congrArg List.tail hdrop; simpa [List.tail_drop] using this
      have haxPos : ax.arguments[pos]? = some (.regular s0 deps0) := by
        have := congrArg (fun l => l[0]?) hdrop; simpa using this
      have hposMem : pos ∈ regEntries.map Prod.fst := by
        rw [hregFst]
        exact (mem_regularPositions_iff ax.arguments pos).mpr ⟨s0, deps0, haxPos⟩
      match hfind0 : regEntries.findFinIdx? (fun e => e.1 == pos) with
      | none => False.elim (by
          obtain ⟨k0, hk0, _⟩ := findFinIdx?_eq_some_of_nodup hposMem
          rw [hfind0] at hk0; cases hk0)
      | some k0 =>
          have hgk0 : (regEntries.get k0).1 = pos := by
            have := eq_of_beq (List.findFinIdx?_eq_some_iff.mp hfind0).1
            simpa [List.get_eq_getElem] using this
          have hs0' : (regEntries.get k0).2.2.val = s0 := by
            obtain ⟨s0', deps0', hax0', hs0', _⟩ := hregSpec (regEntries.get k0) (List.get_mem regEntries k0)
            rw [hgk0] at hax0'
            have hEq := Option.some.inj (hax0'.symm.trans haxPos)
            cases hEq; exact hs0'
          let varOfK : ∀ (k : Fin regEntries.length) (s' : MM0Sort T),
              Var ((regEntries.get k).2.1.map fun p => p.1.1) s' → Nat :=
            fun k s' v => invExt s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v))
          have hregCur : ∀ m : B.Names, regOf m < ctxCur.length ∧
              ctxCur[regOf m]? = some (Binder.regular (B.arity m).2.val ∅) ∧
              regMap (regOf m) = some ⟨m, []⟩ := by
            intro m
            obtain ⟨hm1, hm2, hm3⟩ := hregExt m
            refine ⟨Nat.lt_of_lt_of_le hm1 hleCur, ?_, hm3⟩
            rw [hprefCur _ hm1]; exact hm2
          have hvarCur : ∀ (s' : MM0Sort T) (v : Var ((regEntries.get k0).2.1.map fun p => p.1.1) s'),
              varOfK k0 s' v < ctxCur.length ∧
              ctxCur[varOfK k0 s' v]? = some (Binder.bound s'.val) := by
            intro s' v
            obtain ⟨hc, hlt⟩ := hinvExtCtx s' (r s' (listVarRen (S := mm0Sig T) (regEntries.get k0).2.1 s' v))
            exact ⟨Nat.lt_of_lt_of_le hlt hleCur, by rw [hprefCur _ hlt]; exact hc⟩
          let enc0 := encodeTerm regOf (varOfK k0) ctxCur.length (σF k0)
          have hspec0 := encodeTerm_spec hbnf hGroundArity regOf (σF k0) ctxCur (varOfK k0)
            hwfCur hregCur hvarCur
          have hds0Allow : ∀ d ∈ enc0.2, DummyAllowedVal T d := hspec0.1
          have hty0 : Preterm.HasType T.termSignature (ctxCur ++ enc0.2.map Binder.bound) enc0.1 []
              (regEntries.get k0).2.2.val :=
            hspec0.2.1
          have hocc0 := hspec0.2.2.1
          have hwfNext : Context.WellFormed T.sortSignature (ctxCur ++ enc0.2.map Binder.bound) :=
            context_wf_append_dummies hwfCur hds0Allow
          let ⟨argsRest, dsRest, ⟨hlenRest, hdsAllowRest, hfitsRest, hbdRest, hregRest⟩⟩ :=
            buildAxiomArgs hbnf hGroundArity regOf assign r invExt regEntries hregFst hregSpec
              σF ctx_ext hregExt hinvExtCtx (pos + 1) rem (ctxCur ++ enc0.2.map Binder.bound)
              hdropNext hwfNext (by simp; omega)
              (fun i hi => by
                rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi hleCur)]
                exact hprefCur i hi)
          have hctxEq : ctxCur ++ (enc0.2 ++ dsRest).map Binder.bound =
              (ctxCur ++ enc0.2.map Binder.bound) ++ dsRest.map Binder.bound := by
            simp [List.map_append, List.append_assoc]
          Sigma.mk (enc0.1 :: argsRest) (Sigma.mk (enc0.2 ++ dsRest) ⟨
            congrArg Nat.succ hlenRest,
            fun d hd => by
              rcases List.mem_append.mp hd with h1 | h2
              · exact hds0Allow d h1
              · exact hdsAllowRest d h2,
            .cons (.regular (by
              rw [hctxEq]
              have hty0' := hty0.weakenContext (dsRest.map Binder.bound)
              exact hs0' ▸ hty0')) (hctxEq ▸ hfitsRest),
            fun off u s' hoff hu hrem => by
              cases off with
              | zero => simp at hrem
              | succ off => exact hbdRest off u s' (by simpa using hoff) (by omega) hrem,
            fun off j k hoff hj hfindK => by
              cases off with
              | zero =>
                  simp only [Nat.add_zero] at hj; subst hj
                  have hkEq : k = k0 := Option.some.inj (hfindK.symm.trans hfind0)
                  subst hkEq
                  refine ⟨enc0.1, rfl, ?_, fun {Γ'} env' ρ' hv' hr' => hspec0.2.2.2 env' ρ' hv' hr'⟩
                  intro y hy
                  rcases hocc0 y hy with h1 | h2 | ⟨h3, h4⟩
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2)
                  · change y < ctxCur.length + enc0.2.length at h4
                    exact Or.inr (Or.inr ⟨by omega, by simp only [List.length_append]; omega⟩)
              | succ off =>
                  obtain ⟨a_j, ha_j, hoccJ, hreadJ⟩ :=
                    hregRest off j k (by simpa using hoff) (by omega) hfindK
                  refine ⟨a_j, ha_j, ?_, hreadJ⟩
                  intro y hy
                  rcases hoccJ y hy with h1 | h2 | ⟨h3, h4⟩
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2)
                  · simp only [List.length_append, List.length_map] at h4 ⊢
                    exact Or.inr (Or.inr ⟨h3, by omega⟩)⟩)

/-- Build an `AlphaDerivList` from an indexed family of `AlphaDeriv`s by structural recursion. -/
def alphaDerivListOfIdx {T : Theory} {ctx : Context} {hyps : List Preterm} :
    (es : List Preterm) → (∀ (k : Nat) (hk : k < es.length), AlphaDeriv T ctx hyps (es[k]'hk)) →
    AlphaDerivList T ctx hyps es
  | [], _ => .nil
  | _ :: es, f =>
      .cons (f 0 (Nat.zero_lt_succ _))
        (alphaDerivListOfIdx es (fun k hk => f (k + 1) (Nat.succ_lt_succ hk)))

/-- Unpack the sole argument of a unary judgment's `Args`. -/
def unconsArg {S : Signature} {Γ : Ctx S} {s : S.Srt} : Args S [([], s)] Γ → Term S Γ s
  | .cons u .nil => u

/-! ## Section 4: Computable extraction `DerivFrom → AlphaDeriv` -/

/-- Recursive `Type`-valued extraction from any closed `DerivFrom` tree in
`withHypotheses (mm0Presentation T) B hypsJ` to `AlphaDeriv`. -/
def derivFromToAlphaDerivAux {T : Theory} (hwf : tableWF T = true)
    (hbnf : binderSortsNonFree T = true)
    {ctx : Context} (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType T.termSignature ctx h [] s)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {j' : Judgment (S := signature (mm0Sig T) B.arity) (mm0JudgeArity T)
        (emptyFrame (signature (mm0Sig T) B.arity))}
    (d : DerivFrom (withHypotheses (mm0Presentation T) B hypsJ)
        (emptyFrame (signature (mm0Sig T) B.arity)) (fun _ => PEmpty) j') :
      ∀ (hd : MM0Head T) (Δ_cur : Ctx (mm0Sig T))
        (t : Term (signature (mm0Sig T) B.arity) (Δ_cur ++ Γ) hd.val),
        j' = freezeJudgment ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ →
        ∀ (ds_ext : List Nat) (Γ_ext : Ctx (mm0Sig T)) (env_ext : VarEnv (mm0Sig T) Γ_ext)
          (invExt : ∀ s' : MM0Sort T, Var Γ_ext s' → Nat)
          (w_ext : Ren (mm0Sig T) Γ Γ_ext)
          (r : Ren (mm0Sig T) (Δ_cur ++ Γ) Γ_ext),
          (∀ s' v, env_ext (invExt s' v) = some ⟨s', v⟩) →
          (∀ d ∈ ds_ext, DummyAllowedVal T d) →
          Context.WellFormed T.sortSignature (ctx ++ ds_ext.map Binder.bound) →
          CtxReading T (ctx ++ ds_ext.map Binder.bound) Γ_ext env_ext B regMap →
          (∀ e0 s0 t0, Preterm.VarsBelow ctx.length e0 → ReadsTerm regMap env e0 s0 t0 →
            ReadsTerm regMap env_ext e0 s0 (rename (S := signature (mm0Sig T) B.arity) w_ext t0)) →
          (∀ s₁ s₂ (v₁ : Var (Δ_cur ++ Γ) s₁) (v₂ : Var (Δ_cur ++ Γ) s₂),
            sameVar (r s₁ v₁) (r s₂ v₂) = true → sameVar v₁ v₂ = true) →
          (∀ s (v : Var Γ s), r s (weakenBy (S := mm0Sig T) Δ_cur s v) = w_ext s v) →
          ∀ (e : Preterm),
            Preterm.HasType T.termSignature (ctx ++ ds_ext.map Binder.bound) e [] hd.val.val →
            ReadsTerm regMap env_ext e hd.val (rename (S := signature (mm0Sig T) B.arity) r t) →
            AlphaDeriv T (ctx ++ ds_ext.map Binder.bound) hyps e :=
  match d with
  | .prem hp => PEmpty.elim hp
  | .rule site τ prems =>
    let ih : (p : Fin ((withHypotheses (mm0Presentation T) B hypsJ).rule site).premises.length) →
        ∀ (hd : MM0Head T) (Δ_cur : Ctx (mm0Sig T))
          (t : Term (signature (mm0Sig T) B.arity) (Δ_cur ++ Γ) hd.val),
          (((withHypotheses (mm0Presentation T) B hypsJ).rule site).premises.get p).instantiate τ =
            freezeJudgment ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ →
          ∀ (ds_ext : List Nat) (Γ_ext : Ctx (mm0Sig T)) (env_ext : VarEnv (mm0Sig T) Γ_ext)
            (invExt : ∀ s' : MM0Sort T, Var Γ_ext s' → Nat)
            (w_ext : Ren (mm0Sig T) Γ Γ_ext)
            (r : Ren (mm0Sig T) (Δ_cur ++ Γ) Γ_ext),
            (∀ s' v, env_ext (invExt s' v) = some ⟨s', v⟩) →
            (∀ d ∈ ds_ext, DummyAllowedVal T d) →
            Context.WellFormed T.sortSignature (ctx ++ ds_ext.map Binder.bound) →
            CtxReading T (ctx ++ ds_ext.map Binder.bound) Γ_ext env_ext B regMap →
            (∀ e0 s0 t0, Preterm.VarsBelow ctx.length e0 → ReadsTerm regMap env e0 s0 t0 →
              ReadsTerm regMap env_ext e0 s0 (rename (S := signature (mm0Sig T) B.arity) w_ext t0)) →
            (∀ s₁ s₂ (v₁ : Var (Δ_cur ++ Γ) s₁) (v₂ : Var (Δ_cur ++ Γ) s₂),
              sameVar (r s₁ v₁) (r s₂ v₂) = true → sameVar v₁ v₂ = true) →
            (∀ s (v : Var Γ s), r s (weakenBy (S := mm0Sig T) Δ_cur s v) = w_ext s v) →
            ∀ (e : Preterm),
              Preterm.HasType T.termSignature (ctx ++ ds_ext.map Binder.bound) e [] hd.val.val →
              ReadsTerm regMap env_ext e hd.val (rename (S := signature (mm0Sig T) B.arity) r t) →
              AlphaDeriv T (ctx ++ ds_ext.map Binder.bound) hyps e :=
      fun p => derivFromToAlphaDerivAux hwf hbnf hground hcr hbij hGroundArity regOf hregOf
        hhypsBelow hhypsTyped hhypsFA (prems p)
    match site, τ, ih with
    | .inr (finIdx, Δ_hyp), τ, _ =>
      fun hd Δ_cur t hjEq ds_ext Γ_ext env_ext _ w_ext r _ _ hwf_ext hcr_ext
          hweak_ext _ hr_tail e hty_e hread_e =>
        have hlen : hyps.length = hypsJ.length := hhypsFA.length_eq
        have hltH : finIdx.val < hyps.length := by omega
        have hα : AlphaEq T (ctx ++ ds_ext.map Binder.bound) (hyps[finIdx.val]'hltH) e := by
          have hpair := (List.forall₂_iff_get.mp hhypsFA).2 finIdx.val hltH finIdx.isLt
          obtain ⟨tH, hjH, hreadH⟩ := hpair
          have hconclEmpty :
              ((withHypotheses (mm0Presentation T) B hypsJ).rule (.inr (finIdx, Δ_hyp))).conclusion.instantiate τ =
                weakenJudgment (S := signature (mm0Sig T) B.arity) Δ_hyp (freezeJudgment (hypsJ.get finIdx)) := by
            change (weakenJudgment (S := signature (mm0Sig T) B.arity) Δ_hyp
              (freezeJudgment (hypsJ.get finIdx))).instantiate τ = _
            cases hypsJ.get finIdx with
            | mk hd0 ctx0 args0 =>
                simp only [weakenJudgment, freezeJudgment, Judgment.instantiate]
                congr 1
                have hrenEq : weakenBy (S := signature (mm0Sig T) B.arity) (Γ := ctx0) Δ_hyp =
                    weakenBy (S := mm0Sig T) (Γ := ctx0) Δ_hyp :=
                  funext fun s' => funext fun v => weakenBy_sig (Γ := ctx0) Δ_hyp s' v
                rw [hrenEq, ← freezeArgs_rename (B := B)]
                exact instantiateArgs_freezeArgs_empty τ
                  (renameArgs (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_hyp) args0)
          rw [hconclEmpty] at hjEq
          have hwEq := weakenJudgment_freeze_of_eq (B := B) Δ_hyp hjH
          change weakenJudgment (S := signature (mm0Sig T) B.arity) Δ_hyp (freezeJudgment (hypsJ.get finIdx)) = _ at hwEq
          rw [hwEq] at hjEq
          have hunf :
              (⟨(hypsJ.get finIdx).head, Δ_hyp ++ Γ,
                Args.cons (bs := []) (rename (S := signature (mm0Sig T) B.arity) (weakenBy Δ_hyp) tH) Args.nil⟩ :
                Judgment (mm0JudgeArity T) B) =
              ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
            have := congrArg (unfreezeJudgment (B := B)) hjEq
            simpa [unfreezeJudgment_freezeJudgment] using this
          have hhdEq : (hypsJ.get finIdx).head = hd := congrArg Judgment.head hunf
          have hctxEq : Δ_hyp ++ Γ = Δ_cur ++ Γ := congrArg Judgment.context hunf
          have hΔEq : Δ_hyp = Δ_cur := (List.append_left_inj Γ).mp hctxEq
          subst hΔEq
          have htEq :
              (hhdEq ▸ rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_hyp) tH) = t := by
            have hgen : ∀ {h1 h2 : MM0Head T} (hh : h1 = h2)
                (u₁ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h1.val)
                (u₂ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h2.val),
                (⟨h1, Δ_hyp ++ Γ, Args.cons (bs := []) u₁ Args.nil⟩ : Judgment (mm0JudgeArity T) B) =
                  ⟨h2, Δ_hyp ++ Γ, Args.cons (bs := []) u₂ Args.nil⟩ →
                (hh ▸ u₁) = u₂ := by
              intro _ _ hh _ _ heq; subst hh; cases heq; rfl
            exact hgen hhdEq _ t hunf
          have hreadHypExt : ReadsTerm regMap env_ext (hyps[finIdx.val]'hltH) hd.val
              (rename (S := signature (mm0Sig T) B.arity) r t) := by
            have h1 := hweak_ext (hyps[finIdx.val]'hltH) (hypsJ.get finIdx).head.val tH
              (hhypsBelow _ (List.getElem_mem hltH)) hreadH
            have hrenEq :
                rename (S := signature (mm0Sig T) B.arity) r
                  (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_hyp) tH) =
                rename (S := signature (mm0Sig T) B.arity) w_ext tH :=
              (rename_comp (S := signature (mm0Sig T) B.arity)
                (weakenBy (S := mm0Sig T) Δ_hyp) r tH).trans
                (congrArg (fun fn => rename (S := signature (mm0Sig T) B.arity) fn tH)
                  (funext fun s' => funext fun v => hr_tail s' v))
            have hgen : ∀ {h1 h2 : MM0Head T} (hh : h1 = h2)
                (u₁ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h1.val)
                (u₂ : Term (signature (mm0Sig T) B.arity) (Δ_hyp ++ Γ) h2.val),
                (hh ▸ u₁) = u₂ →
                ReadsTerm regMap env_ext (hyps[finIdx.val]'hltH) h1.val (rename (S := signature (mm0Sig T) B.arity) r u₁) →
                ReadsTerm regMap env_ext (hyps[finIdx.val]'hltH) h2.val (rename (S := signature (mm0Sig T) B.arity) r u₂) := by
              intro _ _ hh _ _ heq hr; subst hh; exact heq ▸ hr
            exact hgen hhdEq _ t htEq (hrenEq.symm ▸ h1)
          have htyHyp : Preterm.HasType T.termSignature (ctx ++ ds_ext.map Binder.bound)
              (hyps[finIdx.val]'hltH) [] hd.val.val := by
            obtain ⟨sH, htH⟩ := hhypsTyped _ (List.getElem_mem hltH)
            have htH' := htH.weakenContext (ds_ext.map Binder.bound)
            obtain ⟨msH, _, hmsH, hreadH'⟩ := ReadsTerm.of_hasType hwf hwf_ext hcr_ext htH'
            obtain ⟨hmsEq, _⟩ := hreadHypExt.deterministic hreadH'
            have hsEq : sH = hd.val.val := ((congrArg Subtype.val hmsEq).trans hmsH).symm
            exact hsEq ▸ htH'
          exact (alphaEq_iff_readTerm_eq hwf hwf_ext hcr_ext hbij htyHyp hty_e).mpr
            ⟨hd.val, rename (S := signature (mm0Sig T) B.arity) r t, hreadHypExt, hread_e⟩
        .alpha hα (.hyp finIdx.val hltH)
    | .inl (.dummySite Γ_d s_d hallow_d hd_d), τ, ih =>
      fun hd Δ_cur t hjEq ds_ext Γ_ext env_ext invExt w_ext r hinvExt hdsAllow hwf_ext hcr_ext
          hweak_ext hr_inj hr_tail e hty_e hread_e =>
        let σ : Assignment ((mm0Presentation T).rule (.dummySite Γ_d s_d hallow_d hd_d)).frame.arity B.arity :=
          fun k => unfreezeTerm (τ k)
        have hτ : τ = fun k => freezeTerm (σ k) := by
          funext k; exact (freezeTerm_unfreezeTerm (τ k)).symm
        have hconclUnf :
            ((mm0Presentation T).rule (.dummySite Γ_d s_d hallow_d hd_d)).conclusion.instantiate σ =
              ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
          rw [hτ] at hjEq
          have hinstLift := instantiate_liftRuleJudgment (B := B) σ
            ((mm0Presentation T).rule (.dummySite Γ_d s_d hallow_d hd_d)).conclusion
          have hj2 : freezeJudgment (((mm0Presentation T).rule (.dummySite Γ_d s_d hallow_d hd_d)).conclusion.instantiate σ) =
              freezeJudgment ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ :=
            hinstLift.symm.trans hjEq
          have := congrArg (unfreezeJudgment (B := B)) hj2
          simpa [unfreezeJudgment_freezeJudgment] using this
        have hgenInst : instantiate (S := mm0Sig T)
            (source := (dummyRule T Γ_d s_d hd_d).frame.arity) (target := B.arity) σ
            (generator (S := mm0Sig T) (declaration := (dummyRule T Γ_d s_d hd_d).frame.arity) ()) = σ () :=
          instantiate_generator (S := mm0Sig T) (source := (dummyRule T Γ_d s_d hd_d).frame.arity)
            (target := B.arity) σ ()
        have hhdEq : hd_d = hd := by
          have := congrArg Judgment.head hconclUnf
          simpa [mm0Presentation, dummyRule, Judgment.instantiate] using this
        have hΓEq : Γ_d = Δ_cur ++ Γ := by
          have := congrArg Judgment.context hconclUnf
          simpa [mm0Presentation, dummyRule, Judgment.instantiate] using this
        have hσEq : σ () = (hhdEq ▸ hΓEq ▸ t) := by
          subst hhdEq; subst hΓEq
          simp only [mm0Presentation, dummyRule, Judgment.instantiate] at hconclUnf
          cases hconclUnf
          exact hgenInst.symm
        have hpremInst :
            ((((withHypotheses (mm0Presentation T) B hypsJ).rule
                (.inl (.dummySite Γ_d s_d hallow_d hd_d))).premises.get ⟨0, by simp [withHypotheses, liftRule, mm0Presentation, dummyRule]⟩).instantiate τ) =
              freezeJudgment ⟨hd, ((s_d : (mm0Sig T).Srt) :: Δ_cur : Ctx (mm0Sig T)) ++ Γ,
                Args.cons (bs := []) (weaken (S := signature (mm0Sig T) B.arity) (t := s_d) t) Args.nil⟩ := by
          subst hhdEq; subst hΓEq
          rw [hτ]
          let prem0 : Judgment (mm0JudgeArity T) (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame :=
            ⟨hd_d, (s_d : (mm0Sig T).Srt) :: (Δ_cur ++ Γ),
              Args.cons (bs := []) (weaken (S := signature (mm0Sig T) (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity)
                (t := s_d) (generator (S := mm0Sig T)
                  (declaration := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) ())) Args.nil⟩
          refine (instantiate_liftRuleJudgment (B := B) σ prem0).trans ?_
          apply congrArg freezeJudgment
          simp only [mm0Presentation, dummyRule, Judgment.instantiate]
          have hwk : instantiate (S := mm0Sig T)
              (source := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) (target := B.arity) σ
              (weaken (S := signature (mm0Sig T) (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity)
                (t := s_d) (generator (S := mm0Sig T)
                  (declaration := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) ())) =
              weaken (S := signature (mm0Sig T) B.arity) (t := s_d) t :=
            (instantiate_rename (S := mm0Sig T) σ
              (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v)
              (generator (S := mm0Sig T)
                (declaration := (dummyRule T (Δ_cur ++ Γ) s_d hd_d).frame.arity) ())).trans
              (congrArg (rename (S := signature (mm0Sig T) B.arity)
                (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v))
                (hgenInst.trans hσEq))
          exact congrArg (fun x => Judgment.mk (arity := mm0JudgeArity T) (F := B)
            hd_d (((s_d : (mm0Sig T).Srt) :: Δ_cur : Ctx (mm0Sig T)) ++ Γ)
            (Args.cons (bs := []) x Args.nil)) hwk
        let ctx_ext := ctx ++ ds_ext.map Binder.bound
        have hwf_next : Context.WellFormed T.sortSignature (ctx_ext ++ [Binder.bound s_d.val]) := by
          obtain ⟨info_d, hinfo_d, hns_d, _⟩ := hallow_d
          exact context_wf_append_bound hwf_ext hinfo_d hns_d
        have hcr_next := ctxReading_append_bound hwf_ext hcr_ext s_d rfl
        have hctxAppEq : ctx ++ (ds_ext ++ [s_d.val]).map Binder.bound = ctx_ext ++ [Binder.bound s_d.val] := by
          simp [ctx_ext, List.map_append, List.append_assoc]
        let invNext : ∀ s' : MM0Sort T, Var ((s_d : (mm0Sig T).Srt) :: Γ_ext) s' → Nat := fun s' v =>
          match v with
          | .zero => ctx_ext.length
          | .succ v' => invExt s' v'
        have hinvNext : ∀ s' v,
            VarEnv.cons (S := mm0Sig T) ctx_ext.length s_d env_ext (invNext s' v) = some ⟨s', v⟩ := by
          intro s' v
          cases v with
          | zero => simp [invNext, VarEnv.cons]; rfl
          | succ v' =>
              have hlt : invExt s' v' < ctx_ext.length :=
                (List.getElem?_eq_some_iff.mp (hcr_ext.env_some_bound (invExt s' v') s' v' (hinvExt s' v'))).1
              have hne : invExt s' v' ≠ ctx_ext.length := by omega
              simp [invNext, VarEnv.cons, hne, hinvExt s' v']; rfl
        let dNext : AlphaDeriv T (ctx ++ (ds_ext ++ [s_d.val]).map Binder.bound) hyps e :=
          ih ⟨0, by simp [withHypotheses, liftRule, mm0Presentation, dummyRule]⟩
            hd ((s_d : (mm0Sig T).Srt) :: Δ_cur)
            (weaken (S := signature (mm0Sig T) B.arity) (t := s_d) t) hpremInst
            (ds_ext ++ [s_d.val]) ((s_d : (mm0Sig T).Srt) :: Γ_ext)
            (VarEnv.cons (S := mm0Sig T) ctx_ext.length s_d env_ext)
            invNext
            (fun s' v => Var.succ (t := (s_d : (mm0Sig T).Srt)) (w_ext s' v))
            (liftRen r [s_d])
            hinvNext
            (fun d hdMem => by
              rcases List.mem_append.mp hdMem with h1 | h2
              · exact hdsAllow d h1
              · rw [List.mem_singleton.mp h2]; exact hallow_d)
            (hctxAppEq.symm ▸ hwf_next)
            (hctxAppEq.symm ▸ hcr_next)
            (fun e0 s0 t0 hvb0 hread0 => by
              have h1 := hweak_ext e0 s0 t0 hvb0 hread0
              have hvb0' : Preterm.VarsBelow ctx_ext.length e0 := varsBelow_mono (by simp [ctx_ext]) hvb0
              have h2 := h1.append_bound hcr_ext hvb0' s_d
              have hcomp := rename_comp (S := signature (mm0Sig T) B.arity)
                w_ext (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v) t0
              exact hcomp ▸ h2)
            (liftRen_singleton_inj r hr_inj s_d)
            (fun s' v => by simp only [weakenBy]; exact congrArg Var.succ (hr_tail s' v))
            e
            (hctxAppEq.symm ▸ hty_e.weakenContext [Binder.bound s_d.val])
            (by
              have hreadE' := hread_e.append_bound hcr_ext hty_e.varsBelow s_d
              have hcomp :
                  weaken (S := signature (mm0Sig T) B.arity) (t := (s_d : (mm0Sig T).Srt))
                    (rename (S := signature (mm0Sig T) B.arity) r t) =
                  rename (S := signature (mm0Sig T) B.arity) (liftRen r [s_d])
                    (weaken (S := signature (mm0Sig T) B.arity) (t := (s_d : (mm0Sig T).Srt)) t) :=
                (rename_comp (S := signature (mm0Sig T) B.arity) r
                  (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v) t).trans
                  (rename_comp (S := signature (mm0Sig T) B.arity)
                    (fun _ v => Var.succ (t := (s_d : (mm0Sig T).Srt)) v) (liftRen r [s_d]) t).symm
              rw [hcomp] at hreadE'
              exact hreadE')
        .dummy s_d.val hallow_d hty_e.varsBelow (hctxAppEq ▸ dNext)
    | .inl (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk), τ, ih =>
      fun hd Δ_cur t hjEq ds_ext Γ_ext env_ext invExt w_ext r hinvExt hdsAllow hwf_ext hcr_ext
          hweak_ext hr_inj hr_tail e hty_e hread_e =>
        have haxAdm := tableWF_thm hwf hfound
        have hruleEq : axiomRule? T ax Γ_ax assign.bMap hHead =
            some ((axiomRule? T ax Γ_ax assign.bMap hHead).get ruleOk) :=
          (Option.some_get ruleOk).symm
        match hregEntries : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ_ax assign.bMap) with
        | none => False.elim (by
            obtain ⟨re', hre', _⟩ := axiomRule?_eq_some_inv hruleEq
            rw [hregEntries] at hre'; cases hre')
        | some regEntries =>
            have hinv := axiomRule?_eq_some_inv hruleEq
            have hinvMatched :
                let F : Frame (mm0Sig T) :=
                  ⟨Fin regEntries.length,
                   fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
                let env0 : VarEnv (mm0Sig T) Γ_ax := fun i =>
                  if i < ax.arguments.length then assign.bMap.lookup i
                  else (ctxVars Γ_ax)[i - ax.arguments.length]?
                let regMapF : RegMap T F := fun j =>
                  match regEntries.findFinIdx? (fun e => e.1 == j) with
                  | none => none
                  | some k =>
                      let allowed := (regEntries.get k).2.1
                      let depIdxs := allowed.map fun (v, pos) =>
                        match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
                        | some (u, _) => u
                        | none => ax.arguments.length + pos
                      some ⟨k, depIdxs⟩
                ∃ (tC : Term (signature (mm0Sig T) F.arity) Γ_ax hHead.val)
                  (premsF : List (Judgment (mm0JudgeArity T) F)),
                  (mm0Presentation T).rule (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk) =
                    ⟨F, premsF, ⟨hHead, Γ_ax, .cons tC .nil⟩⟩ ∧
                  ReadsTerm regMapF env0 ax.conclusion hHead.val tC ∧
                  List.Forall₂
                    (fun (pJ : Judgment (mm0JudgeArity T) F) (hyp : Preterm) =>
                      ∃ (tH : Term (signature (mm0Sig T) F.arity) Γ_ax pJ.head.val),
                        pJ = ⟨pJ.head, Γ_ax, .cons tH .nil⟩ ∧ ReadsTerm regMapF env0 hyp pJ.head.val tH)
                    premsF ax.hypotheses := by
              obtain ⟨re', hre', tC, premsF, hdef, hrc, hpf⟩ := hinv
              have heq : re' = regEntries := Option.some.inj (hre'.symm.trans hregEntries)
              subst heq
              exact ⟨tC, premsF, hdef, hrc, hpf⟩
            let σ : Assignment ((mm0Presentation T).rule
                (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk)).frame.arity B.arity :=
              fun k => unfreezeTerm (τ k)
            have hτ : τ = fun k => freezeTerm (σ k) := by
              funext k; exact (freezeTerm_unfreezeTerm (τ k)).symm
            have hconclUnf :
                ((mm0Presentation T).rule
                  (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk)).conclusion.instantiate σ =
                  ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
              rw [hτ] at hjEq
              have hinstLift := instantiate_liftRuleJudgment (B := B) σ
                ((mm0Presentation T).rule (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk)).conclusion
              have hj2 : freezeJudgment (((mm0Presentation T).rule
                  (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk)).conclusion.instantiate σ) =
                  freezeJudgment ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ :=
                hinstLift.symm.trans hjEq
              have := congrArg (unfreezeJudgment (B := B)) hj2
              simpa [unfreezeJudgment_freezeJudgment] using this
            let F : Frame (mm0Sig T) :=
              ⟨Fin regEntries.length,
               fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩
            have hFrameEq :
                ((mm0Presentation T).rule
                  (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk)).frame = F := by
              obtain ⟨_, _, hdef, _, _⟩ := hinvMatched
              exact congrArg ContextualInference.frame hdef
            let σF : Assignment F.arity B.arity := hFrameEq ▸ σ
            have hhdEq : hHead = hd := by
              obtain ⟨tC, premsF, hdef, _, _⟩ := hinvMatched
              have h1 := congrArg Judgment.head hconclUnf
              simp only [Judgment.instantiate] at h1
              rw [hdef] at h1; exact h1
            have hΓEq : Γ_ax = Δ_cur ++ Γ := by
              obtain ⟨tC, premsF, hdef, _, _⟩ := hinvMatched
              have h1 := congrArg Judgment.context hconclUnf
              simp only [Judgment.instantiate] at h1
              rw [hdef] at h1; exact h1
            have hregFstSpec :
                regEntries.map Prod.fst = regularPositions ax.arguments ∧
                ∀ e ∈ regEntries, ∃ s deps, ax.arguments[e.1]? = some (Binder.regular s deps) ∧
                  e.2.2.val = s ∧
                  e.2.1 = allowedVarsIdx (S := mm0Sig T)
                    ((boundPositions ax.arguments).filterMap fun u =>
                      if u ∈ deps then none else assign.bMap.lookup u) := by
              obtain ⟨re', hre', hfst', hspec'⟩ :=
                mapM_axRegEntries_of_wf haxAdm.context assign.bMap (regularPositions ax.arguments)
                  (fun j hj => (mem_regularPositions_iff ax.arguments j).mp hj)
              have heq : regEntries = re' := Option.some.inj (hregEntries.symm.trans hre')
              exact heq.symm ▸ ⟨hfst', hspec'⟩
            let ctx_ext := ctx ++ ds_ext.map Binder.bound
            have hregExt : ∀ m : B.Names, regOf m < ctx_ext.length ∧
                ctx_ext[regOf m]? = some (Binder.regular (B.arity m).2.val ∅) ∧
                regMap (regOf m) = some ⟨m, []⟩ := by
              intro m
              obtain ⟨hm1, hm2, hm3⟩ := hregOf m
              refine ⟨by simp [ctx_ext]; omega, ?_, hm3⟩
              simp only [ctx_ext, List.getElem?_append_left hm1]; exact hm2
            have hinvExtCtx : ∀ (s' : MM0Sort T) (v : Var Γ_ext s'),
                ctx_ext[invExt s' v]? = some (Binder.bound s'.val) ∧ invExt s' v < ctx_ext.length := by
              intro s' v
              have hc := hcr_ext.env_some_bound (invExt s' v) s' v (hinvExt s' v)
              exact ⟨hc, (List.getElem?_eq_some_iff.mp hc).1⟩
            let rAx : Ren (mm0Sig T) Γ_ax Γ_ext := fun s' v => r s' (hΓEq ▸ v)
            let ⟨args, extraDs, ⟨hargsLen, hextraAllow, hfitsArgs, hbdArgs, hregArgs⟩⟩ :=
              buildAxiomArgs hbnf hGroundArity regOf assign rAx invExt regEntries
                hregFstSpec.1 hregFstSpec.2 σF ctx_ext hregExt hinvExtCtx
                0 ax.arguments ctx_ext (by simp) hwf_ext (Nat.le_refl _) (fun _ _ => rfl)
            let ctx_big := ctx_ext ++ extraDs.map Binder.bound
            have hboundImg_inj : ∀ u₁ u₂ y,
                ((assign.bMap.lookup u₁).map fun ⟨s', v⟩ => invExt s' (rAx s' v)) = some y →
                ((assign.bMap.lookup u₂).map fun ⟨s', v⟩ => invExt s' (rAx s' v)) = some y →
                u₁ = u₂ := by
              intro u₁ u₂ y h₁ h₂
              cases hl1 : assign.bMap.lookup u₁ with
              | none => simp [hl1] at h₁
              | some sv1 =>
                  cases hl2 : assign.bMap.lookup u₂ with
                  | none => simp [hl2] at h₂
                  | some sv2 =>
                      rcases sv1 with ⟨s1, v1⟩; rcases sv2 with ⟨s2, v2⟩
                      simp only [hl1, Option.map_some, Option.some.injEq] at h₁
                      simp only [hl2, Option.map_some, Option.some.injEq] at h₂
                      have he1 := hinvExt s1 (rAx s1 v1)
                      have he2 := hinvExt s2 (rAx s2 v2)
                      rw [h₁] at he1; rw [h₂] at he2
                      have hEqSV : (⟨s1, rAx s1 v1⟩ : Σ s : MM0Sort T, Var Γ_ext s) = ⟨s2, rAx s2 v2⟩ :=
                        Option.some.inj (he1.symm.trans he2)
                      have hsameR := sameVar_of_sigma_eq_aux (S := mm0Sig T) hEqSV
                      have hsameAx : sameVar v1 v2 = true := by
                        have hcastV : ∀ {L₁ L₂ : Ctx (mm0Sig T)} (h : L₁ = L₂)
                            {sa sb : MM0Sort T} (va : Var L₁ sa) (vb : Var L₁ sb),
                            sameVar (h ▸ va) (h ▸ vb) = true → sameVar va vb = true := by
                          intro _ _ h _ _ _ _ hs; subst h; exact hs
                        exact hcastV hΓEq v1 v2 (hr_inj s1 s2 (hΓEq ▸ v1) (hΓEq ▸ v2) hsameR)
                      exact assign.inj u₁ u₂ s1 s2 v1 v2 hl1 hl2 hsameAx
            have hadmArgs : Substitution.Admissible T.termSignature ax.arguments ctx_big args := by
              refine ⟨hfitsArgs, ?_⟩
              intro entry hmem sB img hbd other hother hnotDep hhasVar
              obtain ⟨hlt1, hb1, ha1⟩ := (mem_entries_iff hargsLen entry).mp hmem
              obtain ⟨hlt2, hb2, ha2⟩ := (mem_entries_iff hargsLen other).mp hother
              have hb1Eq : ax.arguments[entry.2]? = some (Binder.bound sB) := by
                rw [List.getElem?_eq_getElem hlt1, ← hb1, congrArg Prod.fst hbd]
              obtain ⟨y1, hbi1, harg1⟩ := hbdArgs entry.2 entry.2 sB hlt1 (by omega) hb1Eq
              have hy1Eq : y1 = img := by
                have h1 : args[entry.2]? = some (.var img) := by
                  rw [List.getElem?_eq_getElem (hargsLen ▸ hlt1), ← ha1, congrArg Prod.snd hbd]
                cases Option.some.inj (harg1.symm.trans h1); rfl
              subst hy1Eq
              cases hb2Case : ax.arguments[other.2]'hlt2 with
              | bound s2 =>
                  have hnePos : entry.2 ≠ other.2 := by
                    intro hEq; apply hnotDep; rw [hb2, hb2Case, Binder.DependsOn]; exact hEq
                  have hb2Q : ax.arguments[other.2]? = some (Binder.bound s2) := by
                    rw [List.getElem?_eq_getElem hlt2, hb2Case]
                  obtain ⟨y2, hbi2, harg2⟩ := hbdArgs other.2 other.2 s2 hlt2 (by omega) hb2Q
                  have hotherArg : other.1.2 = .var y2 := by
                    rw [ha2]
                    have h1 : args[other.2]? = some (args[other.2]'(hargsLen ▸ hlt2)) :=
                      List.getElem?_eq_getElem (hargsLen ▸ hlt2)
                    exact Option.some.inj (h1.symm.trans harg2)
                  rw [hotherArg, Preterm.hasVar_var_iff] at hhasVar
                  rcases hhasVar with ⟨_, _, hyEq⟩ | ⟨sr, ds, hctxY2, _⟩
                  · exact hnePos (hboundImg_inj entry.2 other.2 y1 hbi1 (hyEq ▸ hbi2))
                  · cases hl2 : assign.bMap.lookup other.2 with
                    | none => simp [hl2] at hbi2
                    | some sv2 =>
                        rcases sv2 with ⟨ms2, v2⟩
                        simp only [hl2, Option.map_some, Option.some.injEq] at hbi2
                        subst y2
                        obtain ⟨hc2, hltY2⟩ := hinvExtCtx ms2 (rAx ms2 v2)
                        rw [List.getElem?_append_left hltY2, hc2] at hctxY2; cases hctxY2
              | regular sr deps =>
                  have hnotInDeps : entry.2 ∉ deps := by
                    intro hmemD; apply hnotDep; rw [hb2, hb2Case, Binder.DependsOn]; exact hmemD
                  have haxOther : ax.arguments[other.2]? = some (Binder.regular sr deps) := by
                    rw [List.getElem?_eq_getElem hlt2, hb2Case]
                  have hmemPos : other.2 ∈ regEntries.map Prod.fst := by
                    rw [hregFstSpec.1]
                    exact (mem_regularPositions_iff ax.arguments other.2).mpr ⟨sr, deps, haxOther⟩
                  obtain ⟨k, hfindK, hgk⟩ := findFinIdx?_eq_some_of_nodup hmemPos
                  obtain ⟨a_k, ha_k, hoccK, hreadK⟩ := hregArgs other.2 other.2 k hlt2 (by omega) hfindK
                  have hotherArg : other.1.2 = a_k := by
                    rw [ha2]
                    have h1 : args[other.2]? = some (args[other.2]'(hargsLen ▸ hlt2)) :=
                      List.getElem?_eq_getElem (hargsLen ▸ hlt2)
                    exact Option.some.inj (h1.symm.trans ha_k)
                  rw [hotherArg] at hhasVar
                  have hoccY1 : Preterm.Occurs y1 a_k := by
                    have hgroundBig : GroundRegular ctx_big :=
                      (hground.append_dummies ds_ext).append_dummies extraDs
                    clear hreadK hoccK hotherArg ha_k hfindK hgk hmemPos haxOther hnotInDeps hbi1 harg1 hb1Eq
                    induction a_k with
                    | term _ => cases hhasVar
                    | app f a ihf iha =>
                        cases hhasVar with
                        | function hf => exact .function (ihf hf)
                        | argument ha => exact .argument (iha ha)
                    | var z =>
                        rw [Preterm.hasVar_var_iff] at hhasVar
                        rcases hhasVar with ⟨_, _, rfl⟩ | ⟨s', ds', hzCtx, hmemZ⟩
                        · exact .var
                        · have := hgroundBig _ (List.mem_of_getElem? hzCtx) s' ds' rfl
                          subst this; simp at hmemZ
                  cases hl1 : assign.bMap.lookup entry.2 with
                  | none => simp [hl1] at hbi1
                  | some sv1 =>
                      rcases sv1 with ⟨ms1, v1⟩
                      simp only [hl1, Option.map_some, Option.some.injEq] at hbi1
                      subst y1
                      obtain ⟨hc1, hltY1⟩ := hinvExtCtx ms1 (rAx ms1 v1)
                      rcases hoccK _ hoccY1 with ⟨s', v', hvEq⟩ | ⟨m, hmEq⟩ | ⟨hge, _⟩
                      · have he1 := hinvExt ms1 (rAx ms1 v1)
                        have he2 := hinvExt s' (rAx s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v'))
                        rw [hvEq] at he1
                        have hEqSV : (⟨ms1, rAx ms1 v1⟩ : Σ s : MM0Sort T, Var Γ_ext s) =
                            ⟨s', rAx s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v')⟩ :=
                          Option.some.inj (he1.symm.trans he2)
                        have hsameR := sameVar_of_sigma_eq_aux (S := mm0Sig T) hEqSV
                        have hsameV : sameVar v1 (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v') = true := by
                          have hcastV : ∀ {L₁ L₂ : Ctx (mm0Sig T)} (h : L₁ = L₂)
                              {sa sb : MM0Sort T} (va : Var L₁ sa) (vb : Var L₁ sb),
                              sameVar (h ▸ va) (h ▸ vb) = true → sameVar va vb = true := by
                            intro _ _ h _ _ _ _ hs; subst h; exact hs
                          exact hcastV hΓEq _ _ (hr_inj _ _ _ _ hsameR)
                        obtain ⟨pos', hmemAll⟩ := listVarRen_mem (S := mm0Sig T) (regEntries.get k).2.1 s' v'
                        obtain ⟨sr', deps', haxK, _, hallowEq⟩ := hregFstSpec.2 (regEntries.get k) (List.get_mem regEntries k)
                        rw [hgk] at haxK
                        have hEqR : Binder.regular sr' deps' = Binder.regular sr deps :=
                          Option.some.inj (haxK.symm.trans haxOther)
                        cases hEqR
                        have hmemAll' : (⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v'⟩, pos') ∈
                            allowedVarsIdx (S := mm0Sig T)
                              ((boundPositions ax.arguments).filterMap fun u =>
                                if u ∈ deps then none else assign.bMap.lookup u) :=
                          Eq.mp (congrArg (fun L => (⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v'⟩, pos') ∈ L) hallowEq) hmemAll
                        rw [allowedVarsIdx] at hmemAll'
                        have hnotForbid := (List.mem_filter.mp hmemAll').2
                        simp only [Bool.not_eq_true', List.any_eq_false] at hnotForbid
                        have hforbidMem : (⟨ms1, v1⟩ : Σ s : (mm0Sig T).Srt, Var Γ_ax s) ∈
                            (boundPositions ax.arguments).filterMap (fun u =>
                              if u ∈ deps then none else assign.bMap.lookup u) := by
                          refine List.mem_filterMap.mpr ⟨entry.2, ?_, ?_⟩
                          · exact (mem_boundPositions_iff ax.arguments entry.2).mpr ⟨sB, hb1Eq⟩
                          · simp only [hnotInDeps, ↓reduceIte]; exact hl1
                        exact hnotForbid ⟨ms1, v1⟩ hforbidMem hsameV
                      · obtain ⟨hm1, hm2, _⟩ := hregOf m
                        rw [hmEq] at hc1
                        simp only [ctx_ext, List.getElem?_append_left hm1] at hc1
                        rw [hm2] at hc1; cases hc1
                      · omega
            have hconclVB : Preterm.VarsBelow args.length ax.conclusion := by
              obtain ⟨_, _, htyC, _, _⟩ := haxAdm.conclusion
              exact hargsLen.symm ▸ htyC.varsBelow
            have hhypsVB : ∀ h ∈ ax.hypotheses, Preterm.VarsBelow args.length h := by
              intro h hh
              obtain ⟨_, _, hth, _, _⟩ := haxAdm.hypotheses h hh
              exact hargsLen.symm ▸ hth.varsBelow
            let ⟨c', ⟨hc'⟩⟩ := subPreterm args ax.conclusion hconclVB
            let ⟨hs', ⟨hhs'⟩⟩ := subPretermList args ax.hypotheses hhypsVB
            let inst : TheoremInstance := ⟨hs', c'⟩
            have hinst : TheoremDecl.Instantiates T.termSignature ctx_big ax args inst :=
              ⟨hadmArgs, hhs', hc'⟩
            let appRes := appendDummyData ctx_ext.length env_ext invExt extraDs hextraAllow
            let Δ_ax := appRes.1
            let env_big := appRes.2.1
            let invBig := appRes.2.2
            have hAppSpec := appendDummyData_spec extraDs hextraAllow ctx_ext Γ_ext env_ext invExt
              hwf_ext hcr_ext hinvExt
            have hwf_big : Context.WellFormed T.sortSignature ctx_big := hAppSpec.1
            have hcr_big : CtxReading T ctx_big (Δ_ax ++ Γ_ext) env_big B regMap := hAppSpec.2.1
            have hinvBig : ∀ s' v, env_big (invBig s' v) = some ⟨s', v⟩ := hAppSpec.2.2.1
            have hweak_ax := hAppSpec.2.2.2
            let w_big : Ren (mm0Sig T) Γ (Δ_ax ++ Γ_ext) :=
              fun s' v => weakenBy (S := mm0Sig T) Δ_ax s' (w_ext s' v)
            let r_big : Ren (mm0Sig T) (Δ_cur ++ Γ) (Δ_ax ++ Γ_ext) :=
              fun s' v => weakenBy (S := mm0Sig T) Δ_ax s' (r s' v)
            let rAx_big : Ren (mm0Sig T) Γ_ax (Δ_ax ++ Γ_ext) :=
              fun s' v => weakenBy (S := mm0Sig T) Δ_ax s' (rAx s' v)
            let boundImg : Nat → Option Nat := fun u =>
              (assign.bMap.lookup u).map fun ⟨s', v⟩ => invExt s' (rAx s' v)
            let env0 : VarEnv (mm0Sig T) Γ_ax := fun i =>
              if i < ax.arguments.length then assign.bMap.lookup i
              else (ctxVars Γ_ax)[i - ax.arguments.length]?
            let regMapF : RegMap T F := fun j =>
              match regEntries.findFinIdx? (fun e => e.1 == j) with
              | none => none
              | some k =>
                  let allowed := (regEntries.get k).2.1
                  let depIdxs := allowed.map fun (v, pos) =>
                    match assign.bMap.find? (fun p => sameVar p.2.2 v.2) with
                    | some (u, _) => u
                    | none => ax.arguments.length + pos
                  some ⟨k, depIdxs⟩
            have henvBig_ext : ∀ y s' v, env_ext y = some ⟨s', v⟩ →
                env_big y = some ⟨s', weakenBy (S := mm0Sig T) Δ_ax s' v⟩ := by
              intro y s' v hy
              have hylt : y < ctx_ext.length :=
                (List.getElem?_eq_some_iff.mp (hcr_ext.env_some_bound y s' v hy)).1
              exact readsTerm_inv_bvar_var_aux (hweak_ax (.var y) s' (.var v) hylt (.bvar hy))
            have henvBig_reg : ∀ m : B.Names, env_big (regOf m) = none := by
              intro m
              obtain ⟨hm1, hm2, _⟩ := hregOf m
              have hbig : ctx_big[regOf m]? = some (Binder.regular (B.arity m).2.val ∅) := by
                simp only [ctx_big, ctx_ext]
                rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hm1]
                exact hm2
              exact hcr_big.reg_none (regOf m) _ _ hbig
            have hrelBig : EncodedEnvRel regMapF regMap σF (Substitution.ofList args)
                ax.arguments.length boundImg env0 env_big rAx_big := {
              bound_sub := fun u y hbi => by
                have hbiOrig := hbi
                simp only [boundImg] at hbi
                cases hl : assign.bMap.lookup u with
                | none => simp [hl] at hbi
                | some sv =>
                    have huMem := assign.onlyBound u (by simp [hl])
                    obtain ⟨s0, huAx⟩ := (mem_boundPositions_iff ax.arguments u).mp huMem
                    have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huAx).1
                    obtain ⟨y', hbi', hargU⟩ := hbdArgs u u s0 hult (by omega) huAx
                    have hyEq : y' = y := Option.some.inj (hbi'.symm.trans hbiOrig)
                    exact ⟨hult, by simp only [Substitution.ofList]; rw [hargU, hyEq]⟩
              bound_inj := hboundImg_inj
              env_bound := fun u sv hult hv => by
                change (if u < ax.arguments.length then assign.bMap.lookup u else _) = some sv at hv
                simp only [hult, ↓reduceIte] at hv
                rcases sv with ⟨s', v⟩
                refine ⟨invExt s' (rAx s' v), ?_, ?_⟩
                · unfold boundImg; rw [hv]; rfl
                · exact henvBig_ext (invExt s' (rAx s' v)) s' (rAx s' v) (hinvExt s' (rAx s' v))
              reg_enc := fun j k depIdxs hjlt hreg => by
                simp only [regMapF] at hreg
                cases hf : regEntries.findFinIdx? (fun e => e.1 == j) with
                | none => simp [hf] at hreg
                | some k' =>
                    simp only [hf, Option.some.injEq] at hreg
                    cases hreg
                    obtain ⟨a_j, ha_j, _, hreadJ⟩ := hregArgs j j k hjlt (by omega) hf
                    refine ⟨a_j, fun s' v => invExt s' (rAx s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v)),
                      by simpa [Substitution.ofList] using ha_j, ?_, ?_⟩
                    · intro Γ' env' ρ' hvars' hnone'
                      apply hreadJ env' ρ' hvars'
                      intro m
                      apply hnone' (regOf m)
                      · intro u hbi
                        simp only [boundImg] at hbi
                        cases hl : assign.bMap.lookup u with
                        | none => simp [hl] at hbi
                        | some sv =>
                            rcases sv with ⟨ms', v'⟩
                            simp only [hl, Option.map_some, Option.some.injEq] at hbi
                            obtain ⟨hc', _⟩ := hinvExtCtx ms' (rAx ms' v')
                            obtain ⟨hm1, hm2, _⟩ := hregOf m
                            rw [hbi] at hc'
                            simp only [ctx_ext, List.getElem?_append_left hm1] at hc'
                            rw [hm2] at hc'; cases hc'
                      · exact henvBig_reg m
                    · intro p s' v hcv
                      have hlenAl : (regEntries.get k).2.1.length = (F.arity k).1.length :=
                        (List.length_map _).symm
                      have hplt : p < (regEntries.get k).2.1.length := by
                        have h1 := (List.getElem?_eq_some_iff.mp hcv).1
                        rw [ctxVars_length] at h1
                        exact hlenAl.symm ▸ h1
                      rcases hget : (regEntries.get k).2.1[p]'hplt with ⟨sv, pos⟩
                      have hget? : (regEntries.get k).2.1[p]? = some (sv, pos) := by
                        rw [List.getElem?_eq_getElem hplt, hget]
                      have hsvEq : (⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v⟩ :
                          Σ s : MM0Sort T, Var Γ_ax s) = sv :=
                        listVarRen_ctxVars_get (S := mm0Sig T) (regEntries.get k).2.1 p s' v sv pos hget? hcv
                      cases hfind : assign.bMap.find? (fun q => sameVar q.2.2 sv.2) with
                      | some qu =>
                          rcases qu with ⟨u, ⟨su, vu⟩⟩
                          have hsame : sameVar vu sv.2 = true :=
                            List.find?_some (p := fun q : Nat × (Σ s : MM0Sort T, Var Γ_ax s) =>
                              sameVar q.2.2 sv.2) hfind
                          have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfind
                          have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := lookup_of_mem_nodup assign.nodup hmemU
                          have huMem := assign.onlyBound u (by simp [hlkU])
                          obtain ⟨_, huAx⟩ := (mem_boundPositions_iff ax.arguments u).mp huMem
                          have hult : u < ax.arguments.length := (List.getElem?_eq_some_iff.mp huAx).1
                          obtain ⟨hsuEq, hheq⟩ := sameVar_eq hsame
                          have hsvU : (⟨su, vu⟩ : Σ s : MM0Sort T, Var Γ_ax s) = sv := by
                            rcases sv with ⟨sv1, sv2⟩
                            dsimp only at hsuEq hheq; subst hsuEq; cases hheq; rfl
                          have heqBoth : (⟨su, vu⟩ : Σ s : MM0Sort T, Var Γ_ax s) =
                              ⟨s', listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v⟩ :=
                            hsvU.trans hsvEq.symm
                          refine ⟨u, ?_, Or.inl ⟨u, rfl, hult, ?_⟩⟩
                          · rw [List.getElem?_map, hget?]; simp [hfind]
                          · simp only [boundImg, hlkU, Option.map_some]
                            cases heqBoth; rfl
                      | none =>
                          refine ⟨ax.arguments.length + pos, ?_, Or.inr ⟨Nat.le_add_right _ _, ?_, ?_⟩⟩
                          · rw [List.getElem?_map, hget?]; simp [hfind]
                          · intro u hbi
                            simp only [boundImg] at hbi
                            cases hlu : assign.bMap.lookup u with
                            | none => simp [hlu] at hbi
                            | some svu =>
                                rcases svu with ⟨su, vu⟩
                                simp only [hlu, Option.map_some, Option.some.injEq] at hbi
                                have he1 := hinvExt su (rAx su vu)
                                have he2 := hinvExt s' (rAx s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v))
                                rw [hbi] at he1
                                have hEqSV : (⟨su, rAx su vu⟩ : Σ s : MM0Sort T, Var Γ_ext s) =
                                    ⟨s', rAx s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v)⟩ :=
                                  Option.some.inj (he1.symm.trans he2)
                                have hsameR := sameVar_of_sigma_eq_aux (S := mm0Sig T) hEqSV
                                have hsameV : sameVar vu (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v) = true := by
                                  have hcastV : ∀ {L₁ L₂ : Ctx (mm0Sig T)} (h : L₁ = L₂)
                                      {sa sb : MM0Sort T} (va : Var L₁ sa) (vb : Var L₁ sb),
                                      sameVar (h ▸ va) (h ▸ vb) = true → sameVar va vb = true := by
                                    intro _ _ h _ _ _ _ hs; subst h; exact hs
                                  exact hcastV hΓEq _ _ (hr_inj _ _ _ _ hsameR)
                                have hsameSv : sameVar vu sv.2 = true := by rw [← hsvEq]; exact hsameV
                                have hmemU := list_lookup_mem hlu
                                have hfalse := List.find?_eq_none.mp hfind (u, ⟨su, vu⟩) hmemU
                                simp [hsameSv] at hfalse
                          · intro sv0 hfd
                            simp only [env0, Nat.not_lt.mpr (Nat.le_add_right ax.arguments.length pos),
                              ↓reduceIte, Nat.add_sub_cancel_left] at hfd
                            obtain ⟨_, _, _, _, hallowEq⟩ := hregFstSpec.2 (regEntries.get k) (List.get_mem regEntries k)
                            have hmemAll : (sv, pos) ∈ (regEntries.get k).2.1 := List.mem_of_getElem? hget?
                            rw [hallowEq, allowedVarsIdx] at hmemAll
                            have hctxPos : (ctxVars Γ_ax)[pos]? = some sv :=
                              List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hmemAll).1
                            have hsv0Eq : sv0 = sv := Option.some.inj (hfd.symm.trans hctxPos)
                            subst hsv0Eq
                            cases hsvEq
                            exact henvBig_ext _ s'
                              (rAx s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v))
                              (hinvExt s' (rAx s' (listVarRen (S := mm0Sig T) (regEntries.get k).2.1 s' v)))
            }
            have hboundFormal : ∀ u s0, ax.arguments[u]? = some (Binder.bound s0) → ∃ y, boundImg u = some y := by
              intro u s0 hu
              obtain ⟨ms, v, hlk, _⟩ := assign.covers u ((mem_boundPositions_iff ax.arguments u).mp
                ((mem_boundPositions_iff ax.arguments u).mpr ⟨s0, hu⟩) |> fun _ =>
                  (mem_boundPositions_iff ax.arguments u).mpr ⟨s0, hu⟩)
              exact ⟨invExt ms (rAx ms v), by simp [boundImg, hlk]⟩
            have hctxBigEq : ctx ++ (ds_ext ++ extraDs).map Binder.bound = ctx_big := by
              simp [ctx_big, ctx_ext, List.map_append, List.append_assoc]
            have hpremLenEq :
                ((withHypotheses (mm0Presentation T) B hypsJ).rule
                  (.inl (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk))).premises.length = hs'.length := by
              obtain ⟨tC, premsF, hdef, _, hpremsFA⟩ := hinvMatched
              have hlen1 := hinst.hypotheses.length_eq
              have hlen2 := hpremsFA.length_eq
              simp only [withHypotheses, liftRule, List.length_map]
              rw [hdef]; exact hlen2.trans hlen1
            let buildPrem : ∀ (k : Nat) (hklt : k < hs'.length),
                AlphaDeriv T ctx_big hyps (hs'[k]'hklt) := fun k hklt =>
              let pFin : Fin ((withHypotheses (mm0Presentation T) B hypsJ).rule
                  (.inl (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk))).premises.length :=
                ⟨k, hpremLenEq.symm ▸ hklt⟩
              have hPremData :
                  ∃ (hdP : MM0Head T) (tP_inst : Term (signature (mm0Sig T) B.arity) (Δ_cur ++ Γ) hdP.val),
                    ((((withHypotheses (mm0Presentation T) B hypsJ).rule
                      (.inl (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk))).premises.get pFin).instantiate τ) =
                      freezeJudgment ⟨hdP, Δ_cur ++ Γ, Args.cons (bs := []) tP_inst Args.nil⟩ ∧
                    Preterm.HasType T.termSignature ctx_big (hs'[k]'hklt) [] hdP.val.val ∧
                    ReadsTerm regMap env_big (hs'[k]'hklt) hdP.val
                      (rename (S := signature (mm0Sig T) B.arity) r_big tP_inst) := by
                obtain ⟨tC, premsF, hdef, _, hpremsFA⟩ := hinvMatched
                have hlen1 := hinst.hypotheses.length_eq
                have hlen2 := hpremsFA.length_eq
                have hsubK := (List.forall₂_iff_get.mp hinst.hypotheses).2 k (hlen1 ▸ hklt) hklt
                obtain ⟨tP, hpEq, hreadP⟩ := (List.forall₂_iff_get.mp hpremsFA).2 k
                  (hlen2.symm ▸ hlen1 ▸ hklt) (hlen1 ▸ hklt)
                have hstmtP := haxAdm.hypotheses _ (List.getElem_mem (hlen1 ▸ hklt))
                have htyPEx : ∃ sP, Preterm.HasType T.termSignature ax.arguments
                    (ax.hypotheses[k]'(hlen1 ▸ hklt)) [] sP := by
                  obtain ⟨sP, _, htyP, _, _⟩ := hstmtP; exact ⟨sP, htyP⟩
                have hreadP' := ReadsTerm.instantiate_substitute_encoded σF (Substitution.ofList args)
                  ax.arguments boundImg hboundFormal hreadP htyPEx hsubK hrelBig
                let premK : Judgment (mm0JudgeArity T) F := premsF[k]'(hlen2.symm ▸ hlen1 ▸ hklt)
                have htyP' : Preterm.HasType T.termSignature ctx_big (hs'[k]'hklt) [] premK.head.val.val := by
                  obtain ⟨sP', _, htyPInst, _, _⟩ := hstmtP.substitute hinst.admissible hsubK
                  obtain ⟨ms', _, hms', hreadCheck⟩ := ReadsTerm.of_hasType hwf hwf_big hcr_big htyPInst
                  obtain ⟨hmsEq, _⟩ := hreadP'.deterministic hreadCheck
                  have hsEq : sP' = premK.head.val.val :=
                    ((congrArg Subtype.val hmsEq).trans hms').symm
                  exact hsEq ▸ htyPInst
                refine ⟨premK.head, hΓEq ▸ instantiate (S := mm0Sig T) σF tP, ?_, htyP', ?_⟩
                · rw [hτ]
                  have hgetPrem :
                      ((withHypotheses (mm0Presentation T) B hypsJ).rule
                        (.inl (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk))).premises.get pFin =
                      liftRuleJudgment (B := B) (hFrameEq.symm ▸ premK) := by
                    have hmapGet : ∀ {α β : Type} (f : α → β) (l : List α) (i : Fin (l.map f).length),
                        (l.map f).get i = f (l[i.val]'(by simpa using i.isLt)) := by
                      intro _ _ f l i; simp [List.get_eq_getElem]
                    have hgen : ∀ (r1 r2 : ContextualInference (mm0JudgeArity T)) (h : r1 = r2)
                        (i : Nat) (hi1 : i < r1.premises.length) (hi2 : i < r2.premises.length),
                        r1.premises[i]'hi1 = (congrArg ContextualInference.frame h).symm ▸ (r2.premises[i]'hi2) := by
                      intro _ _ h _ _ _; subst h; rfl
                    exact (hmapGet (liftRuleJudgment (B := B))
                      ((mm0Presentation T).rule (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk)).premises pFin).trans
                      (congrArg (liftRuleJudgment (B := B)) (hgen _ _ hdef k _ _))
                  rw [hgetPrem]
                  refine (instantiate_liftRuleJudgment (B := B) σ (hFrameEq.symm ▸ premK)).trans ?_
                  apply congrArg freezeJudgment
                  have hinstCast : ∀ {F₁ F₂ : Frame (mm0Sig T)} (h : F₁ = F₂)
                      (p : Judgment (mm0JudgeArity T) F₂) (σ1 : Assignment F₁.arity B.arity),
                      (h.symm ▸ p).instantiate σ1 = p.instantiate (h ▸ σ1) := by
                    intro _ _ h _ _; subst h; rfl
                  rw [hinstCast hFrameEq premK σ]
                  have hinstOfEq : ∀ (j : Judgment (mm0JudgeArity T) F)
                      (t0 : Term (signature (mm0Sig T) F.arity) Γ_ax j.head.val),
                      j = ⟨j.head, Γ_ax, .cons t0 .nil⟩ →
                      j.instantiate σF = ⟨j.head, Γ_ax, .cons (instantiate (S := mm0Sig T) σF t0) .nil⟩ := by
                    intro j t0 hj0; rcases j with ⟨hd0, ctx0, args0⟩; dsimp only at t0 hj0; cases hj0; rfl
                  rw [hinstOfEq premK tP hpEq]
                  have hΓCast : ∀ {L₁ L₂ : Ctx (mm0Sig T)} (h : L₁ = L₂) (hd0 : MM0Head T)
                      (u : Term (signature (mm0Sig T) B.arity) L₁ hd0.val),
                      (⟨hd0, L₁, Args.cons (bs := []) u Args.nil⟩ : Judgment (mm0JudgeArity T) B) =
                        ⟨hd0, L₂, Args.cons (bs := []) (h ▸ u) Args.nil⟩ := by
                    intro _ _ h _ _; subst h; rfl
                  exact hΓCast hΓEq premK.head (instantiate (S := mm0Sig T) σF tP)
                · have hrenCast :
                      rename (S := signature (mm0Sig T) B.arity) r_big (hΓEq ▸ instantiate (S := mm0Sig T) σF tP) =
                      rename (S := signature (mm0Sig T) B.arity) rAx_big (instantiate (S := mm0Sig T) σF tP) := by
                    have hgen : ∀ {L₁ L₂ : Ctx (mm0Sig T)} (h : L₁ = L₂)
                        (ρ : Ren (mm0Sig T) L₂ (Δ_ax ++ Γ_ext))
                        (u : Term (signature (mm0Sig T) B.arity) L₁ premK.head.val),
                        rename (S := signature (mm0Sig T) B.arity) ρ (h ▸ u) =
                          rename (S := signature (mm0Sig T) B.arity) (fun s' v => ρ s' (h ▸ v)) u := by
                      intro _ _ h _ _; subst h; rfl
                    exact hgen hΓEq r_big _
                  rw [hrenCast]; exact hreadP'
              let premJ := unfreezeJudgment (B := B)
                ((((withHypotheses (mm0Presentation T) B hypsJ).rule
                  (.inl (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk))).premises.get pFin).instantiate τ)
              have hpremCtx : premJ.context = Δ_cur ++ Γ := by
                obtain ⟨hdP, tP_inst, hEqJ, _, _⟩ := hPremData
                simp only [premJ, hEqJ, unfreezeJudgment_freezeJudgment]
              let hdP : MM0Head T := premJ.head
              let tP_inst : Term (signature (mm0Sig T) B.arity) (Δ_cur ++ Γ) hdP.val :=
                unconsArg (hpremCtx ▸ premJ.arguments)
              have hpremEqJ :
                  ((((withHypotheses (mm0Presentation T) B hypsJ).rule
                    (.inl (.axiomSite idx ax hfound Γ_ax assign hHead ruleOk))).premises.get pFin).instantiate τ) =
                    freezeJudgment ⟨hdP, Δ_cur ++ Γ, Args.cons (bs := []) tP_inst Args.nil⟩ := by
                obtain ⟨hdP', tP', hEqJ, _, _⟩ := hPremData
                rw [hEqJ]
                apply congrArg freezeJudgment
                have hpremJ_eq : premJ = ⟨hdP', Δ_cur ++ Γ, Args.cons (bs := []) tP' Args.nil⟩ := by
                  simp only [premJ, hEqJ, unfreezeJudgment_freezeJudgment]
                have hgenUnpack : ∀ (j : Judgment (mm0JudgeArity T) B) (hc : j.context = Δ_cur ++ Γ)
                    (hd' : MM0Head T) (t' : Term (signature (mm0Sig T) B.arity) (Δ_cur ++ Γ) hd'.val),
                    j = ⟨hd', Δ_cur ++ Γ, Args.cons (bs := []) t' Args.nil⟩ →
                    (⟨hd', Δ_cur ++ Γ, Args.cons (bs := []) t' Args.nil⟩ : Judgment (mm0JudgeArity T) B) =
                      ⟨j.head, Δ_cur ++ Γ, Args.cons (bs := []) (unconsArg (hc ▸ j.arguments)) Args.nil⟩ := by
                  intro j hc hd' t' hj; subst hj; rfl
                exact hgenUnpack premJ hpremCtx hdP' tP' hpremJ_eq
              have htyReadP :
                  Preterm.HasType T.termSignature ctx_big (hs'[k]'hklt) [] hdP.val.val ∧
                  ReadsTerm regMap env_big (hs'[k]'hklt) hdP.val
                    (rename (S := signature (mm0Sig T) B.arity) r_big tP_inst) := by
                obtain ⟨hdP', tP', hEqJ, htyP', hreadP'⟩ := hPremData
                have h2 := hEqJ.symm.trans hpremEqJ
                have h3 := congrArg (unfreezeJudgment (B := B)) h2
                simp only [unfreezeJudgment_freezeJudgment] at h3
                cases h3
                exact ⟨htyP', hreadP'⟩
              hctxBigEq ▸ ih pFin hdP Δ_cur tP_inst hpremEqJ
                (ds_ext ++ extraDs) (Δ_ax ++ Γ_ext) env_big
                invBig w_big r_big hinvBig
                (fun d hdMem => by
                  rcases List.mem_append.mp hdMem with h1 | h2
                  · exact hdsAllow d h1
                  · exact hextraAllow d h2)
                (hctxBigEq.symm ▸ hwf_big) (hctxBigEq.symm ▸ hcr_big)
                (fun e0 s0 t0 hvb0 hread0 => by
                  have h1 := hweak_ext e0 s0 t0 hvb0 hread0
                  have hvbExt : Preterm.VarsBelow ctx_ext.length e0 := varsBelow_mono (by simp [ctx_ext]) hvb0
                  have h2 := hweak_ax e0 s0 _ hvbExt h1
                  have hcomp := rename_comp (S := signature (mm0Sig T) B.arity)
                    w_ext (weakenBy (S := mm0Sig T) Δ_ax) t0
                  exact hcomp ▸ h2)
                (fun s₁ s₂ v₁ v₂ hs => hr_inj s₁ s₂ v₁ v₂ (by simpa [r_big, sameVar_weakenBy_iff] using hs))
                (fun s' v => congrArg (weakenBy (S := mm0Sig T) Δ_ax s') (hr_tail s' v))
                (hs'[k]'hklt)
                (hctxBigEq.symm ▸ htyReadP.1) htyReadP.2
            let hpremsDer : AlphaDerivList T ctx_big hyps inst.hypotheses :=
              alphaDerivListOfIdx hs' buildPrem
            let hderInst : AlphaDeriv T ctx_big hyps inst.conclusion :=
              .app idx args inst hfound hinst hpremsDer
            have hαConcl : AlphaEq T ctx_big inst.conclusion e := by
              obtain ⟨tC, premsF, hdef, hreadC, _⟩ := hinvMatched
              obtain ⟨sC, _, htyC, _, _⟩ := haxAdm.conclusion
              have hreadInst := ReadsTerm.instantiate_substitute_encoded σF (Substitution.ofList args)
                ax.arguments boundImg hboundFormal hreadC ⟨sC, htyC⟩ hinst.conclusion hrelBig
              have htyInst : Preterm.HasType T.termSignature ctx_big inst.conclusion [] hd.val.val := by
                obtain ⟨sC', _, htyCInst, _, _⟩ := haxAdm.conclusion.substitute hinst.admissible hinst.conclusion
                obtain ⟨ms', _, hms', hreadCheck⟩ := ReadsTerm.of_hasType hwf hwf_big hcr_big htyCInst
                obtain ⟨hmsEq, _⟩ := hreadInst.deterministic hreadCheck
                have hsEq : sC' = hd.val.val :=
                  (((congrArg Subtype.val hmsEq).trans hms').symm).trans (congrArg (fun h => h.val.val) hhdEq)
                exact hsEq ▸ htyCInst
              have hreadEBig : ReadsTerm regMap env_big e hd.val
                  (rename (S := signature (mm0Sig T) B.arity) r_big t) := by
                have h1 := hweak_ax e hd.val (rename (S := signature (mm0Sig T) B.arity) r t) hty_e.varsBelow hread_e
                have hcomp := rename_comp (S := signature (mm0Sig T) B.arity) r (weakenBy (S := mm0Sig T) Δ_ax) t
                exact hcomp ▸ h1
              have hreadInst' : ReadsTerm regMap env_big inst.conclusion hd.val
                  (rename (S := signature (mm0Sig T) B.arity) r_big t) := by
                have hconclF : (⟨hHead, Γ_ax, Args.cons (bs := []) (instantiate (S := mm0Sig T) σF tC) Args.nil⟩ :
                    Judgment (mm0JudgeArity T) B) = ⟨hd, Δ_cur ++ Γ, Args.cons (bs := []) t Args.nil⟩ := by
                  have hgen : ∀ (r1 r2 : ContextualInference (mm0JudgeArity T)) (h : r1 = r2)
                      (σ1 : Assignment r1.frame.arity B.arity),
                      r2.conclusion.instantiate ((congrArg ContextualInference.frame h) ▸ σ1) =
                        r1.conclusion.instantiate σ1 := by
                    intro _ _ h _; subst h; rfl
                  have h1 := (hgen _ _ hdef σ).trans hconclUnf
                  simpa [Judgment.instantiate, instantiateArgs] using h1
                subst hhdEq; subst hΓEq
                cases hconclF
                exact hreadInst
              exact (alphaEq_iff_readTerm_eq hwf hwf_big hcr_big hbij htyInst
                (hty_e.weakenContext (extraDs.map Binder.bound))).mpr
                ⟨hd.val, rename (S := signature (mm0Sig T) B.arity) r_big t, hreadInst', hreadEBig⟩
            AlphaDeriv.dummies extraDs hextraAllow hty_e.varsBelow (.alpha hαConcl hderInst)
termination_by structural d

/-- Top-level constructive extraction from a closed `DerivFrom` tree into `AlphaDeriv`
for a prescribed well-typed target preterm `concl` reading to `t`. -/
def derivFromToAlphaDeriv {T : Theory} (hwf : tableWF T = true)
    (hbnf : binderSortsNonFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx) (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort T, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType T.termSignature ctx h [] s)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    {concl : Preterm}
    (hconclTyped : Preterm.HasType T.termSignature ctx concl [] hd.val.val)
    (hreadConcl : ReadsTerm regMap env concl hd.val t)
    (d : DerivFrom (withHypotheses (mm0Presentation T) B hypsJ)
      (emptyFrame (signature (mm0Sig T) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    AlphaDeriv T ctx hyps concl := by
  have hid : rename (S := signature (mm0Sig T) B.arity) (fun _ v => v) t = t :=
    rename_id (S := signature (mm0Sig T) B.arity) t
  simpa using derivFromToAlphaDerivAux hwf hbnf hground hcr hbij hGroundArity regOf hregOf
    hhypsBelow hhypsTyped hhypsFA d hd [] t rfl
    [] Γ env
    varOf (fun _ v => v) (fun _ v => v) hvarOf
    (fun _ h => by cases h) (by simpa using hctxWf) (by simpa using hcr)
    (fun e0 s0 t0 _ hr => by
      have hid0 : rename (S := signature (mm0Sig T) B.arity) (fun _ v => v) t0 = t0 :=
        rename_id (S := signature (mm0Sig T) B.arity) t0
      rw [hid0]; exact hr)
    (fun _ _ _ _ hs => hs) (fun _ _ => rfl)
    concl
    (by simpa using hconclTyped) (by simpa [hid] using hreadConcl)

/-- Extract an `AlphaDeriv` tree for ANY closed `DerivFrom` judgment by encoding the conclusion
via `encodeTerm` into a fresh binder-apart preterm `e` reading to the same GSLT judgment. -/
def derivFromToAlphaDeriv_encoded {T : Theory} (hwf : tableWF T = true)
    (hbnf : binderSortsNonFree T = true)
    {ctx : Context} (hctxWf : Context.WellFormed T.sortSignature ctx) (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {B : Frame (mm0Sig T)} {regMap : RegMap T B}
    (hcr : CtxReading T ctx Γ env B regMap)
    (hbij : RegBijective T B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort T, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity T) B)}
    (hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h)
    (hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType T.termSignature ctx h [] s)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity T) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head T} {t : Term (signature (mm0Sig T) B.arity) Γ hd.val}
    (d : DerivFrom (withHypotheses (mm0Presentation T) B hypsJ)
      (emptyFrame (signature (mm0Sig T) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let enc := encodeTerm regOf varOf ctx.length t
    Σ (Δ_enc : Ctx (mm0Sig T)) (env_enc : VarEnv (mm0Sig T) (Δ_enc ++ Γ)),
      AlphaDeriv T (ctx ++ enc.2.map Binder.bound) hyps enc.1 ×
      PLift (
        (∀ s ∈ enc.2, DummyAllowedVal T s) ∧
        Context.WellFormed T.sortSignature (ctx ++ enc.2.map Binder.bound) ∧
        CtxReading T (ctx ++ enc.2.map Binder.bound) (Δ_enc ++ Γ) env_enc B regMap ∧
        Preterm.HasType T.termSignature (ctx ++ enc.2.map Binder.bound) enc.1 [] hd.val.val ∧
        ReadsTerm regMap env_enc enc.1 hd.val
          (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_enc) t)) :=
  have hvarCtx : ∀ (s' : MM0Sort T) (v : Var Γ s'),
      varOf s' v < ctx.length ∧ ctx[varOf s' v]? = some (Binder.bound s'.val) := by
    intro s' v
    have hc := hcr.env_some_bound (varOf s' v) s' v (hvarOf s' v)
    exact ⟨(List.getElem?_eq_some_iff.mp hc).1, hc⟩
  let enc := encodeTerm regOf varOf ctx.length t
  have hspec := encodeTerm_spec hbnf hGroundArity regOf t ctx varOf hctxWf hregOf hvarCtx
  have hdsAllow : ∀ s ∈ enc.2, DummyAllowedVal T s := hspec.1
  have htyEnc : Preterm.HasType T.termSignature (ctx ++ enc.2.map Binder.bound) enc.1 [] hd.val.val :=
    hspec.2.1
  let appEnc := appendDummyData ctx.length env varOf enc.2 hdsAllow
  let Δ_enc := appEnc.1
  let env_enc := appEnc.2.1
  let invEnc := appEnc.2.2
  have hApp := appendDummyData_spec enc.2 hdsAllow ctx Γ env varOf hctxWf hcr hvarOf
  have hwfEnc : Context.WellFormed T.sortSignature (ctx ++ enc.2.map Binder.bound) := hApp.1
  have hcrEnc : CtxReading T (ctx ++ enc.2.map Binder.bound) (Δ_enc ++ Γ) env_enc B regMap := hApp.2.1
  have hinvEnc : ∀ s' v, env_enc (invEnc s' v) = some ⟨s', v⟩ := hApp.2.2.1
  have hweakEnc := hApp.2.2.2
  have hreadEnc : ReadsTerm regMap env_enc enc.1 hd.val
      (rename (S := signature (mm0Sig T) B.arity) (weakenBy (S := mm0Sig T) Δ_enc) t) := by
    apply hspec.2.2.2 env_enc (weakenBy (S := mm0Sig T) Δ_enc)
    · intro s' v
      have hlt := (hvarCtx s' v).1
      exact readsTerm_inv_bvar_var_aux (hweakEnc (.var (varOf s' v)) s' (.var v) hlt (.bvar (hvarOf s' v)))
    · intro k
      obtain ⟨hk1, hk2, _⟩ := hregOf k
      exact hcrEnc.reg_none (regOf k) _ _ (by rw [List.getElem?_append_left hk1]; exact hk2)
  let ad : AlphaDeriv T (ctx ++ enc.2.map Binder.bound) hyps enc.1 :=
    derivFromToAlphaDerivAux hwf hbnf hground hcr hbij hGroundArity regOf hregOf
      hhypsBelow hhypsTyped hhypsFA d hd [] t rfl
      enc.2 (Δ_enc ++ Γ) env_enc
      invEnc (weakenBy (S := mm0Sig T) Δ_enc) (weakenBy (S := mm0Sig T) Δ_enc)
      hinvEnc hdsAllow hwfEnc hcrEnc hweakEnc
      (fun _ _ _ _ hs => by simpa [sameVar_weakenBy_iff] using hs)
      (fun _ _ => rfl) enc.1 htyEnc hreadEnc
  Sigma.mk Δ_enc (Sigma.mk env_enc (ad, ⟨hdsAllow, hwfEnc, hcrEnc, htyEnc, hreadEnc⟩))

end Mettapedia.Languages.MM0.GSLTAlphaExtract
