module

public import Mettapedia.OSLF.Syntax.BindingSignature
public import Mettapedia.OSLF.Syntax.ContextualMetavariableAssignment
public import Mettapedia.GSLT.LanguageDef.MeTTaILCore

/-!
# Executable Higher-Order MeTTa-IL Rewrite Semantics and `FullLambda` Lowering Soundness

This module defines a generic, executable higher-order rewrite semantics for MeTTa-IL
(`mil:rewrite`) built directly over `Mettapedia.OSLF.Binding` many-sorted binding signatures,
and proves full step-level and multi-step bisimulation soundness and completeness for
lowering the standalone `FullLambda` calculus (`Lam`, `App`, `Ok`, `Err` with `Beta`,
`AppLeft`, `AppRight`, and stepping-under-binders `LamBody`) into MeTTa-IL.

## Architecture

1. **Generic Higher-Order MeTTa-IL IR & Operational Step (Section 1)**:
   `MilHOTerm`, `MilHOPat`, `MilHOPremise` (with binder extensions `binders : List S.Srt`),
   `MilHORewrite`, and the single-rule generic operational relation `MilHORewriteStep`
   parameterized by an arbitrary binding signature `S : Signature` and rule list `rules`.
   Proves universal capture-avoiding substitution stability (`milHORewriteStep_bind`) and
   universal renaming / alpha-preservation (`milHORewriteStep_rename`) for every signature
   and rule list.
2. **Generic Executable `mil:rewrite` Interpreter (Section 2)**:
   Computable pattern matcher (`matchMilPat`), partial metavariable instantiator
   (`instPartial?`), binder-context premise evaluator (`execMilPremises`), and fuel-indexed
   step interpreter (`execMilStep`), proved universally sound (`execMilStep_sound`) for every
   decidable signature `S` and arbitrary rule list `rules`.
3. **Standalone Source `FullLambda` Calculus & Alpha/Capture-Avoidance (Section 3)**:
   Independent intrinsically-scoped source calculus `FullLambdaTerm n` with explicit capture-
   avoiding substitution `FullLambdaTerm.subst0` and 4-constructor reduction `FullLambdaStep`
   (`beta`, `appLeft`, `appRight`, `lamBody`), paired with named lambda terms (`NamedLambda`),
   binder-renaming alpha-invariance (`eraseNamed_renameBinder`), and an explicit naive
   non-capture-avoiding substitution (`naiveSubst0`) witnessing variable capture.
4. **Explicit Lowering `lowerFullLambda` & End-to-End Bisimulation (Sections 4–5)**:
   Bijection `encodeFullLambda` / `decodeFullLambda`, capture-avoiding substitution agreement
   (`encodeFullLambda_subst0`), pure-data 4-rule lowering `lowerFullLambda`, and proved
   equivalences:
   - `fullLambda_lowering_sound`
   - `fullLambda_lowering_complete`
   - `fullLambda_lowering_bisim`
   - `fullLambda_multistep_iff`
   - `fullLambda_exec_iff` (exact agreement of the executable generic interpreter `execMilStep`
     with source `FullLambdaStep`).
5. **`MeTTaILCore` Region `R4_HOBinderSealed` Admission Bridge (Section 6)**:
   Syntax-inspecting extractor `extractRewriteSystemItem` proving `lowerFullLambda` admits
   into `R4_HOBinderSealed` (not `R7_OptInForeign`), separated from a binder-free first-order
   control that classifies into `R1_Relational`.
6. **Positive & Negative Concrete Witnesses (Section 7)**:
   Kernel-verified reductions `(λx. x) ok ⟶ ok`, capture-avoiding `(λx. λy. x) y ⟶ λz. y`,
   stepping under a binder `λx. (λy. y) ok ⟶ λx. ok`, multi-step `(λf. f ok) (λx. x) ⟶* ok`,
   alpha-equivalent erasure, normal-form refusals (`ok`, `err`, `λx. x`), and the concrete
   naive-substitution capture counterexample.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILLambdaSoundness

open Mettapedia.OSLF.Binding
open Mettapedia.GSLT.LanguageDef.MeTTaILCore

/-! ## Section 1: Generic Higher-Order MeTTa-IL IR and Operational Semantics -/

/-- Higher-order MeTTa-IL term in binding signature `S`, ambient context `Γ`, and sort `s`. -/
abbrev MilHOTerm (S : Signature) (Γ : Ctx S) (s : S.Srt) : Type :=
  Term S Γ s

/-- Higher-order MeTTa-IL pattern over metavariable arities `M`, local binder context `Ξ`,
and sort `s`. -/
abbrev MilHOPat (S : Signature) (M : List (MetaArity S)) (Ξ : Ctx S) (s : S.Srt) : Type :=
  Term (withMetas S M) Ξ s

/-- Instantiate a higher-order MeTTa-IL pattern `p` under local binders `bs` using contextual
metavariable assignment `σ` at ambient context `Γ`. -/
def instMeta {S : Signature} {M : List (MetaArity S)} {Γ : Ctx S}
    (σ : ContextualAssignment S M Γ) (bs : Ctx S) {s : S.Srt}
    (p : MilHOPat S M bs s) : MilHOTerm S (bs ++ Γ) s :=
  ContextualAssignment.instantiate σ
    (ContextualAssignment.weakenSub bs (fun _ v => .var v))
    (fun _ v => .var (injPrefix bs v)) p

/-- A recursive step premise of a higher-order MeTTa-IL rewrite rule, checked under
`binders` newly opened local variables (e.g., `[()]` for `LamBody`). -/
structure MilHOPremise (S : Signature) (M : List (MetaArity S)) where
  binders : List S.Srt
  sort : S.Srt
  lhs : MilHOPat S M binders sort
  rhs : MilHOPat S M binders sort

/-- A generic higher-order MeTTa-IL rewrite rule (`mil:rewrite`) over binding signature `S`. -/
structure MilHORewrite (S : Signature) where
  name : String
  metas : List (MetaArity S)
  sort : S.Srt
  lhs : MilHOPat S metas [] sort
  rhs : MilHOPat S metas [] sort
  premises : List (MilHOPremise S metas)

/-- **Generic Higher-Order MeTTa-IL Operational Step (`MilHORewriteStep`)**:
Parameterized by an arbitrary binding signature `S` and rule list `rules : List (MilHORewrite S)`.
A step fires whenever some rule `r ∈ rules` and contextual metavariable assignment
`σ : ContextualAssignment S r.metas Γ` instantiate `r.lhs` to `t`, `r.rhs` to `t'`, and
recursively satisfy every step premise `p ∈ r.premises` in the extended scope `p.binders ++ Γ`. -/
inductive MilHORewriteStep {S : Signature} (rules : List (MilHORewrite S)) :
    {Γ : Ctx S} → {s : S.Srt} → MilHOTerm S Γ s → MilHOTerm S Γ s → Prop where
  | apply {Γ : Ctx S} {r : MilHORewrite S} (hr : r ∈ rules)
      (σ : ContextualAssignment S r.metas Γ)
      (hPrem : ∀ p ∈ r.premises,
        MilHORewriteStep rules
          (instMeta σ p.binders p.lhs)
          (instMeta σ p.binders p.rhs)) :
      MilHORewriteStep rules (instMeta σ [] r.lhs) (instMeta σ [] r.rhs)

private theorem liftSub_injPrefix {S : Signature} {Γ Δ : Ctx S} (τ : Sub S Γ Δ) :
    ∀ (bs : Ctx S) {s : S.Srt} (v : Var bs s),
      liftSub τ bs s (injPrefix bs v) = .var (injPrefix bs v)
  | [], _, v => nomatch v
  | _ :: _, _, .zero => rfl
  | _ :: bs, s, .succ w => by
      simp only [injPrefix, liftSub, liftSub_injPrefix τ bs w, weaken, rename]

/-- Instantiating a pattern commutes with arbitrary capture-avoiding ambient substitution `τ`. -/
theorem instMeta_bind {S : Signature} {M : List (MetaArity S)} {Γ Δ : Ctx S}
    (σ : ContextualAssignment S M Γ) (τ : Sub S Γ Δ) (bs : Ctx S) {s : S.Srt}
    (p : MilHOPat S M bs s) :
    bind (liftSub τ bs) (instMeta σ bs p) =
      instMeta (ContextualAssignment.mapSub τ σ) bs p := by
  unfold instMeta
  rw [ContextualAssignment.bind_instantiate, ContextualAssignment.instantiate_mapSub]
  congr 1
  · funext r v
    have h1 := ContextualAssignment.bind_weakenSub (S := S) τ (fun _ w => .var w) bs
    have h2 : bind (liftSub τ bs) (ContextualAssignment.weakenSub bs (fun _ w => .var w) r v) =
        ContextualAssignment.weakenSub bs (fun _ w => bind τ (.var w)) r v :=
      congrFun (congrFun h1 r) v
    rw [h2]
    simp only [OSLF.Binding.bind, ContextualAssignment.weakenSub]
    exact (bind_var_eq_rename (fun _ w => weakenVar bs w) (τ r v)).symm
  · funext r v
    exact liftSub_injPrefix τ bs v

/-- **Universal Capture-Avoiding Substitution Stability of `MilHORewriteStep`**:
For ANY signature `S`, ANY rule list `rules`, and ANY ambient substitution `τ : Sub S Γ Δ`,
higher-order MeTTa-IL rewrite steps are preserved under capture-avoiding substitution `bind τ`. -/
theorem milHORewriteStep_bind {S : Signature} {rules : List (MilHORewrite S)}
    {Γ Δ : Ctx S} {s : S.Srt} (τ : Sub S Γ Δ) {t t' : MilHOTerm S Γ s}
    (h : MilHORewriteStep rules t t') :
    MilHORewriteStep rules (bind τ t) (bind τ t') := by
  induction h generalizing Δ with
  | @apply Γ r hr σ hPrem ih =>
      have hL : bind τ (instMeta σ [] r.lhs) =
          instMeta (ContextualAssignment.mapSub τ σ) [] r.lhs :=
        instMeta_bind σ τ [] r.lhs
      have hR : bind τ (instMeta σ [] r.rhs) =
          instMeta (ContextualAssignment.mapSub τ σ) [] r.rhs :=
        instMeta_bind σ τ [] r.rhs
      rw [hL, hR]
      refine MilHORewriteStep.apply hr (ContextualAssignment.mapSub τ σ) ?_
      intro p hp
      have hStep := ih p hp (liftSub τ p.binders)
      rwa [instMeta_bind σ τ p.binders p.lhs, instMeta_bind σ τ p.binders p.rhs] at hStep

/-- **Universal Renaming / Alpha-Preservation of `MilHORewriteStep`**:
For ANY signature `S`, ANY rule list `rules`, and ANY scope renaming `ρ : Ren S Γ Δ`,
higher-order MeTTa-IL rewrite steps are equivariant under `rename ρ`. -/
theorem milHORewriteStep_rename {S : Signature} {rules : List (MilHORewrite S)}
    {Γ Δ : Ctx S} {s : S.Srt} (ρ : Ren S Γ Δ) {t t' : MilHOTerm S Γ s}
    (h : MilHORewriteStep rules t t') :
    MilHORewriteStep rules (rename ρ t) (rename ρ t') := by
  simpa only [bind_var_eq_rename] using milHORewriteStep_bind (fun _ v => .var (ρ _ v)) h

/-! ## Section 2: Generic Executable `mil:rewrite` Pattern-Matching & Premise Interpreter -/

section GenericExecutableInterpreter

variable {S : Signature}

/-- Underlying index of a metavariable operator. -/
def metaOpIndex {M : List (MetaArity S)} {s : S.Srt} : MetaOp M s → Fin M.length
  | .mk i => i

/-- Injectivity of `metaOpIndex` across sorts as a heterogeneous equality. -/
theorem metaOpIndex_heq {M : List (MetaArity S)} {s₁ s₂ : S.Srt}
    {a : MetaOp M s₁} {b : MetaOp M s₂} (h : metaOpIndex a = metaOpIndex b) :
    HEq a b := by
  cases a with
  | mk i =>
      cases b with
      | mk j =>
          simp only [metaOpIndex] at h
          subst h
          rfl

/-- Decidable equality on metavariable operators `MetaOp M s`. -/
instance {M : List (MetaArity S)} {s : S.Srt} : DecidableEq (MetaOp M s) := by
  intro a b
  by_cases h : metaOpIndex a = metaOpIndex b
  · exact isTrue (eq_of_heq (metaOpIndex_heq h))
  · exact isFalse fun heq => h (congrArg metaOpIndex heq)

/-- Partial contextual metavariable environment during generic pattern matching. -/
abbrev PartialEnv (S : Signature) (M : List (MetaArity S)) (Γ : Ctx S) : Type :=
  (i : Fin M.length) → Option (Term S ((M.get i).1 ++ Γ) (M.get i).2)

/-- An empty partial metavariable environment. -/
def PartialEnv.empty {M : List (MetaArity S)} {Γ : Ctx S} : PartialEnv S M Γ :=
  fun _ => none

/-- Promote a complete partial environment to a total `ContextualAssignment`. -/
def PartialEnv.toAssignment? {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) : Option (ContextualAssignment S M Γ) :=
  if hAll : ∀ i : Fin M.length, (env i).isSome = true then
    some fun i => (env i).get (hAll i)
  else
    none

/-- Agreement relation: a total contextual assignment `σ` extends a partial environment `env`. -/
def EnvExtends {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) (σ : ContextualAssignment S M Γ) : Prop :=
  ∀ (i : Fin M.length) (val : Term S ((M.get i).1 ++ Γ) (M.get i).2),
    env i = some val → σ i = val

/-- Monotonicity of partial environments: every binding in `env₁` persists in `env₂`. -/
def EnvLe {M : List (MetaArity S)} {Γ : Ctx S}
    (env₁ env₂ : PartialEnv S M Γ) : Prop :=
  ∀ (i : Fin M.length) (val : Term S ((M.get i).1 ++ Γ) (M.get i).2),
    env₁ i = some val → env₂ i = some val

private theorem envLe_refl {M : List (MetaArity S)} {Γ : Ctx S} (env : PartialEnv S M Γ) :
    EnvLe env env := fun _ _ h => h

private theorem envLe_trans {M : List (MetaArity S)} {Γ : Ctx S}
    {e₁ e₂ e₃ : PartialEnv S M Γ} (h₁₂ : EnvLe e₁ e₂) (h₂₃ : EnvLe e₂ e₃) : EnvLe e₁ e₃ :=
  fun i v h => h₂₃ i v (h₁₂ i v h)

private theorem envExtends_of_le {M : List (MetaArity S)} {Γ : Ctx S}
    {e₁ e₂ : PartialEnv S M Γ} {σ : ContextualAssignment S M Γ}
    (hle : EnvLe e₁ e₂) (hext : EnvExtends e₂ σ) : EnvExtends e₁ σ :=
  fun i v h => hext i v (hle i v h)

private theorem envExtends_toAssignment? {M : List (MetaArity S)} {Γ : Ctx S}
    {env : PartialEnv S M Γ} {σ : ContextualAssignment S M Γ}
    (h : env.toAssignment? = some σ) : EnvExtends env σ := by
  unfold PartialEnv.toAssignment? at h
  split at h
  · next hAll =>
      cases h
      intro i val hVal
      simp [hVal]
  · cases h

private theorem joinSub_id {Γ : Ctx S} :
    ∀ (bs : Ctx S) (s : S.Srt) (v : Var (bs ++ Γ) s),
      ContextualAssignment.joinSub (fun _ w => .var (injPrefix bs w))
        (ContextualAssignment.weakenSub bs (fun _ w => .var w)) s v = .var v
  | [], _, v => by
      simp [ContextualAssignment.joinSub, ContextualAssignment.weakenSub_nil]
  | b :: bs, s, v => by
      cases v with
      | zero => rfl
      | succ w =>
          change ContextualAssignment.joinSub
            (fun r u => weaken (.var (injPrefix bs u)))
            (fun r u => weaken (ContextualAssignment.weakenSub bs (fun _ x => .var x) r u)) s w =
            weaken (.var w)
          have hStep := joinSub_id bs s w
          have hWeaken : ∀ (deps : Ctx S) (args : Sub S deps (bs ++ Γ)) (amb : Sub S Γ (bs ++ Γ))
              (r : S.Srt) (u : Var (deps ++ Γ) r),
              ContextualAssignment.joinSub (fun r x => weaken (t := b) (args r x))
                (fun r x => weaken (t := b) (amb r x)) r u =
                weaken (t := b) (ContextualAssignment.joinSub args amb r u) := by
            intro deps
            induction deps with
            | nil => intro _ _ _ _; rfl
            | cons d ds ih =>
                intro args amb r u
                cases u with
                | zero => rfl
                | succ u' => exact ih (fun r x => args r (.succ x)) amb r u'
          rw [hWeaken, hStep]

private theorem instMeta_meta_idArgs {M : List (MetaArity S)} {Γ : Ctx S}
    (σ : ContextualAssignment S M Γ) (i : Fin M.length) :
    instMeta σ (M.get i).1
      (Term.op (S := withMetas S M) (.inr (.mk i)) (idArgs (M := M) (M.get i).1)) =
      σ i := by
  unfold instMeta
  simp only [ContextualAssignment.instantiate, ContextualAssignment.apply]
  have hArgs : argsToSub (ContextualAssignment.instantiateArgs σ
      (ContextualAssignment.weakenSub (M.get i).1 (fun _ v => .var v))
      (fun _ v => .var (injPrefix (M.get i).1 v)) (idArgs (M := M) (M.get i).1)) =
      fun _ v => .var (injPrefix (Γ := Γ) (M.get i).1 v) := by
    funext r v
    rw [ContextualAssignment.argsToSub_instantiateArgs, argsToSub_idArgs]
    rfl
  rw [hArgs]
  have hId : ContextualAssignment.joinSub (Γ := Γ)
      (fun _ w => .var (injPrefix (Γ := Γ) (M.get i).1 w))
      (ContextualAssignment.weakenSub (M.get i).1 (fun _ w => .var w)) =
      fun _ w => .var w := by
    funext r w; exact joinSub_id (M.get i).1 r w
  rw [hId, bind_id]

private theorem castTermCtx_symm_cancel {Γ₁ Γ₂ : Ctx S} {s : S.Srt}
    (h : Γ₁ = Γ₂) (t : Term S Γ₁ s) :
    castTermCtx h.symm (castTermCtx h t) = t := by
  cases h; rfl

private theorem castTermCtx_injPrefix_append {Γ : Ctx S} :
    ∀ (childBs bs : Ctx S) (s : S.Srt) (v : Var (childBs ++ bs) s),
      castTermCtx (List.append_assoc childBs bs Γ)
        (.var (injPrefix (childBs ++ bs) v)) =
        liftSub (fun _ w => .var (injPrefix bs w)) childBs s v
  | [], bs, s, v => rfl
  | c :: cs, bs, s, v => by
      cases v with
      | zero =>
          change castTermCtx (congrArg (List.cons c) (List.append_assoc cs bs Γ))
            (.var .zero) = .var .zero
          rw [castTermCtx_var]
          exact congrArg Term.var (eqRec_var_zero (List.append_assoc cs bs Γ) c)
      | succ w =>
          change castTermCtx (congrArg (List.cons c) (List.append_assoc cs bs Γ))
            (weaken (.var (injPrefix (cs ++ bs) w))) =
            weaken (liftSub (fun _ u => .var (injPrefix bs u)) cs s w)
          rw [castTermCtx_weaken (List.append_assoc cs bs Γ), castTermCtx_injPrefix_append cs bs s w]

private theorem instMeta_child_eq {M : List (MetaArity S)} {Γ : Ctx S}
    (σ : ContextualAssignment S M Γ) (childBs bs : Ctx S) {s : S.Srt}
    (head : MilHOPat S M (childBs ++ bs) s) :
    ContextualAssignment.instantiate σ
      (ContextualAssignment.weakenSub childBs
        (ContextualAssignment.weakenSub bs (fun _ v => .var v)))
      (liftSub (fun _ v => .var (injPrefix bs v)) childBs) head =
      castTermCtx (List.append_assoc childBs bs Γ)
        (instMeta σ (childBs ++ bs) head) := by
  unfold instMeta
  have hCast := ContextualAssignment.instantiate_context_cast
    (sourceEqual := rfl)
    (targetEqual := List.append_assoc childBs bs Γ)
    σ
    (ContextualAssignment.weakenSub (childBs ++ bs) (fun _ v => .var v))
    (fun _ v => .var (injPrefix (childBs ++ bs) v))
    head
  rw [← hCast]
  congr 1
  · funext r v
    have hW := congrFun (congrFun
      (ContextualAssignment.weakenSub_append (fun _ w => .var w) childBs bs) r) v
    rw [hW]
    exact (castTermCtx_symm_cancel (List.append_assoc childBs bs Γ).symm _).symm
  · funext r v
    exact (castTermCtx_injPrefix_append childBs bs r v).symm

mutual
/-- Generic executable partial pattern instantiator over any binding signature `S`. -/
def instPartial? {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) :
    (bs : Ctx S) → {s : S.Srt} →
    MilHOPat S M bs s → Option (MilHOTerm S (bs ++ Γ) s)
  | bs, _, .var v => some (.var (injPrefix bs v))
  | bs, _, .op (.inl f) args =>
      (instPartialArgs? env bs args).map (.op f)
  | bs, _, .op (.inr (.mk i)) args =>
      match env i, instPartialArgs? env bs args with
      | some val, some argVals =>
          some (bind (ContextualAssignment.joinSub (argsToSub argVals)
            (ContextualAssignment.weakenSub bs (fun _ v => .var v))) val)
      | _, _ => none

/-- Argument-list companion to `instPartial?`. -/
def instPartialArgs? {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) (bs : Ctx S) :
    {as : List (List S.Srt × S.Srt)} →
    Args (withMetas S M) as bs → Option (Args S as (bs ++ Γ))
  | [], .nil => some .nil
  | (childBs, _) :: _, .cons ph pt =>
      match instPartial? env (childBs ++ bs) ph, instPartialArgs? env bs pt with
      | some hVal, some tVal =>
          some (.cons (castTermCtx (List.append_assoc childBs bs Γ) hVal) tVal)
      | _, _ => none
end

mutual
/-- Soundness of `instPartial?`: whenever partial instantiation succeeds with `u`, every
total assignment `σ` extending `env` instantiates `p` to `u`. -/
theorem instPartial?_sound {M : List (MetaArity S)} {Γ : Ctx S} :
    ∀ {env : PartialEnv S M Γ} (bs : Ctx S) {s : S.Srt}
      (p : MilHOPat S M bs s) {u : MilHOTerm S (bs ++ Γ) s},
      instPartial? env bs p = some u →
      ∀ σ, EnvExtends env σ → instMeta σ bs p = u
  | _, bs, _, .var v, u, h, σ, _ => by
      cases h; rfl
  | env, bs, _, .op (.inl f) args, u, h, σ, hext => by
      simp only [instPartial?, Option.map_eq_some_iff] at h
      obtain ⟨argVals, hArgs, rfl⟩ := h
      simp only [instMeta, ContextualAssignment.instantiate]
      exact congrArg (Term.op f) (instPartialArgs?_sound bs args hArgs σ hext)
  | env, bs, _, .op (.inr (.mk i)) args, u, h, σ, hext => by
      simp only [instPartial?] at h
      cases hEnv : env i with
      | none => simp [hEnv] at h
      | some val =>
          cases hArgs : instPartialArgs? env bs args with
          | none => simp [hEnv, hArgs] at h
          | some argVals =>
              simp only [hEnv, hArgs, Option.some.injEq] at h
              subst h
              simp only [instMeta, ContextualAssignment.instantiate, ContextualAssignment.apply]
              rw [hext i val hEnv, instPartialArgs?_sound bs args hArgs σ hext]

theorem instPartialArgs?_sound {M : List (MetaArity S)} {Γ : Ctx S} :
    ∀ {env : PartialEnv S M Γ} (bs : Ctx S) {as : List (List S.Srt × S.Srt)}
      (args : Args (withMetas S M) as bs) {argVals : Args S as (bs ++ Γ)},
      instPartialArgs? env bs args = some argVals →
      ∀ σ, EnvExtends env σ →
        ContextualAssignment.instantiateArgs σ
          (ContextualAssignment.weakenSub bs (fun _ v => .var v))
          (fun _ v => .var (injPrefix bs v)) args = argVals
  | _, _, [], .nil, _, h, _, _ => by cases h; rfl
  | env, bs, (childBs, _) :: _, .cons ph pt, _, h, σ, hext => by
      simp only [instPartialArgs?] at h
      cases hH : instPartial? env (childBs ++ bs) ph with
      | none => simp [hH] at h
      | some hVal =>
          cases hT : instPartialArgs? env bs pt with
          | none => simp [hH, hT] at h
          | some tVal =>
              simp only [hH, hT, Option.some.injEq] at h
              subst h
              simp only [ContextualAssignment.instantiateArgs]
              refine congrArg₂ Args.cons ?_ (instPartialArgs?_sound bs pt hT σ hext)
              rw [instMeta_child_eq σ childBs bs ph, instPartial?_sound (childBs ++ bs) ph hH σ hext]
end

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)]

/-- Decidable equality on `withMetas S M` operators. -/
instance {M : List (MetaArity S)} (s : (withMetas S M).Srt) :
    DecidableEq ((withMetas S M).Op s) :=
  instDecidableEqSum

/-- Bind metavariable `i` to `val`, checking structural equality if `i` is already bound
(handling both linear and non-linear pattern occurrences faithfully). -/
def PartialEnv.bind? {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) (i : Fin M.length)
    (val : Term S ((M.get i).1 ++ Γ) (M.get i).2) : Option (PartialEnv S M Γ) :=
  match env i with
  | none =>
      some fun j =>
        if h : j = i then h ▸ some val else env j
  | some prev =>
      if prev = val then some env else none

omit [DecidableEq S.Srt] in
private theorem bind?_le_and_mem {M : List (MetaArity S)} {Γ : Ctx S}
    {env env' : PartialEnv S M Γ} {i : Fin M.length}
    {val : Term S ((M.get i).1 ++ Γ) (M.get i).2}
    (h : env.bind? i val = some env') :
    EnvLe env env' ∧ env' i = some val := by
  unfold PartialEnv.bind? at h
  cases hCur : env i with
  | none =>
      simp only [hCur, Option.some.injEq] at h
      subst h
      refine ⟨fun j w hj => ?_, by simp⟩
      by_cases hji : j = i
      · subst hji; rw [hCur] at hj; cases hj
      · simp [hji, hj]
  | some prev =>
      simp only [hCur] at h
      split at h
      · next hEq =>
          cases h
          exact ⟨envLe_refl env, hEq ▸ hCur⟩
      · cases h

mutual
/-- Generic executable identity-spine higher-order pattern matcher over any decidable binding
signature `S`. -/
def matchMilPat {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) :
    (bs : Ctx S) → {s : S.Srt} →
    MilHOPat S M bs s → MilHOTerm S (bs ++ Γ) s → Option (PartialEnv S M Γ)
  | bs, _, .var v, .var w =>
      if injPrefix bs v = w then some env else none
  | bs, _, .var _, .op _ _ => none
  | bs, _, .op (.inl f) patArgs, .op g termArgs =>
      if hfg : f = g then
        matchMilArgs env bs patArgs (hfg ▸ termArgs)
      else none
  | _, _, .op (.inl _) _, .var _ => none
  | bs, _, .op (.inr (.mk i)) patArgs, t =>
      if hBs : bs = (M.get i).1 then
        let patArgs' : Args (withMetas S M) ((M.get i).1.map fun b => ([], b)) (M.get i).1 :=
          cast (congrArg (Args (withMetas S M) ((M.get i).1.map fun b => ([], b))) hBs) patArgs
        if patArgs' = idArgs (M := M) (M.get i).1 then
          env.bind? i (castTermCtx (congrArg (· ++ Γ) hBs) t)
        else none
      else none

/-- Argument-list companion to `matchMilPat`, opening each argument's declared binders. -/
def matchMilArgs {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) (bs : Ctx S) :
    {as : List (List S.Srt × S.Srt)} →
    Args (withMetas S M) as bs → Args S as (bs ++ Γ) → Option (PartialEnv S M Γ)
  | [], .nil, .nil => some env
  | (childBs, _) :: _, .cons ph pt, .cons th tt =>
      match matchMilPat env (childBs ++ bs) ph
          (castTermCtx (List.append_assoc childBs bs Γ).symm th) with
      | none => none
      | some env' => matchMilArgs env' bs pt tt
end

mutual
/-- Soundness of `matchMilPat`: matching extends the environment monotonically, and any
total assignment `σ` extending the resulting environment instantiates `p` to `t`. -/
theorem matchMilPat_sound {M : List (MetaArity S)} {Γ : Ctx S} :
    ∀ {env env' : PartialEnv S M Γ} (bs : Ctx S) {s : S.Srt}
      (p : MilHOPat S M bs s) (t : MilHOTerm S (bs ++ Γ) s),
      matchMilPat env bs p t = some env' →
      EnvLe env env' ∧ ∀ σ, EnvExtends env' σ → instMeta σ bs p = t
  | env, env', bs, _, .var v, .var w, h => by
      simp only [matchMilPat] at h
      split at h
      · next hEq =>
          cases h
          exact ⟨envLe_refl env, fun σ _ => by simp [instMeta, ContextualAssignment.instantiate, hEq]⟩
      · cases h
  | _, _, _, _, .var _, .op _ _, h => by simp only [matchMilPat] at h; cases h
  | _, _, _, _, .op (.inl _) _, .var _, h => by simp only [matchMilPat] at h; cases h
  | env, env', bs, _, .op (.inl f) patArgs, .op g termArgs, h => by
      simp only [matchMilPat] at h
      split at h
      · next hfg =>
          subst hfg
          obtain ⟨hle, hArgs⟩ := matchMilArgs_sound bs patArgs termArgs h
          refine ⟨hle, fun σ hext => ?_⟩
          simp only [instMeta, ContextualAssignment.instantiate]
          exact congrArg (Term.op f) (hArgs σ hext)
      · cases h
  | env, env', bs, _, .op (.inr (.mk i)) patArgs, t, h => by
      simp only [matchMilPat] at h
      split at h
      · next hBs =>
          subst hBs
          simp only [cast_eq] at h
          split at h
          · next hId =>
              rw [hId]
              obtain ⟨hle, hMem⟩ := bind?_le_and_mem h
              refine ⟨hle, fun σ hext => ?_⟩
              rw [instMeta_meta_idArgs, hext i _ hMem]
              rfl
          · cases h
      · cases h

theorem matchMilArgs_sound {M : List (MetaArity S)} {Γ : Ctx S} :
    ∀ {env env' : PartialEnv S M Γ} (bs : Ctx S)
      {as : List (List S.Srt × S.Srt)}
      (patArgs : Args (withMetas S M) as bs) (termArgs : Args S as (bs ++ Γ)),
      matchMilArgs env bs patArgs termArgs = some env' →
      EnvLe env env' ∧ ∀ σ, EnvExtends env' σ →
        ContextualAssignment.instantiateArgs σ
          (ContextualAssignment.weakenSub bs (fun _ v => .var v))
          (fun _ v => .var (injPrefix bs v)) patArgs = termArgs
  | env, env', _, [], .nil, .nil, h => by
      cases h; exact ⟨envLe_refl env, fun _ _ => rfl⟩
  | env, env', bs, (childBs, _) :: _, .cons ph pt, .cons th tt, h => by
      simp only [matchMilArgs] at h
      cases hHead : matchMilPat env (childBs ++ bs) ph
          (castTermCtx (List.append_assoc childBs bs Γ).symm th) with
      | none => simp [hHead] at h
      | some env1 =>
          simp only [hHead] at h
          obtain ⟨hle1, hP1⟩ := matchMilPat_sound (childBs ++ bs) ph _ hHead
          obtain ⟨hle2, hP2⟩ := matchMilArgs_sound bs pt tt h
          refine ⟨envLe_trans hle1 hle2, fun σ hext => ?_⟩
          simp only [ContextualAssignment.instantiateArgs]
          refine congrArg₂ Args.cons ?_ (hP2 σ hext)
          rw [instMeta_child_eq σ childBs bs ph, hP1 σ (envExtends_of_le hle2 hext)]
          exact castTermCtx_symm_cancel (List.append_assoc childBs bs Γ).symm th
end

/-- Generic executable premise evaluator threading partial metavariable bindings across
a list of `MilHOPremise` conditions. -/
def execMilPremises {M : List (MetaArity S)} {Γ : Ctx S}
    (stepFn : ∀ {Δ : Ctx S} {s : S.Srt}, MilHOTerm S Δ s → List (MilHOTerm S Δ s))
    (env : PartialEnv S M Γ) :
    List (MilHOPremise S M) → List (PartialEnv S M Γ)
  | [] => [env]
  | p :: ps =>
      match instPartial? env p.binders p.lhs with
      | none => []
      | some src =>
          (stepFn src).flatMap fun dst =>
            match matchMilPat env p.binders p.rhs dst with
            | none => []
            | some env' => execMilPremises stepFn env' ps

/-- Execute a single `MilHORewrite` rule against term `t` using recursive stepper `stepFn`. -/
def execMilRule {Γ : Ctx S} {s : S.Srt}
    (stepFn : ∀ {Δ : Ctx S} {r : S.Srt}, MilHOTerm S Δ r → List (MilHOTerm S Δ r))
    (r : MilHORewrite S) (t : MilHOTerm S Γ s) : List (MilHOTerm S Γ s) :=
  if hSort : r.sort = s then
    let t' : MilHOTerm S ([] ++ Γ) r.sort := hSort ▸ t
    match matchMilPat PartialEnv.empty [] r.lhs t' with
    | none => []
    | some env0 =>
        (execMilPremises stepFn env0 r.premises).filterMap fun envEnd =>
          match envEnd.toAssignment? with
          | none => none
          | some σ => some (hSort ▸ instMeta σ [] r.rhs)
  else []

/-- **Generic Executable Higher-Order `mil:rewrite` Step Engine (`execMilStep`)**:
Works over ANY decidable many-sorted binding signature `S` and ANY rule list `rules`. -/
def execMilStep : ℕ → List (MilHORewrite S) →
    {Γ : Ctx S} → {s : S.Srt} → MilHOTerm S Γ s → List (MilHOTerm S Γ s)
  | 0, _, _, _, _ => []
  | fuel + 1, rules, _, _, t =>
      rules.flatMap fun r => execMilRule (fun u => execMilStep fuel rules u) r t

private theorem execMilPremises_sound {M : List (MetaArity S)} {Γ : Ctx S}
    {rules : List (MilHORewrite S)}
    {stepFn : ∀ {Δ : Ctx S} {s : S.Srt}, MilHOTerm S Δ s → List (MilHOTerm S Δ s)}
    (hStepSound : ∀ {Δ : Ctx S} {s : S.Srt} (u u' : MilHOTerm S Δ s),
      u' ∈ stepFn u → MilHORewriteStep rules u u') :
    ∀ (ps : List (MilHOPremise S M)) (env envEnd : PartialEnv S M Γ),
      envEnd ∈ execMilPremises stepFn env ps →
      EnvLe env envEnd ∧
      ∀ σ, EnvExtends envEnd σ →
        ∀ p ∈ ps, MilHORewriteStep rules (instMeta σ p.binders p.lhs) (instMeta σ p.binders p.rhs)
  | [], env, envEnd, hMem => by
      simp only [execMilPremises, List.mem_singleton] at hMem
      rw [hMem]
      exact ⟨envLe_refl env, fun _ _ _ hp => nomatch hp⟩
  | p :: ps, env, envEnd, hMem => by
      simp only [execMilPremises] at hMem
      cases hSrc : instPartial? env p.binders p.lhs with
      | none => simp [hSrc] at hMem
      | some src =>
          simp only [hSrc, List.mem_flatMap] at hMem
          obtain ⟨dst, hDstMem, hTailMem⟩ := hMem
          cases hMatch : matchMilPat env p.binders p.rhs dst with
          | none => simp [hMatch] at hTailMem
          | some env1 =>
              simp only [hMatch] at hTailMem
              obtain ⟨hle1, hRhs⟩ := matchMilPat_sound p.binders p.rhs dst hMatch
              obtain ⟨hle2, hRest⟩ := execMilPremises_sound hStepSound ps env1 envEnd hTailMem
              refine ⟨envLe_trans hle1 hle2, fun σ hext q hq => ?_⟩
              simp only [List.mem_cons] at hq
              rcases hq with hqp | hqRest
              · rw [hqp, instPartial?_sound p.binders p.lhs hSrc σ
                      (envExtends_of_le (envLe_trans hle1 hle2) hext),
                    hRhs σ (envExtends_of_le hle2 hext)]
                exact hStepSound src dst hDstMem
              · exact hRest σ hext q hqRest

/-- **Universal Soundness of the Executable Generic Interpreter (`execMilStep_sound`)**:
For EVERY decidable binding signature `S`, EVERY rule list `rules : List (MilHORewrite S)`,
and EVERY fuel bound `fuel`, every term emitted by `execMilStep fuel rules t` is a genuine
`MilHORewriteStep rules t t'`! -/
theorem execMilStep_sound :
    ∀ (fuel : ℕ) (rules : List (MilHORewrite S)) {Γ : Ctx S} {s : S.Srt}
      {t t' : MilHOTerm S Γ s},
      t' ∈ execMilStep fuel rules t → MilHORewriteStep rules t t'
  | 0, _, _, _, _, _, h => by simp [execMilStep] at h
  | fuel + 1, rules, Γ, s, t, t', h => by
      simp only [execMilStep, List.mem_flatMap] at h
      obtain ⟨r, hr, hRule⟩ := h
      simp only [execMilRule] at hRule
      split at hRule
      · next hSort =>
          subst hSort
          simp only at hRule
          cases hLhs : matchMilPat PartialEnv.empty [] r.lhs t with
          | none => simp [hLhs] at hRule
          | some env0 =>
              simp only [hLhs, List.mem_filterMap] at hRule
              obtain ⟨envEnd, hPremMem, hEmit⟩ := hRule
              cases hTot : envEnd.toAssignment? with
              | none => simp [hTot] at hEmit
              | some σ =>
                  simp only [hTot, Option.some.injEq] at hEmit
                  subst hEmit
                  have hExtEnd := envExtends_toAssignment? hTot
                  obtain ⟨_, hLhsEq⟩ := matchMilPat_sound [] r.lhs t hLhs
                  obtain ⟨hlePrem, hPremValid⟩ := execMilPremises_sound
                    (fun u u' hu => execMilStep_sound fuel rules hu) r.premises env0 envEnd hPremMem
                  have hEqT : instMeta σ [] r.lhs = t :=
                    hLhsEq σ (envExtends_of_le hlePrem hExtEnd)
                  rw [← hEqT]
                  exact MilHORewriteStep.apply hr σ (hPremValid σ hExtEnd)
      · simp at hRule

end GenericExecutableInterpreter

/-! ## Section 3: Standalone Source `FullLambda` Calculus, Alpha-Equivalence, and Capture -/

/-- Standalone intrinsically-scoped source `FullLambda` terms matching `FullLambda.module`
(`Lam`, `App`, `Ok`, `Err` plus de Bruijn variables `var`). -/
inductive FullLambdaTerm : ℕ → Type where
  | var {n : ℕ} (i : Fin n) : FullLambdaTerm n
  | lam {n : ℕ} (body : FullLambdaTerm (n + 1)) : FullLambdaTerm n
  | app {n : ℕ} (fn arg : FullLambdaTerm n) : FullLambdaTerm n
  | ok {n : ℕ} : FullLambdaTerm n
  | err {n : ℕ} : FullLambdaTerm n
  deriving DecidableEq, Repr

namespace FullLambdaTerm

/-- Lift a variable renaming under one lambda binder. -/
def liftRen {m n : ℕ} (ρ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

/-- Capture-avoiding renaming of `FullLambdaTerm`. -/
def rename {m n : ℕ} (ρ : Fin m → Fin n) : FullLambdaTerm m → FullLambdaTerm n
  | .var i => .var (ρ i)
  | .lam b => .lam (rename (liftRen ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)
  | .ok => .ok
  | .err => .err

/-- Weaken a `FullLambdaTerm` by shifting every free index by `+1`. -/
def weaken {n : ℕ} (t : FullLambdaTerm n) : FullLambdaTerm (n + 1) :=
  rename Fin.succ t

/-- Lift a simultaneous substitution under one lambda binder (weakening substituted terms
so free variables are NEVER captured by the newly traversed binder). -/
def liftSub {m n : ℕ} (σ : Fin m → FullLambdaTerm n) : Fin (m + 1) → FullLambdaTerm (n + 1) :=
  Fin.cases (.var 0) (fun i => weaken (σ i))

/-- Simultaneous capture-avoiding substitution on `FullLambdaTerm`. -/
def subst {m n : ℕ} (σ : Fin m → FullLambdaTerm n) : FullLambdaTerm m → FullLambdaTerm n
  | .var i => σ i
  | .lam b => .lam (subst (liftSub σ) b)
  | .app f a => .app (subst σ f) (subst σ a)
  | .ok => .ok
  | .err => .err

/-- Single-variable capture-avoiding β-substitution `[arg / #0] body`. -/
def subst0 {n : ℕ} (body : FullLambdaTerm (n + 1)) (arg : FullLambdaTerm n) : FullLambdaTerm n :=
  subst (Fin.cases arg (fun i => .var i)) body

/-- **Naive (NON-capture-avoiding) substitution** for negative control comparison:
replaces variable at depth `d` with `arg` WITHOUT weakening/shifting `arg`'s free variables
under intervening binders, causing free-variable capture! -/
def liftSubNaive {m n : ℕ} (σ : Fin m → FullLambdaTerm n) :
    Fin (m + 1) → FullLambdaTerm (n + 1) :=
  Fin.cases (.var 0) (fun i =>
    -- Buggy lifting: leaves indices numerically unchanged via Fin.castSucc instead of Fin.succ!
    rename Fin.castSucc (σ i))

def substNaive {m n : ℕ} (σ : Fin m → FullLambdaTerm n) : FullLambdaTerm m → FullLambdaTerm n
  | .var i => σ i
  | .lam b => .lam (substNaive (liftSubNaive σ) b)
  | .app f a => .app (substNaive σ f) (substNaive σ a)
  | .ok => .ok
  | .err => .err

def naiveSubst0 {n : ℕ} (body : FullLambdaTerm (n + 1)) (arg : FullLambdaTerm n) :
    FullLambdaTerm n :=
  substNaive (Fin.cases arg (fun i => .var i)) body

end FullLambdaTerm

/-- **Standalone Source `FullLambda` 1-Step Reduction (`FullLambdaStep`)**:
Matches `FullLambda.module` 1-to-1 (`Beta`, `AppLeft`, `AppRight`, `LamBody`). -/
inductive FullLambdaStep : {n : ℕ} → FullLambdaTerm n → FullLambdaTerm n → Prop where
  | beta {n : ℕ} (body : FullLambdaTerm (n + 1)) (arg : FullLambdaTerm n) :
      FullLambdaStep (.app (.lam body) arg) (body.subst0 arg)
  | appLeft {n : ℕ} {f f' a : FullLambdaTerm n} :
      FullLambdaStep f f' → FullLambdaStep (.app f a) (.app f' a)
  | appRight {n : ℕ} {f a a' : FullLambdaTerm n} :
      FullLambdaStep a a' → FullLambdaStep (.app f a) (.app f a')
  | lamBody {n : ℕ} {b b' : FullLambdaTerm (n + 1)} :
      FullLambdaStep b b' → FullLambdaStep (.lam b) (.lam b')

/-! ### Named Surface Lambda Terms and Alpha-Equivalence Erasure -/

/-- Named surface lambda syntax for verifying alpha-preservation under name erasure. -/
inductive NamedLambda where
  | nvar (x : String)
  | nlam (x : String) (body : NamedLambda)
  | napp (f a : NamedLambda)
  | nok
  | nerr
  deriving DecidableEq, Repr

/-- Resolve a name in a binder stack `env` to its de Bruijn index. -/
def lookupName : (env : List String) → String → Option (Fin env.length)
  | [], _ => none
  | y :: ys, x =>
      if x = y then some 0
      else (lookupName ys x).map Fin.succ

/-- Option-lifted application used by `eraseNamed`. -/
def optApp {n : ℕ} (f a : Option (FullLambdaTerm n)) : Option (FullLambdaTerm n) :=
  match f, a with
  | some f', some a' => some (.app f' a')
  | _, _ => none

/-- Erase named binders to canonical alpha-quotiented `FullLambdaTerm env.length`. -/
def eraseNamed (env : List String) : NamedLambda → Option (FullLambdaTerm env.length)
  | .nvar x => (lookupName env x).map FullLambdaTerm.var
  | .nlam x b => (eraseNamed (x :: env) b).map FullLambdaTerm.lam
  | .napp f a => optApp (eraseNamed env f) (eraseNamed env a)
  | .nok => some .ok
  | .nerr => some .err

/-- Substitute name `x` by fresh name `y` in a named term, respecting shadowing. -/
def renameFreeName (x y : String) : NamedLambda → NamedLambda
  | .nvar z => if z = x then .nvar y else .nvar z
  | .nlam z b => if z = x then .nlam z b else .nlam z (renameFreeName x y b)
  | .napp f a => .napp (renameFreeName x y f) (renameFreeName x y a)
  | .nok => .nok
  | .nerr => .nerr

/-- Predicate asserting name `y` does not occur anywhere in a named term (freshness). -/
def nameAbsent (y : String) : NamedLambda → Bool
  | .nvar z => z != y
  | .nlam z b => (z != y) && nameAbsent y b
  | .napp f a => nameAbsent y f && nameAbsent y a
  | .nok => true
  | .nerr => true

private theorem option_map_heq {α₁ α₂ β₁ β₂ : Type}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (f₁ : α₁ → β₁) (f₂ : α₂ → β₂)
    (o₁ : Option α₁) (o₂ : Option α₂) (hf : HEq f₁ f₂) (ho : HEq o₁ o₂) :
    HEq (o₁.map f₁) (o₂.map f₂) := by
  subst hα; subst hβ; cases hf; cases ho; rfl

private theorem fin_succ_heq {m n : ℕ} (h : m = n) :
    HEq (Fin.succ (n := m)) (Fin.succ (n := n)) := by
  subst h; rfl

private theorem fin_some_zero_heq {m n : ℕ} (h : m = n) :
    HEq (some (0 : Fin (m + 1))) (some (0 : Fin (n + 1))) := by
  subst h; rfl

private theorem fullLambda_var_heq {m n : ℕ} (h : m = n) :
    HEq (FullLambdaTerm.var (n := m)) (FullLambdaTerm.var (n := n)) := by
  subst h; rfl

private theorem fullLambda_lam_heq {m n : ℕ} (h : m = n) :
    HEq (FullLambdaTerm.lam (n := m)) (FullLambdaTerm.lam (n := n)) := by
  subst h; rfl

private theorem fullLambda_ok_heq {m n : ℕ} (h : m = n) :
    HEq (some (.ok : FullLambdaTerm m)) (some (.ok : FullLambdaTerm n)) := by
  subst h; rfl

private theorem fullLambda_err_heq {m n : ℕ} (h : m = n) :
    HEq (some (.err : FullLambdaTerm m)) (some (.err : FullLambdaTerm n)) := by
  subst h; rfl

private theorem fullLambda_app_opt_heq {m n : ℕ} (h : m = n)
    {f₁ a₁ : Option (FullLambdaTerm m)} {f₂ a₂ : Option (FullLambdaTerm n)}
    (hf : HEq f₁ f₂) (ha : HEq a₁ a₂) :
    HEq (optApp f₁ a₁) (optApp f₂ a₂) := by
  subst h; cases hf; cases ha; rfl

private theorem lookupName_rename_heq (x y : String) (env : List String) :
    ∀ (pre : List String) (z : String),
      x ∉ pre → y ∉ pre → z ≠ y →
      HEq (lookupName (pre ++ y :: env) (if z = x then y else z))
          (lookupName (pre ++ x :: env) z)
  | [], z, _, _, hzy => by
      simp only [List.nil_append, lookupName]
      by_cases hzx : z = x
      · simp [hzx]
      · simp [hzx, hzy]
  | hd :: tl, z, hx, hy, hzy => by
      simp only [List.mem_cons, not_or] at hx hy
      simp only [List.cons_append, lookupName]
      have hLen : (tl ++ y :: env).length = (tl ++ x :: env).length := by simp
      have ih := lookupName_rename_heq x y env tl z hx.2 hy.2 hzy
      by_cases hzx : z = x
      · subst hzx
        simp only [↓reduceIte] at ih
        simp only [↓reduceIte, hx.1, hy.1]
        exact option_map_heq (congrArg Fin hLen) (congrArg Fin (congrArg Nat.succ hLen))
          Fin.succ Fin.succ _ _ (fin_succ_heq hLen) ih
      · simp only [hzx, ↓reduceIte] at ih ⊢
        by_cases hzh : z = hd
        · simp only [hzh, ↓reduceIte]
          exact fin_some_zero_heq hLen
        · simp only [hzh, ↓reduceIte]
          exact option_map_heq (congrArg Fin hLen) (congrArg Fin (congrArg Nat.succ hLen))
            Fin.succ Fin.succ _ _ (fin_succ_heq hLen) ih

private theorem lookupName_shadow_heq (z y : String) (env : List String) :
    ∀ (pre : List String) (v : String),
      z ∈ pre → y ∉ pre → v ≠ y →
      HEq (lookupName (pre ++ y :: env) v) (lookupName (pre ++ z :: env) v)
  | [], _, hz, _, _ => nomatch hz
  | hd :: tl, v, hz, hy, hvy => by
      simp only [List.mem_cons] at hz
      simp only [List.mem_cons, not_or] at hy
      simp only [List.cons_append, lookupName]
      have hLen : (tl ++ y :: env).length = (tl ++ z :: env).length := by simp
      by_cases hvh : v = hd
      · simp only [hvh, ↓reduceIte]
        exact fin_some_zero_heq hLen
      · simp only [hvh, ↓reduceIte]
        rcases hz with rfl | hztl
        · have hAfter : ∀ (r : List String), y ∉ r →
              HEq (lookupName (r ++ y :: env) v) (lookupName (r ++ z :: env) v) := by
            intro r hyr
            induction r with
            | nil =>
                simp only [List.nil_append, lookupName, hvy, hvh, ↓reduceIte]
                rfl
            | cons a as iha =>
                simp only [List.mem_cons, not_or] at hyr
                simp only [List.cons_append, lookupName]
                have hLr : (as ++ y :: env).length = (as ++ z :: env).length := by simp
                by_cases hva : v = a
                · simp only [hva, ↓reduceIte]
                  exact fin_some_zero_heq hLr
                · simp only [hva, ↓reduceIte]
                  exact option_map_heq (congrArg Fin hLr) (congrArg Fin (congrArg Nat.succ hLr))
                    Fin.succ Fin.succ _ _ (fin_succ_heq hLr) (iha hyr.2)
          exact option_map_heq (congrArg Fin hLen) (congrArg Fin (congrArg Nat.succ hLen))
            Fin.succ Fin.succ _ _ (fin_succ_heq hLen) (hAfter tl hy.2)
        · exact option_map_heq (congrArg Fin hLen) (congrArg Fin (congrArg Nat.succ hLen))
            Fin.succ Fin.succ _ _ (fin_succ_heq hLen)
            (lookupName_shadow_heq z y env tl v hztl hy.2 hvy)

private theorem eraseNamed_shadow_heq (z y : String) (env : List String) :
    ∀ (pre : List String) (u : NamedLambda),
      z ∈ pre → y ∉ pre → nameAbsent y u = true →
      HEq (eraseNamed (pre ++ y :: env) u) (eraseNamed (pre ++ z :: env) u) := by
  intro pre u hz hy hAbs
  induction u generalizing pre with
  | nok =>
      exact fullLambda_ok_heq (by simp)
  | nerr =>
      exact fullLambda_err_heq (by simp)
  | nvar v =>
      simp only [nameAbsent, bne_iff_ne] at hAbs
      have hL : (pre ++ y :: env).length = (pre ++ z :: env).length := by simp
      exact option_map_heq (congrArg Fin hL) (congrArg FullLambdaTerm hL)
        FullLambdaTerm.var FullLambdaTerm.var _ _
        (fullLambda_var_heq hL) (lookupName_shadow_heq z y env pre v hz hy hAbs)
  | nlam w body ih =>
      simp only [nameAbsent, Bool.and_eq_true, bne_iff_ne] at hAbs
      have hL : (pre ++ y :: env).length = (pre ++ z :: env).length := by simp
      have hStep := ih (w :: pre) (List.mem_cons_of_mem w hz)
        (by simp [Ne.symm hAbs.1, hy]) hAbs.2
      exact option_map_heq (congrArg (fun k => FullLambdaTerm (k + 1)) hL)
        (congrArg FullLambdaTerm hL) FullLambdaTerm.lam FullLambdaTerm.lam _ _
        (fullLambda_lam_heq hL) hStep
  | napp f a ihf iha =>
      simp only [nameAbsent, Bool.and_eq_true] at hAbs
      simp only [eraseNamed]
      have hL : (pre ++ y :: env).length = (pre ++ z :: env).length := by simp
      exact fullLambda_app_opt_heq hL (ihf pre hz hy hAbs.1) (iha pre hz hy hAbs.2)

private theorem eraseNamed_renameFree_heq (x y : String) (env : List String) :
    ∀ (pre : List String) (t : NamedLambda),
      x ∉ pre → y ∉ pre → nameAbsent y t = true →
      HEq (eraseNamed (pre ++ y :: env) (renameFreeName x y t))
          (eraseNamed (pre ++ x :: env) t) := by
  intro pre t hx hy hAbs
  induction t generalizing pre with
  | nok =>
      exact fullLambda_ok_heq (by simp)
  | nerr =>
      exact fullLambda_err_heq (by simp)
  | nvar z =>
      simp only [nameAbsent, bne_iff_ne] at hAbs
      have hL : (pre ++ y :: env).length = (pre ++ x :: env).length := by simp
      simp only [renameFreeName]
      have hVar : eraseNamed (pre ++ y :: env) (if z = x then .nvar y else .nvar z) =
          (lookupName (pre ++ y :: env) (if z = x then y else z)).map FullLambdaTerm.var := by
        split <;> rfl
      rw [hVar]
      exact option_map_heq (congrArg Fin hL) (congrArg FullLambdaTerm hL)
        FullLambdaTerm.var FullLambdaTerm.var _ _
        (fullLambda_var_heq hL) (lookupName_rename_heq x y env pre z hx hy hAbs)
  | nlam z b ih =>
      simp only [nameAbsent, Bool.and_eq_true, bne_iff_ne] at hAbs
      have hL : (pre ++ y :: env).length = (pre ++ x :: env).length := by simp
      by_cases hzx : z = x
      · subst hzx
        simp only [renameFreeName, ↓reduceIte, eraseNamed]
        have hSh := eraseNamed_shadow_heq z y env (z :: pre) b List.mem_cons_self
          (by simp [Ne.symm hAbs.1, hy]) hAbs.2
        exact option_map_heq (congrArg (fun k => FullLambdaTerm (k + 1)) hL)
          (congrArg FullLambdaTerm hL) FullLambdaTerm.lam FullLambdaTerm.lam _ _
          (fullLambda_lam_heq hL) hSh
      · simp only [renameFreeName, hzx, ↓reduceIte, eraseNamed]
        have hStep := ih (z :: pre) (by simp [Ne.symm hzx, hx])
          (by simp [Ne.symm hAbs.1, hy]) hAbs.2
        exact option_map_heq (congrArg (fun k => FullLambdaTerm (k + 1)) hL)
          (congrArg FullLambdaTerm hL) FullLambdaTerm.lam FullLambdaTerm.lam _ _
          (fullLambda_lam_heq hL) hStep
  | napp f a ihf iha =>
      simp only [nameAbsent, Bool.and_eq_true] at hAbs
      simp only [renameFreeName, eraseNamed]
      have hL : (pre ++ y :: env).length = (pre ++ x :: env).length := by simp
      exact fullLambda_app_opt_heq hL (ihf pre hx hy hAbs.1) (iha pre hx hy hAbs.2)

/-- **Alpha-Equivalence Binder-Renaming Theorem (`eraseNamed_renameBinder`)**:
Renaming a lambda binder `x` to any fresh name `y` (`nameAbsent y b = true`) produces the
EXACT SAME erased `FullLambdaTerm` (and hence the exact same encoded `MilHOTerm`). -/
theorem eraseNamed_renameBinder (env : List String) (x y : String) (b : NamedLambda)
    (hFresh : nameAbsent y b = true) :
    eraseNamed env (.nlam y (renameFreeName x y b)) = eraseNamed env (.nlam x b) := by
  simp only [eraseNamed]
  exact congrArg (Option.map FullLambdaTerm.lam)
    (eq_of_heq (eraseNamed_renameFree_heq x y env [] b (by simp) (by simp) hFresh))

/-! ## Section 4: Lowering `FullLambda` to MeTTa-IL (`fullLambdaSig`, `lowerFullLambda`) -/

/-- Constructors of `FullLambda.module` (`Lam`, `App`, `Ok`, `Err`). -/
inductive FullLambdaOp : Unit → Type where
  | lam : FullLambdaOp ()
  | app : FullLambdaOp ()
  | ok  : FullLambdaOp ()
  | err : FullLambdaOp ()
  deriving DecidableEq, Repr

/-- Single-sorted binding signature of `FullLambda.module`:
`Lam` binds 1 term variable, `App` takes 2 non-binding arguments, `Ok` and `Err` are nullary. -/
abbrev fullLambdaSig : Signature where
  Srt := Unit
  Op := FullLambdaOp
  arity := fun {_} o => match o with
    | .lam => [([()], ())]
    | .app => [([], ()), ([], ())]
    | .ok  => []
    | .err => []

instance : DecidableEq fullLambdaSig.Srt := inferInstanceAs (DecidableEq Unit)
instance (s : fullLambdaSig.Srt) : DecidableEq (fullLambdaSig.Op s) := by
  cases s; exact inferInstanceAs (DecidableEq (FullLambdaOp ()))

/-- Canonical `n`-variable context `[(), ..., ()]` in `fullLambdaSig`. -/
abbrev ctxOf (n : ℕ) : Ctx fullLambdaSig := List.replicate n ()

/-- Convert `Fin n` to an intrinsic binding variable `Var (ctxOf n) ()`. -/
def finToVar : {n : ℕ} → Fin n → Var (ctxOf n) ()
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.cases .zero (fun j => .succ (finToVar j)) i

/-- Convert an intrinsic binding variable `Var (ctxOf n) ()` back to `Fin n`. -/
def varToFin : {n : ℕ} → Var (ctxOf n) () → Fin n
  | 0, v => nomatch v
  | _ + 1, .zero => 0
  | _ + 1, .succ w => (varToFin w).succ

theorem varToFin_zero {n : ℕ} : varToFin (n := n + 1) .zero = 0 := rfl

theorem varToFin_succ {n : ℕ} (w : Var (ctxOf n) ()) :
    varToFin (n := n + 1) (.succ w) = (varToFin w).succ := rfl

theorem finToVar_zero {n : ℕ} : finToVar (n := n + 1) 0 = .zero := rfl

theorem finToVar_succ {n : ℕ} (i : Fin n) :
    finToVar (n := n + 1) i.succ = .succ (finToVar i) := rfl

theorem varToFin_finToVar : ∀ {n : ℕ} (i : Fin n), varToFin (finToVar i) = i
  | 0, i => Fin.elim0 i
  | _ + 1, i => by
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j
        rw [finToVar_succ, varToFin_succ, varToFin_finToVar j]

theorem finToVar_varToFin : ∀ {n : ℕ} (v : Var (ctxOf n) ()), finToVar (varToFin v) = v
  | 0, v => nomatch v
  | _ + 1, .zero => rfl
  | _ + 1, .succ w => by
      rw [varToFin_succ, finToVar_succ, finToVar_varToFin w]

/-- Smart constructors for `MilHOTerm fullLambdaSig`. -/
abbrev milLam {Γ : Ctx fullLambdaSig} (b : MilHOTerm fullLambdaSig (() :: Γ) ()) :
    MilHOTerm fullLambdaSig Γ () :=
  .op FullLambdaOp.lam (.cons b .nil)

abbrev milApp {Γ : Ctx fullLambdaSig} (f a : MilHOTerm fullLambdaSig Γ ()) :
    MilHOTerm fullLambdaSig Γ () :=
  .op FullLambdaOp.app (.cons f (.cons a .nil))

abbrev milOk {Γ : Ctx fullLambdaSig} : MilHOTerm fullLambdaSig Γ () :=
  .op FullLambdaOp.ok .nil

abbrev milErr {Γ : Ctx fullLambdaSig} : MilHOTerm fullLambdaSig Γ () :=
  .op FullLambdaOp.err .nil

/-- Encode standalone source `FullLambdaTerm n` into `MilHOTerm fullLambdaSig (ctxOf n) ()`. -/
def encodeFullLambda : {n : ℕ} → FullLambdaTerm n → MilHOTerm fullLambdaSig (ctxOf n) ()
  | _, .var i => .var (finToVar i)
  | _, .lam b => milLam (encodeFullLambda b)
  | _, .app f a => milApp (encodeFullLambda f) (encodeFullLambda a)
  | _, .ok => milOk
  | _, .err => milErr

/-- Decode `MilHOTerm fullLambdaSig (ctxOf n) ()` back to standalone `FullLambdaTerm n`. -/
def decodeFullLambda : {n : ℕ} → MilHOTerm fullLambdaSig (ctxOf n) () → FullLambdaTerm n
  | _, .var v => .var (varToFin v)
  | n, .op .lam (.cons b .nil) => .lam (decodeFullLambda (n := n + 1) b)
  | n, .op .app (.cons f (.cons a .nil)) =>
      .app (decodeFullLambda (n := n) f) (decodeFullLambda (n := n) a)
  | _, .op .ok .nil => .ok
  | _, .op .err .nil => .err
termination_by _ t => termSize t
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

theorem decode_encodeFullLambda :
    ∀ {n : ℕ} (t : FullLambdaTerm n), decodeFullLambda (encodeFullLambda t) = t
  | _, .var i => by
      simp only [encodeFullLambda, decodeFullLambda, varToFin_finToVar]
  | n, .lam b => by
      simp only [encodeFullLambda, milLam, decodeFullLambda]
      exact congrArg FullLambdaTerm.lam (decode_encodeFullLambda (n := n + 1) b)
  | n, .app f a => by
      simp only [encodeFullLambda, milApp, decodeFullLambda]
      exact congrArg₂ FullLambdaTerm.app (decode_encodeFullLambda f) (decode_encodeFullLambda a)
  | _, .ok => by simp only [encodeFullLambda, milOk, decodeFullLambda]
  | _, .err => by simp only [encodeFullLambda, milErr, decodeFullLambda]

theorem encode_decodeFullLambda :
    ∀ {n : ℕ} (u : MilHOTerm fullLambdaSig (ctxOf n) ()),
      encodeFullLambda (decodeFullLambda u) = u
  | _, .var v => by
      simp only [decodeFullLambda, encodeFullLambda, finToVar_varToFin]
  | n, .op .lam (.cons b .nil) => by
      simp only [decodeFullLambda, encodeFullLambda]
      exact congrArg milLam (encode_decodeFullLambda (n := n + 1) b)
  | n, .op .app (.cons f (.cons a .nil)) => by
      simp only [decodeFullLambda, encodeFullLambda]
      exact congrArg₂ milApp
        (encode_decodeFullLambda (n := n) f) (encode_decodeFullLambda (n := n) a)
  | _, .op .ok .nil => by simp only [decodeFullLambda, encodeFullLambda, milOk]
  | _, .op .err .nil => by simp only [decodeFullLambda, encodeFullLambda, milErr]
termination_by _ u => termSize u
decreasing_by all_goals (simp only [termSize, argsSize]; omega)

theorem encodeFullLambda_injective {n : ℕ} :
    Function.Injective (encodeFullLambda (n := n)) :=
  Function.LeftInverse.injective decode_encodeFullLambda

/-- Renaming commutes with `encodeFullLambda`. -/
theorem encodeFullLambda_rename :
    ∀ {m n : ℕ} (ρ : Fin m → Fin n) (t : FullLambdaTerm m),
      encodeFullLambda (t.rename ρ) =
        Mettapedia.OSLF.Binding.rename (fun _ v => finToVar (ρ (varToFin v)))
          (encodeFullLambda t)
  | _, _, ρ, .var i => by
      simp [FullLambdaTerm.rename, encodeFullLambda, Mettapedia.OSLF.Binding.rename,
        varToFin_finToVar]
  | _, _, ρ, .lam b => by
      simp only [FullLambdaTerm.rename, encodeFullLambda, milLam,
        Mettapedia.OSLF.Binding.rename, renameArgs,
        encodeFullLambda_rename (FullLambdaTerm.liftRen ρ) b]
      have hFun : (fun (s : fullLambdaSig.Srt) (v : Var ([()] ++ ctxOf _) s) =>
            match s with | () => finToVar (FullLambdaTerm.liftRen ρ (varToFin v))) =
          liftRen (fun _ v => finToVar (ρ (varToFin v))) [()] := by
        funext s v
        cases s
        cases v with
        | zero => rfl
        | succ w =>
            change finToVar (FullLambdaTerm.liftRen ρ (varToFin (.succ w))) =
              .succ (finToVar (ρ (varToFin w)))
            rw [varToFin_succ]
            simp only [FullLambdaTerm.liftRen, Fin.cases_succ, finToVar_succ]
      exact congrArg milLam
        (congrArg (fun r => Mettapedia.OSLF.Binding.rename r (encodeFullLambda b)) hFun)
  | _, _, ρ, .app f a => by
      simp only [FullLambdaTerm.rename, encodeFullLambda, milApp, Mettapedia.OSLF.Binding.rename,
        renameArgs, liftRen, encodeFullLambda_rename ρ f, encodeFullLambda_rename ρ a]
      rfl
  | _, _, _, .ok => rfl
  | _, _, _, .err => rfl

/-- Simultaneous capture-avoiding substitution commutes with `encodeFullLambda`. -/
theorem encodeFullLambda_subst :
    ∀ {m n : ℕ} (σ : Fin m → FullLambdaTerm n) (t : FullLambdaTerm m),
      encodeFullLambda (t.subst σ) =
        OSLF.Binding.bind (fun _ v => encodeFullLambda (σ (varToFin v))) (encodeFullLambda t)
  | _, _, σ, .var i => by
      simp [FullLambdaTerm.subst, encodeFullLambda, OSLF.Binding.bind, varToFin_finToVar]
  | _, _, σ, .lam b => by
      simp only [FullLambdaTerm.subst, encodeFullLambda, milLam, OSLF.Binding.bind, bindArgs,
        encodeFullLambda_subst (FullLambdaTerm.liftSub σ) b]
      have hFun : (fun (s : fullLambdaSig.Srt) (v : Var ([()] ++ ctxOf _) s) =>
            match s with | () => encodeFullLambda (FullLambdaTerm.liftSub σ (varToFin v))) =
          liftSub (fun _ v => encodeFullLambda (σ (varToFin v))) [()] := by
        funext s v
        cases s
        cases v with
        | zero => rfl
        | succ w =>
            change encodeFullLambda (FullLambdaTerm.liftSub σ (varToFin (.succ w))) =
              weaken (encodeFullLambda (σ (varToFin w)))
            rw [varToFin_succ]
            simp only [FullLambdaTerm.liftSub, Fin.cases_succ, FullLambdaTerm.weaken,
              encodeFullLambda_rename, weaken]
            congr 1
            funext r u
            cases r
            rw [finToVar_succ, finToVar_varToFin]
      exact congrArg milLam
        (congrArg (fun τ => OSLF.Binding.bind τ (encodeFullLambda b)) hFun)
  | _, _, σ, .app f a => by
      simp only [FullLambdaTerm.subst, encodeFullLambda, milApp, OSLF.Binding.bind, bindArgs,
        liftSub, encodeFullLambda_subst σ f, encodeFullLambda_subst σ a]
      rfl
  | _, _, _, .ok => rfl
  | _, _, _, .err => rfl

/-- **Capture-Avoiding β-Substitution Agreement**:
Source `[arg / #0] body` (`FullLambdaTerm.subst0`) equals `Mettapedia.OSLF.Binding.inst`
under `encodeFullLambda`. -/
theorem encodeFullLambda_subst0 {n : ℕ} (body : FullLambdaTerm (n + 1)) (arg : FullLambdaTerm n) :
    encodeFullLambda (body.subst0 arg) =
      inst (encodeFullLambda body) (encodeFullLambda arg) := by
  unfold FullLambdaTerm.subst0 inst
  rw [encodeFullLambda_subst]
  congr 1
  funext s v
  cases s
  cases v with
  | zero => rfl
  | succ w =>
      change encodeFullLambda (Fin.cases arg (fun i => FullLambdaTerm.var i) (varToFin (.succ w))) =
        .var w
      rw [varToFin_succ]
      simp only [Fin.cases_succ, encodeFullLambda, finToVar_varToFin]

/-! ### Explicit Pure-Data Lowering `lowerFullLambda : List (MilHORewrite fullLambdaSig)` -/

/-- Pattern smart constructors over `withMetas fullLambdaSig M`. -/
abbrev patLam {M : List (MetaArity fullLambdaSig)} {Ξ : Ctx fullLambdaSig}
    (b : MilHOPat fullLambdaSig M (() :: Ξ) ()) : MilHOPat fullLambdaSig M Ξ () :=
  .op (Sum.inl FullLambdaOp.lam) (.cons b .nil)

abbrev patApp {M : List (MetaArity fullLambdaSig)} {Ξ : Ctx fullLambdaSig}
    (f a : MilHOPat fullLambdaSig M Ξ ()) : MilHOPat fullLambdaSig M Ξ () :=
  .op (Sum.inl FullLambdaOp.app) (.cons f (.cons a .nil))

/-- Lowered `Beta` rule: `App (Lam (^0. body[#0])) arg ~> body[arg]`. -/
abbrev betaRule : MilHORewrite fullLambdaSig where
  name := "Beta"
  metas := [([()], ()), ([], ())]
  sort := ()
  lhs :=
    patApp
      (patLam (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)))
      (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil)
  rhs :=
    .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩))
      (.cons (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) .nil)
  premises := []

/-- Lowered `AppLeft` congruence rule: `if x ~> y then App(x, other) ~> App(y, other)`. -/
abbrev appLeftRule : MilHORewrite fullLambdaSig where
  name := "AppLeft"
  metas := [([], ()), ([], ()), ([], ())]
  sort := ()
  lhs := patApp (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil)
  rhs := patApp (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil)
  premises :=
    [{ binders := []
       sort := ()
       lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil
       rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }]

/-- Lowered `AppRight` congruence rule: `if x ~> y then App(other, x) ~> App(other, y)`. -/
abbrev appRightRule : MilHORewrite fullLambdaSig where
  name := "AppRight"
  metas := [([], ()), ([], ()), ([], ())]
  sort := ()
  lhs := patApp (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil) (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil)
  rhs := patApp (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil) (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil)
  premises :=
    [{ binders := []
       sort := ()
       lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil
       rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }]

/-- Lowered `LamBody` congruence-under-binder rule:
`if x[#0] ~> y[#0] under binder [()] then Lam(^0. x[#0]) ~> Lam(^0. y[#0])`. -/
abbrev lamBodyRule : MilHORewrite fullLambdaSig where
  name := "LamBody"
  metas := [([()], ()), ([()], ())]
  sort := ()
  lhs := patLam (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil))
  rhs := patLam (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil))
  premises :=
    [{ binders := [()]
       sort := ()
       lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)
       rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil) }]

/-- The explicit MeTTa-IL lowering of `FullLambda.module` as pure `MilHORewrite` data. -/
def lowerFullLambda : List (MilHORewrite fullLambdaSig) :=
  [betaRule, appLeftRule, appRightRule, lamBodyRule]

/-! ## Section 5: End-to-End Lowering Soundness, Completeness, Bisimulation & Execution -/

private theorem joinSub_one_id (Γ : Ctx fullLambdaSig) :
    (ContextualAssignment.joinSub
      (argsToSub (Args.cons (bs := [])
        (Term.var (S := fullLambdaSig) (Γ := [()] ++ Γ) .zero) .nil))
      (ContextualAssignment.weakenSub [()] (fun _ (v : Var Γ _) => .var v)) :
        OSLF.Binding.Sub fullLambdaSig ([()] ++ Γ) ([()] ++ Γ)) =
      fun _ v => .var v := by
  funext s v; cases s; cases v <;> rfl

private theorem bind_joinSub_one_id (Γ : Ctx fullLambdaSig)
    (t : MilHOTerm fullLambdaSig ([()] ++ Γ) ()) :
    OSLF.Binding.bind
      (ContextualAssignment.joinSub
        (argsToSub (Args.cons (bs := [])
          (Term.var (S := fullLambdaSig) (Γ := [()] ++ Γ) .zero) .nil) :
            OSLF.Binding.Sub fullLambdaSig [()] ([()] ++ Γ))
        (ContextualAssignment.weakenSub (S := fullLambdaSig) [()]
          (fun _ (v : Var Γ _) => .var v))) t = t := by
  rw [joinSub_one_id Γ, bind_id]

private theorem instMeta_beta_lhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig betaRule.metas Γ) :
    instMeta σ [] betaRule.lhs =
      milApp (milLam (σ ⟨0, by decide⟩)) (σ ⟨1, by decide⟩) :=
  congrArg₂ milApp (congrArg milLam (bind_joinSub_one_id Γ (σ ⟨0, by decide⟩)))
    (bind_id (σ ⟨1, by decide⟩))

private theorem instMeta_beta_rhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig betaRule.metas Γ) :
    instMeta σ [] betaRule.rhs = inst (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩) := by
  unfold inst
  change OSLF.Binding.bind
    (ContextualAssignment.joinSub
      (argsToSub (Args.cons (bs := [])
        (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩)) .nil))
      (fun _ v => .var v))
    (σ ⟨0, by decide⟩) = _
  rw [bind_id]
  congr 1
  funext s v
  cases s
  cases v <;> rfl

private theorem instMeta_appLeft_lhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig appLeftRule.metas Γ) :
    instMeta σ [] appLeftRule.lhs =
      milApp (σ ⟨0, by decide⟩) (σ ⟨2, by decide⟩) := by
  change milApp
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩))
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨2, by decide⟩)) = _
  rw [bind_id, bind_id]

private theorem instMeta_appLeft_rhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig appLeftRule.metas Γ) :
    instMeta σ [] appLeftRule.rhs =
      milApp (σ ⟨1, by decide⟩) (σ ⟨2, by decide⟩) := by
  change milApp
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩))
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨2, by decide⟩)) = _
  rw [bind_id, bind_id]

private theorem instMeta_appRight_lhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig appRightRule.metas Γ) :
    instMeta σ [] appRightRule.lhs =
      milApp (σ ⟨2, by decide⟩) (σ ⟨0, by decide⟩) := by
  change milApp
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨2, by decide⟩))
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨0, by decide⟩)) = _
  rw [bind_id, bind_id]

private theorem instMeta_appRight_rhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig appRightRule.metas Γ) :
    instMeta σ [] appRightRule.rhs =
      milApp (σ ⟨2, by decide⟩) (σ ⟨1, by decide⟩) := by
  change milApp
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨2, by decide⟩))
    (OSLF.Binding.bind (fun _ v => .var v) (σ ⟨1, by decide⟩)) = _
  rw [bind_id, bind_id]

private theorem instMeta_lamBody_lhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig lamBodyRule.metas Γ) :
    instMeta σ [] lamBodyRule.lhs = milLam (σ ⟨0, by decide⟩) :=
  congrArg milLam (bind_joinSub_one_id Γ (σ ⟨0, by decide⟩))

private theorem instMeta_lamBody_rhs {Γ : Ctx fullLambdaSig}
    (σ : ContextualAssignment fullLambdaSig lamBodyRule.metas Γ) :
    instMeta σ [] lamBodyRule.rhs = milLam (σ ⟨1, by decide⟩) :=
  congrArg milLam (bind_joinSub_one_id Γ (σ ⟨1, by decide⟩))

/-- **Soundness of `lowerFullLambda`**: every source `FullLambdaStep` is simulated by
a genuine generic `MilHORewriteStep lowerFullLambda`. -/
theorem fullLambda_lowering_sound {n : ℕ} {t t' : FullLambdaTerm n}
    (h : FullLambdaStep t t') :
    MilHORewriteStep lowerFullLambda (encodeFullLambda t) (encodeFullLambda t') := by
  induction h with
  | @beta n body arg =>
      let σ : ContextualAssignment fullLambdaSig betaRule.metas (ctxOf n)
        | ⟨0, _⟩ => encodeFullLambda body
        | ⟨1, _⟩ => encodeFullLambda arg
      have hStep := MilHORewriteStep.apply (rules := lowerFullLambda) (r := betaRule)
        (by simp [lowerFullLambda]) σ (fun _ hp => nomatch hp)
      rw [instMeta_beta_lhs σ, instMeta_beta_rhs σ] at hStep
      simpa only [encodeFullLambda, encodeFullLambda_subst0] using hStep
  | @appLeft n f f' a _ ih =>
      let σ : ContextualAssignment fullLambdaSig appLeftRule.metas (ctxOf n)
        | ⟨0, _⟩ => encodeFullLambda f
        | ⟨1, _⟩ => encodeFullLambda f'
        | ⟨2, _⟩ => encodeFullLambda a
      have hStep := MilHORewriteStep.apply (rules := lowerFullLambda) (r := appLeftRule)
        (by simp [lowerFullLambda]) σ (by
          intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          have hL := instMeta_meta_idArgs σ ⟨0, by decide⟩
          have hR := instMeta_meta_idArgs σ ⟨1, by decide⟩
          simpa only [idArgs, σ] using (hL.symm ▸ hR.symm ▸ ih))
      rw [instMeta_appLeft_lhs σ, instMeta_appLeft_rhs σ] at hStep
      exact hStep
  | @appRight n f a a' _ ih =>
      let σ : ContextualAssignment fullLambdaSig appRightRule.metas (ctxOf n)
        | ⟨0, _⟩ => encodeFullLambda a
        | ⟨1, _⟩ => encodeFullLambda a'
        | ⟨2, _⟩ => encodeFullLambda f
      have hStep := MilHORewriteStep.apply (rules := lowerFullLambda) (r := appRightRule)
        (by simp [lowerFullLambda]) σ (by
          intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          have hL := instMeta_meta_idArgs σ ⟨0, by decide⟩
          have hR := instMeta_meta_idArgs σ ⟨1, by decide⟩
          simpa only [idArgs, σ] using (hL.symm ▸ hR.symm ▸ ih))
      rw [instMeta_appRight_lhs σ, instMeta_appRight_rhs σ] at hStep
      exact hStep
  | @lamBody n b b' _ ih =>
      let σ : ContextualAssignment fullLambdaSig lamBodyRule.metas (ctxOf n)
        | ⟨0, _⟩ => encodeFullLambda b
        | ⟨1, _⟩ => encodeFullLambda b'
      have hStep := MilHORewriteStep.apply (rules := lowerFullLambda) (r := lamBodyRule)
        (by simp [lowerFullLambda]) σ (by
          intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          have hL := instMeta_meta_idArgs σ ⟨0, by decide⟩
          have hR := instMeta_meta_idArgs σ ⟨1, by decide⟩
          simpa only [idArgs, σ] using (hL.symm ▸ hR.symm ▸ ih))
      rw [instMeta_lamBody_lhs σ, instMeta_lamBody_rhs σ] at hStep
      exact hStep

/-- Decoded completeness: every `MilHORewriteStep lowerFullLambda` on arbitrary `ctxOf n`
terms reflects back to a genuine source `FullLambdaStep`. -/
theorem fullLambda_lowering_complete_decoded :
    ∀ {Γ : Ctx fullLambdaSig} {s : fullLambdaSig.Srt}
      {u u' : MilHOTerm fullLambdaSig Γ s},
      MilHORewriteStep lowerFullLambda u u' →
      ∀ (n : ℕ) (hΓ : Γ = ctxOf n),
        FullLambdaStep (decodeFullLambda (castTermCtx hΓ (by cases s; exact u)))
          (decodeFullLambda (castTermCtx hΓ (by cases s; exact u'))) := by
  intro Γ s u u' h
  induction h with
  | @apply Γ r hr σ hPrem ih =>
      intro n hΓ
      have hEq : Γ = ctxOf n := hΓ
      cases hEq
      simp only [lowerFullLambda, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · -- Beta
        rw [instMeta_beta_lhs σ, instMeta_beta_rhs σ]
        simp only [castTermCtx, milApp, milLam, decodeFullLambda]
        have hBody := encode_decodeFullLambda (n := n + 1) (σ ⟨0, by decide⟩)
        have hArg := encode_decodeFullLambda (n := n) (σ ⟨1, by decide⟩)
        have hSub : decodeFullLambda (inst (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩)) =
            (decodeFullLambda (n := n + 1) (σ ⟨0, by decide⟩)).subst0
              (decodeFullLambda (n := n) (σ ⟨1, by decide⟩)) := by
          calc decodeFullLambda (inst (σ ⟨0, by decide⟩) (σ ⟨1, by decide⟩))
              = decodeFullLambda (inst
                  (encodeFullLambda (decodeFullLambda (n := n + 1) (σ ⟨0, by decide⟩)))
                  (encodeFullLambda (decodeFullLambda (n := n) (σ ⟨1, by decide⟩)))) := by
                    rw [hBody, hArg]
            _ = decodeFullLambda (encodeFullLambda
                  ((decodeFullLambda (n := n + 1) (σ ⟨0, by decide⟩)).subst0
                    (decodeFullLambda (n := n) (σ ⟨1, by decide⟩)))) := by
                    rw [← encodeFullLambda_subst0]
            _ = _ := decode_encodeFullLambda _
        rw [hSub]
        exact FullLambdaStep.beta _ _
      · -- AppLeft
        have hPremStep := ih
          { binders := [], sort := (),
            lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil,
            rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }
          (List.mem_singleton.mpr rfl) n rfl
        have hL : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) =
            σ ⟨0, by decide⟩ := instMeta_meta_idArgs σ ⟨0, by decide⟩
        have hR : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) =
            σ ⟨1, by decide⟩ := instMeta_meta_idArgs σ ⟨1, by decide⟩
        simp only [castTermCtx] at hPremStep ⊢
        rw [hL, hR] at hPremStep
        rw [instMeta_appLeft_lhs σ, instMeta_appLeft_rhs σ]
        simp only [milApp, decodeFullLambda]
        exact FullLambdaStep.appLeft hPremStep
      · -- AppRight
        have hPremStep := ih
          { binders := [], sort := (),
            lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil,
            rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }
          (List.mem_singleton.mpr rfl) n rfl
        have hL : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) =
            σ ⟨0, by decide⟩ := instMeta_meta_idArgs σ ⟨0, by decide⟩
        have hR : instMeta σ [] (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) =
            σ ⟨1, by decide⟩ := instMeta_meta_idArgs σ ⟨1, by decide⟩
        simp only [castTermCtx] at hPremStep ⊢
        rw [hL, hR] at hPremStep
        rw [instMeta_appRight_lhs σ, instMeta_appRight_rhs σ]
        simp only [milApp, decodeFullLambda]
        exact FullLambdaStep.appRight hPremStep
      · -- LamBody
        have hPremStep := ih
          { binders := [()], sort := (),
            lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil),
            rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil) }
          (List.mem_singleton.mpr rfl) (n + 1) rfl
        have hL : instMeta σ [()]
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)) =
            σ ⟨0, by decide⟩ := instMeta_meta_idArgs σ ⟨0, by decide⟩
        have hR : instMeta σ [()]
            (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil)) =
            σ ⟨1, by decide⟩ := instMeta_meta_idArgs σ ⟨1, by decide⟩
        simp only [castTermCtx] at hPremStep ⊢
        rw [hL, hR] at hPremStep
        rw [instMeta_lamBody_lhs σ, instMeta_lamBody_rhs σ]
        simp only [milLam, decodeFullLambda]
        exact FullLambdaStep.lamBody hPremStep

/-- **Completeness of `lowerFullLambda`**: every `MilHORewriteStep lowerFullLambda` between
encoded `FullLambdaTerm`s reflects a genuine source `FullLambdaStep`. -/
theorem fullLambda_lowering_complete {n : ℕ} {t t' : FullLambdaTerm n}
    (h : MilHORewriteStep lowerFullLambda (encodeFullLambda t) (encodeFullLambda t')) :
    FullLambdaStep t t' := by
  have hDec := fullLambda_lowering_complete_decoded h n rfl
  simpa only [castTermCtx, decode_encodeFullLambda] using hDec

/-- **Step Bisimulation Theorem (`fullLambda_lowering_bisim`)**:
Source `FullLambdaStep` and generic MeTTa-IL `MilHORewriteStep lowerFullLambda` preserve
and reflect 1-step reductions identically. -/
theorem fullLambda_lowering_bisim {n : ℕ} (t t' : FullLambdaTerm n) :
    FullLambdaStep t t' ↔
      MilHORewriteStep lowerFullLambda (encodeFullLambda t) (encodeFullLambda t') :=
  ⟨fullLambda_lowering_sound, fullLambda_lowering_complete⟩

/-- **Multi-Step Preservation & Reflection Theorem (`fullLambda_multistep_iff`)**:
Reflexive-transitive closure of `FullLambdaStep` coincides identically with reflexive-
transitive closure of `MilHORewriteStep lowerFullLambda`. -/
theorem fullLambda_multistep_iff {n : ℕ} (t t' : FullLambdaTerm n) :
    Relation.ReflTransGen FullLambdaStep t t' ↔
      Relation.ReflTransGen (MilHORewriteStep lowerFullLambda)
        (encodeFullLambda t) (encodeFullLambda t') := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (fullLambda_lowering_sound step)
  · intro h
    have hGen : ∀ {u u' : MilHOTerm fullLambdaSig (ctxOf n) ()},
        Relation.ReflTransGen (MilHORewriteStep lowerFullLambda) u u' →
        Relation.ReflTransGen FullLambdaStep (decodeFullLambda u) (decodeFullLambda u') := by
      intro u u' hPath
      induction hPath with
      | refl => exact .refl
      | tail _ step ih =>
          exact ih.tail (by simpa [castTermCtx] using fullLambda_lowering_complete_decoded step n rfl)
    simpa only [decode_encodeFullLambda] using hGen h

/-! ### Completeness of the Executable Generic Interpreter `execMilStep` on `lowerFullLambda` -/

private theorem execMilStep_mono_fuel {S : Signature} [DecidableEq S.Srt]
    [∀ s, DecidableEq (S.Op s)] {rules : List (MilHORewrite S)} :
    ∀ {f₁ f₂ : ℕ}, f₁ ≤ f₂ →
      ∀ {Γ : Ctx S} {s : S.Srt} {t t' : MilHOTerm S Γ s},
        t' ∈ execMilStep f₁ rules t → t' ∈ execMilStep f₂ rules t
  | 0, _, _, _, _, _, _, h => by simp [execMilStep] at h
  | f₁ + 1, 0, hle, _, _, _, _, _ => by omega
  | f₁ + 1, f₂ + 1, hle, Γ, s, t, t', h => by
      have hSub : f₁ ≤ f₂ := Nat.le_of_succ_le_succ hle
      have hPremMono : ∀ {M : List (MetaArity S)} (ps : List (MilHOPremise S M))
          (env envEnd : PartialEnv S M Γ),
          envEnd ∈ execMilPremises (fun u => execMilStep f₁ rules u) env ps →
          envEnd ∈ execMilPremises (fun u => execMilStep f₂ rules u) env ps := by
        intro M ps
        induction ps with
        | nil => intro env envEnd hM; exact hM
        | cons p ps ihp =>
            intro env envEnd hM
            simp only [execMilPremises] at hM ⊢
            cases hSrc : instPartial? env p.binders p.lhs with
            | none => simp [hSrc] at hM
            | some src =>
                simp only [hSrc, List.mem_flatMap] at hM ⊢
                obtain ⟨dst, hDst, hRest⟩ := hM
                refine ⟨dst, execMilStep_mono_fuel hSub hDst, ?_⟩
                cases hMatch : matchMilPat env p.binders p.rhs dst with
                | none => simp [hMatch] at hRest
                | some env1 =>
                    simp only [hMatch] at hRest ⊢
                    exact ihp env1 envEnd hRest
      simp only [execMilStep, List.mem_flatMap] at h ⊢
      obtain ⟨r, hr, hRule⟩ := h
      refine ⟨r, hr, ?_⟩
      simp only [execMilRule] at hRule ⊢
      split at hRule
      · next hSort =>
          rw [dite_eq_left_of_eq_true (eq_true hSort)]
          cases hLhs : matchMilPat PartialEnv.empty [] r.lhs (hSort ▸ t) with
          | none => simp [hLhs] at hRule
          | some env0 =>
              simp only [hLhs, List.mem_filterMap] at hRule ⊢
              obtain ⟨envEnd, hPM, hEmit⟩ := hRule
              exact ⟨envEnd, hPremMono r.premises env0 envEnd hPM, hEmit⟩
      · simp at hRule

private theorem matchMilPat_app {M : List (MetaArity fullLambdaSig)} {Γ : Ctx fullLambdaSig}
    (env : PartialEnv fullLambdaSig M Γ) (bs : Ctx fullLambdaSig)
    (pf pa : MilHOPat fullLambdaSig M bs ()) (tf ta : MilHOTerm fullLambdaSig (bs ++ Γ) ()) :
    matchMilPat env bs (patApp pf pa) (milApp tf ta) =
      match matchMilPat env bs pf tf with
      | none => none
      | some env' => matchMilPat env' bs pa ta := by
  simp only [matchMilPat, ↓reduceDIte]
  rw [matchMilArgs.eq_def]
  simp only [castTermCtx, List.nil_append]
  cases matchMilPat env bs pf tf with
  | none => rfl
  | some env' =>
      dsimp only
      rw [matchMilArgs.eq_def]
      simp only [castTermCtx, List.nil_append]
      cases matchMilPat env' bs pa ta with
      | none => rfl
      | some env'' =>
          dsimp only
          rw [matchMilArgs.eq_def]

private theorem matchMilPat_lam {M : List (MetaArity fullLambdaSig)} {Γ : Ctx fullLambdaSig}
    (env : PartialEnv fullLambdaSig M Γ) (bs : Ctx fullLambdaSig)
    (pb : MilHOPat fullLambdaSig M (() :: bs) ())
    (tb : MilHOTerm fullLambdaSig (() :: (bs ++ Γ)) ()) :
    matchMilPat env bs (patLam pb) (milLam tb) =
      matchMilPat env (() :: bs) pb tb := by
  simp only [matchMilPat, ↓reduceDIte]
  rw [matchMilArgs.eq_def]
  simp only [castTermCtx, List.cons_append, List.nil_append]
  cases matchMilPat env (() :: bs) pb tb with
  | none => rfl
  | some env' =>
      dsimp only
      rw [matchMilArgs.eq_def]

private theorem matchMilPat_meta_id {S : Signature} [DecidableEq S.Srt]
    [∀ s, DecidableEq (S.Op s)] {M : List (MetaArity S)} {Γ : Ctx S}
    (env : PartialEnv S M Γ) (i : Fin M.length)
    (t : MilHOTerm S ((M.get i).1 ++ Γ) (M.get i).2) :
    matchMilPat env (M.get i).1
      (.op (Sum.inr (MetaOp.mk i)) (idArgs (M := M) (M.get i).1)) t =
      env.bind? i t := by
  simp [matchMilPat, castTermCtx]

/-- **Completeness of Executable `execMilStep` on `lowerFullLambda`**:
With fuel `termSize (encodeFullLambda t) + 1`, the generic executable interpreter emits
every source `FullLambdaStep` reduct. -/
theorem execMilStep_lowerFullLambda_complete {n : ℕ} {t t' : FullLambdaTerm n}
    (h : FullLambdaStep t t') :
    encodeFullLambda t' ∈
      execMilStep (termSize (encodeFullLambda t) + 1) lowerFullLambda (encodeFullLambda t) := by
  induction h with
  | @beta n body arg =>
      simp only [execMilStep, lowerFullLambda, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨betaRule, Or.inl rfl, ?_⟩
      simp only [execMilRule, ↓reduceDIte]
      let envEnd : PartialEnv fullLambdaSig betaRule.metas (ctxOf n) := fun i =>
        match i with
        | ⟨0, _⟩ => some (encodeFullLambda body)
        | ⟨1, _⟩ => some (encodeFullLambda arg)
      have hMatch : matchMilPat (S := fullLambdaSig) PartialEnv.empty [] betaRule.lhs
          (encodeFullLambda (.app (.lam body) arg)) = some envEnd := by
        simp only [encodeFullLambda]
        rw [matchMilPat_app, matchMilPat_lam]
        have h0 : matchMilPat (S := fullLambdaSig) (M := betaRule.metas) PartialEnv.empty [()]
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil))
            (encodeFullLambda body) =
            PartialEnv.empty.bind? (M := betaRule.metas) ⟨0, by decide⟩ (encodeFullLambda body) :=
          matchMilPat_meta_id (M := betaRule.metas) PartialEnv.empty ⟨0, by decide⟩
            (encodeFullLambda body)
        rw [h0]
        simp only [PartialEnv.empty, PartialEnv.bind?]
        let envMid : PartialEnv fullLambdaSig betaRule.metas (ctxOf n) := fun j =>
          if h : j = ⟨0, by decide⟩ then h ▸ some (encodeFullLambda body) else none
        have h1 : matchMilPat (S := fullLambdaSig) (M := betaRule.metas) envMid []
            (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) (encodeFullLambda arg) =
            envMid.bind? ⟨1, by decide⟩ (encodeFullLambda arg) :=
          matchMilPat_meta_id (M := betaRule.metas) envMid ⟨1, by decide⟩ (encodeFullLambda arg)
        change matchMilPat envMid []
            (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) (encodeFullLambda arg) = some envEnd
        rw [h1]
        have hNe : (⟨1, by decide⟩ : Fin betaRule.metas.length) ≠ ⟨0, by decide⟩ := by decide
        simp only [PartialEnv.bind?, envMid, hNe, ↓reduceDIte]
        congr 1
        funext i
        fin_cases i <;> rfl
      rw [hMatch]
      simp only [betaRule, execMilPremises, List.filterMap_cons, List.filterMap_nil]
      have hAll : ∀ i : Fin betaRule.metas.length, (envEnd i).isSome = true := by
        intro i; fin_cases i <;> rfl
      have hTot : envEnd.toAssignment? = some (fun i => (envEnd i).get (hAll i)) := by
        unfold PartialEnv.toAssignment?
        rw [dite_eq_left_of_eq_true (eq_true hAll)]
      change encodeFullLambda (body.subst0 arg) ∈
        (match envEnd.toAssignment? with
         | none => none
         | some σ => some (instMeta σ [] betaRule.rhs)).toList
      rw [hTot]
      simp only [Option.toList, List.mem_singleton]
      rw [instMeta_beta_rhs, encodeFullLambda_subst0]
      rfl
  | @appLeft n f f' a _ ih =>
      have hSize : termSize (encodeFullLambda f) + 1 ≤
          termSize (encodeFullLambda (.app f a)) := by
        simp only [encodeFullLambda, milApp, termSize, argsSize]; omega
      have ih' := execMilStep_mono_fuel hSize ih
      simp only [execMilStep, lowerFullLambda, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨appLeftRule, Or.inr (Or.inl rfl), ?_⟩
      simp only [execMilRule, ↓reduceDIte]
      let env0 : PartialEnv fullLambdaSig appLeftRule.metas (ctxOf n) := fun i =>
        match i with
        | ⟨0, _⟩ => some (encodeFullLambda f)
        | ⟨1, _⟩ => none
        | ⟨2, _⟩ => some (encodeFullLambda a)
      have hMatch0 : matchMilPat (S := fullLambdaSig) PartialEnv.empty [] appLeftRule.lhs
          (encodeFullLambda (.app f a)) = some env0 := by
        simp only [encodeFullLambda]
        rw [matchMilPat_app]
        have h0 : matchMilPat (S := fullLambdaSig) (M := appLeftRule.metas) PartialEnv.empty []
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) (encodeFullLambda f) =
            PartialEnv.empty.bind? (M := appLeftRule.metas) ⟨0, by decide⟩ (encodeFullLambda f) :=
          matchMilPat_meta_id (M := appLeftRule.metas) PartialEnv.empty ⟨0, by decide⟩
            (encodeFullLambda f)
        rw [h0]
        simp only [PartialEnv.empty, PartialEnv.bind?]
        let envMid : PartialEnv fullLambdaSig appLeftRule.metas (ctxOf n) := fun j =>
          if h : j = ⟨0, by decide⟩ then h ▸ some (encodeFullLambda f) else none
        have h2 : matchMilPat (S := fullLambdaSig) (M := appLeftRule.metas) envMid []
            (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil) (encodeFullLambda a) =
            envMid.bind? ⟨2, by decide⟩ (encodeFullLambda a) :=
          matchMilPat_meta_id (M := appLeftRule.metas) envMid ⟨2, by decide⟩ (encodeFullLambda a)
        change matchMilPat envMid []
            (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil) (encodeFullLambda a) = some env0
        rw [h2]
        have hNe : (⟨2, by decide⟩ : Fin appLeftRule.metas.length) ≠ ⟨0, by decide⟩ := by decide
        simp only [PartialEnv.bind?, envMid, hNe, ↓reduceDIte]
        congr 1; funext i; fin_cases i <;> rfl
      rw [hMatch0]
      rw [List.mem_filterMap]
      let envEnd : PartialEnv fullLambdaSig appLeftRule.metas (ctxOf n) := fun i =>
        match i with
        | ⟨0, _⟩ => some (encodeFullLambda f)
        | ⟨1, _⟩ => some (encodeFullLambda f')
        | ⟨2, _⟩ => some (encodeFullLambda a)
      refine ⟨envEnd, ?_, ?_⟩
      · have hSrc : instPartial? env0 []
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) =
            some (encodeFullLambda f) := by
          change some (OSLF.Binding.bind (ContextualAssignment.weakenSub [] (fun _ v => .var v))
            (encodeFullLambda f)) = some (encodeFullLambda f)
          rw [ContextualAssignment.weakenSub_nil, bind_id]
        change envEnd ∈ execMilPremises
          (fun u => execMilStep (termSize (encodeFullLambda (.app f a))) lowerFullLambda u)
          env0
          [{ binders := [], sort := (),
             lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil,
             rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }]
        simp only [execMilPremises, hSrc]
        rw [List.mem_flatMap]
        refine ⟨encodeFullLambda f', ih', ?_⟩
        have hM1 : matchMilPat env0 []
            (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) (encodeFullLambda f') = some envEnd := by
          have hStep : matchMilPat env0 []
              (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) (encodeFullLambda f') =
              env0.bind? ⟨1, by decide⟩ (encodeFullLambda f') :=
            matchMilPat_meta_id env0 ⟨1, by decide⟩ (encodeFullLambda f')
          rw [hStep]
          simp only [PartialEnv.bind?, env0]
          congr 1; funext i; fin_cases i <;> rfl
        rw [hM1]
        exact List.mem_singleton.mpr rfl
      · have hAll : ∀ i : Fin appLeftRule.metas.length, (envEnd i).isSome = true := by
          intro i; fin_cases i <;> rfl
        have hTot : envEnd.toAssignment? = some (fun i => (envEnd i).get (hAll i)) := by
          unfold PartialEnv.toAssignment?
          rw [dite_eq_left_of_eq_true (eq_true hAll)]
        rw [hTot]
        exact congrArg some (instMeta_appLeft_rhs (fun i => (envEnd i).get (hAll i)))
  | @appRight n f a a' _ ih =>
      have hSize : termSize (encodeFullLambda a) + 1 ≤
          termSize (encodeFullLambda (.app f a)) := by
        simp only [encodeFullLambda, milApp, termSize, argsSize]; omega
      have ih' := execMilStep_mono_fuel hSize ih
      simp only [execMilStep, lowerFullLambda, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨appRightRule, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      simp only [execMilRule, ↓reduceDIte]
      let env0 : PartialEnv fullLambdaSig appRightRule.metas (ctxOf n) := fun i =>
        match i with
        | ⟨0, _⟩ => some (encodeFullLambda a)
        | ⟨1, _⟩ => none
        | ⟨2, _⟩ => some (encodeFullLambda f)
      have hMatch0 : matchMilPat (S := fullLambdaSig) PartialEnv.empty [] appRightRule.lhs
          (encodeFullLambda (.app f a)) = some env0 := by
        simp only [encodeFullLambda]
        rw [matchMilPat_app]
        have h2 : matchMilPat (S := fullLambdaSig) (M := appRightRule.metas) PartialEnv.empty []
            (.op (Sum.inr (MetaOp.mk ⟨2, by decide⟩)) .nil) (encodeFullLambda f) =
            PartialEnv.empty.bind? (M := appRightRule.metas) ⟨2, by decide⟩ (encodeFullLambda f) :=
          matchMilPat_meta_id (M := appRightRule.metas) PartialEnv.empty ⟨2, by decide⟩
            (encodeFullLambda f)
        rw [h2]
        simp only [PartialEnv.empty, PartialEnv.bind?]
        let envMid : PartialEnv fullLambdaSig appRightRule.metas (ctxOf n) := fun j =>
          if h : j = ⟨2, by decide⟩ then h ▸ some (encodeFullLambda f) else none
        have h0 : matchMilPat (S := fullLambdaSig) (M := appRightRule.metas) envMid []
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) (encodeFullLambda a) =
            envMid.bind? ⟨0, by decide⟩ (encodeFullLambda a) :=
          matchMilPat_meta_id (M := appRightRule.metas) envMid ⟨0, by decide⟩ (encodeFullLambda a)
        change matchMilPat envMid []
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) (encodeFullLambda a) = some env0
        rw [h0]
        have hNe : (⟨0, by decide⟩ : Fin appRightRule.metas.length) ≠ ⟨2, by decide⟩ := by decide
        simp only [PartialEnv.bind?, envMid, hNe, ↓reduceDIte]
        congr 1; funext i; fin_cases i <;> rfl
      rw [hMatch0]
      rw [List.mem_filterMap]
      let envEnd : PartialEnv fullLambdaSig appRightRule.metas (ctxOf n) := fun i =>
        match i with
        | ⟨0, _⟩ => some (encodeFullLambda a)
        | ⟨1, _⟩ => some (encodeFullLambda a')
        | ⟨2, _⟩ => some (encodeFullLambda f)
      refine ⟨envEnd, ?_, ?_⟩
      · have hSrc : instPartial? env0 []
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil) =
            some (encodeFullLambda a) := by
          change some (OSLF.Binding.bind (ContextualAssignment.weakenSub [] (fun _ v => .var v))
            (encodeFullLambda a)) = some (encodeFullLambda a)
          rw [ContextualAssignment.weakenSub_nil, bind_id]
        change envEnd ∈ execMilPremises
          (fun u => execMilStep (termSize (encodeFullLambda (.app f a))) lowerFullLambda u)
          env0
          [{ binders := [], sort := (),
             lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) .nil,
             rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil }]
        simp only [execMilPremises, hSrc]
        rw [List.mem_flatMap]
        refine ⟨encodeFullLambda a', ih', ?_⟩
        have hM1 : matchMilPat env0 []
            (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) (encodeFullLambda a') = some envEnd := by
          have hStep : matchMilPat env0 []
              (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) .nil) (encodeFullLambda a') =
              env0.bind? ⟨1, by decide⟩ (encodeFullLambda a') :=
            matchMilPat_meta_id env0 ⟨1, by decide⟩ (encodeFullLambda a')
          rw [hStep]
          simp only [PartialEnv.bind?, env0]
          congr 1; funext i; fin_cases i <;> rfl
        rw [hM1]
        exact List.mem_singleton.mpr rfl
      · have hAll : ∀ i : Fin appRightRule.metas.length, (envEnd i).isSome = true := by
          intro i; fin_cases i <;> rfl
        have hTot : envEnd.toAssignment? = some (fun i => (envEnd i).get (hAll i)) := by
          unfold PartialEnv.toAssignment?
          rw [dite_eq_left_of_eq_true (eq_true hAll)]
        rw [hTot]
        exact congrArg some (instMeta_appRight_rhs (fun i => (envEnd i).get (hAll i)))
  | @lamBody n b b' _ ih =>
      have hSize : termSize (encodeFullLambda b) + 1 ≤
          termSize (encodeFullLambda (.lam b)) := by
        simp only [encodeFullLambda, milLam, termSize, argsSize]; omega
      have ih' := execMilStep_mono_fuel hSize ih
      simp only [execMilStep, lowerFullLambda, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false]
      refine ⟨lamBodyRule, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      simp only [execMilRule, ↓reduceDIte]
      let env0 : PartialEnv fullLambdaSig lamBodyRule.metas (ctxOf n) := fun i =>
        match i with
        | ⟨0, _⟩ => some (encodeFullLambda b)
        | ⟨1, _⟩ => none
      have hMatch0 : matchMilPat (S := fullLambdaSig) PartialEnv.empty [] lamBodyRule.lhs
          (encodeFullLambda (.lam b)) = some env0 := by
        simp only [encodeFullLambda]
        rw [matchMilPat_lam]
        have h0 : matchMilPat (S := fullLambdaSig) (M := lamBodyRule.metas) PartialEnv.empty [()]
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil))
            (encodeFullLambda b) =
            PartialEnv.empty.bind? (M := lamBodyRule.metas) ⟨0, by decide⟩ (encodeFullLambda b) :=
          matchMilPat_meta_id (M := lamBodyRule.metas) PartialEnv.empty ⟨0, by decide⟩
            (encodeFullLambda b)
        rw [h0]
        simp only [PartialEnv.empty, PartialEnv.bind?]
        congr 1; funext i; fin_cases i <;> rfl
      rw [hMatch0]
      rw [List.mem_filterMap]
      let envEnd : PartialEnv fullLambdaSig lamBodyRule.metas (ctxOf n) := fun i =>
        match i with
        | ⟨0, _⟩ => some (encodeFullLambda b)
        | ⟨1, _⟩ => some (encodeFullLambda b')
      refine ⟨envEnd, ?_, ?_⟩
      · have hSrc : instPartial? env0 [()]
            (.op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil)) =
            some (encodeFullLambda b) :=
          congrArg some (bind_joinSub_one_id (ctxOf n) (encodeFullLambda b))
        change envEnd ∈ execMilPremises
          (fun u => execMilStep (termSize (encodeFullLambda (.lam b))) lowerFullLambda u)
          env0
          [{ binders := [()], sort := (),
             lhs := .op (Sum.inr (MetaOp.mk ⟨0, by decide⟩)) (.cons (.var .zero) .nil),
             rhs := .op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil) }]
        simp only [execMilPremises, hSrc]
        rw [List.mem_flatMap]
        refine ⟨encodeFullLambda b', ih', ?_⟩
        have hM1 : matchMilPat env0 [()]
            (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil))
            (encodeFullLambda b') = some envEnd := by
          have hStep : matchMilPat env0 [()]
              (.op (Sum.inr (MetaOp.mk ⟨1, by decide⟩)) (.cons (.var .zero) .nil))
              (encodeFullLambda b') =
              env0.bind? ⟨1, by decide⟩ (encodeFullLambda b') :=
            matchMilPat_meta_id env0 ⟨1, by decide⟩ (encodeFullLambda b')
          rw [hStep]
          simp only [PartialEnv.bind?, env0]
          congr 1; funext i; fin_cases i <;> rfl
        rw [hM1]
        exact List.mem_singleton.mpr rfl
      · have hAll : ∀ i : Fin lamBodyRule.metas.length, (envEnd i).isSome = true := by
          intro i; fin_cases i <;> rfl
        have hTot : envEnd.toAssignment? = some (fun i => (envEnd i).get (hAll i)) := by
          unfold PartialEnv.toAssignment?
          rw [dite_eq_left_of_eq_true (eq_true hAll)]
        rw [hTot]
        exact congrArg some (instMeta_lamBody_rhs (fun i => (envEnd i).get (hAll i)))

/-- **Executable Interpreter Exact Adequacy (`fullLambda_exec_iff`)**:
The generic computable MeTTa-IL interpreter `execMilStep` emits `u` from `encodeFullLambda t`
if and only if `u = encodeFullLambda t'` for a genuine source step `FullLambdaStep t t'`. -/
theorem fullLambda_exec_iff {n : ℕ} (t : FullLambdaTerm n)
    (u : MilHOTerm fullLambdaSig (ctxOf n) ()) :
    u ∈ execMilStep (termSize (encodeFullLambda t) + 1) lowerFullLambda (encodeFullLambda t) ↔
      ∃ t' : FullLambdaTerm n, u = encodeFullLambda t' ∧ FullLambdaStep t t' := by
  constructor
  · intro hMem
    have hStep := execMilStep_sound _ lowerFullLambda hMem
    refine ⟨decodeFullLambda u, (encode_decodeFullLambda u).symm, ?_⟩
    exact fullLambda_lowering_complete (by rwa [encode_decodeFullLambda])
  · rintro ⟨t', rfl, hStep⟩
    exact execMilStep_lowerFullLambda_complete hStep

/-! ## Section 6: `MeTTaILCore` Region `R4_HOBinderSealed` Admission Bridge -/

mutual
/-- Recursively inspect whether a `MilHOPat` uses any object-level binder constructor
(any operator whose signature arity opens a non-empty binder list). -/
def patHasBinders {S : Signature} {M : List (MetaArity S)} :
    {Ξ : Ctx S} → {s : S.Srt} → MilHOPat S M Ξ s → Bool
  | _, _, .var _ => false
  | _, _, .op (.inl f) args =>
      (S.arity f).any (fun a => !a.1.isEmpty) || argsHasBinders args
  | _, _, .op (.inr _) args => argsHasBinders args

/-- Argument-list companion to `patHasBinders`. -/
def argsHasBinders {S : Signature} {M : List (MetaArity S)} :
    {as : List (List S.Srt × S.Srt)} → {Ξ : Ctx S} → Args (withMetas S M) as Ξ → Bool
  | [], _, .nil => false
  | (childBs, _) :: _, _, .cons head tail =>
      !childBs.isEmpty || patHasBinders head || argsHasBinders tail
end

/-- Inspect whether a `MilHORewrite` rule actually uses higher-order binders:
either a binder-dependent metavariable `(M.get i).1 ≠ []`, a premise opened under
`p.binders ≠ []`, or an object-level binder constructor anywhere in `r.lhs`, `r.rhs`,
or any premise pattern. -/
def MilHORewrite.hasBinders {S : Signature} (r : MilHORewrite S) : Bool :=
  r.metas.any (fun m => !m.1.isEmpty) ||
  r.premises.any (fun p => !p.binders.isEmpty) ||
  patHasBinders r.lhs ||
  patHasBinders r.rhs ||
  r.premises.any (fun p => patHasBinders p.lhs || patHasBinders p.rhs)

/-- Extract a `MeTTaILItem` directly from an arbitrary higher-order rewrite system `rules`
by inspecting its real binder structure (positive read-only nondeterministic rewriting,
zero unsealed negation, zero cancelling rings, zero quotation erasure). -/
def extractRewriteSystemItem {S : Signature} (rules : List (MilHORewrite S)) : MeTTaILItem :=
  { spaceEffect := .readOnlyQuery
    quantifier := .eachQuant
    hasHOBinderOrReflection := rules.any MilHORewrite.hasBinders
    negation := .noNegation
    grading := .ungraded
    semiring := .booleanOrSelective
    lowering := .preservePolarity }

/-- **`FullLambda` Admits Cleanly Into `R4_HOBinderSealed`**:
Inspecting `lowerFullLambda` detects real higher-order binders (`Beta`, `LamBody`), admits
fail-closed into `R4_HOBinderSealed` (never `R7_OptInForeign`), with governing plane
`Plane.reflectionAndPolarity`. -/
theorem lowerFullLambda_admitted_R4 :
    (extractRewriteSystemItem lowerFullLambda).hasHOBinderOrReflection = true ∧
    diagnoseMeTTaIL (extractRewriteSystemItem lowerFullLambda) = .ok .R4_HOBinderSealed ∧
    (∃ adm : AdmittedMeTTaIL (extractRewriteSystemItem lowerFullLambda),
      admitMeTTaIL? (extractRewriteSystemItem lowerFullLambda) = some adm ∧
      adm.region = .R4_HOBinderSealed ∧
      adm.region ≠ .R7_OptInForeign) ∧
    (extractRewriteSystemItem lowerFullLambda).primaryPlane = .reflectionAndPolarity := by
  have hHas : (extractRewriteSystemItem lowerFullLambda).hasHOBinderOrReflection = true := by
    simp [extractRewriteSystemItem, lowerFullLambda, betaRule, MilHORewrite.hasBinders]
  have hDiag : diagnoseMeTTaIL (extractRewriteSystemItem lowerFullLambda) = .ok .R4_HOBinderSealed := by
    simp [extractRewriteSystemItem, lowerFullLambda, betaRule, MilHORewrite.hasBinders,
      diagnoseMeTTaIL, classifyRegion, MeTTaILItem.requiresSealing,
      MeTTaILItem.hasProofDAGConflict, MeTTaILItem.hasParallelForkConflict]
  have hPlane : (extractRewriteSystemItem lowerFullLambda).primaryPlane = .reflectionAndPolarity := by
    simp [MeTTaILItem.primaryPlane, extractRewriteSystemItem, lowerFullLambda, betaRule,
      MilHORewrite.hasBinders, classifyRegion]
  obtain ⟨adm, hAdm, hReg⟩ :=
    (diagnoseMeTTaIL_ok_iff_admit (extractRewriteSystemItem lowerFullLambda)
      .R4_HOBinderSealed).mp hDiag
  exact ⟨hHas, hDiag, ⟨adm, hAdm, hReg, by rw [hReg]; decide⟩, hPlane⟩

/-- Separating control 1: a binder-free first-order rewrite rule (`ok ~> err`) extracts
`hasHOBinderOrReflection = false` and classifies into `R1_Relational`, NOT `R4_HOBinderSealed`. -/
def firstOrderOkToErrRule : MilHORewrite fullLambdaSig where
  name := "OkToErr"
  metas := []
  sort := ()
  lhs := .op (Sum.inl FullLambdaOp.ok) .nil
  rhs := .op (Sum.inl FullLambdaOp.err) .nil
  premises := []

theorem firstOrderRule_classified_R1_not_R4 :
    (extractRewriteSystemItem [firstOrderOkToErrRule]).hasHOBinderOrReflection = false ∧
    diagnoseMeTTaIL (extractRewriteSystemItem [firstOrderOkToErrRule]) = .ok .R1_Relational ∧
    classifyRegion (extractRewriteSystemItem [firstOrderOkToErrRule]) ≠ .R4_HOBinderSealed := by
  have hHas : (extractRewriteSystemItem [firstOrderOkToErrRule]).hasHOBinderOrReflection = false := by
    simp [extractRewriteSystemItem, firstOrderOkToErrRule, MilHORewrite.hasBinders,
      patHasBinders, argsHasBinders]
  have hDiag : diagnoseMeTTaIL (extractRewriteSystemItem [firstOrderOkToErrRule]) = .ok .R1_Relational := by
    simp [extractRewriteSystemItem, firstOrderOkToErrRule, MilHORewrite.hasBinders,
      patHasBinders, argsHasBinders, diagnoseMeTTaIL, classifyRegion, MeTTaILItem.requiresSealing,
      MeTTaILItem.hasProofDAGConflict, MeTTaILItem.hasParallelForkConflict]
  have hClass : classifyRegion (extractRewriteSystemItem [firstOrderOkToErrRule]) = .R1_Relational := by
    simp [extractRewriteSystemItem, firstOrderOkToErrRule, MilHORewrite.hasBinders,
      patHasBinders, argsHasBinders, classifyRegion]
  exact ⟨hHas, hDiag, by rw [hClass]; decide⟩

/-- Separating control 2: even a closed ground rule with empty `metas` and empty `premises`
that contains an object-level binder (`λx. x ~> ok`) is detected by `patHasBinders` as
`hasHOBinderOrReflection = true` and classified into `R4_HOBinderSealed`, NOT `R1_Relational`. -/
def groundLamIdRule : MilHORewrite fullLambdaSig where
  name := "GroundLamId"
  metas := []
  sort := ()
  lhs := patLam (.var .zero)
  rhs := .op (Sum.inl FullLambdaOp.ok) .nil
  premises := []

theorem groundLamIdRule_classified_R4 :
    groundLamIdRule.metas = [] ∧
    groundLamIdRule.premises = [] ∧
    (extractRewriteSystemItem [groundLamIdRule]).hasHOBinderOrReflection = true ∧
    diagnoseMeTTaIL (extractRewriteSystemItem [groundLamIdRule]) = .ok .R4_HOBinderSealed ∧
    classifyRegion (extractRewriteSystemItem [groundLamIdRule]) ≠ .R1_Relational := by
  have hHas : (extractRewriteSystemItem [groundLamIdRule]).hasHOBinderOrReflection = true := by
    simp [extractRewriteSystemItem, groundLamIdRule, MilHORewrite.hasBinders,
      patHasBinders, patLam]
  have hDiag : diagnoseMeTTaIL (extractRewriteSystemItem [groundLamIdRule]) = .ok .R4_HOBinderSealed := by
    simp [extractRewriteSystemItem, groundLamIdRule, MilHORewrite.hasBinders,
      patHasBinders, patLam, diagnoseMeTTaIL, classifyRegion, MeTTaILItem.requiresSealing,
      MeTTaILItem.hasProofDAGConflict, MeTTaILItem.hasParallelForkConflict]
  have hClass : classifyRegion (extractRewriteSystemItem [groundLamIdRule]) = .R4_HOBinderSealed := by
    simp [extractRewriteSystemItem, groundLamIdRule, MilHORewrite.hasBinders,
      patHasBinders, patLam, classifyRegion]
  exact ⟨rfl, rfl, hHas, hDiag, by rw [hClass]; decide⟩

/-! ## Section 7: Positive and Negative Concrete Witnesses -/

namespace Controls

/-- Positive 1: `(λx. x) ok ⟶ ok` via source `FullLambdaStep`, `MilHORewriteStep`, and
executable `execMilStep`. -/
theorem pos_id_ok :
    let t : FullLambdaTerm 0 := .app (.lam (.var 0)) .ok
    FullLambdaStep t .ok ∧
    MilHORewriteStep lowerFullLambda (encodeFullLambda t) (encodeFullLambda .ok) ∧
    encodeFullLambda .ok ∈
      execMilStep (termSize (encodeFullLambda t) + 1) lowerFullLambda (encodeFullLambda t) := by
  have hSrc : FullLambdaStep (.app (.lam (.var 0)) .ok : FullLambdaTerm 0) .ok :=
    FullLambdaStep.beta (.var 0) .ok
  exact ⟨hSrc, fullLambda_lowering_sound hSrc, execMilStep_lowerFullLambda_complete hSrc⟩

/-- Positive 2 (Capture-Avoidance): `(λx. λy. x) y ⟶ λz. y` in 1-variable context `[y]`:
`app (lam (lam (var 1))) (var 0)` reduces to `lam (var 1)` (outer `y` preserved without
capture!), NEVER `lam (var 0)` (`λy. y`), under `FullLambdaStep`, `MilHORewriteStep`, AND
executable `execMilStep`. -/
theorem pos_capture_avoiding_K_app_y :
    let t : FullLambdaTerm 1 := .app (.lam (.lam (.var 1))) (.var 0)
    let expected : FullLambdaTerm 1 := .lam (.var 1)
    let captured : FullLambdaTerm 1 := .lam (.var 0)
    expected ≠ captured ∧
    FullLambdaStep t expected ∧
    MilHORewriteStep lowerFullLambda (encodeFullLambda t) (encodeFullLambda expected) ∧
    encodeFullLambda expected ∈
      execMilStep (termSize (encodeFullLambda t) + 1) lowerFullLambda (encodeFullLambda t) := by
  have hSub : (FullLambdaTerm.lam (.var 1) : FullLambdaTerm 2).subst0 (.var 0) =
      .lam (.var 1) := rfl
  have hSrc : FullLambdaStep (.app (.lam (.lam (.var 1))) (.var 0) : FullLambdaTerm 1)
      (.lam (.var 1)) := by
    rw [← hSub]
    exact FullLambdaStep.beta (.lam (.var 1) : FullLambdaTerm 2) (.var 0 : FullLambdaTerm 1)
  exact ⟨by decide, hSrc, fullLambda_lowering_sound hSrc,
    execMilStep_lowerFullLambda_complete hSrc⟩

/-- Positive 3 (Stepping Under a Binder): `λx. (λy. y) ok ⟶ λx. ok` via `LamBody` + `Beta`,
under `FullLambdaStep`, `MilHORewriteStep`, AND executable `execMilStep`. -/
theorem pos_step_under_binder :
    let t : FullLambdaTerm 0 := .lam (.app (.lam (.var 0)) .ok)
    let t' : FullLambdaTerm 0 := .lam .ok
    FullLambdaStep t t' ∧
    MilHORewriteStep lowerFullLambda (encodeFullLambda t) (encodeFullLambda t') ∧
    encodeFullLambda t' ∈
      execMilStep (termSize (encodeFullLambda t) + 1) lowerFullLambda (encodeFullLambda t) := by
  have hInner : FullLambdaStep (.app (.lam (.var 0)) .ok : FullLambdaTerm 1) .ok :=
    FullLambdaStep.beta (.var 0) .ok
  have hSrc : FullLambdaStep (.lam (.app (.lam (.var 0)) .ok) : FullLambdaTerm 0) (.lam .ok) :=
    FullLambdaStep.lamBody hInner
  exact ⟨hSrc, fullLambda_lowering_sound hSrc, execMilStep_lowerFullLambda_complete hSrc⟩

/-- Positive 4 (Multi-Step): `(λf. f ok) (λx. x) ⟶* ok` via `fullLambda_multistep_iff`. -/
theorem pos_multistep_apply_id :
    let t : FullLambdaTerm 0 := .app (.lam (.app (.var 0) .ok)) (.lam (.var 0))
    Relation.ReflTransGen (MilHORewriteStep lowerFullLambda)
      (encodeFullLambda t) (encodeFullLambda .ok) := by
  refine (fullLambda_multistep_iff _ _).mp ?_
  have h1 : FullLambdaStep (.app (.lam (.app (.var 0) .ok)) (.lam (.var 0)) : FullLambdaTerm 0)
      (.app (.lam (.var 0)) .ok) := by
    have hSub : (FullLambdaTerm.app (.var 0) .ok : FullLambdaTerm 1).subst0 (.lam (.var 0)) =
        .app (.lam (.var 0)) .ok := rfl
    rw [← hSub]
    exact FullLambdaStep.beta (.app (.var 0) .ok : FullLambdaTerm 1) (.lam (.var 0) : FullLambdaTerm 0)
  have h2 : FullLambdaStep (.app (.lam (.var 0)) .ok : FullLambdaTerm 0) .ok :=
    FullLambdaStep.beta (.var 0) .ok
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)

/-- Positive 5 (Alpha-Equivalence Erasure): renaming bound variables `λx. x` vs `λy. y` and
`λx. λy. x` vs `λa. λb. a` erases to the exact same concrete `some` `FullLambdaTerm` (explicitly
non-`none`) and hence the exact same `MilHOTerm`. -/
theorem pos_alpha_equivalent_erasure :
    eraseNamed [] (.nlam "x" (.nvar "x")) = some (.lam (.var 0)) ∧
    eraseNamed [] (.nlam "y" (.nvar "y")) = some (.lam (.var 0)) ∧
    eraseNamed [] (.nlam "x" (.nvar "x")) = eraseNamed [] (.nlam "y" (.nvar "y")) ∧
    eraseNamed [] (.nlam "x" (.nlam "y" (.nvar "x"))) = some (.lam (.lam (.var 1))) ∧
    eraseNamed [] (.nlam "a" (.nlam "b" (.nvar "a"))) = some (.lam (.lam (.var 1))) ∧
    eraseNamed [] (.nlam "x" (.nlam "y" (.nvar "x"))) =
      eraseNamed [] (.nlam "a" (.nlam "b" (.nvar "a"))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative 1: `ok` is a normal form with ZERO outgoing `FullLambdaStep`, ZERO outgoing
`MilHORewriteStep lowerFullLambda`, and empty `execMilStep`. -/
theorem neg_ok_normal_form :
    (∀ t' : FullLambdaTerm 0, ¬ FullLambdaStep .ok t') ∧
    (∀ u : MilHOTerm fullLambdaSig (ctxOf 0) (),
      ¬ MilHORewriteStep lowerFullLambda (encodeFullLambda (.ok : FullLambdaTerm 0)) u) ∧
    execMilStep (termSize (encodeFullLambda (.ok : FullLambdaTerm 0)) + 1)
      lowerFullLambda (encodeFullLambda (.ok : FullLambdaTerm 0)) = [] := by
  have hNoSrc : ∀ t' : FullLambdaTerm 0, ¬ FullLambdaStep .ok t' := fun t' h => nomatch h
  have hNoMil : ∀ u : MilHOTerm fullLambdaSig (ctxOf 0) (),
      ¬ MilHORewriteStep lowerFullLambda (encodeFullLambda (.ok : FullLambdaTerm 0)) u := by
    intro u hStep
    rw [← encode_decodeFullLambda u] at hStep
    exact hNoSrc _ (fullLambda_lowering_complete hStep)
  refine ⟨hNoSrc, hNoMil, ?_⟩
  cases hExec : execMilStep (termSize (encodeFullLambda (.ok : FullLambdaTerm 0)) + 1)
      lowerFullLambda (encodeFullLambda (.ok : FullLambdaTerm 0)) with
  | nil => rfl
  | cons u _ =>
      have hMem : u ∈ execMilStep (termSize (encodeFullLambda (.ok : FullLambdaTerm 0)) + 1)
          lowerFullLambda (encodeFullLambda (.ok : FullLambdaTerm 0)) := by simp [hExec]
      exact False.elim (hNoMil u (execMilStep_sound _ lowerFullLambda hMem))

/-- Negative 2: `err` has ZERO outgoing steps. -/
theorem neg_err_normal_form :
    (∀ t' : FullLambdaTerm 0, ¬ FullLambdaStep .err t') ∧
    (∀ u : MilHOTerm fullLambdaSig (ctxOf 0) (),
      ¬ MilHORewriteStep lowerFullLambda (encodeFullLambda (.err : FullLambdaTerm 0)) u) := by
  refine ⟨(fun _ h => nomatch h), fun u hStep => ?_⟩
  rw [← encode_decodeFullLambda u] at hStep
  exact nomatch (fullLambda_lowering_complete hStep)

/-- Negative 3: `λx. x` has ZERO outgoing steps (even under `LamBody`, because `var 0` has
no step). -/
theorem neg_lam_id_normal_form :
    (∀ t' : FullLambdaTerm 0, ¬ FullLambdaStep (.lam (.var 0)) t') ∧
    (∀ u : MilHOTerm fullLambdaSig (ctxOf 0) (),
      ¬ MilHORewriteStep lowerFullLambda
        (encodeFullLambda (.lam (.var 0) : FullLambdaTerm 0)) u) := by
  have hNoSrc : ∀ t' : FullLambdaTerm 0, ¬ FullLambdaStep (.lam (.var 0)) t' := by
    intro t' h
    cases h with
    | lamBody hb => exact nomatch hb
  refine ⟨hNoSrc, fun u hStep => ?_⟩
  rw [← encode_decodeFullLambda u] at hStep
  exact hNoSrc _ (fullLambda_lowering_complete hStep)

/-- Negative 4 (Non-Capture Counterexample):
On `(λx. λy. x) y`, naive substitution (`naiveSubst0`) WRONGLY captures the free variable `y`,
yielding `λy. y` (`lam (var 0)`), whereas `MilHORewriteStep lowerFullLambda` NEVER produces
`lam (var 0)` and uniquely produces `λz. y` (`lam (var 1)`). -/
theorem neg_naive_subst_captures_while_mil_avoids :
    let body : FullLambdaTerm 2 := .lam (.var 1)
    let arg : FullLambdaTerm 1 := .var 0
    let redex : FullLambdaTerm 1 := .app (.lam body) arg
    let captured : FullLambdaTerm 1 := .lam (.var 0)
    let correct : FullLambdaTerm 1 := .lam (.var 1)
    body.naiveSubst0 arg = captured ∧
    body.subst0 arg = correct ∧
    captured ≠ correct ∧
    ¬ MilHORewriteStep lowerFullLambda (encodeFullLambda redex) (encodeFullLambda captured) ∧
    MilHORewriteStep lowerFullLambda (encodeFullLambda redex) (encodeFullLambda correct) := by
  refine ⟨rfl, rfl, by decide, ?_, pos_capture_avoiding_K_app_y.2.2.1⟩
  intro hBad
  exact nomatch fullLambda_lowering_complete hBad

end Controls

end Mettapedia.GSLT.LanguageDef.MeTTaILLambdaSoundness
