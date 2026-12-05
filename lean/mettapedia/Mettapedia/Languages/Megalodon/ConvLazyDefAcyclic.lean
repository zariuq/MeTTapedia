import Mettapedia.Languages.Megalodon.BetaEtaDeltaConv

/-!
# Totality & Exact `BetaEtaDeltaConv` Equivalence of `conv.lazy` under `DefAcyclic`

Upgrades `convLazy_total_plain`, `convLazy_total_genProp`, their completeness / normal-form
equivalences from `RuleModuleLazyConvComplete.lean`, and all six exact both-ways theorems from
`BetaEtaDeltaConv.lean` from chronological `RankedAcyclic` to definition-graph acyclicity
`DefAcyclic` — so theories containing late-realized parameters (which break `RankedAcyclic` while
remaining acyclic) enjoy the full totality and both-ways βηδ-conversion equivalence.

## Main Results

1. **Definition-Graph Height Function (`defHeight`, `headHeight`, `whClassHeadHeight`)**:
   - Constructed directly by well-founded recursion on `Acc (DefDepends tt) n` (`DefAcyclic tt`)
     over the finite list `tmMentionedNames b` of names occurring in each definition body.
   - `defHeight_lt_of_defDepends`: every dependency edge `DefDepends tt m n` strictly drops
     `defHeight tt hacyc`.
   - `headHeight_lt_of_defn_unfold`: unfolding any defined head via `TmDefInfo tt h (.defn rk a b)`
     strictly drops `headHeight tt hacyc` (`headHeight tt hacyc (leftHead b) < headHeight tt hacyc h`),
     regardless of the stored admission rank `rk`.
2. **Totality & Completeness under `DefAcyclic`**:
   - `convLazy_total_plain_defAcyclic`, `convLazy_total_genProp_defAcyclic`
   - `convLazy_complete_plain_defAcyclic`, `convLazy_complete_genProp_defAcyclic`
   - `convLazy_iff_normEq_plain_defAcyclic`, `convLazy_iff_normEq_genProp_defAcyclic`
   - `convLazy_complete_defAcyclic`, `convLazy_complete_prop_defAcyclic`
3. **Exact Both-Ways `BetaEtaDeltaConv` Equivalence under `DefAcyclic`**:
   - `convLazy_iff_betaEtaDeltaConv_plain_defAcyclic`
   - `convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic`
   - `convLazy_iff_tmBetaEtaDeltaConv_defAcyclic`
   - `convLazy_iff_tmBetaEtaDeltaConv_prop_defAcyclic`
   - `betaEtaDeltaConv_iff_normEq_plain_defAcyclic`
   - `betaEtaDeltaConv_iff_normEq_genProp_defAcyclic`
4. **Controls & Axiom Audit**:
   - Positive control (`pos_late_realized_param_breaks_rankedAcyclic_still_iff`): concrete
     `WellTypedEnv` theory with a late-realized parameter proving `¬ RankedAcyclic env.tt`,
     `DefAcyclic env.tt`, the both-ways `ConvLazy ↔ BetaEtaDeltaConv` equivalence, and that both
     sides hold on `nmD nmQ ≡ nmQ`.
   - Negative control (`neg_self_ref_not_defAcyclic`): self-referential definition violates
     `DefAcyclic`.
   - Every exported theorem audited strictly within `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic

open Mettapedia.Languages.Megalodon.RuleModuleBindings
  (UNat MBool Cmp Name Tp Tm NatCmp NatEq NatAdd natCmp_iff natEq_iff natAdd_iff
    tpEq_iff tmEq_iff)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHolBridge
open Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Logic
open Mettapedia.Logic.HOL hiding Ctx
open Mettapedia.Logic.HOL.ContextualTrinity (BetaStep)
open Mettapedia.Logic.HOL.BetaNormalization (Reduces ReducesStar)
open Mettapedia.Logic.PolymorphicBetaEtaConfluence

/-! ## Section 1: Definition-Graph Height Function from `DefAcyclic` -/

/-- Finite list of all named constants occurring in a `Tm`. -/
def tmMentionedNames : Tm → List Name
  | .db _ => []
  | .prim _ => []
  | .named n => [n]
  | .app f x => tmMentionedNames f ++ tmMentionedNames x
  | .lam _ b => tmMentionedNames b
  | .imp p q => tmMentionedNames p ++ tmMentionedNames q
  | .all _ b => tmMentionedNames b
  | .typeApp f _ => tmMentionedNames f
  | .typeLam b => tmMentionedNames b
  | .typeAll b => tmMentionedNames b

theorem tmMentions_iff_mem_tmMentionedNames (k : Name) (m : Tm) :
    tmMentions k m = true ↔ k ∈ tmMentionedNames m := by
  induction m with
  | db _ | prim _ => simp [tmMentions, tmMentionedNames]
  | named n =>
    simp only [tmMentions, tmMentionedNames, List.mem_singleton, beq_iff_eq]
    exact eq_comm
  | app f x ihf ihx =>
    simp only [tmMentions, tmMentionedNames, Bool.or_eq_true, List.mem_append, ihf, ihx]
  | imp p q ihp ihq =>
    simp only [tmMentions, tmMentionedNames, Bool.or_eq_true, List.mem_append, ihp, ihq]
  | lam _ b ih | all _ b ih | typeApp b _ ih | typeLam b ih | typeAll b ih =>
    exact ih

theorem tmMentions_leftHead_imp {k : Name} {m : Tm}
    (h : tmMentions k (leftHead m) = true) : tmMentions k m = true := by
  induction m with
  | app f _ ihf _ =>
    simp only [leftHead] at h
    simp only [tmMentions, Bool.or_eq_true]
    exact Or.inl (ihf h)
  | typeApp f _ ihf =>
    simp only [leftHead] at h
    exact ihf h
  | db _ | named _ | prim _ | lam _ _ | imp _ _ | all _ _ | typeLam _ | typeAll _ =>
    exact h

private def listMax (xs : List Nat) : Nat := xs.foldl max 0

private theorem le_foldl_max_init (xs : List Nat) (init : Nat) : init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem mem_le_foldl_max {xs : List Nat} {k init : Nat} (hk : k ∈ xs) :
    k ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hk
  | cons x xs ih =>
    cases hk with
    | head => exact Nat.le_trans (Nat.le_max_right _ _) (le_foldl_max_init xs _)
    | tail _ hm => exact ih hm

private theorem mem_le_listMax {xs : List Nat} {k : Nat} (hk : k ∈ xs) : k ≤ listMax xs :=
  mem_le_foldl_max hk

private theorem map_attach_eq_map {α β : Type*} (xs : List α) (g : α → β)
    (f : {x // x ∈ xs} → β) (hf : ∀ p : {x // x ∈ xs}, f p = g p.1) :
    xs.attach.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · exact hf ⟨x, List.mem_cons_self⟩
    · exact ih (fun p => f ⟨p.1, List.mem_cons_of_mem x p.2⟩)
        (fun p => hf ⟨p.1, List.mem_cons_of_mem x p.2⟩)

private noncomputable def defHeightAux (tt : TermTrie) {n : Name} (h : Acc (DefDepends tt) n) : Nat :=
  Acc.recOn (motive := fun _ _ => Nat) h fun n _ ih =>
    match hget : ttGetFn tt n with
    | .defn a b =>
      1 + listMax ((tmMentionedNames b).attach.map fun ⟨m, hm⟩ =>
            ih m ⟨a, b, hget, (tmMentions_iff_mem_tmMentionedNames m b).mpr hm⟩)
    | _ => 0

/-- Height of a symbol in the definition dependency graph of a `DefAcyclic` `TermTrie`:
`0` for parameters/absent names, and `1 + max { defHeight m | m mentioned in body }` for definitions. -/
noncomputable def defHeight (tt : TermTrie) (hacyc : DefAcyclic tt) (n : Name) : Nat :=
  defHeightAux tt (hacyc n)

theorem defHeight_defn_eq {tt : TermTrie} (hacyc : DefAcyclic tt) {n : Name} {a : Tp} {b : Tm}
    (hget : ttGetFn tt n = .defn a b) :
    defHeight tt hacyc n = 1 + listMax ((tmMentionedNames b).map (defHeight tt hacyc)) := by
  unfold defHeight
  cases hn : hacyc n with
  | intro _ f =>
    dsimp only [defHeightAux]
    split
    · rename_i a' b' hget'
      rw [hget] at hget'
      cases hget'
      congr 1
      congr 1
      exact map_attach_eq_map (tmMentionedNames b) (fun m => defHeightAux tt (hacyc m)) _
        (fun _ => rfl)
    · rename_i hne
      exact absurd hget (hne a b)

theorem defHeight_pos_of_defn {tt : TermTrie} (hacyc : DefAcyclic tt) {n : Name} {a : Tp} {b : Tm}
    (hget : ttGetFn tt n = .defn a b) :
    0 < defHeight tt hacyc n := by
  rw [defHeight_defn_eq hacyc hget]
  omega

theorem defHeight_lt_of_defDepends {tt : TermTrie} (hacyc : DefAcyclic tt) {m n : Name}
    (hdep : DefDepends tt m n) :
    defHeight tt hacyc m < defHeight tt hacyc n := by
  rcases hdep with ⟨a, b, hget, hment⟩
  rw [defHeight_defn_eq hacyc hget]
  have hm : m ∈ tmMentionedNames b := (tmMentions_iff_mem_tmMentionedNames m b).mp hment
  have hmem : defHeight tt hacyc m ∈ (tmMentionedNames b).map (defHeight tt hacyc) :=
    List.mem_map_of_mem hm
  have hle := mem_le_listMax hmem
  omega

/-- Definition-graph height of a head term (`defHeight tt hacyc n` for defined `.named n`, `0` otherwise). -/
noncomputable def headHeight (tt : TermTrie) (hacyc : DefAcyclic tt) : Tm → Nat
  | .named n =>
    match ttGetFn tt n with
    | .defn _ _ => defHeight tt hacyc n
    | _ => 0
  | _ => 0

/-- Definition-graph height of a `WhClass` (`headHeight tt hacyc h` for `.neu h sp`, `0` otherwise). -/
noncomputable def whClassHeadHeight (tt : TermTrie) (hacyc : DefAcyclic tt) : WhClass → Nat
  | .neu h _ => headHeight tt hacyc h
  | _ => 0

theorem whClassHeadHeight_le_headHeight (tt : TermTrie) (hacyc : DefAcyclic tt)
    {h : Tm} {sp : Spine} {c : WhClass}
    (hc : WhClassOf (.wh h sp) c) :
    whClassHeadHeight tt hacyc c ≤ headHeight tt hacyc h := by
  cases hc <;> simp [whClassHeadHeight]

theorem headHeight_lt_of_defn_unfold {tt : TermTrie} (hacyc : DefAcyclic tt)
    {h body : Tm} {rk : UNat} {a : Tp}
    (hinfo : TmDefInfo tt h (.defn rk a body)) :
    headHeight tt hacyc (leftHead body) < headHeight tt hacyc h := by
  obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfo
  have hhr : headHeight tt hacyc (.named n) = defHeight tt hacyc n := by
    simp [headHeight, hget]
  rw [hhr]
  have hpos : 0 < defHeight tt hacyc n := defHeight_pos_of_defn hacyc hget
  cases hlh : leftHead body with
  | named k =>
    simp only [headHeight]
    cases hgetk : ttGetFn tt k with
    | absent | param _ => exact hpos
    | defn ak bk =>
      have hm_lh : tmMentions k (leftHead body) = true := by simp [hlh, tmMentions]
      have hm_b : tmMentions k body = true := tmMentions_leftHead_imp hm_lh
      exact defHeight_lt_of_defDepends hacyc ⟨a, body, hget, hm_b⟩
  | db _ | prim _ | app _ _ | lam _ _ | imp _ _ | all _ _ | typeApp _ _ | typeLam _ | typeAll _ =>
    simpa [headHeight] using hpos

/-! ## Section 2: Local HOL & Spine Helpers (Private in `RuleModuleLazyConvComplete`) -/

private theorem fullEta_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂)
    {t₁ : Term MegConst Γ₁ τ₁} {t₂ : Term MegConst Γ₂ τ₂} (ht : HEq t₁ t₂) :
    HEq (fullEta t₁) (fullEta t₂) := by
  subst hΓ; subst hτ; cases eq_of_heq ht; rfl

private theorem renSub_of_heq {Γ₁ Γ₂ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ τ₂ : Ty UNat}
    {s₁ : Term MegConst Γ₁ τ₁} {s₂ : Term MegConst Γ₂ τ₂} {node : HolNode UNat MegConst}
    (hΓ : Γ₁ = Γ₂) (hτ : τ₁ = τ₂) (hs : HEq s₁ s₂)
    (hsub : RenSub ⟨Γ₂, τ₂, s₂⟩ node) : RenSub ⟨Γ₁, τ₁, s₁⟩ node := by
  subst hΓ; subst hτ; cases eq_of_heq hs; exact hsub

private theorem renSub_lift_reducesPlus {Γ₁ : Mettapedia.Logic.HOL.Ctx UNat} {τ₁ : Ty UNat}
    {s s' : Term MegConst Γ₁ τ₁} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ₁, τ₁, s⟩ node) (hred : Relation.TransGen Reduces s s') :
    ∃ node', Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) node' node ∧
      RenSub ⟨Γ₁, τ₁, s'⟩ node' := by
  induction hred with
  | single h1 =>
    rcases node with ⟨Γ₂, τ₂, t₂⟩
    obtain ⟨t', hrt, hsub'⟩ := renSub_lift_reduces hsub h1
    exact ⟨⟨Γ₂, τ₂, t'⟩, .single (.beta hrt), hsub'⟩
  | tail _ hstep ih =>
    obtain ⟨⟨Γ₂, τ₂, t₂⟩, htr, hsub1⟩ := ih
    obtain ⟨t', hrt, hsub2⟩ := renSub_lift_reduces hsub1 hstep
    exact ⟨⟨Γ₂, τ₂, t'⟩, .head (.beta hrt) htr, hsub2⟩

private theorem transGen_symPair_left {α : Type*} {R : α → α → Prop} {a' a b : α}
    (h : Relation.TransGen R a' a) : Relation.TransGen (SymPair R) (a', b) (a, b) := by
  induction h with
  | single h1 => exact .single (.left h1)
  | tail _ hs ih => exact .tail ih (.left hs)

private theorem transGen_symPair_right {α : Type*} {R : α → α → Prop} {a b' b : α}
    (h : Relation.TransGen R b' b) : Relation.TransGen (SymPair R) (a, b') (a, b) := by
  induction h with
  | single h1 => exact .single (.right h1)
  | tail _ hs ih => exact .tail ih (.right hs)

private theorem transGen_symPair_both {α : Type*} {R : α → α → Prop} {a' a b' b : α}
    (ha : Relation.TransGen R a' a) (hb : Relation.TransGen R b' b) :
    Relation.TransGen (SymPair R) (a', b') (a, b) :=
  (transGen_symPair_left ha).trans (transGen_symPair_right hb)

private theorem stepOrSub_fullEta_lam_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ τ : Ty UNat}
    {b : Term MegConst (σ :: Γ) τ} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, σ ⇒ τ, fullEta (.lam b)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨σ :: Γ, τ, fullEta b⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta b)) (.lam (fullEta b))
    (renSub_trans (simpleEta_renSub (σ ⇒ τ) (.lam (fullEta b))) hsub)

private theorem stepOrSub_fullEta_arr_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ τ : Ty UNat}
    {t : Term MegConst Γ (σ ⇒ τ)} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, σ ⇒ τ, fullEta t⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst)
      ⟨σ :: Γ, τ, fullEta (.app (weaken t) (.var .vz))⟩ node := by
  rw [fullEta_arr t] at hsub
  exact stepOrSub_of_renSub_immediate_renSub (renSub_refl_id _) (.lam _) hsub

private theorem stepOrSub_fullEta_impLeft_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat}
    {p q : Formula MegConst Γ} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, .prop, fullEta (.imp p q)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨Γ, .prop, fullEta p⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta p))
    (.impLeft (fullEta p) (fullEta q)) hsub

private theorem stepOrSub_fullEta_impRight_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat}
    {p q : Formula MegConst Γ} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, .prop, fullEta (.imp p q)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨Γ, .prop, fullEta q⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta q))
    (.impRight (fullEta p) (fullEta q)) hsub

private theorem stepOrSub_fullEta_all_of_renSub {Γ : Mettapedia.Logic.HOL.Ctx UNat} {σ : Ty UNat}
    {b : Formula MegConst (σ :: Γ)} {node : HolNode UNat MegConst}
    (hsub : RenSub ⟨Γ, .prop, fullEta (.all b)⟩ node) :
    StepOrSub (Base := UNat) (Const := MegConst) ⟨σ :: Γ, .prop, fullEta b⟩ node :=
  stepOrSub_of_renSub_immediate_renSub (renSub_refl_id (fullEta b)) (.all (fullEta b)) hsub

private theorem toHolTm_typeLam_body_heq {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList}
    {da' : Tm} {c : Tp}
    (hbc_tl : tmBindClosed (.typeLam da') = true)
    (hi_tl : TmPlainInfer env ts (.typeLam da') (.all c))
    (hbc_b : tmBindClosed da' = true)
    (hi_b : TmPlainInfer env (tpsShift1Fn ts) da' c) :
    HEq (fullEta (toHolTm env (tCons (α 0) θ) (tTail α) (tpsShift1Fn ts) da' c hbc_b hi_b))
        (fullEta (toHolTm env θ α ts (.typeLam da') (.all c) hbc_tl hi_tl)) := by
  have hfv : tmFv da' = 0 := by
    simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc_tl; exact hbc_tl.1
  have hb0 : TmPlainInfer env .nil da' c := tmPlainInfer_ctx_agree (fun i hlt => by omega) hi_b
  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
  refine fullEta_heq hctx rfl ?_
  rw [toHolTm_eq_weakenNil (tCons (α 0) θ) (tTail α) (tpsShift1Fn ts) da' c hfv hbc_b hi_b hb0,
      toHolTm_typeLam θ α hbc_tl hbc_b hi_tl hb0]
  exact weakenNil_heq hctx rfl HEq.rfl

private theorem toHolTm_ty_heq {env : TermEnv} (θ α : Nat → Ty UNat) {ts : TpList}
    {m : Tm} {ty₁ ty₂ : Tp} (h : ty₁ = ty₂)
    (hbc : tmBindClosed m = true) (h1 : TmPlainInfer env ts m ty₁) (h2 : TmPlainInfer env ts m ty₂) :
    HEq (toHolTm env θ α ts m ty₁ hbc h1) (toHolTm env θ α ts m ty₂ hbc h2) := by
  subst h; rfl

private theorem toHolTm_alpha_heq {env : TermEnv} (θ : Nat → Ty UNat) {α₁ α₂ : Nat → Ty UNat}
    {ts : TpList} {m : Tm} {ty : Tp} (h : α₁ = α₂)
    (hbc : tmBindClosed m = true) (hi : TmPlainInfer env ts m ty) :
    HEq (toHolTm env θ α₁ ts m ty hbc hi) (toHolTm env θ α₂ ts m ty hbc hi) := by
  subst h; rfl

private theorem toHolTm_typeApp_tshift_var0_heq {env : TermEnv} (henv : WellTypedEnv env)
    (θ α : Nat → Ty UNat) {ts : TpList} {db : Tm} {c : Tp}
    (hbc_b : tmBindClosed db = true)
    (hi_b : TmPlainInfer env ts db (.all c))
    (hbc_ta : tmBindClosed (.typeApp (tmTShift 0 1 db) (.var .z)) = true)
    (hi_ta : TmPlainInfer env (tpsShift1Fn ts) (.typeApp (tmTShift 0 1 db) (.var .z)) c) :
    HEq (fullEta (toHolTm env (tCons (α 0) θ) (tTail α) (tpsShift1Fn ts)
          (.typeApp (tmTShift 0 1 db) (.var .z)) c hbc_ta hi_ta))
        (fullEta (toHolTm env θ α ts db (.all c) hbc_b hi_b)) := by
  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
  refine fullEta_heq hctx rfl ?_
  have hsh_inf : TmPlainInfer env (tpsShift1Fn ts) (tmTShift 0 1 db) (.all (tpShift 1 1 c)) := by
    simpa [tpsShift1Fn, tpShift] using tmPlainInfer_tshift henv (c := 0) (k := 1) hi_b
  have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
  have hta_heq := toHolTm_ty_heq (tCons (α 0) θ) (tTail α) hc_eq.symm hbc_ta hi_ta (.typeApp rfl hsh_inf)
  have hbc_sh : tmBindClosed (tmTShift 0 1 db) = true := hbc_ta
  have hshift := toHolTm_tmTShift henv 0 1 (tCons (α 0) θ) α ts db (.all c) hbc_b hi_b hbc_sh hsh_inf
  rw [tDrop_zero_one_tCons] at hshift
  refine hta_heq.trans ?_
  rw [toHolTm_typeApp (tCons (α 0) θ) (tTail α) hbc_sh rfl (.typeApp rfl hsh_inf) hsh_inf]
  refine (castTy_heq _ _).trans ?_
  have hstream : tCons (toHolTp (tCons (α 0) θ) defaultArgs (.var .z)) (tTail α) = α := by
    simpa [toHolTp] using tCons_head_tail α
  exact (toHolTm_alpha_heq (tCons (α 0) θ) hstream hbc_sh hsh_inf).trans hshift

private theorem convSp_total {env : TermEnv} (henv : WellTypedEnv env)
    {ts : TpList} {θ : Nat → Ty UNat} {nodeA nodeB : HolNode UNat MegConst}
    (ih_pair : ∀ (nA' nB' : HolNode UNat MegConst),
      Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst))) (nA', nB') (nodeA, nodeB) →
      ∀ (ts' : TpList) (a' b' : Tm) (ty' : Tp)
        (hbca' : tmBindClosed a' = true) (hbcb' : tmBindClosed b' = true)
        (hia' : TmPlainInfer env ts' a' ty') (hib' : TmPlainInfer env ts' b' ty')
        (da' db' : Tm) (hda' : TmDeltaTT env.tt a' da') (hdb' : TmDeltaTT env.tt b' db')
        (θ' α' : Nat → Ty UNat),
        RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
          fullEta (toHolTm env θ' α' ts' da' ty'
            (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca')
            (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ nA' →
        RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
          fullEta (toHolTm env θ' α' ts' db' ty'
            (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb')
            (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ nB' →
        ∃ r, ConvLazy env.tt a' b' r)
    {tyH : Tp} {sa sb : Spine}
    (hsa : spineBindClosed sa = true) (hsb : spineBindClosed sb = true)
    (hta : SpineTyped env ts tyH sa) (htb : SpineTyped env ts tyH sb)
    {dsa dsb : Spine} (hdsa : SpineDeltaTT env.tt sa dsa) (hdsb : SpineDeltaTT env.tt sb dsb)
    (hlda : SpineArgsLt env ts θ nodeA dsa)
    (hldb : SpineArgsLt env ts θ nodeB dsb) :
    ∃ r, ConvSp env.tt sa sb r := by
  induction sa generalizing tyH sb dsa dsb with
  | nil =>
    cases sb with
    | nil => exact ⟨.t, .mk .nn .eq⟩
    | cons arg rb => exact ⟨.f, .mk .nc .nc⟩
  | cons argA ra ih =>
    by_cases hsame : Spine.cons argA ra = sb
    · exact ⟨.t, .mk (spEq_iff.mpr (by simp [hsame])) .eq⟩
    · have hspeq : SpEq (.cons argA ra) sb .f := spEq_iff.mpr (by simp [hsame])
      cases sb with
      | nil => exact ⟨.f, .mk hspeq .cn⟩
      | cons argB rb =>
        cases argA with
        | tm x =>
          cases argB with
          | tp _ => exact ⟨.f, .mk hspeq .tmtp⟩
          | tm y =>
            simp only [spineBindClosed, Bool.and_eq_true] at hsa hsb
            cases hta with
            | @tm a b _ _ hx hta' =>
              cases htb with
              | tm hy htb' =>
                cases hdsa with
                | tm hdx hdsa' =>
                  cases hdsb with
                  | tm hdy hdsb' =>
                    have hlt_x := hlda.1 a (tmDeltaTT_bindClosed henv.closedProtDefs hdx hsa.1)
                      (tmDeltaTT_preserves_plainInfer henv hdx hx)
                    have hlt_y := hldb.1 a (tmDeltaTT_bindClosed henv.closedProtDefs hdy hsb.1)
                      (tmDeltaTT_preserves_plainInfer henv hdy hy)
                    obtain ⟨ok, hxy⟩ := ih_pair _ _ (.single (.both hlt_x hlt_y))
                      ts x y a hsa.1 hsb.1 hx hy _ _ hdx hdy θ defaultArgs
                      (renSub_refl_id _) (renSub_refl_id _)
                    cases ok with
                    | f => exact ⟨.f, .mk hspeq (.tmtm hxy .f)⟩
                    | t =>
                      obtain ⟨r, hrest⟩ :=
                        ih hsa.2 hsb.2 hta' htb' hdsa' hdsb' hlda.2 hldb.2
                      exact ⟨r, .mk hspeq (.tmtm hxy (.t hrest))⟩
        | tp a =>
          cases argB with
          | tm _ => exact ⟨.f, .mk hspeq .tptm⟩
          | tp b =>
            simp only [spineBindClosed] at hsa hsb
            cases hta with
            | tp _ hta' =>
              cases htb with
              | tp _ htb' =>
                cases hdsa with
                | tp hdsa' =>
                  cases hdsb with
                  | tp hdsb' =>
                    by_cases hab : a = b
                    · subst hab
                      obtain ⟨r, hrest⟩ :=
                        ih (sb := rb) hsa hsb hta' htb' hdsa' hdsb' hlda hldb
                      exact ⟨r, .mk hspeq (.tptp (tpEq_iff.mpr (by simp)) (.t hrest))⟩
                    · exact ⟨.f, .mk hspeq (.tptp (tpEq_iff.mpr (by simp [hab])) .f)⟩

/-! ## Section 3: Totality of `conv.lazy` under `DefAcyclic` -/

private theorem convCls_total_plain_defAcyclic_aux {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    (pair : HolNode UNat MegConst × HolNode UNat MegConst)
    (hacc : Acc (Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst)))) pair) :
    ∀ (depth sz ht : Nat) (θ α : Nat → Ty UNat) (ts : TpList) (ty : Tp) (ca cb : WhClass)
      (hbca : tmBindClosed (whClassToTm ca) = true) (hbcb : tmBindClosed (whClassToTm cb) = true)
      (hia : TmPlainInfer env ts (whClassToTm ca) ty) (hib : TmPlainInfer env ts (whClassToTm cb) ty)
      (da db : Tm)
      (hda : TmDeltaTT env.tt (whClassToTm ca) da) (hdb : TmDeltaTT env.tt (whClassToTm cb) db),
      tpAllDepth ty ≤ depth →
      tmSize da + tmSize db ≤ sz →
      whClassHeadHeight env.tt hacyc ca + whClassHeadHeight env.tt hacyc cb ≤ ht →
      RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
        fullEta (toHolTm env θ α ts da ty
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hbca)
          (tmDeltaTT_preserves_plainInfer henv hda hia))⟩ pair.1 →
      RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
        fullEta (toHolTm env θ α ts db ty
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb)
          (tmDeltaTT_preserves_plainInfer henv hdb hib))⟩ pair.2 →
      ∃ r, ConvCls env.tt ca cb r := by
  induction hacc with
  | intro pair _ ih_pair =>
    have ih_lazy_lt : ∀ (nA' nB' : HolNode UNat MegConst),
        Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst))) (nA', nB') pair →
        ∀ (ts' : TpList) (a' b' : Tm) (ty' : Tp)
          (hbca' : tmBindClosed a' = true) (hbcb' : tmBindClosed b' = true)
          (hia' : TmPlainInfer env ts' a' ty') (hib' : TmPlainInfer env ts' b' ty')
          (da' db' : Tm) (hda' : TmDeltaTT env.tt a' da') (hdb' : TmDeltaTT env.tt b' db')
          (θ' α' : Nat → Ty UNat),
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' da' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca')
              (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ nA' →
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' db' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb')
              (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ nB' →
          ∃ r, ConvLazy env.tt a' b' r := by
      intro nA' nB' hlt ts' a' b' ty' hbca' hbcb' hia' hib' da' db' hda' hdb' θ' α' hsubA' hsubB'
      by_cases heq : a' = b'
      · exact ⟨.t, .mk (tmEq_iff.mpr (by simp [heq])) .eq⟩
      · obtain ⟨hwa, spa, hpa0, da1, hda1, houtA⟩ := whnfPeel_total (sp := .nil) henv hbca' hia' hda'
        obtain ⟨hwb, spb, hpb0, db1, hdb1, houtB⟩ := whnfPeel_total (sp := .nil) henv hbcb' hib' hdb'
        obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
        obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hbca' hda').1
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hbcb' hdb').1
        have hia1 : TmPlainInfer env ts' (spRebuildFn hwa spa) ty' :=
          whnfPeel_preserves_plainInfer henv hpa0 hbca' hia'
        have hib1 : TmPlainInfer env ts' (spRebuildFn hwb spb) ty' :=
          whnfPeel_preserves_plainInfer henv hpb0 hbcb' hib'
        have ⟨nA1, hleA, hsubA1⟩ : ∃ nA1,
            (nA1 = nA' ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nA1 nA') ∧
            RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
              fullEta (toHolTm env θ' α' ts' da1 ty'
                (tmDeltaTT_bindClosed henv.closedProtDefs hda1 hpa1)
                (tmDeltaTT_preserves_plainInfer henv hda1 hia1))⟩ nA1 := by
          rcases houtA with hredA | ⟨heqA, _⟩ | ⟨heqA, _, _⟩
          · obtain ⟨nA1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubA' (hredA θ' α')
            exact ⟨nA1, .inr htr, hsub1⟩
          · exact ⟨nA', .inl rfl, by rw [← heqA θ' α']; exact hsubA'⟩
          · subst heqA; exact ⟨nA', .inl rfl, hsubA'⟩
        have ⟨nB1, hleB, hsubB1⟩ : ∃ nB1,
            (nB1 = nB' ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nB1 nB') ∧
            RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
              fullEta (toHolTm env θ' α' ts' db1 ty'
                (tmDeltaTT_bindClosed henv.closedProtDefs hdb1 hpb1)
                (tmDeltaTT_preserves_plainInfer henv hdb1 hib1))⟩ nB1 := by
          rcases houtB with hredB | ⟨heqB, _⟩ | ⟨heqB, _, _⟩
          · obtain ⟨nB1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubB' (hredB θ' α')
            exact ⟨nB1, .inr htr, hsub1⟩
          · exact ⟨nB', .inl rfl, by rw [← heqB θ' α']; exact hsubB'⟩
          · subst heqB; exact ⟨nB', .inl rfl, hsubB'⟩
        have hlt1 : Relation.TransGen (SymPair (StepOrSub (Base := UNat) (Const := MegConst))) (nA1, nB1) pair := by
          rcases hleA with rfl | htrA
          · rcases hleB with rfl | htrB
            · exact hlt
            · exact (transGen_symPair_right htrB).trans hlt
          · rcases hleB with rfl | htrB
            · exact (transGen_symPair_left htrA).trans hlt
            · exact (transGen_symPair_both htrA htrB).trans hlt
        have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
        have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
        have hia1c : TmPlainInfer env ts' (whClassToTm ca') ty' := by rw [whClassOf_tm hca']; exact hia1
        have hib1c : TmPlainInfer env ts' (whClassToTm cb') ty' := by rw [whClassOf_tm hcb']; exact hib1
        have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
        have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
        obtain ⟨r, hcls⟩ := ih_pair (nA1, nB1) hlt1 (tpAllDepth ty') (tmSize da1 + tmSize db1)
          (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb') θ' α' ts' ty' ca' cb'
          hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_refl _) hsubA1 hsubB1
        exact ⟨r, .mk (tmEq_iff.mpr (by simp [heq])) (.ne (.mk hpa0) (.mk hpb0) hca' hcb' hcls)⟩
    intro depth
    induction depth using Nat.strongRecOn with
    | ind depth ih_depth =>
      have ih_lazy_dep : ∀ (ts' : TpList) (a' b' : Tm) (ty' : Tp)
          (hbca' : tmBindClosed a' = true) (hbcb' : tmBindClosed b' = true)
          (hia' : TmPlainInfer env ts' a' ty') (hib' : TmPlainInfer env ts' b' ty')
          (da' db' : Tm) (hda' : TmDeltaTT env.tt a' da') (hdb' : TmDeltaTT env.tt b' db')
          (θ' α' : Nat → Ty UNat),
          tpAllDepth ty' < depth →
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' da' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca')
              (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ pair.1 →
          RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
            fullEta (toHolTm env θ' α' ts' db' ty'
              (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb')
              (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ pair.2 →
          ∃ r, ConvLazy env.tt a' b' r := by
        intro ts' a' b' ty' hbca' hbcb' hia' hib' da' db' hda' hdb' θ' α' hdep_lt hsubA' hsubB'
        by_cases heq : a' = b'
        · exact ⟨.t, .mk (tmEq_iff.mpr (by simp [heq])) .eq⟩
        · obtain ⟨hwa, spa, hpa0, da1, hda1, houtA⟩ := whnfPeel_total (sp := .nil) henv hbca' hia' hda'
          obtain ⟨hwb, spb, hpb0, db1, hdb1, houtB⟩ := whnfPeel_total (sp := .nil) henv hbcb' hib' hdb'
          obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
          obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
          have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hbca' hda').1
          have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hbcb' hdb').1
          have hia1 : TmPlainInfer env ts' (spRebuildFn hwa spa) ty' :=
            whnfPeel_preserves_plainInfer henv hpa0 hbca' hia'
          have hib1 : TmPlainInfer env ts' (spRebuildFn hwb spb) ty' :=
            whnfPeel_preserves_plainInfer henv hpb0 hbcb' hib'
          have ⟨nA1, hleA, hsubA1⟩ : ∃ nA1,
              (nA1 = pair.1 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nA1 pair.1) ∧
              RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
                fullEta (toHolTm env θ' α' ts' da1 ty'
                  (tmDeltaTT_bindClosed henv.closedProtDefs hda1 hpa1)
                  (tmDeltaTT_preserves_plainInfer henv hda1 hia1))⟩ nA1 := by
            rcases houtA with hredA | ⟨heqA, _⟩ | ⟨heqA, _, _⟩
            · obtain ⟨nA1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubA' (hredA θ' α')
              exact ⟨nA1, .inr htr, hsub1⟩
            · exact ⟨pair.1, .inl rfl, by rw [← heqA θ' α']; exact hsubA'⟩
            · subst heqA; exact ⟨pair.1, .inl rfl, hsubA'⟩
          have ⟨nB1, hleB, hsubB1⟩ : ∃ nB1,
              (nB1 = pair.2 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nB1 pair.2) ∧
              RenSub ⟨toHolCtx θ' ts', toHolTp θ' α' ty',
                fullEta (toHolTm env θ' α' ts' db1 ty'
                  (tmDeltaTT_bindClosed henv.closedProtDefs hdb1 hpb1)
                  (tmDeltaTT_preserves_plainInfer henv hdb1 hib1))⟩ nB1 := by
            rcases houtB with hredB | ⟨heqB, _⟩ | ⟨heqB, _, _⟩
            · obtain ⟨nB1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubB' (hredB θ' α')
              exact ⟨nB1, .inr htr, hsub1⟩
            · exact ⟨pair.2, .inl rfl, by rw [← heqB θ' α']; exact hsubB'⟩
            · subst heqB; exact ⟨pair.2, .inl rfl, hsubB'⟩
          have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
          have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
          have hia1c : TmPlainInfer env ts' (whClassToTm ca') ty' := by rw [whClassOf_tm hca']; exact hia1
          have hib1c : TmPlainInfer env ts' (whClassToTm cb') ty' := by rw [whClassOf_tm hcb']; exact hib1
          have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
          have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
          have hcls_ex : ∃ r, ConvCls env.tt ca' cb' r := by
            rcases hleA with rfl | htrA
            · rcases hleB with rfl | htrB
              · exact ih_depth (tpAllDepth ty') hdep_lt (tmSize da1 + tmSize db1)
                  (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb') θ' α' ts' ty' ca' cb'
                  hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _)
                  (Nat.le_refl _) hsubA1 hsubB1
              · exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty')
                  (tmSize da1 + tmSize db1) (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                  θ' α' ts' ty' ca' cb' hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
            · rcases hleB with rfl | htrB
              · exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty')
                  (tmSize da1 + tmSize db1) (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                  θ' α' ts' ty' ca' cb' hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
              · exact ih_pair (nA1, nB1) (transGen_symPair_both htrA htrB) (tpAllDepth ty')
                  (tmSize da1 + tmSize db1) (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                  θ' α' ts' ty' ca' cb' hpa1c hpb1c hia1c hib1c da1 db1 hda1c hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
          obtain ⟨r, hcls⟩ := hcls_ex
          exact ⟨r, .mk (tmEq_iff.mpr (by simp [heq])) (.ne (.mk hpa0) (.mk hpb0) hca' hcb' hcls)⟩
      intro sz
      induction sz using Nat.strongRecOn with
      | ind sz ih_sz =>
        intro ht
        induction ht using Nat.strongRecOn with
        | ind ht ih_ht =>
          intro θ α ts ty ca cb hbca hbcb hia hib da db hda hdb hdep hsz hht hsubA hsubB
          have unfold_right : ∀ {hb : Tm} {sb : Spine} {rkb : UNat} {tb : Tp} {bb : Tm},
              cb = .neu hb sb → TmDefInfo env.tt hb (.defn rkb tb bb) →
              ∃ wb cb', WhnfPeel bb sb wb ∧ WhClassOf wb cb' ∧ ∃ r, ConvCls env.tt ca cb' r := by
            intro hb sb rkb tb bb hcb_eq hinfoB
            subst hcb_eq
            dsimp only [whClassToTm] at hbcb hib hdb hsubB
            have hpb_u := bindClosed_unfold_spRebuild henv hinfoB hbcb
            have hdb_u := tmDeltaTT_unfold_spRebuild hinfoB hdb
            have hib_u : TmPlainInfer env ts (spRebuildFn bb sb) ty := by
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoB
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n tb bb hget
              exact tmPlainInfer_spRebuild_replace (fun _ hn => by
                cases hn with
                | named hg0 hi0 =>
                  rw [hget] at hg0; subst hg0; cases hi0
                  exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf_b)) hib
            obtain ⟨hwb, spb, hpeelB, db1, hdb1, houtB⟩ := whnfPeel_total henv hpb_u hib_u hdb_u
            obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
            have hpb1 := (whnfPeel_sound henv.closedProtDefs hpeelB hpb_u hdb_u).1
            have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) ty :=
              whnfPeel_preserves_plainInfer henv hpeelB hpb_u hib_u
            have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
            have hib1c : TmPlainInfer env ts (whClassToTm cb') ty := by rw [whClassOf_tm hcb']; exact hib1
            have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
            have hcls_ex : ∃ r, ConvCls env.tt ca cb' r := by
              rcases houtB with hredB | ⟨heqB, hszB⟩ | ⟨heqB, _, hheadB⟩
              · obtain ⟨nB1, htrB, hsubB1⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                  (tmSize da + tmSize db1) (whClassHeadHeight env.tt hacyc ca + whClassHeadHeight env.tt hacyc cb')
                  θ α ts ty ca cb' hbca hpb1c hia hib1c da db1 hda hdb1c
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA hsubB1
              · have hsubB1 : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts db1 ty
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb1c hpb1c)
                      (tmDeltaTT_preserves_plainInfer henv hdb1c hib1c))⟩ pair.2 := by
                  rw [← heqB θ α]; exact hsubB
                exact ih_sz (tmSize da + tmSize db1) (by omega)
                  (whClassHeadHeight env.tt hacyc ca + whClassHeadHeight env.tt hacyc cb') θ α ts ty ca cb'
                  hbca hpb1c hia hib1c da db1 hda hdb1c hdep (Nat.le_refl _)
                  (Nat.le_refl _) hsubA hsubB1
              · subst db1
                have hht_lt : whClassHeadHeight env.tt hacyc cb' < whClassHeadHeight env.tt hacyc (.neu hb sb) := by
                  have h1 := whClassHeadHeight_le_headHeight env.tt hacyc hcb'
                  have h2 := headHeight_lt_of_defn_unfold hacyc hinfoB
                  rw [hheadB] at h1
                  change whClassHeadHeight env.tt hacyc cb' < headHeight env.tt hacyc hb
                  omega
                exact ih_ht (whClassHeadHeight env.tt hacyc ca + whClassHeadHeight env.tt hacyc cb') (by omega)
                  θ α ts ty ca cb' hbca hpb1c hia hib1c da db hda hdb1c hdep hsz
                  (Nat.le_refl _) hsubA hsubB
            exact ⟨.wh hwb spb, cb', hpeelB, hcb', hcls_ex⟩
          have unfold_left : ∀ {ha : Tm} {sa : Spine} {rka : UNat} {ta : Tp} {ba : Tm},
              ca = .neu ha sa → TmDefInfo env.tt ha (.defn rka ta ba) →
              ∃ wa ca', WhnfPeel ba sa wa ∧ WhClassOf wa ca' ∧ ∃ r, ConvCls env.tt ca' cb r := by
            intro ha sa rka ta ba hca_eq hinfoA
            subst hca_eq
            dsimp only [whClassToTm] at hbca hia hda hsubA
            have hpa_u := bindClosed_unfold_spRebuild henv hinfoA hbca
            have hda_u := tmDeltaTT_unfold_spRebuild hinfoA hda
            have hia_u : TmPlainInfer env ts (spRebuildFn ba sa) ty := by
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoA
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n ta ba hget
              exact tmPlainInfer_spRebuild_replace (fun _ hn => by
                cases hn with
                | named hg0 hi0 =>
                  rw [hget] at hg0; subst hg0; cases hi0
                  exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts) (tmPlainInfer_of_inferEnv hinf_b)) hia
            obtain ⟨hwa, spa, hpeelA, da1, hda1, houtA⟩ := whnfPeel_total henv hpa_u hia_u hda_u
            obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
            have hpa1 := (whnfPeel_sound henv.closedProtDefs hpeelA hpa_u hda_u).1
            have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) ty :=
              whnfPeel_preserves_plainInfer henv hpeelA hpa_u hia_u
            have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
            have hia1c : TmPlainInfer env ts (whClassToTm ca') ty := by rw [whClassOf_tm hca']; exact hia1
            have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
            have hcls_ex : ∃ r, ConvCls env.tt ca' cb r := by
              rcases houtA with hredA | ⟨heqA, hszA⟩ | ⟨heqA, _, hheadA⟩
              · obtain ⟨nA1, htrA, hsubA1⟩ := renSub_lift_reducesPlus hsubA (hredA θ α)
                exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty)
                  (tmSize da1 + tmSize db) (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb)
                  θ α ts ty ca' cb hpa1c hbcb hia1c hib da1 db hda1c hdb
                  (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB
              · have hsubA1 : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts da1 ty
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda1c hpa1c)
                      (tmDeltaTT_preserves_plainInfer henv hda1c hia1c))⟩ pair.1 := by
                  rw [← heqA θ α]; exact hsubA
                exact ih_sz (tmSize da1 + tmSize db) (by omega)
                  (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb) θ α ts ty ca' cb
                  hpa1c hbcb hia1c hib da1 db hda1c hdb hdep (Nat.le_refl _)
                  (Nat.le_refl _) hsubA1 hsubB
              · subst da1
                have hht_lt : whClassHeadHeight env.tt hacyc ca' < whClassHeadHeight env.tt hacyc (.neu ha sa) := by
                  have h1 := whClassHeadHeight_le_headHeight env.tt hacyc hca'
                  have h2 := headHeight_lt_of_defn_unfold hacyc hinfoA
                  rw [hheadA] at h1
                  change whClassHeadHeight env.tt hacyc ca' < headHeight env.tt hacyc ha
                  omega
                exact ih_ht (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb) (by omega)
                  θ α ts ty ca' cb hpa1c hbcb hia1c hib da db hda1c hdb hdep hsz
                  (Nat.le_refl _) hsubA hsubB
            exact ⟨.wh hwa spa, ca', hpeelA, hca', hcls_ex⟩
          cases ca with
          | lam ta ba =>
            cases cb with
            | lam tb bb =>
              by_cases htab : ta = tb
              · subst htab
                cases hia with
                | @lam _ _ _ ret ha_pl hba =>
                  cases hib with
                  | lam _ hbb =>
                    cases hda with
                    | lam hda' =>
                      cases hdb with
                      | lam hdb' =>
                        rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hda' hba)] at hsubA
                        rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hdb' hbb)] at hsubB
                        have hltA := stepOrSub_fullEta_lam_of_renSub hsubA
                        have hltB := stepOrSub_fullEta_lam_of_renSub hsubB
                        obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                          (.cons ta ts) ba bb ret hbca hbcb hba hbb _ _ hda' hdb' θ α
                          (renSub_refl_id _) (renSub_refl_id _)
                        exact ⟨r, .lamLam (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .lamLam (tpEq_iff.mpr (by simp [htab])) .f⟩
            | tlam _ => exact ⟨.f, .lamTlam⟩
            | imp _ _ => exact ⟨.f, .lamImp⟩
            | all _ _ => exact ⟨.f, .lamAll⟩
            | tall _ => exact ⟨.f, .lamTall⟩
            | neu hb sb =>
              cases hia with
              | @lam _ _ _ ret ha_pl hba =>
                dsimp only [whClassToTm] at hbcb hib hdb hsubB
                cases hda with
                | @lam _ _ da' hda' =>
                  rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hda' hba)] at hsubA
                  have hltA := stepOrSub_fullEta_lam_of_renSub hsubA
                  let mb := spRebuildFn hb sb
                  let mb1 := tmShift 0 1 mb
                  have hpb' : tmBindClosed (.app mb1 (.db .z)) = true := by
                    simp [mb1, mb, tmBindClosed, tmBindClosed_shift hbcb]
                  have hib' : TmPlainInfer env (.cons ta ts) (.app mb1 (.db .z)) ret :=
                    .app (tmPlainInfer_shift1_zero hib) (.db rfl)
                  have hdb' : TmDeltaTT env.tt (.app mb1 (.db .z)) (.app (tmShift 0 1 db) (.db .z)) :=
                    .app (tmDeltaTT_shift henv.closedProtDefs hdb) .db
                  have hdb_hol : toHolTm env θ α (.cons ta ts) (.app (tmShift 0 1 db) (.db .z)) ret
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb')
                      (tmDeltaTT_preserves_plainInfer henv hdb' hib') =
                    .app (weaken (toHolTm env θ α ts db (.arr ta ret)
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb)
                      (tmDeltaTT_preserves_plainInfer henv hdb hib))) (.var .vz) := by
                    have hdi_b := tmDeltaTT_preserves_plainInfer henv hdb hib
                    have hdbc_b := tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb
                    have hdi_sh : TmPlainInfer env (.cons ta ts) (tmShift 0 1 db) (.arr ta ret) :=
                      tmPlainInfer_shift1_zero hdi_b
                    have hdbc_sh : tmBindClosed (tmShift 0 1 db) = true := tmBindClosed_shift hdbc_b
                    rw [toHolTm_app θ α (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb') hdbc_sh rfl
                          (tmDeltaTT_preserves_plainInfer henv hdb' hib') hdi_sh (.db rfl),
                        toHolTm_tmShift01 θ α ta ts db (.arr ta ret) hdbc_b hdi_b hdbc_sh hdi_sh]
                    have hdb0 : toHolTm env θ defaultArgs (.cons ta ts) (.db .z) ta rfl (.db rfl) = .var .vz := by
                      simp [toHolTm, ha_pl, toHolVar]
                    rw [hdb0]; rfl
                  have hltB : StepOrSub (Base := UNat) (Const := MegConst)
                      ⟨toHolCtx θ (.cons ta ts), toHolTp θ α ret,
                        fullEta (toHolTm env θ α (.cons ta ts) (.app (tmShift 0 1 db) (.db .z)) ret
                          (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb')
                          (tmDeltaTT_preserves_plainInfer henv hdb' hib'))⟩ pair.2 := by
                    rw [hdb_hol]
                    exact stepOrSub_fullEta_arr_of_renSub hsubB
                  obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                    (.cons ta ts) ba (.app mb1 (.db .z)) ret hbca hpb' hba hib' _ _ hda' hdb' θ α
                    (renSub_refl_id _) (renSub_refl_id _)
                  exact ⟨r, .lamNeu (spRebuild_iff.mpr rfl) (tmShift_iff.mpr rfl) hl⟩
          | tlam ba =>
            cases cb with
            | lam _ _ => exact ⟨.f, .tlamLam⟩
            | tlam bb =>
              cases hia with
              | @typeLam _ _ c hba =>
                cases hib with
                | typeLam hbb =>
                  simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca hbcb
                  cases hda with
                  | typeLam hda' =>
                    cases hdb with
                    | typeLam hdb' =>
                      have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
                        simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
                      have hsubA' := renSub_of_heq hctx rfl
                        (toHolTm_typeLam_body_heq θ α _ _
                          (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca.2)
                          (tmDeltaTT_preserves_plainInfer henv hda' hba)) hsubA
                      have hsubB' := renSub_of_heq hctx rfl
                        (toHolTm_typeLam_body_heq θ α _ _
                          (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb.2)
                          (tmDeltaTT_preserves_plainInfer henv hdb' hbb)) hsubB
                      have hdep_lt : tpAllDepth c < depth := by simp only [tpAllDepth] at hdep; omega
                      obtain ⟨r, hl⟩ := ih_lazy_dep (tpsShift1Fn ts) ba bb c hbca.2 hbcb.2 hba hbb _ _
                        hda' hdb' (tCons (α 0) θ) (tTail α) hdep_lt hsubA' hsubB'
                      exact ⟨r, .tlamTlam hl⟩
            | imp _ _ => exact ⟨.f, .tlamImp⟩
            | all _ _ => exact ⟨.f, .tlamAll⟩
            | tall _ => exact ⟨.f, .tlamTall⟩
            | neu hb sb =>
              cases hia with
              | @typeLam _ _ c hba =>
                dsimp only [whClassToTm] at hbcb hib hdb hsubB
                simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca
                cases hda with
                | typeLam hda' =>
                  let mb := spRebuildFn hb sb
                  let mb1 := tmTShift 0 1 mb
                  have hpb' : tmBindClosed (.typeApp mb1 (.var .z)) = true := by
                    simpa [mb1, mb, tmBindClosed] using hbcb
                  have hib' : TmPlainInfer env (tpsShift1Fn ts) (.typeApp mb1 (.var .z)) c := by
                    have hsh := tmPlainInfer_tshift henv (c := 0) (k := 1) hib
                    have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
                    exact hc_eq ▸ .typeApp rfl (by simpa [mb1, mb, tpsShift1Fn, tpShift] using hsh)
                  have hdb' : TmDeltaTT env.tt (.typeApp mb1 (.var .z)) (.typeApp (tmTShift 0 1 db) (.var .z)) :=
                    .typeApp (tmDeltaTT_tshift henv.closedProtDefs hdb)
                  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
                    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
                  have hsubA' := renSub_of_heq hctx rfl
                    (toHolTm_typeLam_body_heq θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda' hbca.2)
                      (tmDeltaTT_preserves_plainInfer henv hda' hba)) hsubA
                  have hsubB' := renSub_of_heq hctx rfl
                    (toHolTm_typeApp_tshift_var0_heq henv θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hpb')
                      (tmDeltaTT_preserves_plainInfer henv hdb' hib')) hsubB
                  have hdep_lt : tpAllDepth c < depth := by simp only [tpAllDepth] at hdep; omega
                  obtain ⟨r, hl⟩ := ih_lazy_dep (tpsShift1Fn ts) ba (.typeApp mb1 (.var .z)) c
                    hbca.2 hpb' hba hib' _ _ hda' hdb' (tCons (α 0) θ) (tTail α) hdep_lt hsubA' hsubB'
                  exact ⟨r, .tlamNeu (spRebuild_iff.mpr rfl) (tmTShift_iff.mpr rfl) hl⟩
          | imp p1 q1 =>
            cases cb with
            | lam _ _ => exact ⟨.f, .impLam⟩
            | tlam _ => exact ⟨.f, .impTlam⟩
            | imp p2 q2 =>
              simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca hbcb
              cases hia with
              | imp hp1 hq1 =>
                cases hib with
                | imp hp2 hq2 =>
                  cases hda with
                  | imp hdp1 hdq1 =>
                    cases hdb with
                    | imp hdp2 hdq2 =>
                      rw [toHolTm_imp θ α _
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdp1 hbca.1)
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdq1 hbca.2) _
                            (tmDeltaTT_preserves_plainInfer henv hdp1 hp1)
                            (tmDeltaTT_preserves_plainInfer henv hdq1 hq1)] at hsubA
                      rw [toHolTm_imp θ α _
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdp2 hbcb.1)
                            (tmDeltaTT_bindClosed henv.closedProtDefs hdq2 hbcb.2) _
                            (tmDeltaTT_preserves_plainInfer henv hdp2 hp2)
                            (tmDeltaTT_preserves_plainInfer henv hdq2 hq2)] at hsubB
                      have hltP1 := stepOrSub_fullEta_impLeft_of_renSub hsubA
                      have hltP2 := stepOrSub_fullEta_impLeft_of_renSub hsubB
                      obtain ⟨ep, hlp⟩ := ih_lazy_lt _ _ (.single (.both hltP1 hltP2))
                        ts p1 p2 .prop hbca.1 hbcb.1 hp1 hp2 _ _ hdp1 hdp2 θ defaultArgs
                        (renSub_refl_id _) (renSub_refl_id _)
                      cases ep with
                      | f => exact ⟨.f, .impImp hlp .f⟩
                      | t =>
                        have hltQ1 := stepOrSub_fullEta_impRight_of_renSub hsubA
                        have hltQ2 := stepOrSub_fullEta_impRight_of_renSub hsubB
                        obtain ⟨rq, hlq⟩ := ih_lazy_lt _ _ (.single (.both hltQ1 hltQ2))
                          ts q1 q2 .prop hbca.2 hbcb.2 hq1 hq2 _ _ hdq1 hdq2 θ defaultArgs
                          (renSub_refl_id _) (renSub_refl_id _)
                        exact ⟨rq, .impImp hlp (.t hlq)⟩
            | all _ _ => exact ⟨.f, .impAll⟩
            | tall _ => exact ⟨.f, .impTall⟩
            | neu hb sb =>
              obtain ⟨infoB, hinfoB⟩ := tmDefInfo_exists env.tt hb
              cases infoB with
              | absent => exact ⟨.f, .impNeu (.mk hinfoB .absent)⟩
              | param _ => exact ⟨.f, .impNeu (.mk hinfoB .param)⟩
              | defn rkb tb bb =>
                obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hinfoB
                exact ⟨r, .impNeu (.mk hinfoB (.defn hpeelB hcb' hcls))⟩
          | all ta ba =>
            cases cb with
            | lam _ _ => exact ⟨.f, .allLam⟩
            | tlam _ => exact ⟨.f, .allTlam⟩
            | imp _ _ => exact ⟨.f, .allImp⟩
            | all tb bb =>
              by_cases htab : ta = tb
              · subst htab
                cases hia with
                | all _ hba =>
                  cases hib with
                  | all _ hbb =>
                    cases hda with
                    | all hda' =>
                      cases hdb with
                      | all hdb' =>
                        rw [toHolTm_all θ α _ _ (tmDeltaTT_preserves_plainInfer henv hda' hba)] at hsubA
                        rw [toHolTm_all θ α _ _ (tmDeltaTT_preserves_plainInfer henv hdb' hbb)] at hsubB
                        have hltA := stepOrSub_fullEta_all_of_renSub hsubA
                        have hltB := stepOrSub_fullEta_all_of_renSub hsubB
                        obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                          (.cons ta ts) ba bb .prop hbca hbcb hba hbb _ _ hda' hdb' θ defaultArgs
                          (renSub_refl_id _) (renSub_refl_id _)
                        exact ⟨r, .allAll (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .allAll (tpEq_iff.mpr (by simp [htab])) .f⟩
            | tall _ => exact ⟨.f, .allTall⟩
            | neu hb sb =>
              obtain ⟨infoB, hinfoB⟩ := tmDefInfo_exists env.tt hb
              cases infoB with
              | absent => exact ⟨.f, .allNeu (.mk hinfoB .absent)⟩
              | param _ => exact ⟨.f, .allNeu (.mk hinfoB .param)⟩
              | defn rkb tb bb =>
                obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hinfoB
                exact ⟨r, .allNeu (.mk hinfoB (.defn hpeelB hcb' hcls))⟩
          | tall _ => cases hia
          | neu ha sa =>
            cases cb with
            | lam tb bb =>
              cases hib with
              | @lam _ _ _ ret hb_pl hbb =>
                dsimp only [whClassToTm] at hbca hia hda hsubA
                cases hdb with
                | @lam _ _ db' hdb' =>
                  rw [toHolTm_lam θ α _ _ (tmDeltaTT_preserves_plainInfer henv hdb' hbb)] at hsubB
                  have hltB := stepOrSub_fullEta_lam_of_renSub hsubB
                  let ma := spRebuildFn ha sa
                  let ma1 := tmShift 0 1 ma
                  have hpa' : tmBindClosed (.app ma1 (.db .z)) = true := by
                    simp [ma1, ma, tmBindClosed, tmBindClosed_shift hbca]
                  have hia' : TmPlainInfer env (.cons tb ts) (.app ma1 (.db .z)) ret :=
                    .app (tmPlainInfer_shift1_zero hia) (.db rfl)
                  have hda' : TmDeltaTT env.tt (.app ma1 (.db .z)) (.app (tmShift 0 1 da) (.db .z)) :=
                    .app (tmDeltaTT_shift henv.closedProtDefs hda) .db
                  have hda_hol : toHolTm env θ α (.cons tb ts) (.app (tmShift 0 1 da) (.db .z)) ret
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa')
                      (tmDeltaTT_preserves_plainInfer henv hda' hia') =
                    .app (weaken (toHolTm env θ α ts da (.arr tb ret)
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda hbca)
                      (tmDeltaTT_preserves_plainInfer henv hda hia))) (.var .vz) := by
                    have hdi_a := tmDeltaTT_preserves_plainInfer henv hda hia
                    have hdbc_a := tmDeltaTT_bindClosed henv.closedProtDefs hda hbca
                    have hdi_sh : TmPlainInfer env (.cons tb ts) (tmShift 0 1 da) (.arr tb ret) :=
                      tmPlainInfer_shift1_zero hdi_a
                    have hdbc_sh : tmBindClosed (tmShift 0 1 da) = true := tmBindClosed_shift hdbc_a
                    rw [toHolTm_app θ α (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa') hdbc_sh rfl
                          (tmDeltaTT_preserves_plainInfer henv hda' hia') hdi_sh (.db rfl),
                        toHolTm_tmShift01 θ α tb ts da (.arr tb ret) hdbc_a hdi_a hdbc_sh hdi_sh]
                    have hdb0 : toHolTm env θ defaultArgs (.cons tb ts) (.db .z) tb rfl (.db rfl) = .var .vz := by
                      simp [toHolTm, hb_pl, toHolVar]
                    rw [hdb0]; rfl
                  have hltA : StepOrSub (Base := UNat) (Const := MegConst)
                      ⟨toHolCtx θ (.cons tb ts), toHolTp θ α ret,
                        fullEta (toHolTm env θ α (.cons tb ts) (.app (tmShift 0 1 da) (.db .z)) ret
                          (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa')
                          (tmDeltaTT_preserves_plainInfer henv hda' hia'))⟩ pair.1 := by
                    rw [hda_hol]
                    exact stepOrSub_fullEta_arr_of_renSub hsubA
                  obtain ⟨r, hl⟩ := ih_lazy_lt _ _ (.single (.both hltA hltB))
                    (.cons tb ts) (.app ma1 (.db .z)) bb ret hpa' hbcb hia' hbb _ _ hda' hdb' θ α
                    (renSub_refl_id _) (renSub_refl_id _)
                  exact ⟨r, .neuLam (spRebuild_iff.mpr rfl) (tmShift_iff.mpr rfl) hl⟩
            | tlam bb =>
              cases hib with
              | @typeLam _ _ c hbb =>
                dsimp only [whClassToTm] at hbca hia hda hsubA
                simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbcb
                cases hdb with
                | typeLam hdb' =>
                  let ma := spRebuildFn ha sa
                  let ma1 := tmTShift 0 1 ma
                  have hpa' : tmBindClosed (.typeApp ma1 (.var .z)) = true := by
                    simpa [ma1, ma, tmBindClosed] using hbca
                  have hia' : TmPlainInfer env (tpsShift1Fn ts) (.typeApp ma1 (.var .z)) c := by
                    have hsh := tmPlainInfer_tshift henv (c := 0) (k := 1) hia
                    have hc_eq : tpInst 0 (.var .z) (tpShift 1 1 c) = c := tpInst_var0_tpShift1_gen 0 c
                    exact hc_eq ▸ .typeApp rfl (by simpa [ma1, ma, tpsShift1Fn, tpShift] using hsh)
                  have hda' : TmDeltaTT env.tt (.typeApp ma1 (.var .z)) (.typeApp (tmTShift 0 1 da) (.var .z)) :=
                    .typeApp (tmDeltaTT_tshift henv.closedProtDefs hda)
                  have hctx : toHolCtx (tCons (α 0) θ) (tpsShift1Fn ts) = toHolCtx θ ts := by
                    simpa [tpsShift1Fn, tDrop_zero_one_tCons] using toHolCtx_tshift 0 1 (tCons (α 0) θ) ts
                  have hsubA' := renSub_of_heq hctx rfl
                    (toHolTm_typeApp_tshift_var0_heq henv θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hda' hpa')
                      (tmDeltaTT_preserves_plainInfer henv hda' hia')) hsubA
                  have hsubB' := renSub_of_heq hctx rfl
                    (toHolTm_typeLam_body_heq θ α _ _
                      (tmDeltaTT_bindClosed henv.closedProtDefs hdb' hbcb.2)
                      (tmDeltaTT_preserves_plainInfer henv hdb' hbb)) hsubB
                  have hdep_lt : tpAllDepth c < depth := by simp only [tpAllDepth] at hdep; omega
                  obtain ⟨r, hl⟩ := ih_lazy_dep (tpsShift1Fn ts) (.typeApp ma1 (.var .z)) bb c
                    hpa' hbcb.2 hia' hbb _ _ hda' hdb' (tCons (α 0) θ) (tTail α) hdep_lt hsubA' hsubB'
                  exact ⟨r, .neuTlam (spRebuild_iff.mpr rfl) (tmTShift_iff.mpr rfl) hl⟩
            | imp p2 q2 =>
              obtain ⟨infoA, hinfoA⟩ := tmDefInfo_exists env.tt ha
              cases infoA with
              | absent => exact ⟨.f, .neuImp (.mk hinfoA .absent)⟩
              | param _ => exact ⟨.f, .neuImp (.mk hinfoA .param)⟩
              | defn rka ta ba =>
                obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hinfoA
                exact ⟨r, .neuImp (.mk hinfoA (.defn hpeelA hca' hcls))⟩
            | all tb bb =>
              obtain ⟨infoA, hinfoA⟩ := tmDefInfo_exists env.tt ha
              cases infoA with
              | absent => exact ⟨.f, .neuAll (.mk hinfoA .absent)⟩
              | param _ => exact ⟨.f, .neuAll (.mk hinfoA .param)⟩
              | defn rka ta ba =>
                obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hinfoA
                exact ⟨r, .neuAll (.mk hinfoA (.defn hpeelA hca' hcls))⟩
            | tall _ => cases hib
            | neu hb sb =>
              dsimp only [whClassToTm] at hbca hbcb hia hib hda hdb hsubA hsubB
              by_cases hhab : ha = hb
              · subst hhab
                obtain ⟨tyH1, hh1, hst1⟩ := spineTyped_of_spRebuild hia
                obtain ⟨tyH2, hh2, hst2⟩ := spineTyped_of_spRebuild hib
                have htyH := tmPlainInfer_unique hh1 hh2; subst htyH
                obtain ⟨dha, dsa, hdha, hdsa, hda_eq⟩ := tmDeltaTT_spRebuild_iff.mp hda
                obtain ⟨dhb, dsb, hdhb, hdsb, hdb_eq⟩ := tmDeltaTT_spRebuild_iff.mp hdb
                have hdi_a := tmDeltaTT_preserves_plainInfer henv hda hia
                have hdi_b := tmDeltaTT_preserves_plainInfer henv hdb hib
                have hdbc_a := tmDeltaTT_bindClosed henv.closedProtDefs hda hbca
                have hdbc_b := tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb
                have hd_hi_a : TmPlainInfer env ts (spRebuildFn dha dsa) ty := hda_eq ▸ hdi_a
                have hd_hi_b : TmPlainInfer env ts (spRebuildFn dhb dsb) ty := hdb_eq ▸ hdi_b
                have hd_bc_a : tmBindClosed (spRebuildFn dha dsa) = true := hda_eq ▸ hdbc_a
                have hd_bc_b : tmBindClosed (spRebuildFn dhb dsb) = true := hdb_eq ▸ hdbc_b
                obtain ⟨tyHd1, hhd1, hstd1⟩ := spineTyped_of_spRebuild hd_hi_a
                obtain ⟨tyHd2, hhd2, hstd2⟩ := spineTyped_of_spRebuild hd_hi_b
                have htyHd1 : tyHd1 = tyH1 :=
                  tmPlainInfer_unique hhd1 (tmDeltaTT_preserves_plainInfer henv hdha hh1)
                have htyHd2 : tyHd2 = tyH1 :=
                  tmPlainInfer_unique hhd2 (tmDeltaTT_preserves_plainInfer henv hdhb hh2)
                subst htyHd1; subst htyHd2
                have hsubA_sp : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts (spRebuildFn dha dsa) ty hd_bc_a hd_hi_a)⟩ pair.1 := by
                  subst hda_eq; exact hsubA
                have hsubB_sp : RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                    fullEta (toHolTm env θ α ts (spRebuildFn dhb dsb) ty hd_bc_b hd_hi_b)⟩ pair.2 := by
                  subst hdb_eq; exact hsubB
                have hlda := (spineArgsLt_of_spRebuild hd_bc_a hd_hi_a hhd1 hstd1 α hsubA_sp).2
                have hldb := (spineArgsLt_of_spRebuild hd_bc_b hd_hi_b hhd2 hstd2 α hsubB_sp).2
                have hsa_bc : spineBindClosed sa = true := by
                  rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbca; exact hbca.2
                have hsb_bc : spineBindClosed sb = true := by
                  rw [tmBindClosed_spRebuild, Bool.and_eq_true] at hbcb; exact hbcb.2
                obtain ⟨ok, hsp⟩ := convSp_total henv ih_lazy_lt hsa_bc hsb_bc hst1 hst2 hdsa hdsb
                  hlda hldb
                cases ok with
                | t => exact ⟨.t, .neuNeu (.mk (tmEq_iff.mpr (by simp)) (.t hsp .t))⟩
                | f =>
                  obtain ⟨info, hinfo⟩ := tmDefInfo_exists env.tt ha
                  cases info with
                  | absent =>
                    exact ⟨.f, .neuNeu (.mk (tmEq_iff.mpr (by simp)) (.t hsp (.f hinfo .absent)))⟩
                  | param _ =>
                    exact ⟨.f, .neuNeu (.mk (tmEq_iff.mpr (by simp)) (.t hsp (.f hinfo .param)))⟩
                  | defn rka ta body =>
                    have hpa_u := bindClosed_unfold_spRebuild henv hinfo hbca
                    have hpb_u := bindClosed_unfold_spRebuild henv hinfo hbcb
                    have hda_u := tmDeltaTT_unfold_spRebuild hinfo hda
                    have hdb_u := tmDeltaTT_unfold_spRebuild hinfo hdb
                    obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfo
                    have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n ta body hget
                    have hrep_body : ∀ {s : Spine}, TmPlainInfer env ts (spRebuildFn (.named n) s) ty →
                        TmPlainInfer env ts (spRebuildFn body s) ty := fun hi =>
                      tmPlainInfer_spRebuild_replace (fun _ hn => by
                        cases hn with
                        | named hg0 hi0 =>
                          rw [hget] at hg0; subst hg0; cases hi0
                          exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                            (tmPlainInfer_of_inferEnv hinf_b)) hi
                    have hia_u := hrep_body hia
                    have hib_u := hrep_body hib
                    obtain ⟨hwa, spa, hpeelA, da1, hda1, houtA⟩ := whnfPeel_total henv hpa_u hia_u hda_u
                    obtain ⟨hwb, spb, hpeelB, db1, hdb1, houtB⟩ := whnfPeel_total henv hpb_u hib_u hdb_u
                    obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
                    obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
                    have hpa1 := (whnfPeel_sound henv.closedProtDefs hpeelA hpa_u hda_u).1
                    have hpb1 := (whnfPeel_sound henv.closedProtDefs hpeelB hpb_u hdb_u).1
                    have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) ty :=
                      whnfPeel_preserves_plainInfer henv hpeelA hpa_u hia_u
                    have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) ty :=
                      whnfPeel_preserves_plainInfer henv hpeelB hpb_u hib_u
                    have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
                    have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
                    have hia1c : TmPlainInfer env ts (whClassToTm ca') ty := by rw [whClassOf_tm hca']; exact hia1
                    have hib1c : TmPlainInfer env ts (whClassToTm cb') ty := by rw [whClassOf_tm hcb']; exact hib1
                    have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
                    have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
                    have hcls_ex : ∃ r, ConvCls env.tt ca' cb' r := by
                      have ⟨nA1, hleA, hsubA1⟩ : ∃ nA1,
                          (nA1 = pair.1 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nA1 pair.1) ∧
                          RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                            fullEta (toHolTm env θ α ts da1 ty
                              (tmDeltaTT_bindClosed henv.closedProtDefs hda1c hpa1c)
                              (tmDeltaTT_preserves_plainInfer henv hda1c hia1c))⟩ nA1 := by
                        rcases houtA with hredA | ⟨heqA, _⟩ | ⟨heqA, _, _⟩
                        · obtain ⟨nA1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubA (hredA θ α)
                          exact ⟨nA1, .inr htr, hsub1⟩
                        · exact ⟨pair.1, .inl rfl, by rw [← heqA θ α]; exact hsubA⟩
                        · subst heqA; exact ⟨pair.1, .inl rfl, hsubA⟩
                      have ⟨nB1, hleB, hsubB1⟩ : ∃ nB1,
                          (nB1 = pair.2 ∨ Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst)) nB1 pair.2) ∧
                          RenSub ⟨toHolCtx θ ts, toHolTp θ α ty,
                            fullEta (toHolTm env θ α ts db1 ty
                              (tmDeltaTT_bindClosed henv.closedProtDefs hdb1c hpb1c)
                              (tmDeltaTT_preserves_plainInfer henv hdb1c hib1c))⟩ nB1 := by
                        rcases houtB with hredB | ⟨heqB, _⟩ | ⟨heqB, _, _⟩
                        · obtain ⟨nB1, htr, hsub1⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                          exact ⟨nB1, .inr htr, hsub1⟩
                        · exact ⟨pair.2, .inl rfl, by rw [← heqB θ α]; exact hsubB⟩
                        · subst heqB; exact ⟨pair.2, .inl rfl, hsubB⟩
                      rcases hleA with rfl | htrA
                      · rcases hleB with rfl | htrB
                        · rcases houtA with hredA | ⟨_, hszA⟩ | ⟨heqA, _, hheadA⟩
                          · obtain ⟨nA1, htrA, hsubA1'⟩ := renSub_lift_reducesPlus hsubA (hredA θ α)
                            exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty)
                              (tmSize da1 + tmSize db1)
                              (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                              θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                              da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                              hsubA1' hsubB1
                          · rcases houtB with hredB | ⟨_, hszB⟩ | ⟨heqB, _, _⟩
                            · obtain ⟨nB1, htrB, hsubB1'⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                              exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                                (tmSize da1 + tmSize db1)
                                (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                                hsubA1 hsubB1'
                            · exact ih_sz (tmSize da1 + tmSize db1) (by omega)
                                (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da1 db1 hda1c hdb1c hdep (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
                            · subst db1
                              exact ih_sz (tmSize da1 + tmSize db) (by omega)
                                (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da1 db hda1c hdb1c hdep (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
                          · subst da1
                            rcases houtB with hredB | ⟨_, hszB⟩ | ⟨heqB, _, hheadB⟩
                            · obtain ⟨nB1, htrB, hsubB1'⟩ := renSub_lift_reducesPlus hsubB (hredB θ α)
                              exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                                (tmSize da + tmSize db1)
                                (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                                hsubA1 hsubB1'
                            · exact ih_sz (tmSize da + tmSize db1) (by omega)
                                (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da db1 hda1c hdb1c hdep (Nat.le_refl _) (Nat.le_refl _) hsubA1 hsubB1
                            · subst db1
                              have hhtA : whClassHeadHeight env.tt hacyc ca' < headHeight env.tt hacyc (.named n) := by
                                have h1 := whClassHeadHeight_le_headHeight env.tt hacyc hca'
                                have h2 := headHeight_lt_of_defn_unfold hacyc hinfo
                                rw [hheadA] at h1; omega
                              have hhtB : whClassHeadHeight env.tt hacyc cb' < headHeight env.tt hacyc (.named n) := by
                                have h1 := whClassHeadHeight_le_headHeight env.tt hacyc hcb'
                                have h2 := headHeight_lt_of_defn_unfold hacyc hinfo
                                rw [hheadB] at h1; omega
                              exact ih_ht (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                                (by simp only [whClassHeadHeight] at hht; omega)
                                θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                                da db hda1c hdb1c hdep hsz (Nat.le_refl _) hsubA1 hsubB1
                        · exact ih_pair (pair.1, nB1) (transGen_symPair_right htrB) (tpAllDepth ty)
                            (tmSize da1 + tmSize db1)
                            (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                            θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                            da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                            hsubA1 hsubB1
                      · rcases hleB with rfl | htrB
                        · exact ih_pair (nA1, pair.2) (transGen_symPair_left htrA) (tpAllDepth ty)
                            (tmSize da1 + tmSize db1)
                            (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                            θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                            da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                            hsubA1 hsubB1
                        · exact ih_pair (nA1, nB1) (transGen_symPair_both htrA htrB) (tpAllDepth ty)
                            (tmSize da1 + tmSize db1)
                            (whClassHeadHeight env.tt hacyc ca' + whClassHeadHeight env.tt hacyc cb')
                            θ α ts ty ca' cb' hpa1c hpb1c hia1c hib1c
                            da1 db1 hda1c hdb1c (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
                            hsubA1 hsubB1
                    obtain ⟨r, hcls⟩ := hcls_ex
                    exact ⟨r, .neuNeu (.mk (tmEq_iff.mpr (by simp))
                      (.t hsp (.f hinfo (.defn hpeelA hpeelB hca' hcb' hcls))))⟩
              · have hneq_tm := (tmEq_iff (a := ha) (b := hb) (r := .f)).mpr (by simp [hhab])
                obtain ⟨ia, hia_info⟩ := tmDefInfo_exists env.tt ha
                obtain ⟨ib, hib_info⟩ := tmDefInfo_exists env.tt hb
                cases ia with
                | absent =>
                  cases ib with
                  | absent => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .aa))⟩
                  | param _ => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .ap))⟩
                  | defn rkb tb bb =>
                    obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hib_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.ad hpeelB hcb' hcls)))⟩
                | param _ =>
                  cases ib with
                  | absent => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .pa))⟩
                  | param _ => exact ⟨.f, .neuNeu (.mk hneq_tm (.f hia_info hib_info .pp))⟩
                  | defn rkb tb bb =>
                    obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hib_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.pd hpeelB hcb' hcls)))⟩
                | defn rka ta ba =>
                  cases ib with
                  | absent =>
                    obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.da hpeelA hca' hcls)))⟩
                  | param _ =>
                    obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                    exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dp hpeelA hca' hcls)))⟩
                  | defn rkb tb bb =>
                    have hcmp : NatCmp rka rkb (RuleModuleBindings.cmpOfOrdering (compare rka.toNat rkb.toNat)) :=
                      natCmp_iff.mpr rfl
                    cases hord : RuleModuleBindings.cmpOfOrdering (compare rka.toNat rkb.toNat) with
                    | lt =>
                      rw [hord] at hcmp
                      obtain ⟨_, _, hpeelB, hcb', r, hcls⟩ := unfold_right rfl hib_info
                      exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dd hcmp (.lt hpeelB hcb' hcls))))⟩
                    | eq =>
                      rw [hord] at hcmp
                      obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                      exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dd hcmp (.eq hpeelA hca' hcls))))⟩
                    | gt =>
                      rw [hord] at hcmp
                      obtain ⟨_, _, hpeelA, hca', r, hcls⟩ := unfold_left rfl hia_info
                      exact ⟨r, .neuNeu (.mk hneq_tm (.f hia_info hib_info (.dd hcmp (.gt hpeelA hca' hcls))))⟩

/-- **Plain Totality under `DefAcyclic`**: `conv.lazy` always terminates with a boolean result on
any pair of well-typed `tmBindClosed` terms of the same type in any `WellTypedEnv` + `DefAcyclic`
theory (including theories with late-realized parameters that break `RankedAcyclic`). -/
theorem convLazy_total_plain_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    ∃ r, ConvLazy env.tt a b r := by
  by_cases heq : a = b
  · exact ⟨.t, .mk (tmEq_iff.mpr (by simp [heq])) .eq⟩
  · obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc a
    obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc b
    obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
    obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
    obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
    obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
    have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
    have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
    have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) ty :=
      whnfPeel_preserves_plainInfer henv hpa0 hpa hia
    have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) ty :=
      whnfPeel_preserves_plainInfer henv hpb0 hpb hib
    rw [← whClassOf_tm hca] at hpa1 hia1 hda
    rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
    let tA := fullEta (toHolTm env defaultArgs defaultArgs ts da ty
      (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
      (tmDeltaTT_preserves_plainInfer henv hda hia1))
    let tB := fullEta (toHolTm env defaultArgs defaultArgs ts db ty
      (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
      (tmDeltaTT_preserves_plainInfer henv hdb hib1))
    have hacc := (acc_stepOrSub_pair ⟨toHolCtx defaultArgs ts, toHolTp defaultArgs defaultArgs ty, tA⟩
      ⟨toHolCtx defaultArgs ts, toHolTp defaultArgs defaultArgs ty, tB⟩).transGen
    obtain ⟨r, hcls⟩ := convCls_total_plain_defAcyclic_aux henv hacyc _ hacc (tpAllDepth ty)
      (tmSize da + tmSize db) (whClassHeadHeight env.tt hacyc ca + whClassHeadHeight env.tt hacyc cb)
      defaultArgs defaultArgs ts ty ca cb hpa1 hpb1 hia1 hib1 da db hda hdb
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _) (renSub_refl_id _)
    exact ⟨r, .mk (tmEq_iff.mpr (by simp [heq])) (.ne (.mk hpa0) (.mk hpb0) hca hcb hcls)⟩

private theorem convCls_total_gpL_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} (ca : WhClass)
    (hca_imp : ∀ p1 q1 p2 q2, ca = .imp p1 q1 →
      tmBindClosed p2 = true → tmBindClosed q2 = true →
      TmPlainInfer env ts p2 .prop → TmPlainInfer env ts q2 .prop →
      (∃ r, ConvLazy env.tt p1 p2 r) ∧ (∃ r, ConvLazy env.tt q1 q2 r))
    (hca_all : ∀ ta ba bb, ca = .all ta ba →
      tmBindClosed bb = true → TmPlainInfer env (.cons ta ts) bb .prop →
      ∃ r, ConvLazy env.tt ba bb r)
    (hca_head : (∃ p q, ca = .imp p q) ∨ (∃ ta ba, ca = .all ta ba) ∨ (∃ ba, ca = .tall ba))
    (nodeB : HolNode UNat MegConst)
    (haccB : Acc (Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst))) nodeB) :
    ∀ (szB htB : Nat) (cb : WhClass)
      (hbcb : tmBindClosed (whClassToTm cb) = true)
      (hib : TmPlainInfer env ts (whClassToTm cb) .prop)
      (db : Tm) (hdb : TmDeltaTT env.tt (whClassToTm cb) db),
      tmSize db ≤ szB →
      whClassHeadHeight env.tt hacyc cb ≤ htB →
      RenSub ⟨toHolCtx defaultArgs ts, .prop,
        fullEta (toHolTm env defaultArgs defaultArgs ts db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hbcb)
          (tmDeltaTT_preserves_plainInfer henv hdb hib))⟩ nodeB →
      ∃ r, ConvCls env.tt ca cb r := by
  induction haccB with
  | intro nodeB _ ih_node =>
    intro szB
    induction szB using Nat.strongRecOn with
    | ind szB ih_sz =>
      intro htB
      induction htB using Nat.strongRecOn with
      | ind htB ih_ht =>
        intro cb hbcb hib db hdb hszB hhtB hsubB
        cases cb with
        | lam _ _ => cases hib
        | tlam _ => cases hib
        | tall _ => cases hib
        | imp p2 q2 =>
          simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbcb
          cases hib with
          | imp hp2 hq2 =>
            rcases hca_head with ⟨p1, q1, rfl⟩ | ⟨ta, ba, rfl⟩ | ⟨ba, rfl⟩
            · obtain ⟨⟨ep, hlp⟩, ⟨rq, hlq⟩⟩ := hca_imp p1 q1 p2 q2 rfl hbcb.1 hbcb.2 hp2 hq2
              cases ep with
              | f => exact ⟨.f, .impImp hlp .f⟩
              | t => exact ⟨rq, .impImp hlp (.t hlq)⟩
            · exact ⟨.f, .allImp⟩
            · exact ⟨.f, .tallImp⟩
        | all tb bb =>
          cases hib with
          | all _ hbb =>
            rcases hca_head with ⟨p1, q1, rfl⟩ | ⟨ta, ba, rfl⟩ | ⟨ba, rfl⟩
            · exact ⟨.f, .impAll⟩
            · by_cases htab : ta = tb
              · subst htab
                obtain ⟨r, hl⟩ := hca_all ta ba bb rfl hbcb hbb
                exact ⟨r, .allAll (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .allAll (tpEq_iff.mpr (by simp [htab])) .f⟩
            · exact ⟨.f, .tallAll⟩
        | neu hb sb =>
          dsimp only [whClassToTm] at hbcb hib hdb hsubB
          obtain ⟨infoB, hinfoB⟩ := tmDefInfo_exists env.tt hb
          have hunf : ∃ r, ConvUnfoldR env.tt ca hb sb r := by
            cases infoB with
            | absent => exact ⟨.f, .mk hinfoB .absent⟩
            | param _ => exact ⟨.f, .mk hinfoB .param⟩
            | defn rkb tb bb =>
              have hpb_u := bindClosed_unfold_spRebuild henv hinfoB hbcb
              have hdb_u := tmDeltaTT_unfold_spRebuild hinfoB hdb
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoB
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n tb bb hget
              have hib_u : TmPlainInfer env ts (spRebuildFn bb sb) .prop :=
                tmPlainInfer_spRebuild_replace (fun _ hn => by
                  cases hn with
                  | named hg0 hi0 =>
                    rw [hget] at hg0; subst hg0; cases hi0
                    exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                      (tmPlainInfer_of_inferEnv hinf_b)) hib
              obtain ⟨hwb, spb, hpeelB, db1, hdb1, houtB⟩ := whnfPeel_total henv hpb_u hib_u hdb_u
              obtain ⟨cb', hcb'⟩ := whClassOf_exists (.wh hwb spb)
              have hpb1 := (whnfPeel_sound henv.closedProtDefs hpeelB hpb_u hdb_u).1
              have hib1 : TmPlainInfer env ts (spRebuildFn hwb spb) .prop :=
                whnfPeel_preserves_plainInfer henv hpeelB hpb_u hib_u
              have hpb1c : tmBindClosed (whClassToTm cb') = true := by rw [whClassOf_tm hcb']; exact hpb1
              have hib1c : TmPlainInfer env ts (whClassToTm cb') .prop := by rw [whClassOf_tm hcb']; exact hib1
              have hdb1c : TmDeltaTT env.tt (whClassToTm cb') db1 := by rw [whClassOf_tm hcb']; exact hdb1
              have hcls_ex : ∃ r, ConvCls env.tt ca cb' r := by
                rcases houtB with hredB | ⟨heqB, hsz1⟩ | ⟨heqB, _, hheadB⟩
                · obtain ⟨nB1, htrB, hsubB1⟩ := renSub_lift_reducesPlus hsubB (hredB defaultArgs defaultArgs)
                  exact ih_node nB1 htrB (tmSize db1) (whClassHeadHeight env.tt hacyc cb') cb' hpb1c hib1c
                    db1 hdb1c (Nat.le_refl _) (Nat.le_refl _) hsubB1
                · have hsubB1 : RenSub ⟨toHolCtx defaultArgs ts, .prop,
                      fullEta (toHolTm env defaultArgs defaultArgs ts db1 .prop
                        (tmDeltaTT_bindClosed henv.closedProtDefs hdb1c hpb1c)
                        (tmDeltaTT_preserves_plainInfer henv hdb1c hib1c))⟩ nodeB := by
                    rw [← heqB defaultArgs defaultArgs]; exact hsubB
                  exact ih_sz (tmSize db1) (by omega) (whClassHeadHeight env.tt hacyc cb') cb' hpb1c hib1c
                    db1 hdb1c (Nat.le_refl _) (Nat.le_refl _) hsubB1
                · subst db1
                  have hht_lt : whClassHeadHeight env.tt hacyc cb' < headHeight env.tt hacyc (.named n) := by
                    have h1 := whClassHeadHeight_le_headHeight env.tt hacyc hcb'
                    have h2 := headHeight_lt_of_defn_unfold hacyc hinfoB
                    rw [hheadB] at h1; omega
                  exact ih_ht (whClassHeadHeight env.tt hacyc cb') (by simp only [whClassHeadHeight] at hhtB; omega)
                    cb' hpb1c hib1c db hdb1c hszB (Nat.le_refl _) hsubB
              obtain ⟨r, hcls⟩ := hcls_ex
              exact ⟨r, .mk hinfoB (.defn hpeelB hcb' hcls)⟩
          obtain ⟨r, hu⟩ := hunf
          rcases hca_head with ⟨p1, q1, rfl⟩ | ⟨ta, ba, rfl⟩ | ⟨ba, rfl⟩
          · exact ⟨r, .impNeu hu⟩
          · exact ⟨r, .allNeu hu⟩
          · exact ⟨r, .tallNeu hu⟩

private theorem convCls_total_gpR_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} (cb : WhClass)
    (hcb_imp : ∀ p1 q1 p2 q2, cb = .imp p2 q2 →
      tmBindClosed p1 = true → tmBindClosed q1 = true →
      TmPlainInfer env ts p1 .prop → TmPlainInfer env ts q1 .prop →
      (∃ r, ConvLazy env.tt p1 p2 r) ∧ (∃ r, ConvLazy env.tt q1 q2 r))
    (hcb_all : ∀ tb ba bb, cb = .all tb bb →
      tmBindClosed ba = true → TmPlainInfer env (.cons tb ts) ba .prop →
      ∃ r, ConvLazy env.tt ba bb r)
    (hcb_head : (∃ p q, cb = .imp p q) ∨ (∃ tb bb, cb = .all tb bb) ∨ (∃ bb, cb = .tall bb))
    (nodeA : HolNode UNat MegConst)
    (haccA : Acc (Relation.TransGen (StepOrSub (Base := UNat) (Const := MegConst))) nodeA) :
    ∀ (szA htA : Nat) (ca : WhClass)
      (hbca : tmBindClosed (whClassToTm ca) = true)
      (hia : TmPlainInfer env ts (whClassToTm ca) .prop)
      (da : Tm) (hda : TmDeltaTT env.tt (whClassToTm ca) da),
      tmSize da ≤ szA →
      whClassHeadHeight env.tt hacyc ca ≤ htA →
      RenSub ⟨toHolCtx defaultArgs ts, .prop,
        fullEta (toHolTm env defaultArgs defaultArgs ts da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hbca)
          (tmDeltaTT_preserves_plainInfer henv hda hia))⟩ nodeA →
      ∃ r, ConvCls env.tt ca cb r := by
  induction haccA with
  | intro nodeA _ ih_node =>
    intro szA
    induction szA using Nat.strongRecOn with
    | ind szA ih_sz =>
      intro htA
      induction htA using Nat.strongRecOn with
      | ind htA ih_ht =>
        intro ca hbca hia da hda hszA hhtA hsubA
        cases ca with
        | lam _ _ => cases hia
        | tlam _ => cases hia
        | tall _ => cases hia
        | imp p1 q1 =>
          simp only [whClassToTm, tmBindClosed, Bool.and_eq_true] at hbca
          cases hia with
          | imp hp1 hq1 =>
            rcases hcb_head with ⟨p2, q2, rfl⟩ | ⟨tb, bb, rfl⟩ | ⟨bb, rfl⟩
            · obtain ⟨⟨ep, hlp⟩, ⟨rq, hlq⟩⟩ := hcb_imp p1 q1 p2 q2 rfl hbca.1 hbca.2 hp1 hq1
              cases ep with
              | f => exact ⟨.f, .impImp hlp .f⟩
              | t => exact ⟨rq, .impImp hlp (.t hlq)⟩
            · exact ⟨.f, .impAll⟩
            · exact ⟨.f, .impTall⟩
        | all ta ba =>
          cases hia with
          | all _ hba =>
            rcases hcb_head with ⟨p2, q2, rfl⟩ | ⟨tb, bb, rfl⟩ | ⟨bb, rfl⟩
            · exact ⟨.f, .allImp⟩
            · by_cases htab : ta = tb
              · subst htab
                obtain ⟨r, hl⟩ := hcb_all ta ba bb rfl hbca hba
                exact ⟨r, .allAll (tpEq_iff.mpr (by simp)) (.t hl)⟩
              · exact ⟨.f, .allAll (tpEq_iff.mpr (by simp [htab])) .f⟩
            · exact ⟨.f, .allTall⟩
        | neu ha sa =>
          dsimp only [whClassToTm] at hbca hia hda hsubA
          obtain ⟨infoA, hinfoA⟩ := tmDefInfo_exists env.tt ha
          have hunf : ∃ r, ConvUnfoldL env.tt ha sa cb r := by
            cases infoA with
            | absent => exact ⟨.f, .mk hinfoA .absent⟩
            | param _ => exact ⟨.f, .mk hinfoA .param⟩
            | defn rka ta ba =>
              have hpa_u := bindClosed_unfold_spRebuild henv hinfoA hbca
              have hda_u := tmDeltaTT_unfold_spRebuild hinfoA hda
              obtain ⟨n, rfl, hget⟩ := tmDefInfo_def_unfold hinfoA
              have ⟨_, _, _, _, _, hinf_b⟩ := henv.defs_ok n ta ba hget
              have hia_u : TmPlainInfer env ts (spRebuildFn ba sa) .prop :=
                tmPlainInfer_spRebuild_replace (fun _ hn => by
                  cases hn with
                  | named hg0 hi0 =>
                    rw [hget] at hg0; subst hg0; cases hi0
                    exact tmPlainInfer_append (ts1 := .nil) (ts2 := ts)
                      (tmPlainInfer_of_inferEnv hinf_b)) hia
              obtain ⟨hwa, spa, hpeelA, da1, hda1, houtA⟩ := whnfPeel_total henv hpa_u hia_u hda_u
              obtain ⟨ca', hca'⟩ := whClassOf_exists (.wh hwa spa)
              have hpa1 := (whnfPeel_sound henv.closedProtDefs hpeelA hpa_u hda_u).1
              have hia1 : TmPlainInfer env ts (spRebuildFn hwa spa) .prop :=
                whnfPeel_preserves_plainInfer henv hpeelA hpa_u hia_u
              have hpa1c : tmBindClosed (whClassToTm ca') = true := by rw [whClassOf_tm hca']; exact hpa1
              have hia1c : TmPlainInfer env ts (whClassToTm ca') .prop := by rw [whClassOf_tm hca']; exact hia1
              have hda1c : TmDeltaTT env.tt (whClassToTm ca') da1 := by rw [whClassOf_tm hca']; exact hda1
              have hcls_ex : ∃ r, ConvCls env.tt ca' cb r := by
                rcases houtA with hredA | ⟨heqA, hsz1⟩ | ⟨heqA, _, hheadA⟩
                · obtain ⟨nA1, htrA, hsubA1⟩ := renSub_lift_reducesPlus hsubA (hredA defaultArgs defaultArgs)
                  exact ih_node nA1 htrA (tmSize da1) (whClassHeadHeight env.tt hacyc ca') ca' hpa1c hia1c
                    da1 hda1c (Nat.le_refl _) (Nat.le_refl _) hsubA1
                · have hsubA1 : RenSub ⟨toHolCtx defaultArgs ts, .prop,
                      fullEta (toHolTm env defaultArgs defaultArgs ts da1 .prop
                        (tmDeltaTT_bindClosed henv.closedProtDefs hda1c hpa1c)
                        (tmDeltaTT_preserves_plainInfer henv hda1c hia1c))⟩ nodeA := by
                    rw [← heqA defaultArgs defaultArgs]; exact hsubA
                  exact ih_sz (tmSize da1) (by omega) (whClassHeadHeight env.tt hacyc ca') ca' hpa1c hia1c
                    da1 hda1c (Nat.le_refl _) (Nat.le_refl _) hsubA1
                · subst da1
                  have hht_lt : whClassHeadHeight env.tt hacyc ca' < headHeight env.tt hacyc (.named n) := by
                    have h1 := whClassHeadHeight_le_headHeight env.tt hacyc hca'
                    have h2 := headHeight_lt_of_defn_unfold hacyc hinfoA
                    rw [hheadA] at h1; omega
                  exact ih_ht (whClassHeadHeight env.tt hacyc ca') (by simp only [whClassHeadHeight] at hhtA; omega)
                    ca' hpa1c hia1c da hda1c hszA (Nat.le_refl _) hsubA
              obtain ⟨r, hcls⟩ := hcls_ex
              exact ⟨r, .mk hinfoA (.defn hpeelA hca' hcls)⟩
          obtain ⟨r, hu⟩ := hunf
          rcases hcb_head with ⟨p2, q2, rfl⟩ | ⟨tb, bb, rfl⟩ | ⟨bb, rfl⟩
          · exact ⟨r, .neuImp hu⟩
          · exact ⟨r, .neuAll hu⟩
          · exact ⟨r, .neuTall hu⟩

/-- **Generalized Proposition Totality under `DefAcyclic`**: `conv.lazy` always terminates with a
boolean result on any pair of `tmBindClosed` generalized propositions in any `WellTypedEnv` +
`DefAcyclic` theory. -/
theorem convLazy_total_genProp_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt) :
    ∀ {ts : TpList} {a b : Tm},
      tmBindClosed a = true → tmBindClosed b = true →
      TmGenProp env ts a → TmGenProp env ts b →
      ∃ r, ConvLazy env.tt a b r := by
  intro ts a b hpa hpb hga hgb
  induction hga generalizing b with
  | @ofInfer _ a hia =>
    induction hgb generalizing a hpa with
    | ofInfer hib => exact convLazy_total_plain_defAcyclic henv hacyc hpa hpb hia hib
    | @typeAll _ bb hbb _ =>
      by_cases heq : a = .typeAll bb
      · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
      · have hneq := (tmEq_iff (a := a) (b := .typeAll bb) (r := .f)).mpr (by simp [heq])
        obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc a
        obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
        obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
        have hia1 : TmPlainInfer env _ (spRebuildFn hwa spa) .prop :=
          whnfPeel_preserves_plainInfer henv hpa0 hpa hia
        rw [← whClassOf_tm hca] at hpa1 hia1 hda
        let tA := fullEta (toHolTm env defaultArgs defaultArgs _ da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
          (tmDeltaTT_preserves_plainInfer henv hda hia1))
        obtain ⟨r, hcls⟩ := convCls_total_gpR_defAcyclic henv hacyc (.tall bb)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (.inr (.inr ⟨bb, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tA⟩ (acc_stepOrSub tA).transGen
          (tmSize da) (whClassHeadHeight env.tt hacyc ca) ca hpa1 hia1 da hda
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk hpa0) (.mk .typeAll) hca .tall hcls)⟩
    | @imp _ p2 q2 hp2 hq2 ihp2 ihq2 =>
      by_cases heq : a = .imp p2 q2
      · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
      · have hneq := (tmEq_iff (a := a) (b := .imp p2 q2) (r := .f)).mpr (by simp [heq])
        simp only [tmBindClosed, Bool.and_eq_true] at hpb
        obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc a
        obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
        obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
        have hia1 : TmPlainInfer env _ (spRebuildFn hwa spa) .prop :=
          whnfPeel_preserves_plainInfer henv hpa0 hpa hia
        rw [← whClassOf_tm hca] at hpa1 hia1 hda
        let tA := fullEta (toHolTm env defaultArgs defaultArgs _ da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
          (tmDeltaTT_preserves_plainInfer henv hda hia1))
        obtain ⟨r, hcls⟩ := convCls_total_gpR_defAcyclic henv hacyc (.imp p2 q2)
          (fun p1 q1 _ _ h hbp1 hbq1 hip1 hiq1 => by
            cases h
            exact ⟨ihp2 hip1 hbp1 hpb.1, ihq2 hiq1 hbq1 hpb.2⟩)
          (fun _ _ _ h => by cases h) (.inl ⟨p2, q2, rfl⟩)
          ⟨toHolCtx defaultArgs _, .prop, tA⟩ (acc_stepOrSub tA).transGen
          (tmSize da) (whClassHeadHeight env.tt hacyc ca) ca hpa1 hia1 da hda
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk hpa0) (.mk .imp) hca .imp hcls)⟩
    | @all _ tb bb _ hbb ihbb =>
      by_cases heq : a = .all tb bb
      · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
      · have hneq := (tmEq_iff (a := a) (b := .all tb bb) (r := .f)).mpr (by simp [heq])
        simp only [tmBindClosed] at hpb
        obtain ⟨da0, hda0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc a
        obtain ⟨hwa, spa, hpa0, da, hda, _⟩ := whnfPeel_total (sp := .nil) henv hpa hia hda0
        obtain ⟨ca, hca⟩ := whClassOf_exists (.wh hwa spa)
        have hpa1 := (whnfPeel_sound henv.closedProtDefs hpa0 hpa hda0).1
        have hia1 : TmPlainInfer env _ (spRebuildFn hwa spa) .prop :=
          whnfPeel_preserves_plainInfer henv hpa0 hpa hia
        rw [← whClassOf_tm hca] at hpa1 hia1 hda
        let tA := fullEta (toHolTm env defaultArgs defaultArgs _ da .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa1)
          (tmDeltaTT_preserves_plainInfer henv hda hia1))
        obtain ⟨r, hcls⟩ := convCls_total_gpR_defAcyclic henv hacyc (.all tb bb)
          (fun _ _ _ _ h => by cases h)
          (fun _ ba _ h hba hiba => by
            cases h
            exact ihbb hiba hba hpb)
          (.inr (.inl ⟨tb, bb, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tA⟩ (acc_stepOrSub tA).transGen
          (tmSize da) (whClassHeadHeight env.tt hacyc ca) ca hpa1 hia1 da hda
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk hpa0) (.mk .all) hca .all hcls)⟩
  | @typeAll _ ba hba ihba =>
    by_cases heq : Tm.typeAll ba = b
    · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
    · have hneq := (tmEq_iff (a := .typeAll ba) (b := b) (r := .f)).mpr (by simp [heq])
      simp only [tmBindClosed, Bool.and_eq_true] at hpa
      cases hgb with
      | ofInfer hib =>
        obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc b
        obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
        obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
        have hib1 : TmPlainInfer env _ (spRebuildFn hwb spb) .prop :=
          whnfPeel_preserves_plainInfer henv hpb0 hpb hib
        rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
        let tB := fullEta (toHolTm env defaultArgs defaultArgs _ db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
          (tmDeltaTT_preserves_plainInfer henv hdb hib1))
        obtain ⟨r, hcls⟩ := convCls_total_gpL_defAcyclic henv hacyc (.tall ba)
          (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (.inr (.inr ⟨ba, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tB⟩ (acc_stepOrSub tB).transGen
          (tmSize db) (whClassHeadHeight env.tt hacyc cb) cb hpb1 hib1 db hdb
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk .typeAll) (.mk hpb0) .tall hcb hcls)⟩
      | @typeAll _ bb hbb =>
        simp only [tmBindClosed, Bool.and_eq_true] at hpb
        obtain ⟨r, hl⟩ := ihba hpa.2 hpb.2 hbb
        exact ⟨r, .mk hneq (.ne (.mk .typeAll) (.mk .typeAll) .tall .tall (.tallTall hl))⟩
      | imp _ _ => exact ⟨.f, .mk hneq (.ne (.mk .typeAll) (.mk .imp) .tall .imp .tallImp)⟩
      | all _ _ => exact ⟨.f, .mk hneq (.ne (.mk .typeAll) (.mk .all) .tall .all .tallAll)⟩
  | @imp _ p1 q1 hp1 hq1 ihp1 ihq1 =>
    by_cases heq : Tm.imp p1 q1 = b
    · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
    · have hneq := (tmEq_iff (a := .imp p1 q1) (b := b) (r := .f)).mpr (by simp [heq])
      simp only [tmBindClosed, Bool.and_eq_true] at hpa
      cases hgb with
      | ofInfer hib =>
        obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc b
        obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
        obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
        have hib1 : TmPlainInfer env _ (spRebuildFn hwb spb) .prop :=
          whnfPeel_preserves_plainInfer henv hpb0 hpb hib
        rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
        let tB := fullEta (toHolTm env defaultArgs defaultArgs _ db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
          (tmDeltaTT_preserves_plainInfer henv hdb hib1))
        obtain ⟨r, hcls⟩ := convCls_total_gpL_defAcyclic henv hacyc (.imp p1 q1)
          (fun _ _ p2 q2 h hbp2 hbq2 hip2 hiq2 => by
            cases h
            exact ⟨ihp1 hpa.1 hbp2 (.ofInfer hip2), ihq1 hpa.2 hbq2 (.ofInfer hiq2)⟩)
          (fun _ _ _ h => by cases h) (.inl ⟨p1, q1, rfl⟩)
          ⟨toHolCtx defaultArgs _, .prop, tB⟩ (acc_stepOrSub tB).transGen
          (tmSize db) (whClassHeadHeight env.tt hacyc cb) cb hpb1 hib1 db hdb
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk .imp) (.mk hpb0) .imp hcb hcls)⟩
      | typeAll _ => exact ⟨.f, .mk hneq (.ne (.mk .imp) (.mk .typeAll) .imp .tall .impTall)⟩
      | @imp _ p2 q2 hp2 hq2 =>
        simp only [tmBindClosed, Bool.and_eq_true] at hpb
        obtain ⟨ep, hlp⟩ := ihp1 hpa.1 hpb.1 hp2
        cases ep with
        | f => exact ⟨.f, .mk hneq (.ne (.mk .imp) (.mk .imp) .imp .imp (.impImp hlp .f))⟩
        | t =>
          obtain ⟨rq, hlq⟩ := ihq1 hpa.2 hpb.2 hq2
          exact ⟨rq, .mk hneq (.ne (.mk .imp) (.mk .imp) .imp .imp (.impImp hlp (.t hlq)))⟩
      | all _ _ => exact ⟨.f, .mk hneq (.ne (.mk .imp) (.mk .all) .imp .all .impAll)⟩
  | @all _ ta ba _ hba ihba =>
    by_cases heq : Tm.all ta ba = b
    · subst heq; exact ⟨.t, .mk (tmEq_iff.mpr (by simp)) .eq⟩
    · have hneq := (tmEq_iff (a := .all ta ba) (b := b) (r := .f)).mpr (by simp [heq])
      simp only [tmBindClosed] at hpa
      cases hgb with
      | ofInfer hib =>
        obtain ⟨db0, hdb0⟩ := tmDeltaTT_exists_of_defAcyclic hacyc b
        obtain ⟨hwb, spb, hpb0, db, hdb, _⟩ := whnfPeel_total (sp := .nil) henv hpb hib hdb0
        obtain ⟨cb, hcb⟩ := whClassOf_exists (.wh hwb spb)
        have hpb1 := (whnfPeel_sound henv.closedProtDefs hpb0 hpb hdb0).1
        have hib1 : TmPlainInfer env _ (spRebuildFn hwb spb) .prop :=
          whnfPeel_preserves_plainInfer henv hpb0 hpb hib
        rw [← whClassOf_tm hcb] at hpb1 hib1 hdb
        let tB := fullEta (toHolTm env defaultArgs defaultArgs _ db .prop
          (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb1)
          (tmDeltaTT_preserves_plainInfer henv hdb hib1))
        obtain ⟨r, hcls⟩ := convCls_total_gpL_defAcyclic henv hacyc (.all ta ba)
          (fun _ _ _ _ h => by cases h)
          (fun _ _ bb h hbb hibb => by
            cases h
            exact ihba hpa hbb (.ofInfer hibb))
          (.inr (.inl ⟨ta, ba, rfl⟩))
          ⟨toHolCtx defaultArgs _, .prop, tB⟩ (acc_stepOrSub tB).transGen
          (tmSize db) (whClassHeadHeight env.tt hacyc cb) cb hpb1 hib1 db hdb
          (Nat.le_refl _) (Nat.le_refl _) (renSub_refl_id _)
        exact ⟨r, .mk hneq (.ne (.mk .all) (.mk hpb0) .all hcb hcls)⟩
      | typeAll _ => exact ⟨.f, .mk hneq (.ne (.mk .all) (.mk .typeAll) .all .tall .allTall)⟩
      | imp _ _ => exact ⟨.f, .mk hneq (.ne (.mk .all) (.mk .imp) .all .imp .allImp)⟩
      | @all _ tb bb _ hbb =>
        simp only [tmBindClosed] at hpb
        by_cases htab : ta = tb
        · subst htab
          obtain ⟨r, hl⟩ := ihba hpa hpb hbb
          exact ⟨r, .mk hneq (.ne (.mk .all) (.mk .all) .all .all
            (.allAll (tpEq_iff.mpr (by simp)) (.t hl)))⟩
        · exact ⟨.f, .mk hneq (.ne (.mk .all) (.mk .all) .all .all
            (.allAll (tpEq_iff.mpr (by simp [htab])) .f))⟩

/-! ## Section 4: Completeness & Normal-Form Equivalences under `DefAcyclic` -/

theorem convLazy_complete_plain_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t := by
  obtain ⟨r, hr⟩ := convLazy_total_plain_defAcyclic henv hacyc hpa hpb hia hib
  cases r with
  | t => exact hr
  | f =>
    cases hna with
    | mk hda hnfa =>
      cases hnb with
      | mk hdb hnfb =>
        have h1 := (tmNf_props hnfa (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa)).2.2.2
        have h2 := (tmNf_props hnfb (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb)).2.2.2
        have hec : EConv (erase _) (erase _) :=
          .trans (eConv_of_star h1) (.symm (eConv_of_star h2))
        exact False.elim (convLazy_false_not_econv henv hr rfl hpa hpb (.plain hia hib) hda hdb hec)

theorem convLazy_iff_normEq_plain_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    ConvLazy env.tt a b .t ↔ ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x := by
  constructor
  · intro hconv
    have hnorm := normalizingGenEnv_of_defAcyclic henv hacyc
    obtain ⟨xa, hna⟩ := hnorm.norm_infer ts a ty hpa hia
    obtain ⟨xb, hnb⟩ := hnorm.norm_infer ts b ty hpb hib
    have hxy := convLazy_refines_convNormalForms_plain henv hctx hpa hpb hia hib hconv hna hnb
    subst hxy
    exact ⟨xa, hna, hnb⟩
  · rintro ⟨x, hna, hnb⟩
    exact convLazy_complete_plain_defAcyclic henv hacyc hpa hpb hia hib hna hnb

theorem convLazy_complete_genProp_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t := by
  obtain ⟨r, hr⟩ := convLazy_total_genProp_defAcyclic henv hacyc hpa hpb hga hgb
  cases r with
  | t => exact hr
  | f =>
    cases hna with
    | mk hda hnfa =>
      cases hnb with
      | mk hdb hnfb =>
        have h1 := (tmNf_props hnfa (tmDeltaTT_bindClosed henv.closedProtDefs hda hpa)).2.2.2
        have h2 := (tmNf_props hnfb (tmDeltaTT_bindClosed henv.closedProtDefs hdb hpb)).2.2.2
        have hec : EConv (erase _) (erase _) :=
          .trans (eConv_of_star h1) (.symm (eConv_of_star h2))
        exact False.elim (convLazy_false_not_econv henv hr rfl hpa hpb (.genProp hga hgb) hda hdb hec)

theorem convLazy_iff_normEq_genProp_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    ConvLazy env.tt a b .t ↔ ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x := by
  constructor
  · intro hconv
    have hnorm := normalizingGenEnv_of_defAcyclic henv hacyc
    obtain ⟨xa, hna⟩ := hnorm.norm_genProp ts a hpa hga
    obtain ⟨xb, hnb⟩ := hnorm.norm_genProp ts b hpb hgb
    have hxy := convLazy_refines_convNormalForms_genProp henv hctx hpa hpb hga hgb hconv hna hnb
    subst hxy
    exact ⟨xa, hna, hnb⟩
  · rintro ⟨x, hna, hnb⟩
    exact convLazy_complete_genProp_defAcyclic henv hacyc hpa hpb hga hgb hna hnb

theorem convLazy_complete_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmInferEnv env d ts a ty) (hib : TmInferEnv env d ts b ty)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t :=
  convLazy_complete_plain_defAcyclic henv hacyc (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmPlainInfer_of_inferEnv hia) (tmPlainInfer_of_inferEnv hib) hna hnb

theorem convLazy_complete_prop_defAcyclic {env : TermEnv}
    (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmIsPropEnv env d ts a) (hib : TmIsPropEnv env d ts b)
    {x : Tm} (hna : TmNormTT env.tt a x) (hnb : TmNormTT env.tt b x) :
    ConvLazy env.tt a b .t :=
  convLazy_complete_genProp_defAcyclic henv hacyc (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmGenProp_of_isPropEnv hia) (tmGenProp_of_isPropEnv hib) hna hnb

/-! ## Section 5: Exact Both-Ways `BetaEtaDeltaConv` Equivalences under `DefAcyclic` -/

/-- **Exact Equivalence with `ConvLazy` on Plain Typed Terms (`DefAcyclic`)**:
on well-typed `tmBindClosed` terms of the same type in any `WellTypedEnv` + `DefAcyclic` theory,
`ConvLazy env.tt a b .t` holds if and only if `BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)`. -/
theorem convLazy_iff_betaEtaDeltaConv_plain_defAcyclic
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    ConvLazy env.tt a b .t ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  constructor
  · exact convLazy_sound_betaEtaDeltaConv henv.closedProtDefs hacyc hpa hpb
  · intro hbed
    obtain ⟨r, hr⟩ := convLazy_total_plain_defAcyclic henv hacyc hpa hpb hia hib
    cases r with
    | t => exact hr
    | f =>
      exact False.elim
        (convLazy_false_not_betaEtaDeltaConv henv hacyc hpa hpb (.plain hia hib) hr hbed)

/-- **Exact Equivalence with `ConvLazy` on Generalized Propositions (`DefAcyclic`)**:
on `tmBindClosed` generalized propositions (including outer `typeAll`) in any `WellTypedEnv` +
`DefAcyclic` theory, `ConvLazy env.tt a b .t` holds if and only if
`BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)`. -/
theorem convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    ConvLazy env.tt a b .t ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  constructor
  · exact convLazy_sound_betaEtaDeltaConv henv.closedProtDefs hacyc hpa hpb
  · intro hbed
    obtain ⟨r, hr⟩ := convLazy_total_genProp_defAcyclic henv hacyc hpa hpb hga hgb
    cases r with
    | t => exact hr
    | f =>
      exact False.elim
        (convLazy_false_not_betaEtaDeltaConv henv hacyc hpa hpb (.genProp hga hgb) hr hbed)

/-- Convenience corollary for `TmInferEnv` + `tmProt` (matching `TmBetaEtaDeltaConv`) under `DefAcyclic`. -/
theorem convLazy_iff_tmBetaEtaDeltaConv_defAcyclic
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmInferEnv env d ts a ty) (hib : TmInferEnv env d ts b ty) :
    ConvLazy env.tt a b .t ↔ TmBetaEtaDeltaConv (tmDefsOfTermTrie env.tt) a b := by
  unfold TmBetaEtaDeltaConv
  rw [defsOfTm_tmDefsOfTermTrie]
  exact convLazy_iff_betaEtaDeltaConv_plain_defAcyclic henv hacyc
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmPlainInfer_of_inferEnv hia) (tmPlainInfer_of_inferEnv hib)

/-- Convenience corollary for `TmIsPropEnv` + `tmProt` (matching `TmBetaEtaDeltaConv`) under `DefAcyclic`. -/
theorem convLazy_iff_tmBetaEtaDeltaConv_prop_defAcyclic
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmIsPropEnv env d ts a) (hib : TmIsPropEnv env d ts b) :
    ConvLazy env.tt a b .t ↔ TmBetaEtaDeltaConv (tmDefsOfTermTrie env.tt) a b := by
  unfold TmBetaEtaDeltaConv
  rw [defsOfTm_tmDefsOfTermTrie]
  exact convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic henv hacyc
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmGenProp_of_isPropEnv hia) (tmGenProp_of_isPropEnv hib)

/-- **Exact Agreement with `TmNormTT` on Plain Typed Terms (`DefAcyclic`)**:
two same-type `tmBindClosed` terms in a plain context are `BetaEtaDeltaConv`-convertible iff they
have the exact same full βηδ normal form under `TmNormTT`. -/
theorem betaEtaDeltaConv_iff_normEq_plain_defAcyclic
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) ↔
      ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x :=
  (convLazy_iff_betaEtaDeltaConv_plain_defAcyclic henv hacyc hpa hpb hia hib).symm.trans
    (convLazy_iff_normEq_plain_defAcyclic henv hacyc hctx hpa hpb hia hib)

/-- **Exact Agreement with `TmNormTT` on Generalized Propositions (`DefAcyclic`)**:
two `tmBindClosed` generalized propositions in a plain context are `BetaEtaDeltaConv`-convertible
iff they have the exact same full βηδ normal form under `TmNormTT`. -/
theorem betaEtaDeltaConv_iff_normEq_genProp_defAcyclic
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) ↔
      ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x :=
  (convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic henv hacyc hpa hpb hga hgb).symm.trans
    (convLazy_iff_normEq_genProp_defAcyclic henv hacyc hctx hpa hpb hga hgb)

/-! ## Section 6: Positive & Negative Controls (Late-Realized Parameter) -/

section Controls

private def nmQ : Name := .nil
private def nmD : Name := .o .nil
private def nmP : Name := .i .nil

/-- Concrete theory with a **late-realized parameter**:
1. `nmQ : prop` (parameter, rank 0)
2. `nmD : prop → prop := λ(x:prop). nmP x` (defined at rank 1 while `nmP` was still a parameter)
3. `nmP : prop → prop := λ(x:prop). x` (parameter realized late at rank 2 > 1!)

This breaks `RankedAcyclic` (`nmD` at rank 1 mentions `nmP` at rank 2) while preserving `DefAcyclic`. -/
private def lateRealizedTT : TermTrie :=
  ttPutFn
    (ttPutFn
      (ttPutFn .nil nmQ (.param .prop) .z)
      nmD (.defn (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z)))) (.s .z))
    nmP (.defn (.arr .prop .prop) (.lam .prop (.db .z))) (.s (.s .z))

private def lateRealizedEnv : TermEnv := ⟨.nil, lateRealizedTT⟩

private theorem lateRealizedTT_get_Q : ttGetFn lateRealizedTT nmQ = .param .prop := by
  decide

private theorem lateRealizedTT_get_D :
    ttGetFn lateRealizedTT nmD =
      .defn (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z))) := by
  decide

private theorem lateRealizedTT_get_P :
    ttGetFn lateRealizedTT nmP = .defn (.arr .prop .prop) (.lam .prop (.db .z)) := by
  decide

private theorem lateRealizedTT_get_other {n : Name} (hQ : n ≠ nmQ) (hD : n ≠ nmD) (hP : n ≠ nmP) :
    ttGetFn lateRealizedTT n = .absent := by
  simp only [lateRealizedTT, ttGetFn_ttPutFn_ne _ hP.symm, ttGetFn_ttPutFn_ne _ hD.symm,
    ttGetFn_ttPutFn_ne _ hQ.symm, ttGetFn]

private theorem lateRealizedEnv_wellTyped : WellTypedEnv lateRealizedEnv where
  prims_closed := by intro i a h; cases i <;> simp [lateRealizedEnv, primsNthFn] at h
  params_closed := by
    intro n a h
    by_cases hQ : n = nmQ
    · subst hQ; rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_Q] at h
      cases h; exact ⟨rfl, rfl⟩
    · by_cases hD : n = nmD
      · subst hD; rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_D] at h
        cases h
      · by_cases hP : n = nmP
        · subst hP; rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_P] at h
          cases h
        · rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_other hQ hD hP] at h
          cases h
  defs_ok := by
    intro n a b h
    by_cases hP : n = nmP
    · subst hP
      rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_P] at h
      cases h
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact .lam .prop (.db .z)
    · by_cases hD : n = nmD
      · subst hD
        rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_D] at h
        cases h
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
        exact .lam .prop (.app (.named (ttGet_iff.mpr lateRealizedTT_get_P.symm) .defn) (.db .z))
      · by_cases hQ : n = nmQ
        · subst hQ
          rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_Q] at h
          cases h
        · rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_other hQ hD hP] at h
          cases h

/-- **Positive Control (Late-Realized Parameter Breaks `RankedAcyclic`, Satisfies `DefAcyclic`,
and Enjoys Both-Ways `ConvLazy ↔ BetaEtaDeltaConv`)**:
proves all four properties simultaneously on `lateRealizedEnv`. -/
theorem pos_late_realized_param_breaks_rankedAcyclic_still_iff :
    let lhs : Tm := .app (.named nmD) (.named nmQ)
    let rhs : Tm := .named nmQ
    ¬ RankedAcyclic lateRealizedEnv.tt ∧
    DefAcyclic lateRealizedEnv.tt ∧
    (ConvLazy lateRealizedEnv.tt lhs rhs .t ↔
      BetaEtaDeltaConv (defsOfTermTrie lateRealizedEnv.tt) (erase lhs) (erase rhs)) ∧
    ConvLazy lateRealizedEnv.tt lhs rhs .t := by
  intro lhs rhs
  have hnotRanked : ¬ RankedAcyclic lateRealizedEnv.tt := by
    intro hrk
    have hgetD : ttGetRankedFn lateRealizedEnv.tt nmD =
        .defn (.s .z) (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z))) := by decide
    have hgetP : ttGetRankedFn lateRealizedEnv.tt nmP =
        .defn (.s (.s .z)) (.arr .prop .prop) (.lam .prop (.db .z)) := by decide
    have hlt := (hrk nmD (.s .z) (.arr .prop .prop) (.lam .prop (.app (.named nmP) (.db .z))) hgetD).1
      (.s (.s .z)) (.arr .prop .prop) (.lam .prop (.db .z)) hgetP
    simp [UNat.toNat] at hlt
  have hdefAcyc : DefAcyclic lateRealizedEnv.tt := by
    have haccP : Acc (DefDepends lateRealizedTT) nmP :=
      Acc.intro nmP fun m ⟨a, b, hget, hment⟩ => by
        rw [lateRealizedTT_get_P] at hget; cases hget; simp [tmMentions] at hment
    have haccD : Acc (DefDepends lateRealizedTT) nmD :=
      Acc.intro nmD fun m ⟨a, b, hget, hment⟩ => by
        rw [lateRealizedTT_get_D] at hget; cases hget
        simp only [tmMentions, Bool.or_false, beq_iff_eq] at hment
        subst hment
        exact haccP
    intro n
    by_cases hP : n = nmP
    · subst hP; exact haccP
    · by_cases hD : n = nmD
      · subst hD; exact haccD
      · refine Acc.intro n fun m ⟨a, b, hget, _⟩ => ?_
        by_cases hQ : n = nmQ
        · subst hQ; rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_Q] at hget
          cases hget
        · rw [show lateRealizedEnv.tt = lateRealizedTT from rfl, lateRealizedTT_get_other hQ hD hP] at hget
          cases hget
  have hia : TmPlainInfer lateRealizedEnv .nil lhs .prop :=
    .app (.named (show ttGetFn lateRealizedEnv.tt nmD = _ from lateRealizedTT_get_D) .defn)
      (.named (show ttGetFn lateRealizedEnv.tt nmQ = _ from lateRealizedTT_get_Q) .param)
  have hib : TmPlainInfer lateRealizedEnv .nil rhs .prop :=
    .named (show ttGetFn lateRealizedEnv.tt nmQ = _ from lateRealizedTT_get_Q) .param
  have hiff := convLazy_iff_betaEtaDeltaConv_plain_defAcyclic
    lateRealizedEnv_wellTyped hdefAcyc (by decide) (by decide) hia hib
  have hbed : BetaEtaDeltaConv (defsOfTermTrie lateRealizedEnv.tt) (erase lhs) (erase rhs) := by
    have huD : BetaEtaDeltaConv (defsOfTermTrie lateRealizedEnv.tt)
        (.app (ETm.named nmD) (ETm.named nmQ))
        (.app (.lam (.app (ETm.named nmP) (.db 0))) (ETm.named nmQ)) :=
      .appL (.unfold (by
        simp [defsOfTermTrie, show lateRealizedEnv.tt = lateRealizedTT from rfl,
          lateRealizedTT_get_D, erase, UNat.toNat_z]))
    have hbD : BetaEtaDeltaConv (defsOfTermTrie lateRealizedEnv.tt)
        (.app (.lam (.app (ETm.named nmP) (.db 0))) (ETm.named nmQ))
        (.app (ETm.named nmP) (ETm.named nmQ)) := by
      simpa [einst, pinst, eshift, pshift] using
        (BetaEtaDeltaConv.beta (defs := defsOfTermTrie lateRealizedEnv.tt)
          (.app (ETm.named nmP) (.db 0)) (ETm.named nmQ))
    have huP : BetaEtaDeltaConv (defsOfTermTrie lateRealizedEnv.tt)
        (.app (ETm.named nmP) (ETm.named nmQ))
        (.app (.lam (.db 0)) (ETm.named nmQ)) :=
      .appL (.unfold (by
        simp [defsOfTermTrie, show lateRealizedEnv.tt = lateRealizedTT from rfl,
          lateRealizedTT_get_P, erase, UNat.toNat_z]))
    have hbP : BetaEtaDeltaConv (defsOfTermTrie lateRealizedEnv.tt)
        (.app (.lam (.db 0)) (ETm.named nmQ)) (ETm.named nmQ) := by
      simpa [einst, pinst, eshift, pshift] using
        (BetaEtaDeltaConv.beta (defs := defsOfTermTrie lateRealizedEnv.tt)
          (.db 0) (ETm.named nmQ))
    exact .trans huD (.trans hbD (.trans huP hbP))
  exact ⟨hnotRanked, hdefAcyc, hiff, hiff.mpr hbed⟩

/-- **Negative Control**: a self-referential definition violates `DefAcyclic`, confirming the
acyclicity hypothesis cannot be dropped. -/
theorem neg_self_ref_not_defAcyclic :
    let tt := ttPutFn .nil nmP (.defn .prop (.named nmP)) .z
    ¬ DefAcyclic tt := by
  intro tt hacyc
  have hget : ttGetFn tt nmP = .defn .prop (.named nmP) := by decide
  have hdep : DefDepends tt nmP nmP := ⟨.prop, .named nmP, hget, by simp [tmMentions]⟩
  have hlt := defHeight_lt_of_defDepends hacyc hdep
  omega

end Controls

/-! ## Section 7: Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms tmMentions_iff_mem_tmMentionedNames
#print axioms defHeight_defn_eq
#print axioms defHeight_pos_of_defn
#print axioms defHeight_lt_of_defDepends
#print axioms whClassHeadHeight_le_headHeight
#print axioms headHeight_lt_of_defn_unfold
#print axioms convLazy_total_plain_defAcyclic
#print axioms convLazy_total_genProp_defAcyclic
#print axioms convLazy_complete_plain_defAcyclic
#print axioms convLazy_iff_normEq_plain_defAcyclic
#print axioms convLazy_complete_genProp_defAcyclic
#print axioms convLazy_iff_normEq_genProp_defAcyclic
#print axioms convLazy_complete_defAcyclic
#print axioms convLazy_complete_prop_defAcyclic
#print axioms convLazy_iff_betaEtaDeltaConv_plain_defAcyclic
#print axioms convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic
#print axioms convLazy_iff_tmBetaEtaDeltaConv_defAcyclic
#print axioms convLazy_iff_tmBetaEtaDeltaConv_prop_defAcyclic
#print axioms betaEtaDeltaConv_iff_normEq_plain_defAcyclic
#print axioms betaEtaDeltaConv_iff_normEq_genProp_defAcyclic
#print axioms pos_late_realized_param_breaks_rankedAcyclic_still_iff
#print axioms neg_self_ref_not_defAcyclic

end Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic
