module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
public import TCalcSpec.LeanKernel.Level

/-!
# Shared Derivation Induction, `TCalcSpec.Naturals` Bridges, and `TTerm` Decoders for `LeanKernel`

`Spec`-independent foundational layer for `LeanKernel.tcalc`:

* Scoped derivation induction `lp_ind` (context-aware, exposing both `SDerivable` and the motive
  at every premise, including `with`, `reset`, and cofinite `fresh` blocks).
* Rule-list head-pruning lemmas (`rule_not_head_of_all`) and single-step `PremListInst`
  inversion helpers (`inv_nil`, `inv_atom`, `inv_neq`, `inv_absent`, `inv_fresh`, `inv_with`,
  `inv_reset`).
* Exact `StoreHeadsOnly` (`13` declared `store-map` heads) and `CtxOnlyFamHeads` (`4` declared
  `family` heads) invariants, plus `not_derivable_decline` (proving `decline` never derives).
* Exact adequacy bridges from `natHostRel` (and `SDerivable` of all `15` `Nat.*` host relations)
  to `TCalcSpec.Naturals.compute_some_iff` and `NatOp.result` / `NatOp.value` (including
  `lean4#14849` refusal limits).
* Total `TTerm` algebraic decoders (`toBool?`, `toNat?`, `toTList?`/`mkTList`,
  `toKName?`/`mkKName`, `toKLevel?`/`mkKLevel`, `toSafety?`, `toQuotKind?`, `toStringChars?`)
  with exact round-trip and injectivity theorems.
* Higher-order substitution freshness lemmas (`hoSubst_freshAtom_eq_self`,
  `hoSubst_two_freshAtoms_eq`) for `id1/lam` (`is-id2`) and `lic/c` (`lam-is-const`).

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel TCalcSpec.LeanKernel.Level
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules

abbrev TTerm := TCalcSpec.Term
abbrev TCtx := List (String × TTerm)

/-! ## 1. Context-Aware Scoped Derivation Induction -/

def PremHoldsCtx (M : TCtx → TTerm → Prop) : TCtx → ScopedPrem String TTerm → Prop
  | Γ, .req j => M Γ j
  | Γ, .withAssump f a p => PremHoldsCtx M ((f, a) :: Γ) p
  | Γ, .reset fs p => PremHoldsCtx M (resetFams fs Γ) p
  | Γ, .empty fs => ∀ e ∈ Γ, e.1 ∉ fs
  | Γ, .all p => ∃ L : List Nat, ∀ x, x ∉ L → PremHoldsCtx M Γ (p x)

mutual
theorem sderivable_ind_ctx {R : ScopedInst String TTerm → Prop}
    {M : TCtx → TTerm → Prop}
    (hAssump : ∀ Γ f j, (f, j) ∈ Γ → M Γ j)
    (hRule : ∀ Γ r, R r →
      (∀ p ∈ r.prems, SPremDerivable R Γ p) →
      (∀ p ∈ r.prems, PremHoldsCtx M Γ p) → M Γ r.concl) :
    ∀ {Γ : TCtx} {j : TTerm}, SDerivable R Γ j → M Γ j
  | Γ, _, .assumption hm => hAssump Γ _ _ hm
  | Γ, _, .rule hr hp =>
      hRule Γ _ hr hp (fun p hpm => sprem_ind_ctx hAssump hRule (hp p hpm))

theorem sprem_ind_ctx {R : ScopedInst String TTerm → Prop}
    {M : TCtx → TTerm → Prop}
    (hAssump : ∀ Γ f j, (f, j) ∈ Γ → M Γ j)
    (hRule : ∀ Γ r, R r →
      (∀ p ∈ r.prems, SPremDerivable R Γ p) →
      (∀ p ∈ r.prems, PremHoldsCtx M Γ p) → M Γ r.concl) :
    ∀ {Γ : TCtx} {p : ScopedPrem String TTerm}, SPremDerivable R Γ p → PremHoldsCtx M Γ p
  | _, _, .req hj => sderivable_ind_ctx hAssump hRule hj
  | _, _, .withAssump hq => by dsimp only [PremHoldsCtx]; exact sprem_ind_ctx hAssump hRule hq
  | _, _, .reset hq => by dsimp only [PremHoldsCtx]; exact sprem_ind_ctx hAssump hRule hq
  | _, _, .empty he => he
  | _, _, .all L hq => ⟨L, fun x hx => sprem_ind_ctx hAssump hRule (hq x hx)⟩
end

theorem freshBlock_holdsCtx {M : TCtx → TTerm → Prop} {Γ : TCtx} {count : Nat}
    {child : Nat → Fin count → ScopedPrem String TTerm}
    (h : ∀ p ∈ List.ofFn (fun i => .all fun k => child k i), PremHoldsCtx M Γ p) :
    ∃ avoid : List Nat, ∀ k, k ∉ avoid → ∀ i, PremHoldsCtx M Γ (child k i) := by
  have openings (i : Fin count) :
      ∃ denied : List Nat, ∀ k, k ∉ denied → PremHoldsCtx M Γ (child k i) :=
    h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  classical
  let excl := fun i => (openings i).choose
  refine ⟨(List.ofFn excl).flatten, fun k hk i => (openings i).choose_spec k ?_⟩
  intro hm; exact hk (List.mem_flatten.mpr ⟨excl i, List.mem_ofFn.mpr ⟨i, rfl⟩, hm⟩)

/-! ## 2. Store & Scoped Context Head Invariants -/

/-- The `13` declared `store-map` predicate heads in `LeanKernel.tcalc`. -/
def lpStoreHeads : List String :=
  ["cfg-policy", "cfg-policy-sealed", "cfg-allowed-axiom",
   "env-tag", "env-sig", "env-def", "env-quot",
   "env-ind", "env-ctor", "env-rec",
   "pending-ind", "ind-lock", "ind-committed"]

/-- Every fact stored in `store` is headed by one of the `13` declared `store-map` predicates. -/
def StoreHeadsOnly (store : TTerm → Prop) : Prop :=
  ∀ a, store a → ∃ h args, a = .app h args ∧ h ∈ lpStoreHeads

/-- The `4` declared scoped family predicate heads in `LeanKernel.tcalc`. -/
def lpFamHeads : List String :=
  ["lparam-in", "cur-safety", "local-decl", "tmp-sig"]

/-- Every scoped context entry `(fam, a) ∈ Γ` has `a` headed by `lpFamHead fam ∈ lpFamHeads`. -/
def CtxOnlyFamHeads (Γ : TCtx) : Prop :=
  ∀ e ∈ Γ, ∃ args, e.2 = .app (lpFamHead e.1) args ∧ lpFamHead e.1 ∈ lpFamHeads

theorem ctxOnlyFamHeads_nil : CtxOnlyFamHeads [] := fun _ h => nomatch h

theorem ctxOnlyFamHeads_cons {Γ : TCtx} {fam : String} {args : List TTerm}
    (hΓ : CtxOnlyFamHeads Γ) (hf : lpFamHead fam ∈ lpFamHeads) :
    CtxOnlyFamHeads ((fam, .app (lpFamHead fam) args) :: Γ) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | htl
  · exact ⟨args, rfl, hf⟩
  · exact hΓ e htl

theorem ctxOnlyFamHeads_reset {Γ : TCtx} (fs : List String) (hΓ : CtxOnlyFamHeads Γ) :
    CtxOnlyFamHeads (resetFams fs Γ) := by
  intro e he
  have hmem : e ∈ Γ := (List.mem_filter.mp he).1
  exact hΓ e hmem

theorem not_store_of_head {store : TTerm → Prop} (hS : StoreHeadsOnly store)
    {h : String} {args : List TTerm} (hnot : h ∉ lpStoreHeads) :
    ¬ store (.app h args) := by
  intro hs
  obtain ⟨h', _, heq, hmem⟩ := hS _ hs
  cases (Term.app.inj heq).1
  exact hnot hmem

theorem not_mem_ctx_of_head {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ)
    {f h : String} {args : List TTerm} (hnot : h ∉ lpFamHeads) :
    (f, .app h args) ∉ Γ := by
  intro hm
  obtain ⟨_, heq, hmem⟩ := hΓ _ hm
  have := (Term.app.inj heq).1
  rw [this] at hnot
  exact hnot hmem

theorem not_natHostRel_of_head {maxNat : Nat} {h : String} {args : List TTerm}
    (hnot : NatOp.ofName? h = none) :
    ¬ natHostRel maxNat (.app h args) := by
  intro hn
  unfold natHostRel at hn
  split at hn
  · next _ _ _ heq =>
      cases (Term.app.inj heq).1; simp [NatOp.ofName?, NatOp.all, NatOp.name] at hnot
  · next _ fn _ _ _ heq =>
      cases (Term.app.inj heq).1; rw [hnot] at hn; exact hn
  · exact hn

/-! ## 3. Rule-List Head Pruning & `PremListInst` Inversion -/

/-- Decidable check that no `infer` rule in `rs` concludes with a head in `heads` (or `@apply`). -/
def noInferHeadIn (heads : List String) (rs : List PaperRule) : Bool :=
  rs.all fun r =>
    r.kind != .infer ||
      match r.concls with
      | [.app h _] => !heads.contains h && h != "@apply"
      | _ => false

theorem noInferHeadIn_append (heads : List String) (xs ys : List PaperRule) :
    noInferHeadIn heads (xs ++ ys) = (noInferHeadIn heads xs && noInferHeadIn heads ys) :=
  List.all_append

theorem hoSWList_eq_map (τ : HOSolution) (d : Nat) :
    ∀ args : List TTerm, hoSWList τ d args = args.map (hoSW τ d)
  | [] => rfl
  | a :: as => by simp [hoSWList, hoSWList_eq_map τ d as]

theorem hoSW_app_head {τ : HOSolution} {d : Nat} {h : String} {args : List TTerm}
    (hne : h ≠ "@apply") :
    ∃ args', hoSW τ d (.app h args) = .app h args' ∧ args' = args.map (hoSW τ d) :=
  ⟨args.map (hoSW τ d), by simp [hoSW, hoSWAppFrom, hne, hoSWList_eq_map], rfl⟩

theorem inferInst_not_head_of_list {store : TTerm → Prop} {famHead : String → String}
    {heads : List String} {rs : List PaperRule} (hall : noInferHeadIn heads rs = true)
    {r : PaperRule} (hr : r ∈ rs) {inst : ScopedInst String TTerm}
    (hi : InferInst store famHead r inst) {h : String} {args : List TTerm}
    (hh : h ∈ heads) (hc : inst.concl = .app h args) : False := by
  have h1 := List.all_eq_true.mp hall r hr
  obtain ⟨c, τ, bound, hk, hcs, _, _, hceq⟩ := hi
  rw [hk] at h1
  simp only [bne_self_eq_false, Bool.false_or] at h1
  rw [hcs] at h1
  cases c with
  | app ch cargs =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h1
      obtain ⟨_, heq, _⟩ := hoSW_app_head (τ := τ) (d := 0) (args := cargs) h1.2
      rw [heq] at hceq
      rw [hc] at hceq
      have hheq := (Term.app.inj hceq).1
      subst hheq
      have hct : heads.contains h = true := List.contains_iff_mem.mpr hh
      rw [h1.1] at hct; cases hct
  | _ => cases h1

theorem inv_prem_nil {store famHead wild bound τ ps}
    (h : PremListInst store famHead wild bound τ [] ps) : ps = [] := by
  cases h; rfl

theorem inv_prem_atom {store famHead wild bound τ p args rest ps}
    (h : PremListInst store famHead wild bound τ (.atom p args :: rest) ps) :
    ∃ ps', ps = .req (.app p (args.map (hoSW τ 0))) :: ps' ∧
      PremListInst store famHead wild bound τ rest ps' := by
  cases h with
  | cons hp hps =>
      cases hp with
      | atom => exact ⟨_, rfl, hps⟩

theorem inv_prem_neq {store famHead wild bound τ a b rest ps}
    (h : PremListInst store famHead wild bound τ (.neq a b :: rest) ps) :
    hoDiffers 0 plainHOState []
      (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 b) = true ∧
      PremListInst store famHead wild bound τ rest ps := by
  cases h with
  | cons hp hps =>
      cases hp with
      | neq hne => exact ⟨hne, hps⟩

theorem inv_prem_absent {store famHead wild bound τ g rest ps}
    (h : PremListInst store famHead wild bound τ (.absent g :: rest) ps) :
    (∀ a, store a → hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 g) a = true) ∧
      PremListInst store famHead wild bound τ rest ps := by
  cases h with
  | cons hp hps =>
      cases hp with
      | absent habs => exact ⟨habs, hps⟩

theorem inv_prem_with {store famHead wild bound τ fam args body rest ps}
    (h : PremListInst store famHead wild bound τ (.withAssump fam args body :: rest) ps) :
    ∃ ib ips, ps = ib.map (.withAssump fam (.app (famHead fam) (args.map (hoSW τ 0)))) ++ ips ∧
      PremListInst store famHead wild bound τ body ib ∧
      PremListInst store famHead wild bound τ rest ips := by
  cases h with
  | cons hp hps =>
      cases hp with
      | withAssump hb => exact ⟨_, _, rfl, hb, hps⟩

theorem inv_prem_reset {store famHead wild bound τ fams body rest ps}
    (h : PremListInst store famHead wild bound τ (.reset fams body :: rest) ps) :
    ∃ ib ips, ps = ib.map (.reset fams) ++ ips ∧
      PremListInst store famHead wild bound τ body ib ∧
      PremListInst store famHead wild bound τ rest ips := by
  cases h with
  | cons hp hps =>
      cases hp with
      | reset hb => exact ⟨_, _, rfl, hb, hps⟩

theorem inv_prem_fresh {store famHead wild bound τ x body rest ps}
    (h : PremListInst store famHead wild bound τ (.fresh x body :: rest) ps) :
    ∃ (count : Nat) (children : Nat → Fin count → ScopedPrem String TTerm) (ips : List (ScopedPrem String TTerm)),
      ps = List.ofFn (fun i => .all fun k => children k i) ++ ips ∧
      (∀ k, bound ≤ k →
        PremListInst store famHead wild (k + 1) (updLoc τ x (freshAtom k)) body (List.ofFn (children k))) ∧
      PremListInst store famHead wild bound τ rest ips := by
  cases h with
  | cons hp hps =>
      cases hp with
      | fresh opened => exact ⟨_, _, _, rfl, opened, hps⟩

theorem inv_hoSW_loc {τ : HOSolution} {n bound i : Nat} (hwf : solWf n bound τ) (hi : i < n) :
    ∃ v, τ (.vLocal i) = some v ∧ hoSW τ 0 (.loc i) = v ∧
      locallyClosed 0 v = true ∧ noMeta v = true ∧ namesBelow bound v ∧
      TCalcSpec.HigherOrder.hoIsNormal v = true ∧ TCalcSpec.HigherOrder.hoHasText v = false := by
  obtain ⟨v, hv, hlc, hnm, hnb, hnorm, htxt⟩ := hwf i hi
  exact ⟨v, hv, by simp [hoSW, hoSWKey, hv, hoLift], hlc, hnm, hnb, hnorm, htxt⟩

/-! ## 4. `TCalcSpec.Naturals` Adequacy Bridges & `decline` Refusal -/

theorem noInferHeadIn_lpRules {heads : List String}
    (h2 : noInferHeadIn heads lpRulesPart2 = true)
    (h3 : noInferHeadIn heads lpRulesPart3 = true)
    (h4 : noInferHeadIn heads lpRulesPart4 = true)
    (h5 : noInferHeadIn heads lpRulesPart5 = true)
    (h6 : noInferHeadIn heads lpRulesPart6 = true)
    (h7 : noInferHeadIn heads lpRulesPart7 = true)
    (h8a : noInferHeadIn heads lpRulesPart8a = true)
    (h8c : noInferHeadIn heads lpRulesPart8c = true)
    (h9 : noInferHeadIn heads lpRulesPart9 = true) :
    noInferHeadIn heads lpRules = true := by
  simp only [lpRules, noInferHeadIn_append, h2, h3, h4, h5, h6, h7, h8a, h8c, h9, Bool.and_self]

private theorem no_infer_nat_ops :
    noInferHeadIn (NatOp.all.map NatOp.name) lpRules = true :=
  noInferHeadIn_lpRules (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem no_infer_decline :
    noInferHeadIn ["decline"] lpRules = true :=
  noInferHeadIn_lpRules (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`decline` is NEVER derivable** (host decline reasons `dec-reduce-bool`, `dec-reduce-nat`,
    `dec-aux-limit` always refuse derivation). -/
theorem not_derivable_decline {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {why : TTerm} :
    ¬ SDerivable (LeanTheory maxNat store) Γ (.app "decline" [why]) := by
  intro hd
  generalize hj : Term.app "decline" [why] = j at hd
  cases hd with
  | assumption hm =>
      subst hj; exact not_mem_ctx_of_head hΓ (by decide) hm
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          subst hj
          rcases hs with h | h
          · exact not_store_of_head hS (by decide) h
          · exact not_natHostRel_of_head (by decide) h
      | inferRule hmem hi =>
          exact inferInst_not_head_of_list no_infer_decline hmem hi List.mem_cons_self hj.symm

/-- Invert any derived `Nat.succ a r` directly via `TCalcSpec.Naturals.compute_some_iff`. -/
theorem nat_succ_sound {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ) {a r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "Nat.succ" [a, r])) :
    ∃ na : Nat, a = .code (na : Int) ∧ r = .code ((na + 1 : Nat) : Int) ∧
      refusedAfter maxNat .succ (na + 1) = false := by
  generalize hj : Term.app "Nat.succ" [a, r] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (not_mem_ctx_of_head hΓ (by decide) hm).elim
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          subst hj
          rcases hs with h | h
          · exact (not_store_of_head hS (by decide) h).elim
          · simp only [natHostRel, compute_some_iff] at h
            obtain ⟨na, nb, hnat, _, haf, rfl⟩ := h
            cases a with
            | code ca =>
                simp only [naturals, NatOp.arity, true_and] at hnat
                split at hnat
                · next hge =>
                    have hna := (Prod.mk.inj (Option.some.inj hnat)).1
                    subst hna
                    refine ⟨ca.toNat, ?_, rfl, haf⟩
                    exact congrArg Term.code (Int.toNat_of_nonneg hge).symm
                · cases hnat
            | _ => simp [naturals] at hnat
      | inferRule hmem hi =>
          exact (inferInst_not_head_of_list no_infer_nat_ops hmem hi (by decide) hj.symm).elim

/-- Invert any derived binary `Nat.*` host relation (`op ≠ .succ`) directly via
    `TCalcSpec.Naturals.compute_some_iff`. -/
theorem nat_bin_sound {maxNat : Nat} {store : TTerm → Prop}
    (hS : StoreHeadsOnly store) {Γ : TCtx} (hΓ : CtxOnlyFamHeads Γ)
    {op : NatOp} (hne : op ≠ .succ) {a b r : TTerm}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app op.name [a, b, r])) :
    ∃ na nb : Nat, a = .code (na : Int) ∧ b = .code (nb : Int) ∧
      refusedBefore maxNat op na nb = false ∧
      refusedAfter maxNat op (op.value na nb) = false ∧
      r = op.result na nb := by
  have hmemAll : op.name ∈ NatOp.all.map NatOp.name := by cases op <;> decide
  have hofNm : NatOp.ofName? op.name = some op := by cases op <;> decide
  have hnotStore : op.name ∉ lpStoreHeads := by cases op <;> decide
  have hnotFam : op.name ∉ lpFamHeads := by cases op <;> decide
  have har : op.arity = 2 := by cases op <;> first | exact (hne rfl).elim | rfl
  generalize hj : Term.app op.name [a, b, r] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (not_mem_ctx_of_head hΓ hnotFam hm).elim
  | rule hr _ =>
      cases hr with
      | storeFact hs =>
          subst hj
          rcases hs with h | h
          · exact (not_store_of_head hS hnotStore h).elim
          · simp only [natHostRel, hofNm] at h
            obtain ⟨_, hc⟩ := h
            rw [compute_some_iff] at hc
            obtain ⟨na, nb, hnat, hbef, haf, rfl⟩ := hc
            cases a with
            | code ca =>
                cases b with
                | code cb =>
                    simp only [naturals, har, true_and] at hnat
                    split at hnat
                    · next hge =>
                        obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hnat)
                        subst h1; subst h2
                        refine ⟨ca.toNat, cb.toNat, ?_, ?_, hbef, haf, rfl⟩
                        · exact congrArg Term.code (Int.toNat_of_nonneg hge.1).symm
                        · exact congrArg Term.code (Int.toNat_of_nonneg hge.2).symm
                    · cases hnat
                | _ => simp [naturals] at hnat
            | _ => simp [naturals] at hnat
      | inferRule hmem hi =>
          exact (inferInst_not_head_of_list no_infer_nat_ops hmem hi hmemAll hj.symm).elim

theorem nat_add_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b r}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "Nat.add" [a, b, r])) :
    ∃ na nb : Nat, a = .code (na : Int) ∧ b = .code (nb : Int) ∧ r = .code ((na + nb : Nat) : Int) := by
  obtain ⟨na, nb, ha, hb, _, _, hr⟩ := nat_bin_sound hS hΓ (op := .add) (by decide) hd
  exact ⟨na, nb, ha, hb, hr⟩

theorem nat_sub_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b r}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "Nat.sub" [a, b, r])) :
    ∃ na nb : Nat, a = .code (na : Int) ∧ b = .code (nb : Int) ∧ r = .code ((na - nb : Nat) : Int) := by
  obtain ⟨na, nb, ha, hb, _, _, hr⟩ := nat_bin_sound hS hΓ (op := .sub) (by decide) hd
  exact ⟨na, nb, ha, hb, hr⟩

theorem nat_ble_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b r}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "Nat.ble" [a, b, r])) :
    ∃ na nb : Nat, a = .code (na : Int) ∧ b = .code (nb : Int) ∧ r = boolTerm (decide (na ≤ nb)) := by
  obtain ⟨na, nb, ha, hb, _, _, hr⟩ := nat_bin_sound hS hΓ (op := .ble) (by decide) hd
  exact ⟨na, nb, ha, hb, hr⟩

theorem nat_beq_sound {maxNat store} (hS : StoreHeadsOnly store) {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b r}
    (hd : SDerivable (LeanTheory maxNat store) Γ (.app "Nat.beq" [a, b, r])) :
    ∃ na nb : Nat, a = .code (na : Int) ∧ b = .code (nb : Int) ∧ r = boolTerm (na == nb) := by
  obtain ⟨na, nb, ha, hb, _, _, hr⟩ := nat_bin_sound hS hΓ (op := .beq) (by decide) hd
  exact ⟨na, nb, ha, hb, hr⟩

theorem code_nat_inj {a b : Nat} (h : (Term.code (a : Int)) = .code (b : Int)) : a = b :=
  Int.ofNat.inj (Term.code.inj h)

/-! ## 5. Algebraic `TTerm` Decoders & Round-Trip Theorems -/

def toBool? : TTerm → Option Bool
  | .app "tt" [] => some true
  | .app "ff" [] => some false
  | _ => none

def mkBool (b : Bool) : TTerm := if b then .app "tt" [] else .app "ff" []

theorem toBool?_mkBool (b : Bool) : toBool? (mkBool b) = some b := by cases b <;> rfl
theorem mkBool_eq_boolTerm (b : Bool) : mkBool b = boolTerm b := by cases b <;> rfl

theorem mkBool_of_toBool? {t : TTerm} {b : Bool} (h : toBool? t = some b) : t = mkBool b := by
  unfold toBool? at h
  split at h <;> cases h <;> rfl

def toNat? : TTerm → Option Nat
  | .code n => if 0 ≤ n then some n.toNat else none
  | _ => none

theorem toNat?_code_nat (n : Nat) : toNat? (.code (n : Int)) = some n := by
  simp [toNat?]

theorem code_of_toNat? {t : TTerm} {n : Nat} (h : toNat? t = some n) : t = .code (n : Int) := by
  cases t with
  | code c =>
      simp only [toNat?] at h
      split at h
      · next hge => cases Option.some.inj h; exact congrArg Term.code (Int.toNat_of_nonneg hge).symm
      · cases h
  | _ => cases h

def toTList? : TTerm → Option (List TTerm)
  | .app "nil" [] => some []
  | .app "cons" [x, xs] => (toTList? xs).map (x :: ·)
  | _ => none

def mkTList : List TTerm → TTerm
  | [] => .app "nil" []
  | x :: xs => .app "cons" [x, mkTList xs]

theorem toTList?_mkTList : ∀ xs : List TTerm, toTList? (mkTList xs) = some xs
  | [] => rfl
  | x :: xs => by simp [mkTList, toTList?, toTList?_mkTList xs]

theorem mkTList_of_toTList? {t : TTerm} {xs : List TTerm} (h : toTList? t = some xs) :
    t = mkTList xs := by
  unfold toTList? at h
  split at h
  · cases Option.some.inj h; rfl
  · next x xs' =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ys, hys, rfl⟩ := h
      exact congrArg (fun tl => Term.app "cons" [x, tl]) (mkTList_of_toTList? hys)
  · cases h

theorem mkTList_inj {xs ys : List TTerm} (h : mkTList xs = mkTList ys) : xs = ys := by
  have := congrArg toTList? h
  rw [toTList?_mkTList, toTList?_mkTList] at this
  exact Option.some.inj this

def toKName? : TTerm → Option KName
  | .app "nm-anon" [] => some .anonymous
  | .app "nm-str" [pre, .str s] => (toKName? pre).map fun p => .str p s
  | .app "nm-num" [pre, .code k] =>
      if 0 ≤ k then (toKName? pre).map fun p => .num p k.toNat else none
  | _ => none

def mkKName : KName → TTerm
  | .anonymous => .app "nm-anon" []
  | .str p s => .app "nm-str" [mkKName p, .str s]
  | .num p k => .app "nm-num" [mkKName p, .code (k : Int)]

theorem toKName?_mkKName : ∀ n : KName, toKName? (mkKName n) = some n
  | .anonymous => rfl
  | .str p s => by simp [mkKName, toKName?, toKName?_mkKName p]
  | .num p k => by simp [mkKName, toKName?, toKName?_mkKName p]

theorem mkKName_of_toKName? {t : TTerm} {n : KName} (h : toKName? t = some n) :
    t = mkKName n := by
  unfold toKName? at h
  split at h
  · cases Option.some.inj h; rfl
  · next pre s =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      rw [mkKName_of_toKName? hp]; rfl
  · next pre k =>
      split at h
      · next hge =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          rw [mkKName_of_toKName? hp, mkKName, Int.toNat_of_nonneg hge]
      · cases h
  · cases h

theorem mkKName_inj {a b : KName} (h : mkKName a = mkKName b) : a = b := by
  have := congrArg toKName? h
  rw [toKName?_mkKName, toKName?_mkKName] at this
  exact Option.some.inj this

theorem toKName?_inj {t₁ t₂ : TTerm} {n : KName}
    (h₁ : toKName? t₁ = some n) (h₂ : toKName? t₂ = some n) : t₁ = t₂ :=
  (mkKName_of_toKName? h₁).trans (mkKName_of_toKName? h₂).symm

def toKLevel? : TTerm → Option KLevel
  | .app "l-zero" [] => some .zero
  | .app "l-succ" [u] => (toKLevel? u).map .succ
  | .app "l-max" [u, v] =>
      match toKLevel? u, toKLevel? v with
      | some a, some b => some (.max a b)
      | _, _ => none
  | .app "l-imax" [u, v] =>
      match toKLevel? u, toKLevel? v with
      | some a, some b => some (.imax a b)
      | _, _ => none
  | .app "l-param" [p] => (toKName? p).map .param
  | _ => none

def mkKLevel : KLevel → TTerm
  | .zero => .app "l-zero" []
  | .succ u => .app "l-succ" [mkKLevel u]
  | .max u v => .app "l-max" [mkKLevel u, mkKLevel v]
  | .imax u v => .app "l-imax" [mkKLevel u, mkKLevel v]
  | .param p => .app "l-param" [mkKName p]

theorem toKLevel?_mkKLevel : ∀ l : KLevel, toKLevel? (mkKLevel l) = some l
  | .zero => rfl
  | .succ u => by simp [mkKLevel, toKLevel?, toKLevel?_mkKLevel u]
  | .max u v => by simp [mkKLevel, toKLevel?, toKLevel?_mkKLevel u, toKLevel?_mkKLevel v]
  | .imax u v => by simp [mkKLevel, toKLevel?, toKLevel?_mkKLevel u, toKLevel?_mkKLevel v]
  | .param p => by simp [mkKLevel, toKLevel?, toKName?_mkKName p]

theorem mkKLevel_of_toKLevel? {t : TTerm} {l : KLevel} (h : toKLevel? t = some l) :
    t = mkKLevel l := by
  unfold toKLevel? at h
  split at h
  · cases Option.some.inj h; rfl
  · next u =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      rw [mkKLevel_of_toKLevel? ha]; rfl
  · next u v =>
      cases hu : toKLevel? u with
      | none => simp [hu] at h
      | some a =>
          cases hv : toKLevel? v with
          | none => simp [hu, hv] at h
          | some b =>
              simp [hu, hv] at h; subst h
              rw [mkKLevel_of_toKLevel? hu, mkKLevel_of_toKLevel? hv]; rfl
  · next u v =>
      cases hu : toKLevel? u with
      | none => simp [hu] at h
      | some a =>
          cases hv : toKLevel? v with
          | none => simp [hu, hv] at h
          | some b =>
              simp [hu, hv] at h; subst h
              rw [mkKLevel_of_toKLevel? hu, mkKLevel_of_toKLevel? hv]; rfl
  · next p =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [mkKName_of_toKName? hn]; rfl
  · cases h

theorem mkKLevel_inj {a b : KLevel} (h : mkKLevel a = mkKLevel b) : a = b := by
  have := congrArg toKLevel? h
  rw [toKLevel?_mkKLevel, toKLevel?_mkKLevel] at this
  exact Option.some.inj this

def toSafety? : TTerm → Option Safety
  | .app "s-safe" [] => some .safe
  | .app "s-partial" [] => some .partial_
  | .app "s-unsafe" [] => some .unsafe_
  | _ => none

def toQuotKind? : TTerm → Option QuotKind
  | .app "qk-type" [] => some .type
  | .app "qk-ctor" [] => some .ctor
  | .app "qk-lift" [] => some .lift
  | .app "qk-ind" [] => some .ind
  | _ => none

/-- Decode a `cons`/`nil` list of valid Unicode scalar code points to `List Char`. -/
def toCharList? : TTerm → Option (List Char)
  | .app "nil" [] => some []
  | .app "cons" [.code c, rest] =>
      if 0 ≤ c then
        let u := c.toNat.toUInt32
        if hval : c.toNat < UInt32.size ∧ u.isValidChar then
          (toCharList? rest).map (⟨u, hval.2⟩ :: ·)
        else none
      else none
  | _ => none

def mkCharList (cs : List Char) : TTerm :=
  mkTList (cs.map fun c => .code (c.toNat : Int))

theorem toCharList?_mkCharList : ∀ cs : List Char, toCharList? (mkCharList cs) = some cs
  | [] => rfl
  | c :: cs => by
      simp only [mkCharList, List.map_cons, mkTList, toCharList?, Int.natCast_nonneg,
        ↓reduceIte, Int.toNat_natCast]
      have hlt : c.toNat < UInt32.size := c.val.toBitVec.isLt
      have hu : c.toNat.toUInt32 = c.val := UInt32.ofNat_toNat
      have ih : toCharList? (mkTList (cs.map fun c => .code (c.toNat : Int))) = some cs :=
        toCharList?_mkCharList cs
      simp only [hu, hlt, c.valid, and_self, ↓reduceDIte, ih, Option.map_some]

/-! ## 6. Higher-Order Substitution Freshness Lemmas (`id1/lam`, `lic/c`) -/

theorem hoSubst_freshAtom_eq_freshAtom {body : TTerm} {k : Nat}
    (hfresh : k ∉ namesOf body)
    (heq : hoSubst (hoBetaMap 0 [freshAtom k]) body = freshAtom k) :
    body = .bvar 0 := by
  cases body with
  | bvar i =>
      cases i with
      | zero => rfl
      | succ m => simp [hoSubst, freshAtom] at heq
  | app f args =>
      simp only [hoSubst, freshAtom, Term.app.injEq] at heq
      obtain ⟨rfl, ha⟩ := heq
      cases args with
      | nil => simp [hoSubstList] at ha
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [hoSubstList] at ha
          | nil =>
              simp only [hoSubstList, List.cons.injEq, and_true] at ha
              cases a with
              | bvar i =>
                  cases i with
                  | zero => simp [hoSubst] at ha
                  | succ m => simp [hoSubst] at ha
              | app g gs =>
                  simp only [hoSubst, Term.app.injEq] at ha
                  obtain ⟨rfl, hga⟩ := ha
                  cases gs with
                  | nil => simp [hoSubstList] at hga
                  | cons x xs =>
                      cases xs with
                      | cons _ _ => simp [hoSubstList] at hga
                      | nil =>
                          simp only [hoSubstList, List.cons.injEq, and_true] at hga
                          cases x with
                          | name m =>
                              simp only [hoSubst, Term.name.injEq] at hga
                              subst hga
                              exact (hfresh (by simp [namesOf, namesOfList])).elim
                          | bvar i =>
                              cases i with
                              | zero => simp [hoSubst] at hga
                              | succ m => simp [hoSubst] at hga
                          | var _ | loc _ | fresh _ | code _ | str _ | lam _ | app _ _ =>
                              simp [hoSubst] at hga
              | var _ | loc _ | fresh _ | name _ | code _ | str _ | lam _ =>
                  simp [hoSubst] at ha
  | var _ | loc _ | fresh _ | name _ | code _ | str _ | lam _ =>
      simp [hoSubst, freshAtom] at heq

mutual
theorem namesOf_hoRen (sh : Nat → Nat) : ∀ x : TTerm, namesOf (hoRen sh x) = namesOf x
  | .bvar _ | .var _ | .loc _ | .fresh _ | .name _ | .code _ | .str _ => rfl
  | .lam b => namesOf_hoRen _ b
  | .app _ args => namesOfList_hoRen sh args

theorem namesOfList_hoRen (sh : Nat → Nat) :
    ∀ xs : List TTerm, namesOfList (hoRenList sh xs) = namesOfList xs
  | [] => rfl
  | x :: xs => by simp [hoRenList, namesOfList, namesOf_hoRen sh x, namesOfList_hoRen sh xs]
end

mutual
theorem hoSubst_two_fresh_const {d k₁ k₂ : Nat} (hne : k₁ ≠ k₂)
    (S₁ S₂ : Nat → TTerm)
    (hagree : ∀ i, i ≠ d → S₁ i = S₂ i)
    (hd1 : S₁ d = freshAtom k₁) (hd2 : S₂ d = freshAtom k₂) :
    ∀ (t : TTerm), k₁ ∉ namesOf t → k₂ ∉ namesOf t →
      (∀ i, i ≠ d → k₁ ∉ namesOf (S₁ i) ∧ k₂ ∉ namesOf (S₁ i)) →
      hoSubst S₁ t = hoSubst S₂ t →
      ∀ (S₃ : Nat → TTerm), (∀ i, i ≠ d → S₃ i = S₁ i) → hoSubst S₃ t = hoSubst S₁ t
  | .bvar i, _, _, _, heq, S₃, h3 => by
      by_cases hi : i = d
      · subst hi; simp only [hoSubst, hd1, hd2, freshAtom, Term.app.injEq, List.cons.injEq,
          Term.name.injEq, true_and, and_true] at heq
        exact (hne heq).elim
      · simp [hoSubst, h3 i hi]
  | .lam b, hk1, hk2, hS, heq, S₃, h3 => by
      simp only [hoSubst, Term.lam.injEq] at heq ⊢
      refine hoSubst_two_fresh_const (d := d + 1) hne (hoUpS S₁) (hoUpS S₂) ?_ ?_ ?_ b hk1 hk2 ?_ heq (hoUpS S₃) ?_
      · intro i hi; cases i with
        | zero => rfl
        | succ m => simp [hoUpS, hagree m (by omega)]
      · simp [hoUpS, hd1, hoRen, hoRenList, freshAtom]
      · simp [hoUpS, hd2, hoRen, hoRenList, freshAtom]
      · intro i hi; cases i with
        | zero => simp [hoUpS, namesOf]
        | succ m =>
            simp only [hoUpS]
            have hm := hS m (by omega)
            rw [namesOf_hoRen]; exact hm
      · intro i hi; cases i with
        | zero => rfl
        | succ m => simp [hoUpS, h3 m (by omega)]
  | .app f args, hk1, hk2, hS, heq, S₃, h3 => by
      simp only [hoSubst, Term.app.injEq, true_and] at heq ⊢
      exact hoSubstList_two_fresh_const hne S₁ S₂ hagree hd1 hd2 args hk1 hk2 hS heq S₃ h3
  | .var _, _, _, _, _, _, _ | .loc _, _, _, _, _, _, _ | .fresh _, _, _, _, _, _, _
  | .name _, _, _, _, _, _, _ | .code _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _ => rfl

theorem hoSubstList_two_fresh_const {d k₁ k₂ : Nat} (hne : k₁ ≠ k₂)
    (S₁ S₂ : Nat → TTerm)
    (hagree : ∀ i, i ≠ d → S₁ i = S₂ i)
    (hd1 : S₁ d = freshAtom k₁) (hd2 : S₂ d = freshAtom k₂) :
    ∀ (ts : List TTerm), k₁ ∉ namesOfList ts → k₂ ∉ namesOfList ts →
      (∀ i, i ≠ d → k₁ ∉ namesOf (S₁ i) ∧ k₂ ∉ namesOf (S₁ i)) →
      hoSubstList S₁ ts = hoSubstList S₂ ts →
      ∀ (S₃ : Nat → TTerm), (∀ i, i ≠ d → S₃ i = S₁ i) → hoSubstList S₃ ts = hoSubstList S₁ ts
  | [], _, _, _, _, _, _ => rfl
  | t :: ts, hk1, hk2, hS, heq, S₃, h3 => by
      simp only [namesOfList, List.mem_append, not_or] at hk1 hk2
      simp only [hoSubstList, List.cons.injEq] at heq ⊢
      exact ⟨hoSubst_two_fresh_const hne S₁ S₂ hagree hd1 hd2 t hk1.1 hk2.1 hS heq.1 S₃ h3,
             hoSubstList_two_fresh_const hne S₁ S₂ hagree hd1 hd2 ts hk1.2 hk2.2 hS heq.2 S₃ h3⟩
end

/-- Key soundness lemma for `lic/c` (`lam-is-const`): if opening `body` at two distinct fresh
    names `k₁ ≠ k₂` yields the exact same term, then `body` does not depend on `.bvar 0` at all. -/
theorem hoSubst_two_freshAtoms_eq {body : TTerm} {k₁ k₂ : Nat} (hne : k₁ ≠ k₂)
    (hk1 : k₁ ∉ namesOf body) (hk2 : k₂ ∉ namesOf body)
    (heq : hoSubst (hoBetaMap 0 [freshAtom k₁]) body = hoSubst (hoBetaMap 0 [freshAtom k₂]) body)
    (u : TTerm) :
    hoSubst (hoBetaMap 0 [u]) body = hoSubst (hoBetaMap 0 [freshAtom k₁]) body :=
  hoSubst_two_fresh_const (d := 0) hne _ _
    (fun i hi => by cases i with | zero => exact (hi rfl).elim | succ m => simp [hoBetaMap])
    rfl rfl body hk1 hk2
    (fun i hi => by cases i with | zero => exact (hi rfl).elim | succ m => simp [hoBetaMap, namesOf])
    heq _ (fun i hi => by cases i with | zero => exact (hi rfl).elim | succ m => simp [hoBetaMap])

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
