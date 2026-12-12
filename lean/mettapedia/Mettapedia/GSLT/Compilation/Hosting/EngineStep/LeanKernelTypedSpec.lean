module

public import TCalcSpec.LeanKernel.Spec
public import Lean4Lean.Theory.Typing.Env
public import Lean4Lean.Theory.Typing.InductiveLemmas
import all Lean.Level

/-!
# Additive Typed Specification for `LeanKernel` Aligned with `Lean4Lean.Theory`

Defines a single-judgment typed conversion and typing specification (`TypedDefEq`) over
`TCalcSpec.LeanKernel.RawExpr`, side-by-side with `TCalcSpec.LeanKernel.Spec` (keeping all
existing downstream modules untouched).

Design alignment:

* **Single typed judgment** `TypedDefEq ext E ps safety Γ e₁ e₂ A`, mirroring the 13 rules of
  `Lean4Lean.VEnv.IsDefEq` (no untyped `all_conversion`, no closed-universe collapse, no
  bounded `UInt64` local-binder collision).
* **Two-tier flag `ext : Bool`** on the same judgment:
  * `ext = false`: the exact 6-constructor core (`bvar`, `sort`, `const`, `app`, `lam`,
    `forallE`) plus `delta` and `extra`, with a direct sorry-free erasure theorem
    `TypedDefEq.toLean4Lean` into `Lean4Lean.VEnv.IsDefEq`.
  * `ext = true`: adds `RawExpr` extensions (`letE`/`zeta`/`bvarZeta`, `natLit`, `strLit`,
    `proj` with constructor-telescope typing and explicit `ProjGuardPolicy`, projection-based
    structure eta `structEta`, and `quotLiftBeta`).
    Inductive `iota` and lean4lean's recursor-based structure `eta` rules are carried directly in
    `eqs` (so they work for both `ext = false` and `ext = true`), and the K-rule
    `TypedDefEq.kLike` is proved as a derived theorem of `proofIrrel`.
* **Safety and axiom policies** (`constAllowed`, `axiomAllowed`, `KName.isQuotFamily`):
  safe checking rejects both `unsafe` and `partial` constants; `partial` definitions reject
  `unsafe` constants; theorems must land in `Prop` (`Level.SemEq u .zero`).
* **Canonical 4-step quotient admission** (`canonicalEqType`, `canonicalEqReflType`,
  `canonicalQuotType`, `canonicalQuotMkType`, `canonicalQuotLiftType`, `canonicalQuotIndType`).
* **Inductive admission grounded in `Lean4Lean.VInductDecl.WF` and `VEnv.addInduct`**:
  `InductiveBlockWitness` ties each admitted inductive block directly to a well-formed
  `Lean4Lean.VInductDecl` rather than permitting unchecked block entries.
* **Positive and negative separation controls**, all sorry-free using standard Lean axioms.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec

open TCalcSpec.LeanKernel
open TCalcSpec.LeanKernel.Level
open TCalcSpec.LeanKernel.Spec
open Lean4Lean

/-! ## 1. Exact Syntax Translation `TCalcSpec.LeanKernel` ↔ `Lean4Lean` -/

/-- Exact bijection from `KName` to `Lean.Name`. -/
def kNameToName : KName → Lean.Name
  | .anonymous => .anonymous
  | .str p s   => .str (kNameToName p) s
  | .num p i   => .num (kNameToName p) i

/-- Inverse bijection from `Lean.Name` to `KName`. -/
def nameToKName : Lean.Name → KName
  | .anonymous => .anonymous
  | .str p s   => .str (nameToKName p) s
  | .num p i   => .num (nameToKName p) i

theorem nameToKName_kNameToName : ∀ n : KName, nameToKName (kNameToName n) = n
  | .anonymous => rfl
  | .str p s   => congrArg (fun x => KName.str x s) (nameToKName_kNameToName p)
  | .num p i   => congrArg (fun x => KName.num x i) (nameToKName_kNameToName p)

theorem kNameToName_nameToKName : ∀ n : Lean.Name, kNameToName (nameToKName n) = n
  | .anonymous => rfl
  | .str p s   => congrArg (fun x => Lean.Name.str x s) (kNameToName_nameToKName p)
  | .num p i   => congrArg (fun x => Lean.Name.num x i) (kNameToName_nameToKName p)

theorem kNameToName_injective {a b : KName} (h : kNameToName a = kNameToName b) : a = b := by
  have := congrArg nameToKName h
  simpa [nameToKName_kNameToName] using this

/-- Translate a `KLevel` to a `VLevel` relative to universe parameter list `ps`. -/
def kLevelToVLevel (ps : List KName) : KLevel → VLevel
  | .zero     => .zero
  | .succ l   => .succ (kLevelToVLevel ps l)
  | .max a b  => .max (kLevelToVLevel ps a) (kLevelToVLevel ps b)
  | .imax a b => .imax (kLevelToVLevel ps a) (kLevelToVLevel ps b)
  | .param n  => .param (ps.idxOf n)

/-- Translate a `KLevel` valuation `ns : List Nat` on `ps` into a `KName → Nat` assignment. -/
def levelAssign (ps : List KName) (ns : List Nat) (n : KName) : Nat :=
  ns.getD (ps.idxOf n) 0

theorem vLevel_eval_kLevelToVLevel (ps : List KName) (ns : List Nat) :
    ∀ l : KLevel, (kLevelToVLevel ps l).eval ns = Level.eval (levelAssign ps ns) l
  | .zero     => rfl
  | .succ l   => congrArg (· + 1) (vLevel_eval_kLevelToVLevel ps ns l)
  | .max a b  => by
    simp only [kLevelToVLevel, VLevel.eval, Level.eval,
      vLevel_eval_kLevelToVLevel ps ns a, vLevel_eval_kLevelToVLevel ps ns b]
  | .imax a b => by
    simp only [kLevelToVLevel, VLevel.eval, Level.eval, Lean.Nat.imax,
      vLevel_eval_kLevelToVLevel ps ns a, vLevel_eval_kLevelToVLevel ps ns b]
  | .param _  => rfl

theorem kLevelToVLevel_semEq {ps : List KName} {u v : KLevel} (h : Level.SemEq u v) :
    kLevelToVLevel ps u ≈ kLevelToVLevel ps v := by
  rw [VLevel.equiv_def]
  intro ns
  rw [vLevel_eval_kLevelToVLevel, vLevel_eval_kLevelToVLevel]
  exact h (levelAssign ps ns)

theorem kLevelToVLevel_list_semEq {ps : List KName} {us vs : List KLevel}
    (h : LevelListSemEq us vs) :
    List.Forall₂ (· ≈ ·) (us.map (kLevelToVLevel ps)) (vs.map (kLevelToVLevel ps)) := by
  induction h with
  | nil => exact .nil
  | cons huv _ ih => exact .cons (kLevelToVLevel_semEq huv) ih

private theorem idxOf_lt_length_of_mem.{u} {α : Type u} [BEq α] [LawfulBEq α]
    {xs : List α} {a : α} (h : a ∈ xs) : xs.idxOf a < xs.length := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.idxOf_cons, List.length_cons]
    by_cases hax : x == a
    · simp [hax]
    · simp only [hax]
      rcases List.mem_cons.mp h with rfl | hm
      · simp at hax
      · exact Nat.succ_lt_succ (ih hm)

theorem kLevelToVLevel_wf {ps : List KName} {l : KLevel}
    (h : Level.paramsInScope ps l = true) : (kLevelToVLevel ps l).WF ps.length := by
  induction l with
  | zero => trivial
  | succ l ih => exact ih h
  | max a b iha ihb =>
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | imax a b iha ihb =>
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | param n =>
    simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at h
    exact idxOf_lt_length_of_mem h

/-- Plain (non-normalizing) parallel level substitution matching `VLevel.inst` syntactically. -/
def substLevelRaw (ps : List KName) (us : List KLevel) : KLevel → KLevel
  | .zero     => .zero
  | .succ l   => .succ (substLevelRaw ps us l)
  | .max a b  => .max (substLevelRaw ps us a) (substLevelRaw ps us b)
  | .imax a b => .imax (substLevelRaw ps us a) (substLevelRaw ps us b)
  | .param n  => (Level.lookupParam n ps us).getD (.param n)

/-- Plain parallel level substitution on `RawExpr` matching `VExpr.instL` syntactically. -/
def substLevelsRaw (ps : List KName) (us : List KLevel) : RawExpr → RawExpr
  | .bvar i             => .bvar i
  | .fvar fid           => .fvar fid
  | .sort l             => .sort (substLevelRaw ps us l)
  | .const nm ls        => .const nm (ls.map (substLevelRaw ps us))
  | .app f x            => .app (substLevelsRaw ps us f) (substLevelsRaw ps us x)
  | .lam nm ty b bi     => .lam nm (substLevelsRaw ps us ty) (substLevelsRaw ps us b) bi
  | .forallE nm ty b bi => .forallE nm (substLevelsRaw ps us ty) (substLevelsRaw ps us b) bi
  | .letE nm ty v b nd  =>
      .letE nm (substLevelsRaw ps us ty) (substLevelsRaw ps us v) (substLevelsRaw ps us b) nd
  | .natLit n           => .natLit n
  | .strLit s           => .strLit s
  | .proj tn i s        => .proj tn i (substLevelsRaw ps us s)

private theorem kLevelToVLevel_lookupParam {ps qps : List KName} {us : List KLevel} {n : KName}
    (hlen : us.length = ps.length) (hmem : n ∈ ps) :
    kLevelToVLevel qps ((Level.lookupParam n ps us).getD (.param n)) =
      (us.map (kLevelToVLevel qps)).getD (ps.idxOf n) .zero := by
  induction ps generalizing us with
  | nil => cases hmem
  | cons p ps ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [Level.lookupParam, List.idxOf_cons, List.map_cons]
      by_cases hnp : n == p
      · have heq : n = p := beq_iff_eq.mp hnp
        subst heq
        simp [List.getD]
      · have hpn : (p == n) = false := by
          cases h : (p == n) with
          | false => rfl
          | true => exact False.elim (hnp (beq_iff_eq.mpr (beq_iff_eq.mp h).symm))
        simp only [hnp, hpn, List.getD]
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · simp at hnp
        · exact ih hlen hmem'

theorem kLevelToVLevel_substLevelRaw {ps qps : List KName} {us : List KLevel}
    (hlen : us.length = ps.length) :
    ∀ {l : KLevel}, Level.paramsInScope ps l = true →
      kLevelToVLevel qps (substLevelRaw ps us l) =
        (kLevelToVLevel ps l).inst (us.map (kLevelToVLevel qps))
  | .zero, _ => rfl
  | .succ l, h => congrArg VLevel.succ (kLevelToVLevel_substLevelRaw hlen h)
  | .max a b, h => by
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    simp only [substLevelRaw, kLevelToVLevel, VLevel.inst,
      kLevelToVLevel_substLevelRaw hlen h.1, kLevelToVLevel_substLevelRaw hlen h.2]
  | .imax a b, h => by
    simp only [Level.paramsInScope, Bool.and_eq_true] at h
    simp only [substLevelRaw, kLevelToVLevel, VLevel.inst,
      kLevelToVLevel_substLevelRaw hlen h.1, kLevelToVLevel_substLevelRaw hlen h.2]
  | .param n, h => by
    simp only [Level.paramsInScope, List.contains_eq_mem, decide_eq_true_eq] at h
    simp only [substLevelRaw, kLevelToVLevel, VLevel.inst]
    exact kLevelToVLevel_lookupParam hlen h

/-- All universe parameters appearing in `e` lie in `ps`. -/
def exprLevelsInScope (ps : List KName) : RawExpr → Bool
  | .bvar _ | .fvar _ | .natLit _ | .strLit _ => true
  | .sort l => Level.paramsInScope ps l
  | .const _ ls => ls.all (Level.paramsInScope ps)
  | .app f a | .lam _ f a _ | .forallE _ f a _ =>
      exprLevelsInScope ps f && exprLevelsInScope ps a
  | .letE _ t v b _ =>
      exprLevelsInScope ps t && exprLevelsInScope ps v && exprLevelsInScope ps b
  | .proj _ _ s => exprLevelsInScope ps s

/-- Whether the loose bound variable `i` occurs in `e` (binders shift `i`). -/
def _root_.TCalcSpec.LeanKernel.RawExpr.hasLooseBVar : RawExpr → Nat → Bool
  | .bvar j, i => j == i
  | .app f a, i => f.hasLooseBVar i || a.hasLooseBVar i
  | .lam _ ty b _, i => ty.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | .forallE _ ty b _, i => ty.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | .letE _ ty v b _, i => ty.hasLooseBVar i || v.hasLooseBVar i || b.hasLooseBVar (i + 1)
  | .proj _ _ s, i => s.hasLooseBVar i
  | _, _ => false

/-- Erase binder annotations on the 6-constructor `Lean4Lean.VExpr` core. -/
def rawToVExpr (ps : List KName) : RawExpr → Option VExpr
  | .bvar i             => some (.bvar i)
  | .sort u             => some (.sort (kLevelToVLevel ps u))
  | .const nm us        => some (.const (kNameToName nm) (us.map (kLevelToVLevel ps)))
  | .app f x            => do pure (.app (← rawToVExpr ps f) (← rawToVExpr ps x))
  | .lam _ ty b _       => do pure (.lam (← rawToVExpr ps ty) (← rawToVExpr ps b))
  | .forallE _ ty b _   => do pure (.forallE (← rawToVExpr ps ty) (← rawToVExpr ps b))
  | .fvar _ | .letE .. | .natLit _ | .strLit _ | .proj .. => none

theorem rawToVExpr_lift (ps : List KName) (d : Nat) :
    ∀ (e : RawExpr) (k : Nat) (ve : VExpr),
      rawToVExpr ps e = some ve →
      rawToVExpr ps (e.lift d k) = some (ve.liftN d k)
  | .bvar i, k, _, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h
    simp only [RawExpr.lift, VExpr.liftN, liftVar]
    by_cases hlt : i < k
    · have hng : ¬ (i ≥ k) := by omega
      simp [hlt, hng, rawToVExpr]
    · have hge : i ≥ k := by omega
      simp [hlt, hge, rawToVExpr, Nat.add_comm]
  | .sort u, _, _, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h; rfl
  | .const nm us, _, _, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h; rfl
  | .app f a, k, _, h => by
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases hf : rawToVExpr ps f with
    | none => simp [hf] at h
    | some vf =>
      cases ha : rawToVExpr ps a with
      | none => simp [hf, ha] at h
      | some va =>
        simp only [hf, ha, Option.some.injEq] at h; subst h
        simp [RawExpr.lift, rawToVExpr, rawToVExpr_lift ps d f k vf hf,
          rawToVExpr_lift ps d a k va ha, VExpr.liftN]
  | .lam _ t b _, k, _, h => by
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases ht : rawToVExpr ps t with
    | none => simp [ht] at h
    | some vt =>
      cases hb : rawToVExpr ps b with
      | none => simp [ht, hb] at h
      | some vb =>
        simp only [ht, hb, Option.some.injEq] at h; subst h
        simp [RawExpr.lift, rawToVExpr, rawToVExpr_lift ps d t k vt ht,
          rawToVExpr_lift ps d b (k + 1) vb hb, VExpr.liftN]
  | .forallE _ t b _, k, _, h => by
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases ht : rawToVExpr ps t with
    | none => simp [ht] at h
    | some vt =>
      cases hb : rawToVExpr ps b with
      | none => simp [ht, hb] at h
      | some vb =>
        simp only [ht, hb, Option.some.injEq] at h; subst h
        simp [RawExpr.lift, rawToVExpr, rawToVExpr_lift ps d t k vt ht,
          rawToVExpr_lift ps d b (k + 1) vb hb, VExpr.liftN]
  | .fvar _, _, _, h | .letE .., _, _, h | .natLit _, _, _, h
  | .strLit _, _, _, h | .proj .., _, _, h => by simp [rawToVExpr] at h

theorem rawToVExpr_inst1 (ps : List KName) (repl : RawExpr) (vrepl : VExpr)
    (hr : rawToVExpr ps repl = some vrepl) :
    ∀ (e : RawExpr) (k : Nat) (ve : VExpr),
      rawToVExpr ps e = some ve →
      rawToVExpr ps (e.inst1 repl k) = some (ve.inst vrepl k)
  | .bvar i, k, _, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h
    simp only [RawExpr.inst1, RawExpr.instRev, VExpr.inst, VExpr.instVar, List.length_singleton]
    by_cases hlt : i < k
    · simp [hlt, rawToVExpr]
    · by_cases heq : i = k
      · subst heq
        simp only [Nat.lt_irrefl, ite_false, ite_true, Nat.sub_self, Nat.zero_lt_one,
          List.getElem?_cons_zero]
        by_cases hk0 : i > 0
        · simp only [hk0, ite_true]
          exact rawToVExpr_lift ps i repl 0 vrepl hr
        · have hi0 : i = 0 := by omega
          subst hi0
          simp [hr]
      · have hgt : ¬ (i - k < 1) := by omega
        simp [hlt, heq, hgt, rawToVExpr]
  | .sort _, _, _, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h; rfl
  | .const _ _, _, _, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h; rfl
  | .app f a, k, _, h => by
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases hf : rawToVExpr ps f with
    | none => simp [hf] at h
    | some vf =>
      cases ha : rawToVExpr ps a with
      | none => simp [hf, ha] at h
      | some va =>
        simp only [hf, ha, Option.some.injEq] at h; subst h
        have ihf := rawToVExpr_inst1 ps repl vrepl hr f k vf hf
        have iha := rawToVExpr_inst1 ps repl vrepl hr a k va ha
        simp [RawExpr.inst1, RawExpr.instRev, rawToVExpr, VExpr.inst] at ihf iha ⊢
        simp [ihf, iha]
  | .lam _ t b _, k, _, h => by
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases ht : rawToVExpr ps t with
    | none => simp [ht] at h
    | some vt =>
      cases hb : rawToVExpr ps b with
      | none => simp [ht, hb] at h
      | some vb =>
        simp only [ht, hb, Option.some.injEq] at h; subst h
        have iht := rawToVExpr_inst1 ps repl vrepl hr t k vt ht
        have ihb := rawToVExpr_inst1 ps repl vrepl hr b (k + 1) vb hb
        simp [RawExpr.inst1, RawExpr.instRev, rawToVExpr, VExpr.inst] at iht ihb ⊢
        simp [iht, ihb]
  | .forallE _ t b _, k, _, h => by
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases ht : rawToVExpr ps t with
    | none => simp [ht] at h
    | some vt =>
      cases hb : rawToVExpr ps b with
      | none => simp [ht, hb] at h
      | some vb =>
        simp only [ht, hb, Option.some.injEq] at h; subst h
        have iht := rawToVExpr_inst1 ps repl vrepl hr t k vt ht
        have ihb := rawToVExpr_inst1 ps repl vrepl hr b (k + 1) vb hb
        simp [RawExpr.inst1, RawExpr.instRev, rawToVExpr, VExpr.inst] at iht ihb ⊢
        simp [iht, ihb]
  | .fvar _, _, _, h | .letE .., _, _, h | .natLit _, _, _, h
  | .strLit _, _, _, h | .proj .., _, _, h => by simp [rawToVExpr] at h

theorem rawToVExpr_substLevelsRaw {ps qps : List KName} {us : List KLevel}
    (hlen : us.length = ps.length) :
    ∀ {e : RawExpr} {ve : VExpr},
      exprLevelsInScope ps e = true →
      rawToVExpr ps e = some ve →
      rawToVExpr qps (substLevelsRaw ps us e) = some (ve.instL (us.map (kLevelToVLevel qps)))
  | .bvar _, _, _, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h; rfl
  | .sort l, _, hl, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h
    simp [substLevelsRaw, rawToVExpr, VExpr.instL, kLevelToVLevel_substLevelRaw hlen hl]
  | .const nm ls, _, hls, h => by
    simp only [rawToVExpr, Option.some.injEq] at h; subst h
    simp only [exprLevelsInScope, List.all_eq_true] at hls
    simp only [substLevelsRaw, rawToVExpr, VExpr.instL, Option.some.injEq, List.map_map]
    congr 1; apply List.map_congr_left
    intro l hl; exact kLevelToVLevel_substLevelRaw hlen (hls l hl)
  | .app f a, _, hfa, h => by
    simp only [exprLevelsInScope, Bool.and_eq_true] at hfa
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases hf : rawToVExpr ps f with
    | none => simp [hf] at h
    | some vf =>
      cases ha : rawToVExpr ps a with
      | none => simp [hf, ha] at h
      | some va =>
        simp only [hf, ha, Option.some.injEq] at h; subst h
        simp [substLevelsRaw, rawToVExpr, VExpr.instL,
          rawToVExpr_substLevelsRaw hlen hfa.1 hf, rawToVExpr_substLevelsRaw hlen hfa.2 ha]
  | .lam _ t b _, _, htb, h => by
    simp only [exprLevelsInScope, Bool.and_eq_true] at htb
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases ht : rawToVExpr ps t with
    | none => simp [ht] at h
    | some vt =>
      cases hb : rawToVExpr ps b with
      | none => simp [ht, hb] at h
      | some vb =>
        simp only [ht, hb, Option.some.injEq] at h; subst h
        simp [substLevelsRaw, rawToVExpr, VExpr.instL,
          rawToVExpr_substLevelsRaw hlen htb.1 ht, rawToVExpr_substLevelsRaw hlen htb.2 hb]
  | .forallE _ t b _, _, htb, h => by
    simp only [exprLevelsInScope, Bool.and_eq_true] at htb
    simp only [rawToVExpr, bind, Option.bind, pure] at h
    cases ht : rawToVExpr ps t with
    | none => simp [ht] at h
    | some vt =>
      cases hb : rawToVExpr ps b with
      | none => simp [ht, hb] at h
      | some vb =>
        simp only [ht, hb, Option.some.injEq] at h; subst h
        simp [substLevelsRaw, rawToVExpr, VExpr.instL,
          rawToVExpr_substLevelsRaw hlen htb.1 ht, rawToVExpr_substLevelsRaw hlen htb.2 hb]
  | .fvar _, _, _, h | .letE .., _, _, h | .natLit _, _, _, h
  | .strLit _, _, _, h | .proj .., _, _, h => by simp [rawToVExpr] at h

/-- Translate a `cdecl`-only local context `Γ` to a `Lean4Lean` context `List VExpr`. -/
def ctxToVEnv (ps : List KName) : List RawLocalDecl → Option (List VExpr)
  | [] => some []
  | .cdecl ty :: rest => do
    let vty ← rawToVExpr ps ty
    let vrest ← ctxToVEnv ps rest
    pure (vty :: vrest)
  | .ldecl .. :: _ => none

/-! ## 2. Safety & Axiom Policies and Canonical `Eq`/`Quot` Schemas -/

/-- Whether referencing constant `ci` is permitted under checking safety `safety`.
Matches strict standalone kernel policy: `unsafe` constants require `unsafe_` mode
(refused in both `safe` and `partial_` definitions); `partial` constants are allowed in
`partial_` and `unsafe_` modes (refused in `safe` mode). -/
def constAllowed (safety : Safety) (ci : RawConstInfo) : Prop :=
  (ci.isUnsafe = true → safety = .unsafe_) ∧
  (ci.isPartial = true → safety ≠ .safe)

/-- Whether admitting an axiom named `nm` with `isUnsafe` satisfies `policy`. -/
def axiomAllowed (policy : KAxiomPolicy) (nm : KName) (isUnsafe : Bool) : Prop :=
  KName.isQuotFamily nm = false ∧
  (isUnsafe = true → policy.allowUnsafe = true) ∧
  match policy.allowedAxioms with
  | none => True
  | some wl => nm ∈ wl

/-- Projection elimination policy for structures living in `Sort structLvl`:
* `strictNeverZero`: `!Level.isNeverZero structLvl` requires a `Prop` field (matches all
  four standalone checkers `NAT`/`TLC`/`PAP`/`PAPK`).
* `semEqZero`: only `Level.SemEq structLvl .zero` restricts projection to `Prop` fields
  (matches Lean 4's C++ kernel `add_inductive` on polymorphic `Sort u` structures). -/
inductive ProjGuardPolicy where
  | strictNeverZero
  | semEqZero
  deriving Repr, DecidableEq, Inhabited

/-- Whether `structLvl` is guaranteed non-`Prop` under `pg` (so eliminating into non-`Prop`
fields and dependent prior non-`Prop` fields is unrestricted). -/
def projStructNeverProp (pg : ProjGuardPolicy) (structLvl : KLevel) : Prop :=
  match pg with
  | .strictNeverZero => Level.isNeverZero structLvl = true
  | .semEqZero       => ¬ Level.SemEq structLvl .zero

/-- Whether projecting a field of sort `fieldLvl` from a structure of sort `structLvl`
is permitted under `pg`. -/
def projFieldAllowed (pg : ProjGuardPolicy) (structLvl fieldLvl : KLevel) : Prop :=
  projStructNeverProp pg structLvl ∨ Level.SemEq fieldLvl .zero

def biD : BinderInfo := .default
def biI : BinderInfo := .implicit
def an : KName := .anonymous

/-- `Eq.refl` well-known name. -/
def eqReflName : KName := KName.mkStr2 "Eq" "refl"

/-- Canonical `Eq.{u} : ∀ {α : Sort u}, α → α → Prop`. -/
def canonicalEqType (u : KName) : RawExpr :=
  .forallE an (.sort (.param u))
    (.forallE an (.bvar 0)
      (.forallE an (.bvar 1) (.sort .zero) biD) biD) biI

/-- Canonical `Eq.refl.{u} : ∀ {α : Sort u} (a : α), Eq.{u} α a a`. -/
def canonicalEqReflType (u : KName) : RawExpr :=
  .forallE an (.sort (.param u))
    (.forallE an (.bvar 0)
      (.app (.app (.app (.const KName.eqName [.param u]) (.bvar 1)) (.bvar 0)) (.bvar 0)) biD) biI

/-- Canonical `Quot.{u} : ∀ {α : Sort u}, (α → α → Prop) → Sort u`. -/
def canonicalQuotType (u : KName) : RawExpr :=
  .forallE an (.sort (.param u))
    (.forallE an (.forallE an (.bvar 0) (.forallE an (.bvar 1) (.sort .zero) biD) biD)
      (.sort (.param u)) biD) biI

/-- Canonical `Quot.mk.{u} : ∀ {α : Sort u} (r : α → α → Prop), α → Quot.{u} α r`. -/
def canonicalQuotMkType (u : KName) : RawExpr :=
  .forallE an (.sort (.param u))
    (.forallE an (.forallE an (.bvar 0) (.forallE an (.bvar 1) (.sort .zero) biD) biD)
      (.forallE an (.bvar 1)
        (.app (.app (.const KName.quotName [.param u]) (.bvar 2)) (.bvar 1)) biD) biD) biI

/-- Canonical `Quot.lift.{u, v} : ∀ {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β),
(∀ a b : α, r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β`. -/
def canonicalQuotLiftType (u v : KName) : RawExpr :=
  let rTy := RawExpr.forallE an (.bvar 0) (.forallE an (.bvar 1) (.sort .zero) biD) biD
  let invTy :=
    RawExpr.forallE an (.bvar 3)
      (.forallE an (.bvar 4)
        (.forallE an (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
          (.app (.app (.app (.const KName.eqName [.param v]) (.bvar 4))
            (.app (.bvar 3) (.bvar 2)))
            (.app (.bvar 3) (.bvar 1))) biD) biD) biD
  .forallE an (.sort (.param u))
    (.forallE an rTy
      (.forallE an (.sort (.param v))
        (.forallE an (.forallE an (.bvar 2) (.bvar 1) biD)
          (.forallE an invTy
            (.forallE an (.app (.app (.const KName.quotName [.param u]) (.bvar 4)) (.bvar 3))
              (.bvar 3) biD) biD) biD) biI) biI) biI

/-- Canonical `Quot.ind.{u} : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot.{u} α r → Prop},
(∀ a : α, β (Quot.mk.{u} α r a)) → ∀ q : Quot.{u} α r, β q`. -/
def canonicalQuotIndType (u : KName) : RawExpr :=
  let rTy := RawExpr.forallE an (.bvar 0) (.forallE an (.bvar 1) (.sort .zero) biD) biD
  let qTy2 := RawExpr.app (.app (.const KName.quotName [.param u]) (.bvar 1)) (.bvar 0)
  let qTy4 := RawExpr.app (.app (.const KName.quotName [.param u]) (.bvar 3)) (.bvar 2)
  .forallE an (.sort (.param u))
    (.forallE an rTy
      (.forallE an (.forallE an qTy2 (.sort .zero) biD)
        (.forallE an
          (.forallE an (.bvar 2)
            (.app (.bvar 1) (.app (.app (.app (.const KName.quotMkName [.param u]) (.bvar 3)) (.bvar 2)) (.bvar 0)))
            biD)
          (.forallE an qTy4 (.app (.bvar 2) (.bvar 0)) biD) biD) biI) biI) biI

/-- Pre-condition verifying `Eq` and `Eq.refl` are installed with exact canonical schemas
(up to binder alpha-equivalence). -/
def EqInstalled (E : RawEnv) : Prop :=
  (∃ u ty, E.lookup KName.eqName =
      some (.inductInfo KName.eqName [u] ty 2 1 0 [KName.eqName] [eqReflName] false false false) ∧
      RawAlphaEq ty (canonicalEqType u)) ∧
  (∃ u ty, E.lookup eqReflName =
      some (.ctorInfo eqReflName [u] ty KName.eqName 0 2 0 false) ∧
      RawAlphaEq ty (canonicalEqReflType u))

/-- Pre-condition verifying `Quot`, `Quot.mk`, `Quot.lift`, and `Quot.ind` are installed
with exact canonical schemas (up to binder alpha-equivalence). -/
def QuotInstalled (E : RawEnv) : Prop :=
  E.quotInit = true ∧
  EqInstalled E ∧
  (∃ u ty, E.lookup KName.quotName = some (.quotInfo KName.quotName [u] ty .type) ∧
      RawAlphaEq ty (canonicalQuotType u)) ∧
  (∃ u ty, E.lookup KName.quotMkName = some (.quotInfo KName.quotMkName [u] ty .ctor) ∧
      RawAlphaEq ty (canonicalQuotMkType u)) ∧
  (∃ u v ty, u ≠ v ∧ E.lookup KName.quotLiftName = some (.quotInfo KName.quotLiftName [u, v] ty .lift) ∧
      RawAlphaEq ty (canonicalQuotLiftType u v)) ∧
  (∃ u ty, E.lookup KName.quotIndName = some (.quotInfo KName.quotIndName [u] ty .ind) ∧
      RawAlphaEq ty (canonicalQuotIndType u))

/-- Predicate selecting only constants that belong to an inductive declaration block
(`.inductInfo`, `.ctorInfo`, `.recInfo`). -/
def isInductiveBlockMember : RawConstInfo → Prop
  | .inductInfo .. | .ctorInfo .. | .recInfo .. => True
  | _ => False

/-- Closed definitional equation registered in a `RawEnv` extension (for `delta`, `iota`,
`quotLift`, and structure `eta`). -/
structure RawDefEq where
  lparams : List KName
  lhs     : RawExpr
  rhs     : RawExpr
  type    : RawExpr

/-! ## 3. De Bruijn Local Context Lookup -/

/-- Type lookup in an innermost-first `List RawLocalDecl`, lifting past traversed binders. -/
inductive LocalTyLookup : List RawLocalDecl → Nat → RawExpr → Prop where
  | zeroC {ty : RawExpr} {Γ : List RawLocalDecl} :
      LocalTyLookup (.cdecl ty :: Γ) 0 (ty.lift 1 0)
  | zeroL {ty val : RawExpr} {Γ : List RawLocalDecl} :
      LocalTyLookup (.ldecl ty val :: Γ) 0 (ty.lift 1 0)
  | succ {d : RawLocalDecl} {Γ : List RawLocalDecl} {i : Nat} {ty : RawExpr} :
      LocalTyLookup Γ i ty → LocalTyLookup (d :: Γ) (i + 1) (ty.lift 1 0)

/-- Value lookup for `let`-bound local variables (`ldecl`). -/
inductive LocalValLookup : List RawLocalDecl → Nat → RawExpr → RawExpr → Prop where
  | zero {ty val : RawExpr} {Γ : List RawLocalDecl} :
      LocalValLookup (.ldecl ty val :: Γ) 0 (val.lift 1 0) (ty.lift 1 0)
  | succ {d : RawLocalDecl} {Γ : List RawLocalDecl} {i : Nat} {val ty : RawExpr} :
      LocalValLookup Γ i val ty → LocalValLookup (d :: Γ) (i + 1) (val.lift 1 0) (ty.lift 1 0)

theorem LocalTyLookup.toLean4Lean {ps : List KName} {Γ : List RawLocalDecl} {vΓ : List VExpr}
    {i : Nat} {ty : RawExpr}
    (hl : LocalTyLookup Γ i ty) (hctx : ctxToVEnv ps Γ = some vΓ) :
    ∃ vty, rawToVExpr ps ty = some vty ∧ Lookup vΓ i vty := by
  induction hl generalizing vΓ with
  | @zeroC t rest =>
    simp only [ctxToVEnv, bind, Option.bind, pure] at hctx
    cases ht : rawToVExpr ps t with
    | none => simp [ht] at hctx
    | some vt =>
      cases hr : ctxToVEnv ps rest with
      | none => simp [ht, hr] at hctx
      | some vr =>
        simp only [ht, hr, Option.some.injEq] at hctx; subst hctx
        exact ⟨vt.lift, rawToVExpr_lift ps 1 t 0 vt ht, .zero⟩
  | zeroL => simp [ctxToVEnv] at hctx
  | @succ d rest i t _ ih =>
    cases d with
    | ldecl => simp [ctxToVEnv] at hctx
    | cdecl td =>
      simp only [ctxToVEnv, bind, Option.bind, pure] at hctx
      cases ht : rawToVExpr ps td with
      | none => simp [ht] at hctx
      | some vtd =>
        cases hr : ctxToVEnv ps rest with
        | none => simp [ht, hr] at hctx
        | some vr =>
          simp only [ht, hr, Option.some.injEq] at hctx; subst hctx
          obtain ⟨vt, hvt, hlk⟩ := ih hr
          exact ⟨vt.lift, rawToVExpr_lift ps 1 t 0 vt hvt, .succ hlk⟩

/-! ## 4. Single Typed Conversion & Typing Judgment (`TypedDefEq`) -/

/-- Single typed definitional equality and typing judgment over `RawExpr`.
Typing is the diagonal `TypedHasType ext pg E eqs ps safety Γ e A := TypedDefEq ext pg E eqs ps safety Γ e e A`.

* With `ext = false`, only the 13 `Lean4Lean.VEnv.IsDefEq` rules + safe `delta` + registered
  `eqs` fire; every derivation erases directly to `Lean4Lean.VEnv.IsDefEq`.
* With `ext = true`, `letE`/`zeta`/`bvarZeta`, `natLit`, `strLit`, `proj` (constructor-telescope
  typed under `pg`), projection-based structure eta (`structEta`), and `quotLiftBeta` (guarded by
  `QuotInstalled`) are additionally enabled.
  Inductive `iota` and lean4lean's recursor-based structure `eta` rules flow through `extra` via
  `eqs`; the K-rule `TypedDefEq.kLike` is derived from `proofIrrel` for both `ext = false` and
  `ext = true`. -/
inductive TypedDefEq (ext : Bool) (pg : ProjGuardPolicy)
    (E : RawEnv) (eqs : RawDefEq → Prop) (ps : List KName) (safety : Safety) :
    List RawLocalDecl → RawExpr → RawExpr → RawExpr → Prop where
  | bvar {Γ i A} :
      LocalTyLookup Γ i A →
      TypedDefEq ext pg E eqs ps safety Γ (.bvar i) (.bvar i) A
  | symm {Γ e₁ e₂ A} :
      TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A →
      TypedDefEq ext pg E eqs ps safety Γ e₂ e₁ A
  | trans {Γ e₁ e₂ e₃ A} :
      TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A →
      TypedDefEq ext pg E eqs ps safety Γ e₂ e₃ A →
      TypedDefEq ext pg E eqs ps safety Γ e₁ e₃ A
  | sortDF {Γ l l'} :
      Level.paramsInScope ps l = true →
      Level.paramsInScope ps l' = true →
      Level.SemEq l l' →
      TypedDefEq ext pg E eqs ps safety Γ (.sort l) (.sort l') (.sort (.succ l))
  | constDF {Γ c ci ls ls'} :
      E.lookup c = some ci →
      constAllowed safety ci →
      exprLevelsInScope ci.levelParams ci.type = true →
      (∀ l ∈ ls, Level.paramsInScope ps l = true) →
      (∀ l ∈ ls', Level.paramsInScope ps l = true) →
      ls.length = ci.levelParams.length →
      LevelListSemEq ls ls' →
      TypedDefEq ext pg E eqs ps safety Γ
        (.const c ls) (.const c ls') (substLevelsRaw ci.levelParams ls ci.type)
  | appDF {Γ n bi f f' a a' A B} :
      TypedDefEq ext pg E eqs ps safety Γ f f' (.forallE n A B bi) →
      TypedDefEq ext pg E eqs ps safety Γ a a' A →
      TypedDefEq ext pg E eqs ps safety Γ (.app f a) (.app f' a') (B.inst1 a 0)
  | lamDF {Γ n₁ n₂ bi₁ bi₂ A A' u body body' B} :
      TypedDefEq ext pg E eqs ps safety Γ A A' (.sort u) →
      TypedDefEq ext pg E eqs ps safety (.cdecl A :: Γ) body body' B →
      TypedDefEq ext pg E eqs ps safety Γ
        (.lam n₁ A body bi₁) (.lam n₂ A' body' bi₂) (.forallE n₁ A B bi₁)
  | forallEDF {Γ n₁ n₂ bi₁ bi₂ A A' u body body' v} :
      TypedDefEq ext pg E eqs ps safety Γ A A' (.sort u) →
      TypedDefEq ext pg E eqs ps safety (.cdecl A :: Γ) body body' (.sort v) →
      TypedDefEq ext pg E eqs ps safety Γ
        (.forallE n₁ A body bi₁) (.forallE n₂ A' body' bi₂) (.sort (.imax u v))
  | defeqDF {Γ A B u e₁ e₂} :
      TypedDefEq ext pg E eqs ps safety Γ A B (.sort u) →
      TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ A →
      TypedDefEq ext pg E eqs ps safety Γ e₁ e₂ B
  | beta {Γ n bi A e e' B} :
      TypedDefEq ext pg E eqs ps safety (.cdecl A :: Γ) e e B →
      TypedDefEq ext pg E eqs ps safety Γ e' e' A →
      TypedDefEq ext pg E eqs ps safety Γ
        (.app (.lam n A e bi) e') (e.inst1 e' 0) (B.inst1 e' 0)
  | eta {Γ n bi A B e} :
      TypedDefEq ext pg E eqs ps safety Γ e e (.forallE n A B bi) →
      TypedDefEq ext pg E eqs ps safety Γ
        (.lam n A (.app (e.lift 1 0) (.bvar 0)) bi) e (.forallE n A B bi)
  | proofIrrel {Γ p h h'} :
      TypedDefEq ext pg E eqs ps safety Γ p p (.sort .zero) →
      TypedDefEq ext pg E eqs ps safety Γ h h p →
      TypedDefEq ext pg E eqs ps safety Γ h' h' p →
      TypedDefEq ext pg E eqs ps safety Γ h h' p
  | delta {Γ c ci val ls} :
      E.lookup c = some ci →
      constAllowed safety ci →
      ci.deltaValue? = some val →
      exprLevelsInScope ci.levelParams ci.type = true →
      exprLevelsInScope ci.levelParams val = true →
      (∀ l ∈ ls, Level.paramsInScope ps l = true) →
      ls.length = ci.levelParams.length →
      TypedDefEq ext pg E eqs ps safety Γ
        (.const c ls) (substLevelsRaw ci.levelParams ls val)
        (substLevelsRaw ci.levelParams ls ci.type)
  | extra {Γ df ls} :
      eqs df →
      exprLevelsInScope df.lparams df.lhs = true →
      exprLevelsInScope df.lparams df.rhs = true →
      exprLevelsInScope df.lparams df.type = true →
      (∀ l ∈ ls, Level.paramsInScope ps l = true) →
      ls.length = df.lparams.length →
      TypedDefEq ext pg E eqs ps safety Γ
        (substLevelsRaw df.lparams ls df.lhs)
        (substLevelsRaw df.lparams ls df.rhs)
        (substLevelsRaw df.lparams ls df.type)
  -- `RawExpr` extensions (gated by `ext = true`)
  | bvarZeta {Γ i val ty} :
      ext = true →
      LocalValLookup Γ i val ty →
      TypedDefEq ext pg E eqs ps safety Γ (.bvar i) val ty
  | letDF {Γ n₁ n₂ nd₁ nd₂ A A' u v v' b b' B} :
      ext = true →
      TypedDefEq ext pg E eqs ps safety Γ A A' (.sort u) →
      TypedDefEq ext pg E eqs ps safety Γ v v' A →
      TypedDefEq ext pg E eqs ps safety (.ldecl A v :: Γ) b b' B →
      TypedDefEq ext pg E eqs ps safety Γ
        (.letE n₁ A v b nd₁) (.letE n₂ A' v' b' nd₂) (B.inst1 v 0)
  | zeta {Γ n nd A v b B} :
      ext = true →
      TypedDefEq ext pg E eqs ps safety Γ v v A →
      TypedDefEq ext pg E eqs ps safety (.ldecl A v :: Γ) b b B →
      TypedDefEq ext pg E eqs ps safety Γ
        (.letE n A v b nd) (b.inst1 v 0) (B.inst1 v 0)
  | natLitDF {Γ n} :
      ext = true →
      E.lookup KName.natName =
        some (.inductInfo KName.natName [] (.sort (.succ .zero)) 0 0 0
          [KName.natName] [KName.natZeroName, KName.natSuccName] true false false) →
      TypedDefEq ext pg E eqs ps safety Γ (natLitToRaw n) (natLitToRaw n) (.const KName.natName []) →
      TypedDefEq ext pg E eqs ps safety Γ (.natLit n) (natLitToRaw n) (.const KName.natName [])
  | strLitDF {Γ s} :
      ext = true →
      (∃ ci, E.lookup KName.stringName = some ci ∧ constAllowed safety ci) →
      TypedDefEq ext pg E eqs ps safety Γ (strLitToRaw s) (strLitToRaw s) (.const KName.stringName []) →
      TypedDefEq ext pg E eqs ps safety Γ (.strLit s) (strLitToRaw s) (.const KName.stringName [])
  | quotLiftBeta {Γ u v α r β f h a} :
      ext = true →
      QuotInstalled E →
      Level.paramsInScope ps u = true →
      Level.paramsInScope ps v = true →
      TypedDefEq ext pg E eqs ps safety Γ
        (.app (.app (.app (.app (.app (.app (.const KName.quotLiftName [u, v]) α) r) β) f) h)
          (.app (.app (.app (.const KName.quotMkName [u]) α) r) a))
        (.app (.app (.app (.app (.app (.app (.const KName.quotLiftName [u, v]) α) r) β) f) h)
          (.app (.app (.app (.const KName.quotMkName [u]) α) r) a))
        β →
      TypedDefEq ext pg E eqs ps safety Γ (.app f a) (.app f a) β →
      TypedDefEq ext pg E eqs ps safety Γ
        (.app (.app (.app (.app (.app (.app (.const KName.quotLiftName [u, v]) α) r) β) f) h)
          (.app (.app (.app (.const KName.quotMkName [u]) α) r) a))
        (.app f a) β
  /-- Projection typing, as the kernel's projection inference: the structure's type is an inductive
  type with exactly one constructor, applied to its parameters and then its indices (nested,
  recursive and mutual types included). The constructor's type is instantiated with the
  parameters and walked over the fields before `i`, each instantiated with its projection. Unless
  the policy rules the structure out of `Prop`, the projected field must be a proposition, and so
  must every earlier field on which the rest of the telescope depends (its step body mentions the
  bound variable `0`). Safety is checked where constants are typed, as in Lean's kernel, and is
  not re-checked at projections. -/
  | projDF {Γ tn indLps indTy nP nI nN allNms isRec isRefl uInd ctorNm ctorLps ctorTy nF uCtor
            i ls params indices s₁ s₂ structLvl fieldLvl fieldTy}
      {rTys stepDoms stepBodies : List RawExpr}
      {stepLvls : List KLevel} {stepNms : List KName} {stepBis : List BinderInfo}
      {finalLvl finalNm finalBody finalBi} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indLps indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy tn 0 nP nF uCtor) →
      i < nF →
      params.length = nP →
      indices.length = nI →
      ls.length = indLps.length →
      ls.length = ctorLps.length →
      (∀ l ∈ ls, Level.paramsInScope ps l = true) →
      exprLevelsInScope ctorLps ctorTy = true →
      TypedDefEq ext pg E eqs ps safety Γ
        (RawExpr.mkAppList (.const tn ls) (params ++ indices))
        (RawExpr.mkAppList (.const tn ls) (params ++ indices))
        (.sort structLvl) →
      TypedDefEq ext pg E eqs ps safety Γ s₁ s₂
        (RawExpr.mkAppList (.const tn ls) (params ++ indices)) →
      rTys.length = nP + i + 1 →
      stepLvls.length = nP + i →
      stepNms.length = nP + i →
      stepDoms.length = nP + i →
      stepBodies.length = nP + i →
      stepBis.length = nP + i →
      rTys[0]? = some (substLevelsRaw ctorLps ls ctorTy) →
      (∀ k : Fin (nP + i),
        TypedDefEq ext pg E eqs ps safety Γ
          (rTys.getD k.val (.sort .zero))
          (.forallE (stepNms.getD k.val an) (stepDoms.getD k.val (.sort .zero))
            (stepBodies.getD k.val (.sort .zero)) (stepBis.getD k.val biD))
          (.sort (stepLvls.getD k.val .zero))) →
      (∀ k : Fin (nP + i),
        rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst1
          ((params ++ (List.range i).map (fun j => RawExpr.proj tn j s₁)).getD k.val (.sort .zero)) 0)) →
      (∀ k : Fin (nP + i),
        nP ≤ k.val → ¬ projStructNeverProp pg structLvl →
        (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
        TypedDefEq ext pg E eqs ps safety Γ
          (stepDoms.getD k.val (.sort .zero)) (stepDoms.getD k.val (.sort .zero)) (.sort .zero)) →
      TypedDefEq ext pg E eqs ps safety Γ
        (rTys.getD (nP + i) (.sort .zero))
        (.forallE finalNm fieldTy finalBody finalBi)
        (.sort finalLvl) →
      TypedDefEq ext pg E eqs ps safety Γ fieldTy fieldTy (.sort fieldLvl) →
      projFieldAllowed pg structLvl fieldLvl →
      TypedDefEq ext pg E eqs ps safety Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy
  | projBeta {Γ tn indLps indTy nP nI nN allNms isRec isRefl uInd ctorNm ctorLps ctorTy nF uCtor
              i ls args fieldTy val} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indLps indTy nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy tn 0 nP nF uCtor) →
      i < nF →
      args.length = nP + nF →
      args[nP + i]? = some val →
      TypedDefEq ext pg E eqs ps safety Γ
        (.proj tn i (RawExpr.mkAppList (.const ctorNm ls) args))
        (.proj tn i (RawExpr.mkAppList (.const ctorNm ls) args))
        fieldTy →
      TypedDefEq ext pg E eqs ps safety Γ val val fieldTy →
      TypedDefEq ext pg E eqs ps safety Γ
        (.proj tn i (RawExpr.mkAppList (.const ctorNm ls) args))
        val fieldTy
  /-- Structure eta, as the kernel's definitional equality states it: for an inductive type with
  exactly one constructor, no indices and no recursive occurrence in its block, a term `e` of the
  type applied to its parameters is the constructor applied to those parameters and to the
  projections of `e`: `e ≡ C.{ls} params (e.0) … (e.(n-1)) : T.{ls} params`, where `n` is the
  constructor's number of fields. Both sides are typed by the premises, and the sort of the type is
  not restricted. lean4lean's theory has no projections and states structure eta with projections
  defined by the recursor, so the correspondence of this rule to lean4lean depends on a translation
  of projections there, which is an open question. -/
  | structEta {Γ tn indLps indTy nP nN allNms isRefl uInd ctorNm ctorLps ctorTy nF uCtor
               ls params e} :
      ext = true →
      E.lookup tn = some (.inductInfo tn indLps indTy nP 0 nN allNms [ctorNm] false isRefl uInd) →
      E.lookup ctorNm = some (.ctorInfo ctorNm ctorLps ctorTy tn 0 nP nF uCtor) →
      params.length = nP →
      TypedDefEq ext pg E eqs ps safety Γ e e (RawExpr.mkAppList (.const tn ls) params) →
      TypedDefEq ext pg E eqs ps safety Γ
        (RawExpr.mkAppList (.const ctorNm ls)
          (params ++ (List.range nF).map (fun j => RawExpr.proj tn j e)))
        (RawExpr.mkAppList (.const ctorNm ls)
          (params ++ (List.range nF).map (fun j => RawExpr.proj tn j e)))
        (RawExpr.mkAppList (.const tn ls) params) →
      TypedDefEq ext pg E eqs ps safety Γ e
        (RawExpr.mkAppList (.const ctorNm ls)
          (params ++ (List.range nF).map (fun j => RawExpr.proj tn j e)))
        (RawExpr.mkAppList (.const tn ls) params)

/-- Typed inhabitation is the diagonal of `TypedDefEq`. -/
abbrev TypedHasType (ext : Bool) (pg : ProjGuardPolicy)
    (E : RawEnv) (eqs : RawDefEq → Prop) (ps : List KName) (safety : Safety)
    (Γ : List RawLocalDecl) (e A : RawExpr) : Prop :=
  TypedDefEq ext pg E eqs ps safety Γ e e A

/-- **Derived K-rule:** for any `Prop`-sorted inductive type family `indNm ls indArgs : Sort 0`,
any major premise `major` is definitionally equal to a 0-field constructor application
`ctorNm ls (indArgs.take nP)` of the same type directly by `proofIrrel` (holds for both
`ext = false` and `ext = true` without a separate primitive rule). -/
theorem TypedDefEq.kLike {ext pg E eqs ps safety Γ indNm ctorNm ls indArgs nP major}
    (hprop : TypedHasType ext pg E eqs ps safety Γ
      (RawExpr.mkAppList (.const indNm ls) indArgs) (.sort .zero))
    (hmajor : TypedHasType ext pg E eqs ps safety Γ
      major (RawExpr.mkAppList (.const indNm ls) indArgs))
    (hctor : TypedHasType ext pg E eqs ps safety Γ
      (RawExpr.mkAppList (.const ctorNm ls) (indArgs.take nP))
      (RawExpr.mkAppList (.const indNm ls) indArgs)) :
    TypedDefEq ext pg E eqs ps safety Γ
      major (RawExpr.mkAppList (.const ctorNm ls) (indArgs.take nP))
      (RawExpr.mkAppList (.const indNm ls) indArgs) :=
  .proofIrrel hprop hmajor hctor

/-- Core derivations (`ext = false`) embed monotonically into extended derivations (`ext = true`). -/
theorem TypedDefEq.toExt {pg E eqs ps safety Γ e₁ e₂ A}
    (H : TypedDefEq false pg E eqs ps safety Γ e₁ e₂ A) :
    TypedDefEq true pg E eqs ps safety Γ e₁ e₂ A := by
  induction H with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF h1 h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta h1 h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 => exact .extra h1 h2 h3 h4 h5 h6
  | bvarZeta h | letDF h | zeta h | natLitDF h
  | strLitDF h | quotLiftBeta h | projDF h | projBeta h | structEta h => cases h

/-! ## 5. Environment Simulation & Sorry-Free Erasure into `Lean4Lean.VEnv.IsDefEq` -/

/-- Simulation relation linking a `RawEnv` + equation set `eqs` (under `safety`)
to a `Lean4Lean.VEnv`. -/
structure EnvSim (E : RawEnv) (eqs : RawDefEq → Prop) (safety : Safety) (venv : VEnv) : Prop where
  const_sim : ∀ {c ci}, E.lookup c = some ci → constAllowed safety ci →
    ∃ vty, rawToVExpr ci.levelParams ci.type = some vty ∧
      venv.constants (kNameToName c) = some ⟨ci.levelParams.length, vty⟩
  delta_sim : ∀ {c ci val}, E.lookup c = some ci → constAllowed safety ci →
    ci.deltaValue? = some val →
    ∃ vty vval,
      rawToVExpr ci.levelParams ci.type = some vty ∧
      rawToVExpr ci.levelParams val = some vval ∧
      venv.defeqs ⟨ci.levelParams.length,
        .const (kNameToName c) (VLevel.params ci.levelParams.length), vval, vty⟩
  extra_sim : ∀ {df}, eqs df →
    ∃ vlhs vrhs vty,
      rawToVExpr df.lparams df.lhs = some vlhs ∧
      rawToVExpr df.lparams df.rhs = some vrhs ∧
      rawToVExpr df.lparams df.type = some vty ∧
      venv.defeqs ⟨df.lparams.length, vlhs, vrhs, vty⟩

theorem EnvSim.empty (safety : Safety) : EnvSim RawEnv.empty (fun _ => False) safety VEnv.empty where
  const_sim h := by cases h
  delta_sim h := by cases h
  extra_sim h := h.elim

private theorem map_inst_params {n : Nat} {ls : List VLevel} (h : ls.length = n) :
    (VLevel.params n).map (VLevel.inst ls) = ls :=
  VLevel.inst_map_id h

/-- **Main Erasure Theorem:** every core `TypedDefEq false` derivation over a `cdecl` context
translates directly (with zero `sorry`s and zero open metatheory assumptions) into a
`Lean4Lean.VEnv.IsDefEq` derivation in any simulating `venv : VEnv`. -/
theorem TypedDefEq.toLean4Lean {pg E eqs ps safety venv}
    (hsim : EnvSim E eqs safety venv)
    {Γ : List RawLocalDecl} {e₁ e₂ A : RawExpr}
    (H : TypedDefEq false pg E eqs ps safety Γ e₁ e₂ A) :
    ∀ {vΓ : List VExpr}, ctxToVEnv ps Γ = some vΓ →
      ∃ ve₁ ve₂ vA : VExpr,
        rawToVExpr ps e₁ = some ve₁ ∧
        rawToVExpr ps e₂ = some ve₂ ∧
        rawToVExpr ps A = some vA ∧
        venv.IsDefEq ps.length vΓ ve₁ ve₂ vA := by
  induction H with
  | bvar hl =>
    intro vΓ hctx
    obtain ⟨vty, hvty, hlk⟩ := hl.toLean4Lean hctx
    exact ⟨_, _, vty, rfl, rfl, hvty, .bvar hlk⟩
  | symm _ ih =>
    intro vΓ hctx
    obtain ⟨v1, v2, vA, h1, h2, hA, hd⟩ := ih hctx
    exact ⟨v2, v1, vA, h2, h1, hA, .symm hd⟩
  | trans _ _ ih1 ih2 =>
    intro vΓ hctx
    obtain ⟨v1, v2, vA, h1, h2, hA, hd1⟩ := ih1 hctx
    obtain ⟨v2', v3, vA', h2', h3, hA', hd2⟩ := ih2 hctx
    rw [h2] at h2'; cases h2'
    rw [hA] at hA'; cases hA'
    exact ⟨v1, v3, vA, h1, h3, hA, .trans hd1 hd2⟩
  | sortDF hl hl' heqv =>
    intro vΓ _
    exact ⟨_, _, _, rfl, rfl, rfl,
      .sortDF (kLevelToVLevel_wf hl) (kLevelToVLevel_wf hl') (kLevelToVLevel_semEq heqv)⟩
  | @constDF _ c ci ls ls' hc hall hscope hls hls' hlen hfa =>
    intro vΓ _
    obtain ⟨vty, hvty, hvc⟩ := hsim.const_sim hc hall
    have hsub := rawToVExpr_substLevelsRaw (qps := ps) hlen hscope hvty
    refine ⟨_, _, _, rfl, rfl, hsub, .constDF hvc ?_ ?_ (by simp [hlen]) (kLevelToVLevel_list_semEq hfa)⟩
    · intro l hl
      obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl
      exact kLevelToVLevel_wf (hls kl hkl)
    · intro l hl
      obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl
      exact kLevelToVLevel_wf (hls' kl hkl)
  | @appDF _ _ _ _ _ _ _ A B _ _ ihf iha =>
    intro vΓ hctx
    obtain ⟨vf, vf', vpi, hf, hf', hpi, hdf⟩ := ihf hctx
    obtain ⟨va, va', vA, ha, ha', hA, hda⟩ := iha hctx
    simp only [rawToVExpr, bind, Option.bind, pure] at hpi
    cases hAt : rawToVExpr ps A with
    | none => simp [hAt] at hpi
    | some vA' =>
      cases hBt : rawToVExpr ps B with
      | none => simp [hAt, hBt] at hpi
      | some vB =>
        simp only [hAt, hBt, Option.some.injEq] at hpi; subst hpi
        rw [hA] at hAt; cases hAt
        exact ⟨.app vf va, .app vf' va', vB.inst va,
          by simp [rawToVExpr, hf, ha],
          by simp [rawToVExpr, hf', ha'],
          rawToVExpr_inst1 ps _ va ha B 0 vB hBt,
          .appDF hdf hda⟩
  | @lamDF Γ' _ _ _ _ A _ _ _ _ _ _ _ ihA ihb =>
    intro vΓ hctx
    obtain ⟨vA, vA', vs, hA, hA', hs, hdA⟩ := ihA hctx
    simp only [rawToVExpr, Option.some.injEq] at hs; subst hs
    have hctx' : ctxToVEnv ps (.cdecl A :: Γ') = some (vA :: vΓ) := by
      simp [ctxToVEnv, hA, hctx]
    obtain ⟨vb, vb', vB, hb, hb', hB, hdb⟩ := ihb hctx'
    exact ⟨.lam vA vb, .lam vA' vb', .forallE vA vB,
      by simp [rawToVExpr, hA, hb],
      by simp [rawToVExpr, hA', hb'],
      by simp [rawToVExpr, hA, hB],
      .lamDF hdA hdb⟩
  | @forallEDF Γ' _ _ _ _ A _ _ _ _ _ _ _ ihA ihB =>
    intro vΓ hctx
    obtain ⟨vA, vA', vsu, hA, hA', hsu, hdA⟩ := ihA hctx
    simp only [rawToVExpr, Option.some.injEq] at hsu; subst hsu
    have hctx' : ctxToVEnv ps (.cdecl A :: Γ') = some (vA :: vΓ) := by
      simp [ctxToVEnv, hA, hctx]
    obtain ⟨vB, vB', vsv, hB, hB', hsv, hdB⟩ := ihB hctx'
    simp only [rawToVExpr, Option.some.injEq] at hsv; subst hsv
    exact ⟨.forallE vA vB, .forallE vA' vB', .sort (.imax _ _),
      by simp [rawToVExpr, hA, hB],
      by simp [rawToVExpr, hA', hB'],
      rfl,
      .forallEDF hdA hdB⟩
  | defeqDF _ _ ihAB ihe =>
    intro vΓ hctx
    obtain ⟨vA, vB, vs, hA, hB, hs, hdAB⟩ := ihAB hctx
    simp only [rawToVExpr, Option.some.injEq] at hs; subst hs
    obtain ⟨v1, v2, vA', h1, h2, hA', hde⟩ := ihe hctx
    rw [hA] at hA'; cases hA'
    exact ⟨v1, v2, vB, h1, h2, hB, .defeqDF hdAB hde⟩
  | @beta Γ' _ _ A e e' B _ _ ihe iha =>
    intro vΓ hctx
    obtain ⟨va, va', vA, ha, ha', hA, hda⟩ := iha hctx
    rw [ha] at ha'; cases ha'
    have hctx' : ctxToVEnv ps (.cdecl A :: Γ') = some (vA :: vΓ) := by
      simp [ctxToVEnv, hA, hctx]
    obtain ⟨ve, ve', vB, he, he', hB, hde⟩ := ihe hctx'
    rw [he] at he'; cases he'
    exact ⟨.app (.lam vA ve) va, ve.inst va, vB.inst va,
      by simp [rawToVExpr, hA, he, ha],
      rawToVExpr_inst1 ps e' va ha e 0 ve he,
      rawToVExpr_inst1 ps e' va ha B 0 vB hB,
      .beta hde hda⟩
  | @eta _ _ _ A B e _ ihe =>
    intro vΓ hctx
    obtain ⟨ve, ve', vpi, he, he', hpi, hde⟩ := ihe hctx
    rw [he] at he'; cases he'
    simp only [rawToVExpr, bind, Option.bind, pure] at hpi
    cases hAt : rawToVExpr ps A with
    | none => simp [hAt] at hpi
    | some vA =>
      cases hBt : rawToVExpr ps B with
      | none => simp [hAt, hBt] at hpi
      | some vB =>
        simp only [hAt, hBt, Option.some.injEq] at hpi; subst hpi
        exact ⟨.lam vA (.app ve.lift (.bvar 0)), ve, .forallE vA vB,
          by simp [rawToVExpr, hAt, rawToVExpr_lift ps 1 e 0 ve he],
          he,
          by simp [rawToVExpr, hAt, hBt],
          .eta hde⟩
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    intro vΓ hctx
    obtain ⟨vp, vp', vs, hp, hp', hs, hdp⟩ := ihp hctx
    rw [hp] at hp'; cases hp'
    simp only [rawToVExpr, kLevelToVLevel, Option.some.injEq] at hs; subst hs
    obtain ⟨v1, v1', vp1, h1, h1', hp1, hd1⟩ := ih1 hctx
    rw [h1] at h1'; cases h1'
    obtain ⟨v2, v2', vp2, h2, h2', hp2, hd2⟩ := ih2 hctx
    rw [h2] at h2'; cases h2'
    rw [hp] at hp1 hp2; cases hp1; cases hp2
    exact ⟨v1, v2, vp, h1, h2, hp, .proofIrrel hdp hd1 hd2⟩
  | @delta _ c ci val ls hc hall hdv hst hsv hls hlen =>
    intro vΓ _
    obtain ⟨vty, vval, hvty, hvval, hvdf⟩ := hsim.delta_sim hc hall hdv
    have hsubT := rawToVExpr_substLevelsRaw (qps := ps) hlen hst hvty
    have hsubV := rawToVExpr_substLevelsRaw (qps := ps) hlen hsv hvval
    have hlwf : ∀ l ∈ ls.map (kLevelToVLevel ps), l.WF ps.length := fun l hl => by
      obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl
      exact kLevelToVLevel_wf (hls kl hkl)
    have hex := VEnv.IsDefEq.extra (Γ := vΓ) hvdf hlwf (by simp [hlen])
    have hlhs : (VExpr.const (kNameToName c) (VLevel.params ci.levelParams.length)).instL
        (ls.map (kLevelToVLevel ps)) = .const (kNameToName c) (ls.map (kLevelToVLevel ps)) := by
      simp only [VExpr.instL]
      rw [map_inst_params (by simp [hlen])]
    rw [hlhs] at hex
    exact ⟨_, _, _, rfl, hsubV, hsubT, hex⟩
  | @extra _ df ls hdf hsl hsr hst hls hlen =>
    intro vΓ _
    obtain ⟨vl, vr, vt, hvl, hvr, hvt, hvdf⟩ := hsim.extra_sim hdf
    have hlwf : ∀ l ∈ ls.map (kLevelToVLevel ps), l.WF ps.length := fun l hl => by
      obtain ⟨kl, hkl, rfl⟩ := List.mem_map.mp hl
      exact kLevelToVLevel_wf (hls kl hkl)
    exact ⟨_, _, _,
      rawToVExpr_substLevelsRaw (qps := ps) hlen hsl hvl,
      rawToVExpr_substLevelsRaw (qps := ps) hlen hsr hvr,
      rawToVExpr_substLevelsRaw (qps := ps) hlen hst hvt,
      .extra hvdf hlwf (by simp [hlen])⟩
  | bvarZeta h | letDF h | zeta h | natLitDF h
  | strLitDF h | quotLiftBeta h | projDF h | projBeta h | structEta h => cases h

/-! ## 6. Inductive Block Witness & Typed Environment Declarations -/

/-- Witness tying a `RawEnv` inductive block extension directly to a well-formed
`Lean4Lean.VInductDecl` (validated by `VInductDecl.WF` and `VEnv.addInduct_WF`). -/
structure InductiveBlockWitness (venv : VEnv) (lparams : List KName) (added : List RawConstInfo) where
  vdecl : VInductDecl
  venv' : VEnv
  uvars_eq : vdecl.uvars = lparams.length
  wf : vdecl.WF venv
  installed : venv.addInduct vdecl = some venv'
  constants_match : ∀ ci ∈ added,
    ∃ vty, rawToVExpr ci.levelParams ci.type = some vty ∧
      venv'.constants (kNameToName ci.name) = some ⟨ci.levelParams.length, vty⟩

/-- Single well-typed declaration step respecting `KAxiomPolicy`, `Safety`, exact 4-step
`Quot` schemas, reserved quotient names, `Prop`-only theorems, and `VInductDecl.WF`. -/
inductive TypedDeclStep (ext : Bool) (pg : ProjGuardPolicy) (policy : KAxiomPolicy) :
    (RawEnv × (RawDefEq → Prop)) → (RawEnv × (RawDefEq → Prop)) → Prop where
  | addAxiom {E eqs} (nm : KName) (lps : List KName) (ty : RawExpr) (isUnsafe : Bool) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hdist : lps.Nodup)
      (hpol : axiomAllowed policy nm isUnsafe)
      (hscope : exprLevelsInScope lps ty = true)
      (hty : TypedHasType ext pg E eqs lps (if isUnsafe then .unsafe_ else .safe) [] ty (.sort u)) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.axiomInfo nm lps ty isUnsafe), eqs)
  | addDef {E eqs} (nm : KName) (lps : List KName) (ty val : RawExpr) (s : Safety) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hnotq : KName.isQuotFamily nm = false)
      (hdist : lps.Nodup)
      (hpol : (s = .unsafe_ → policy.allowUnsafe = true) ∧
              (s = .partial_ → policy.allowPartial = true))
      (hscopeT : exprLevelsInScope lps ty = true)
      (hscopeV : exprLevelsInScope lps val = true)
      (hty : TypedHasType ext pg E eqs lps s [] ty (.sort u))
      (hval : TypedHasType ext pg E eqs lps s [] val ty) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.defnInfo nm lps ty val s), eqs)
  | addThm {E eqs} (nm : KName) (lps : List KName) (ty val : RawExpr) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hnotq : KName.isQuotFamily nm = false)
      (hdist : lps.Nodup)
      (hscopeT : exprLevelsInScope lps ty = true)
      (hscopeV : exprLevelsInScope lps val = true)
      (hty : TypedHasType ext pg E eqs lps .safe [] ty (.sort u))
      (hprop : Level.SemEq u .zero)
      (hval : TypedHasType ext pg E eqs lps .safe [] val ty) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.thmInfo nm lps ty val), eqs)
  | addOpaque {E eqs} (nm : KName) (lps : List KName) (ty val : RawExpr) (isUnsafe : Bool) (u : KLevel)
      (hfresh : E.lookup nm = none)
      (hnotq : KName.isQuotFamily nm = false)
      (hdist : lps.Nodup)
      (hpol : isUnsafe = true → policy.allowUnsafe = true)
      (hscopeT : exprLevelsInScope lps ty = true)
      (hty : TypedHasType ext pg E eqs lps (if isUnsafe then .unsafe_ else .safe) [] ty (.sort u))
      (hval : TypedHasType ext pg E eqs lps (if isUnsafe then .unsafe_ else .safe) [] val ty) :
      TypedDeclStep ext pg policy (E, eqs) (E.extend (.opaqueInfo nm lps ty val isUnsafe), eqs)
  | addQuotType {E eqs} (u : KName) (ty : RawExpr)
      (hfresh : E.lookup KName.quotName = none)
      (heq : EqInstalled E)
      (hsig : RawAlphaEq ty (canonicalQuotType u)) :
      TypedDeclStep ext pg policy (E, eqs)
        (E.extend (.quotInfo KName.quotName [u] ty .type), eqs)
  | addQuotMk {E eqs} (u : KName) (ty : RawExpr)
      (hfresh : E.lookup KName.quotMkName = none)
      (hprev : ∃ ci, E.lookup KName.quotName = some ci)
      (heq : EqInstalled E)
      (hsig : RawAlphaEq ty (canonicalQuotMkType u)) :
      TypedDeclStep ext pg policy (E, eqs)
        (E.extend (.quotInfo KName.quotMkName [u] ty .ctor), eqs)
  | addQuotLift {E eqs} (u v : KName) (ty : RawExpr)
      (hfresh : E.lookup KName.quotLiftName = none)
      (hdist : u ≠ v)
      (hprev : ∃ ci, E.lookup KName.quotMkName = some ci)
      (heq : EqInstalled E)
      (hsig : RawAlphaEq ty (canonicalQuotLiftType u v)) :
      TypedDeclStep ext pg policy (E, eqs)
        (E.extend (.quotInfo KName.quotLiftName [u, v] ty .lift), eqs)
  | addQuotInd {E eqs} (u : KName) (ty : RawExpr)
      (hfresh : E.lookup KName.quotIndName = none)
      (hprev : ∃ ci, E.lookup KName.quotLiftName = some ci)
      (heq : EqInstalled E)
      (hsig : RawAlphaEq ty (canonicalQuotIndType u)) :
      TypedDeclStep ext pg policy (E, eqs)
        ({ (E.extend (.quotInfo KName.quotIndName [u] ty .ind)) with quotInit := true }, eqs)
  | addInductive {E eqs eqs'} (lps : List KName) (isUnsafe : Bool) (added : List RawConstInfo)
      (venv : VEnv)
      (hnonempty : added ≠ [])
      (hdistParams : lps.Nodup)
      (hpol : isUnsafe = true → policy.allowUnsafe = true)
      (hnotq : ∀ ci ∈ added, KName.isQuotFamily ci.name = false)
      (hkind : ∀ ci ∈ added, isInductiveBlockMember ci)
      (hfresh : ∀ ci ∈ added, E.lookup ci.name = none)
      (hdist : (added.map RawConstInfo.name).Nodup)
      (hsim : EnvSim E eqs (if isUnsafe then .unsafe_ else .safe) venv)
      (hwit : InductiveBlockWitness venv lps added)
      (heqs : ∀ df, eqs' df → eqs df ∨
        (∃ vl vr vt,
          rawToVExpr df.lparams df.lhs = some vl ∧
          rawToVExpr df.lparams df.rhs = some vr ∧
          rawToVExpr df.lparams df.type = some vt ∧
          hwit.venv'.defeqs ⟨df.lparams.length, vl, vr, vt⟩)) :
      TypedDeclStep ext pg policy (E, eqs) (added.foldl RawEnv.extend E, eqs')

/-- Multi-step well-typed environment extension. -/
inductive TypedEnvExt (ext : Bool) (pg : ProjGuardPolicy) (policy : KAxiomPolicy) :
    (RawEnv × (RawDefEq → Prop)) → (RawEnv × (RawDefEq → Prop)) → Prop where
  | refl (st) : TypedEnvExt ext pg policy st st
  | step {s₁ s₂ s₃} :
      TypedEnvExt ext pg policy s₁ s₂ →
      TypedDeclStep ext pg policy s₂ s₃ →
      TypedEnvExt ext pg policy s₁ s₃

/-- Impredicative `False := ∀ (p : Sort 0), p` in `RawExpr`. -/
def rawFalse : RawExpr := .forallE an (.sort .zero) (.bvar 0) biD

theorem rawToVExpr_rawFalse (ps : List KName) :
    rawToVExpr ps rawFalse = some (.forallE (.sort .zero) (.bvar 0)) := rfl

/-! ## 7. Positive & Negative Controls -/

/-- **Positive control:** polymorphic `Prop` identity `λ (p : Prop) (x : p), x` is well-typed
in `RawEnv.empty` and erases directly into `VEnv.empty.HasType`. -/
theorem positive_control_prop_id (pg : ProjGuardPolicy) :
    TypedHasType false pg RawEnv.empty (fun _ => False) [] .safe []
      (.lam an (.sort .zero) (.lam an (.bvar 0) (.bvar 0) biD) biD)
      (.forallE an (.sort .zero) (.forallE an (.bvar 0) (.bvar 1) biD) biD) := by
  refine .lamDF (.sortDF rfl rfl (fun _ => rfl)) ?_
  exact .lamDF (.bvar .zeroC) (.bvar .zeroC)

private theorem lookup_extend_cases {E : RawEnv} {a ci : RawConstInfo} {nm : KName}
    (h : (E.extend a).lookup nm = some ci) : ci = a ∨ E.lookup nm = some ci := by
  change (if (nm == a.name) = true then some a else E.lookup nm) = some ci at h
  by_cases he : (nm == a.name) = true
  · simp [he] at h; exact Or.inl h.symm
  · simp [he] at h; exact Or.inr h

private theorem lookup_foldl_extend_indBlock {added : List RawConstInfo} {E : RawEnv}
    (hkind : ∀ ci ∈ added, isInductiveBlockMember ci)
    {nm : KName} {ci : RawConstInfo}
    (hE : ∀ c, E.lookup nm = some c → isInductiveBlockMember c)
    (hlk : (added.foldl RawEnv.extend E).lookup nm = some ci) :
    isInductiveBlockMember ci := by
  induction added generalizing E with
  | nil => exact hE ci hlk
  | cons a rest ih =>
    apply ih (fun c hc => hkind c (List.mem_cons_of_mem a hc))
    · intro c hc
      rcases lookup_extend_cases hc with rfl | hprev
      · exact hkind a List.mem_cons_self
      · exact hE c hprev
    · exact hlk

/-- **Negative control 1:** an empty axiom whitelist rejects admitting `axiom boom : rawFalse`. -/
theorem negative_control_empty_whitelist_rejects_axiom (ext : Bool) (pg : ProjGuardPolicy)
    (h : TypedDeclStep ext pg { allowUnsafe := false, allowPartial := false, allowedAxioms := some [] }
      (RawEnv.empty, fun _ => False)
      (RawEnv.empty.extend (.axiomInfo (KName.mkSimple "boom") [] rawFalse false), fun _ => False)) :
    False := by
  let target : RawEnv × (RawDefEq → Prop) :=
    (RawEnv.empty.extend (.axiomInfo (KName.mkSimple "boom") [] rawFalse false), fun _ => False)
  change TypedDeclStep ext pg _ (RawEnv.empty, fun _ => False) target at h
  generalize ht : target = st' at h
  have hboom : st'.1.lookup (KName.mkSimple "boom") =
      some (.axiomInfo (KName.mkSimple "boom") [] rawFalse false) := by
    rw [← ht]
    simp [target, RawEnv.extend, RawConstInfo.name]
  cases h with
  | addAxiom _ _ _ _ _ _ _ hpol => exact List.not_mem_nil hpol.2.2
  | addDef => rcases lookup_extend_cases hboom with hc | hc <;> cases hc
  | addThm => rcases lookup_extend_cases hboom with hc | hc <;> cases hc
  | addOpaque => rcases lookup_extend_cases hboom with hc | hc <;> cases hc
  | addQuotType => rcases lookup_extend_cases hboom with hc | hc <;> cases hc
  | addQuotMk => rcases lookup_extend_cases hboom with hc | hc <;> cases hc
  | addQuotLift => rcases lookup_extend_cases hboom with hc | hc <;> cases hc
  | addQuotInd =>
    dsimp only at hboom
    rcases lookup_extend_cases hboom with hc | hc <;> cases hc
  | addInductive _ _ _ _ _ _ _ _ hkind =>
    exact lookup_foldl_extend_indBlock hkind (fun _ hc => by cases hc) hboom

/-- **Negative control 2:** `constAllowed` rejects `unsafe` constants inside `partial` definitions
(and rejects both `unsafe` and `partial` constants inside `safe` checking). -/
theorem negative_control_safety_isolation :
    (¬ constAllowed .partial_ (.axiomInfo (KName.mkSimple "u") [] rawFalse true)) ∧
    (¬ constAllowed .safe (.defnInfo (KName.mkSimple "p") [] rawFalse rawFalse .partial_)) ∧
    (¬ constAllowed .safe (.axiomInfo (KName.mkSimple "u") [] rawFalse true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h.1 rfl
  · intro h; exact h.2 rfl rfl
  · intro h; cases h.1 rfl

/-- **Negative control 3:** `Quot` family names cannot be spoofed as user axioms. -/
theorem negative_control_quot_reserved :
    ¬ axiomAllowed {} KName.quotName false ∧
    ¬ axiomAllowed {} KName.quotMkName false ∧
    ¬ axiomAllowed {} KName.quotLiftName false ∧
    ¬ axiomAllowed {} KName.quotIndName false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; have hq := h.1;
     simp [KName.isQuotFamily, KName.quotName, KName.quotMkName,
           KName.quotLiftName, KName.quotIndName] at hq)

/-- **Negative control 4:** `thm` in `Sort 1` (`Type 0`) is rejected (`1 ≠ 0`). -/
theorem negative_control_thm_not_in_type :
    ¬ Level.SemEq (.succ .zero) .zero := by
  intro h
  have := h (fun _ => 0)
  simp [Level.eval] at this

/-! ### Projections: the dependence test and the structures `projDF` covers -/

/-- **Dependence test, negative control:** below a field binder, the body `x₁ x₂` (indices `1`
and `2`) mentions only context variables, so the rest of the telescope does not depend on the
field. Instantiating the binder still changes it, for every argument, because instantiation
lowers every loose index above `0`: a test by instantiation calls it dependent. -/
theorem control_hasLooseBVar_context_only :
    (RawExpr.app (.bvar 1) (.bvar 2)).hasLooseBVar 0 = false ∧
    ∀ x, (RawExpr.app (.bvar 1) (.bvar 2)).inst1 x 0 ≠ .app (.bvar 1) (.bvar 2) := by
  refine ⟨rfl, fun x h => ?_⟩
  have hx : (RawExpr.app (.bvar 1) (.bvar 2)).inst1 x 0 = .app (.bvar 0) (.bvar 1) := rfl
  rw [hx] at h
  simp at h

/-- **Dependence test, positive control:** a body that mentions the field (index `0`) depends
on it. -/
theorem control_hasLooseBVar_field :
    (RawExpr.app (.bvar 0) (.bvar 1)).hasLooseBVar 0 = true := rfl

namespace ProjControl

def kW : KName := KName.mkSimple "W"
def kWmk : KName := KName.mkStr2 "W" "mk"
def kS : KName := KName.mkSimple "S"
def kSmk : KName := KName.mkStr2 "S" "mk"

/-- `W : Prop → Type`. -/
def wTy : RawExpr := .forallE an (.sort .zero) (.sort (.succ .zero)) biD

/-- `W.mk : (p : Prop) → W p → W p`: one constructor, recursive in its second field, with one
index. -/
def wMkTy : RawExpr :=
  .forallE an (.sort .zero)
    (.forallE an (.app (.const kW []) (.bvar 0)) (.app (.const kW []) (.bvar 1)) biD) biD

/-- `S : Prop → Prop`. -/
def sTy : RawExpr := .forallE an (.sort .zero) (.sort .zero) biD

/-- `S.mk : (P : Prop) → Type → P → S P`: a proposition with one parameter whose first field is
not a proposition. -/
def sMkTy : RawExpr :=
  .forallE an (.sort .zero)
    (.forallE an (.sort (.succ .zero))
      (.forallE an (.bvar 1) (.app (.const kS []) (.bvar 2)) biD) biD) biD

def wInfo : RawConstInfo := .inductInfo kW [] wTy 0 1 0 [kW] [kWmk] true false false
def wMkInfo : RawConstInfo := .ctorInfo kWmk [] wMkTy kW 0 0 2 false
def sInfo : RawConstInfo := .inductInfo kS [] sTy 1 0 0 [kS] [kSmk] false false false
def sMkInfo : RawConstInfo := .ctorInfo kSmk [] sMkTy kS 0 1 2 false

def projEnv : RawEnv :=
  (((RawEnv.empty.extend wInfo).extend wMkInfo).extend sInfo).extend sMkInfo

theorem projEnv_W : projEnv.lookup kW = some wInfo := by
  simp [projEnv, RawEnv.extend, RawEnv.empty, wInfo, wMkInfo, sInfo, sMkInfo, RawConstInfo.name,
    kW, kWmk, kS, kSmk, KName.mkSimple, KName.mkStr2]

theorem projEnv_Wmk : projEnv.lookup kWmk = some wMkInfo := by
  simp [projEnv, RawEnv.extend, RawEnv.empty, wInfo, wMkInfo, sInfo, sMkInfo, RawConstInfo.name,
    kW, kWmk, kS, kSmk, KName.mkSimple, KName.mkStr2]

theorem projEnv_S : projEnv.lookup kS = some sInfo := by
  simp [projEnv, RawEnv.extend, RawEnv.empty, wInfo, wMkInfo, sInfo, sMkInfo, RawConstInfo.name,
    kW, kWmk, kS, kSmk, KName.mkSimple, KName.mkStr2]

theorem projEnv_Smk : projEnv.lookup kSmk = some sMkInfo := by
  simp [projEnv, RawEnv.extend, RawEnv.empty, wInfo, wMkInfo, sInfo, sMkInfo, RawConstInfo.name,
    kW, kWmk, kS, kSmk, KName.mkSimple, KName.mkStr2]

/-- `W a : Type` for every `a : Prop` that is a local variable. -/
theorem appW_typed (pg : ProjGuardPolicy) {Δ : List RawLocalDecl} {j : Nat}
    (hj : LocalTyLookup Δ j (.sort .zero)) :
    TypedHasType true pg projEnv (fun _ => False) [] .safe Δ (.app (.const kW []) (.bvar j))
      (.sort (.succ .zero)) :=
  .appDF (A := .sort .zero) (B := .sort (.succ .zero)) (n := an) (bi := biD)
    (.constDF (ls := []) (ls' := []) projEnv_W
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl
      (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil)
    (.bvar hj)

/-- `S a : Prop` for every `a : Prop` that is a local variable. -/
theorem appS_typed (pg : ProjGuardPolicy) {Δ : List RawLocalDecl} {j : Nat}
    (hj : LocalTyLookup Δ j (.sort .zero)) :
    TypedHasType true pg projEnv (fun _ => False) [] .safe Δ (.app (.const kS []) (.bvar j))
      (.sort .zero) :=
  .appDF (A := .sort .zero) (B := .sort .zero) (n := an) (bi := biD)
    (.constDF (ls := []) (ls' := []) projEnv_S
      ⟨fun h => (by cases h), fun h => (by cases h)⟩ rfl
      (fun _ h => by cases h) (fun _ h => by cases h) rfl .nil)
    (.bvar hj)

/-- **Projection from a recursive structure with an index**, derived with `projDF`: in the
context `q : Prop, x : W q`, the first field `x.1 : Prop`. The structure's type `W q` has no
parameter and the index `q`; the constructor is recursive. -/
theorem proj_recursive_indexed (pg : ProjGuardPolicy) :
    TypedHasType true pg projEnv (fun _ => False) [] .safe
      [.cdecl (.app (.const kW []) (.bvar 0)), .cdecl (.sort .zero)]
      (.proj kW 0 (.bvar 0)) (.sort .zero) := by
  have hq : LocalTyLookup [.cdecl (.app (.const kW []) (.bvar 0)), .cdecl (.sort .zero)] 1
      (.sort .zero) := .succ .zeroC
  refine TypedDefEq.projDF (ls := []) (params := []) (indices := [.bvar 1])
    (structLvl := .succ .zero) (fieldLvl := .succ .zero) (rTys := [wMkTy]) (stepDoms := [])
    (stepBodies := []) (stepLvls := []) (stepNms := []) (stepBis := [])
    (finalLvl := .imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) (finalNm := an)
    (finalBody := .forallE an (.app (.const kW []) (.bvar 0)) (.app (.const kW []) (.bvar 1)) biD)
    (finalBi := biD)
    rfl projEnv_W projEnv_Wmk (by decide) rfl rfl rfl rfl
    (fun _ h => by cases h) rfl (appW_typed pg hq) (.bvar .zeroC) rfl rfl rfl rfl rfl rfl rfl
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) ?_ (.sortDF rfl rfl (fun _ => rfl)) ?_
  · exact .forallEDF (.sortDF rfl rfl (fun _ => rfl))
      (.forallEDF (appW_typed pg .zeroC) (appW_typed pg (.succ .zeroC)))
  · cases pg
    · exact Or.inl rfl
    · exact Or.inl fun h => by have := h (fun _ => 0); simp [Level.eval] at this

/-- **Projection past a field the rest of the telescope does not depend on**, derived with
`projDF`: in the context `P : Prop, s : S P`, the second field `s.2 : P`. `S P` may be a
proposition, so a field before the projected one must be a proposition when later fields
depend on it. The skipped field is a type (`x : Type`), and the body after it, `P → S P`,
mentions only context variables (`P`, at index `2` below the field binder): it does not depend
on the field, and no proposition is required. A dependence test by instantiation calls the same
body dependent and would demand `Type : Prop` here. -/
theorem proj_past_context_only_field (pg : ProjGuardPolicy) :
    TypedHasType true pg projEnv (fun _ => False) [] .safe
      [.cdecl (.app (.const kS []) (.bvar 0)), .cdecl (.sort .zero)]
      (.proj kS 1 (.bvar 0)) (.bvar 1) ∧
    ∀ x, (RawExpr.forallE an (.bvar 2) (.app (.const kS []) (.bvar 3)) biD).inst1 x 0 ≠
      .forallE an (.bvar 2) (.app (.const kS []) (.bvar 3)) biD := by
  refine ⟨?_, fun x h => ?_⟩
  · have hP : LocalTyLookup [.cdecl (.app (.const kS []) (.bvar 0)), .cdecl (.sort .zero)] 1
        (.sort .zero) := .succ .zeroC
    refine TypedDefEq.projDF (ls := []) (params := [.bvar 1]) (indices := [])
      (structLvl := .zero) (fieldLvl := .zero)
      (rTys := [sMkTy,
        .forallE an (.sort (.succ .zero))
          (.forallE an (.bvar 2) (.app (.const kS []) (.bvar 3)) biD) biD,
        .forallE an (.bvar 1) (.app (.const kS []) (.bvar 2)) biD])
      (stepDoms := [.sort .zero, .sort (.succ .zero)])
      (stepBodies := [.forallE an (.sort (.succ .zero))
          (.forallE an (.bvar 1) (.app (.const kS []) (.bvar 2)) biD) biD,
        .forallE an (.bvar 2) (.app (.const kS []) (.bvar 3)) biD])
      (stepLvls := [.imax (.succ .zero) (.imax (.succ (.succ .zero)) (.imax .zero .zero)),
        .imax (.succ (.succ .zero)) (.imax .zero .zero)])
      (stepNms := [an, an]) (stepBis := [biD, biD]) (finalLvl := .imax .zero .zero)
      (finalNm := an) (finalBody := .app (.const kS []) (.bvar 2)) (finalBi := biD)
      rfl projEnv_S projEnv_Smk (by decide) rfl rfl rfl rfl
      (fun _ h => by cases h) rfl (appS_typed pg hP) (.bvar .zeroC) rfl rfl rfl rfl rfl rfl rfl
      ?_ ?_ ?_ ?_ (.bvar hP) (Or.inr fun _ => rfl)
    · intro ⟨k, hk⟩
      match k, hk with
      | 0, _ =>
        exact .forallEDF (.sortDF rfl rfl (fun _ => rfl))
          (.forallEDF (.sortDF rfl rfl (fun _ => rfl))
            (.forallEDF (.bvar (.succ .zeroC)) (appS_typed pg (.succ (.succ .zeroC)))))
      | 1, _ =>
        exact .forallEDF (.sortDF rfl rfl (fun _ => rfl))
          (.forallEDF (.bvar (.succ (.succ .zeroC))) (appS_typed pg (.succ (.succ (.succ .zeroC)))))
      | k + 2, hk => exact absurd hk (by omega)
    · intro ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | k + 2, hk => exact absurd hk (by omega)
    · intro ⟨k, hk⟩ hnP _ hdep
      match k, hk, hnP, hdep with
      | 0, _, hnP, _ => simp at hnP
      | 1, _, _, hdep => simp [RawExpr.hasLooseBVar] at hdep
      | k + 2, hk, _, _ => exact absurd hk (by omega)
    · exact .forallEDF (.bvar hP) (appS_typed pg (.succ (.succ .zeroC)))
  · have hx : (RawExpr.forallE an (.bvar 2) (.app (.const kS []) (.bvar 3)) biD).inst1 x 0 =
        .forallE an (.bvar 1) (.app (.const kS []) (.bvar 2)) biD := rfl
    rw [hx] at h
    simp at h

end ProjControl

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTypedSpec
