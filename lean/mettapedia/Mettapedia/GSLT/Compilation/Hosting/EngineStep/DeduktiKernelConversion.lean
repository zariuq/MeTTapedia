module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelStruct

/-!
# Soundness of Weak-Head Normalization and Conversion for `DeduktiKernel.tcalc`

Proves four clean, layered soundness theorems on the full unmodified `DeduktiTheory store`
covering all `66` non-structural strategy rules of Part 6 (`match-pat*`, `try-rules`, `whnf`,
`whnf-sp`, `typed-conv-b`, `tcb-after`, `conv-b`, `cb-after-*`, `cb-force-na`, `conv-whnf`,
`conv-list`, `econv`):

1. **Unconditional domain-erased soundness** (`whnf_erased_sound`, `conv_b_erased_sound`,
   `econv_erased_sound`): **zero** confluence, **zero** subject reduction, **zero**
   left-linearity, works for all terms including domain-free `ULam` and non-left-linear rules.
2. **Left-linear forward reduction soundness** (`whnf_reduces_sound`): **zero** confluence,
   **zero** subject reduction; under `env.allLeftLinear` and `env.allTransparentNoULam`,
   `mp/pv-eq` is unreachable and `whnf` produces genuine stage-restricted `ReducesSub θ P`.
3. **Typed Church-style conversion lifting** (`conv_b_tt_sound`, `typed_conv_b_tt_sound`,
   `econv_tt_sound`): lifts unmodified domain-ignoring `cw/lam-ll` and `ec/lam` to full
   Church-style `Mettapedia.GSLT.Dedukti.Conv` for well-typed left-linear derivations using
   stage-restricted `SubjectReductionSub p θ P`, `Confluent (Step θ)`, `θ.Headed`, and
   `Functional p` (no β-normalization required for non-lambda equation hypotheses).
4. **Negative convertibility (`#ASSERTNOT`) soundness** (`whnf_stuck_sound`, `conv_b_ff_sound`,
   `typed_conv_b_ff_sound`): proves `¬ Conv env.toTheory` for rule-free documents (pure LF/CoC
   with arbitrary transparent `def`s) and orthogonal documents (using `Inert` / `nonOverlapping`
   on pattern subterms).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelConversion

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelStruct
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst subst0 lookupBody)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile)
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.Relation (Confluent)

/-! ## Shared head-filter & binder helpers -/

private def isConvHead (h : String) : Bool :=
  h ∈ ["match-pat", "match-pats", "try-rules", "whnf", "whnf-sp",
       "typed-conv-b", "tcb-after", "conv-b", "cb-after-hd", "cb-after-len",
       "cb-after-cong", "cb-force-na", "conv-whnf", "conv-list", "econv"]

private def ruleHasNonConvHead (r : PaperRule) : Bool :=
  r.kind != .infer ||
    match r.concls with
    | [.app h _] => h != "@apply" && !isConvHead h
    | _ => false

private theorem parts2345_non_conv :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5).all ruleHasNonConvHead = true := by
  decide +kernel

private theorem part6a_head15_non_conv :
    (dkRulesPart6a.take 15).all ruleHasNonConvHead = true := by
  decide +kernel

private theorem part6b_struct_non_conv :
    ((dkRulesPart6b.drop 14).take 18).all ruleHasNonConvHead = true ∧
    ((dkRulesPart6b.drop 42).take 14).all ruleHasNonConvHead = true := by
  decide +kernel

private def isPart6bConvHead (h : String) : Bool :=
  h ∈ ["typed-conv-b", "tcb-after", "conv-b", "cb-after-hd", "cb-after-len",
       "cb-after-cong", "cb-force-na", "conv-whnf", "conv-list", "econv"]

private def ruleHasNonPart6bConvHead (r : PaperRule) : Bool :=
  r.kind != .infer ||
    match r.concls with
    | [.app h _] => h != "@apply" && !isPart6bConvHead h
    | _ => false

private theorem parts23456a_non_6bconv :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++ dkRulesPart6a).all
      ruleHasNonPart6bConvHead = true := by
  decide +kernel

private def isWhnfHead (h : String) : Bool :=
  h ∈ ["match-pat", "match-pats", "try-rules", "whnf", "whnf-sp"]

private def ruleHasNonWhnfHead (r : PaperRule) : Bool :=
  r.kind != .infer ||
    match r.concls with
    | [.app h _] => h != "@apply" && !isWhnfHead h
    | _ => false

private theorem parts23456b_non_whnf :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++ dkRulesPart6b).all
      ruleHasNonWhnfHead = true := by
  decide +kernel

private theorem part6a_mem_drop15 {r : PaperRule} (h6a : r ∈ dkRulesPart6a)
    (hc : ruleHasNonConvHead r = false) : r ∈ dkRulesPart6a.drop 15 := by
  rcases List.mem_append.mp ((List.take_append_drop 15 dkRulesPart6a).symm ▸ h6a) with ht | hd
  · have := List.all_eq_true.mp part6a_head15_non_conv r ht; rw [this] at hc; cases hc
  · exact hd

private theorem part6b_mem_conv {r : PaperRule} (h6b : r ∈ dkRulesPart6b)
    (hc : ruleHasNonConvHead r = false) :
    r ∈ dkRulesPart6b.take 14 ∨
    r ∈ (dkRulesPart6b.drop 32).take 10 ∨
    r ∈ dkRulesPart6b.drop 56 := by
  obtain ⟨idx, hidx, hridx⟩ := List.mem_iff_getElem.mp h6b
  by_cases h1 : idx < 14
  · left; exact hridx ▸ List.mem_iff_getElem.mpr ⟨idx, by simp; omega, by simp [List.getElem_take]⟩
  · by_cases h2 : idx < 32
    · have := List.all_eq_true.mp part6b_struct_non_conv.1 r (hridx ▸ List.mem_iff_getElem.mpr
        ⟨idx - 14, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩)
      rw [this] at hc; cases hc
    · by_cases h3 : idx < 42
      · right; left; exact hridx ▸ List.mem_iff_getElem.mpr
          ⟨idx - 32, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩
      · by_cases h4 : idx < 56
        · have := List.all_eq_true.mp part6b_struct_non_conv.2 r (hridx ▸ List.mem_iff_getElem.mpr
            ⟨idx - 42, by simp; omega, by simp [List.getElem_take, List.getElem_drop]; congr 1; omega⟩)
          rw [this] at hc; cases hc
        · right; right; exact hridx ▸ List.mem_iff_getElem.mpr
            ⟨idx - 56, by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩

/-- Binding-list monotonic extension (lookup results of `bs` are preserved in `bs'`). -/
def ExtendsBind (bs bs' : List (TTerm × TTerm)) : Prop :=
  ∀ k v, lookupBind bs k = some v → lookupBind bs' k = some v

theorem extendsBind_refl (bs : List (TTerm × TTerm)) : ExtendsBind bs bs :=
  fun _ _ h => h

theorem extendsBind_trans {a b c} (h1 : ExtendsBind a b) (h2 : ExtendsBind b c) :
    ExtendsBind a c := fun k v h => h2 k v (h1 k v h)

theorem extendsBind_cons_none {bs : List (TTerm × TTerm)} {k t : TTerm}
    (hnone : lookupBind bs k = none) : ExtendsBind bs ((k, t) :: bs) := by
  intro j v hj
  unfold lookupBind
  by_cases hjk : j = k
  · subst hjk; rw [hnone] at hj; cases hj
  · have hf : termEqB j k = false := by
      cases hb : termEqB j k
      · rfl
      · exact (hjk ((termEqB_iff j k).mp hb)).elim
    simpa [hf] using hj

/-- Every `i ∈ patternVars ep` is bound to some `(k, v)` with `encTermNat k = i` in `bs`. -/
def CoversPVars (bs : List (TTerm × TTerm)) (vs : List Nat) : Prop :=
  ∀ i ∈ vs, ∃ k v, closedAtom k = true ∧ encTermNat k = i ∧ lookupBind bs k = some v

theorem coversPVars_mono {bs bs' vs} (he : ExtendsBind bs bs') (hc : CoversPVars bs vs) :
    CoversPVars bs' vs := by
  intro i hi; obtain ⟨k, v, hkc, hki, hlk⟩ := hc i hi
  exact ⟨k, v, hkc, hki, he k v hlk⟩

theorem patternVars_mkAppSpine (h : LF.Term) (us : List LF.Term) :
    patternVars (mkAppSpine h us) = patternVars h ++ (us.map patternVars).flatten := by
  induction us generalizing h with
  | nil => simp [mkAppSpine]
  | cons u us ih =>
      simp only [mkAppSpine_cons, ih, patternVars, List.map_cons, List.flatten_cons, List.append_assoc]

theorem mkAppSpine_con_inj_all {c₁ c₂ : String} {xs ys : List LF.Term}
    (h : mkAppSpine (.con c₁) xs = mkAppSpine (.con c₂) ys) : c₁ = c₂ ∧ xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
      cases ys using List.reverseRecOn with
      | nil => exact ⟨LF.Term.con.inj h, rfl⟩
      | append_singleton ys' y => rw [mkAppSpine_app_last] at h; cases h
  | append_singleton xs' x ih =>
      cases ys using List.reverseRecOn with
      | nil => rw [mkAppSpine_app_last] at h; cases h
      | append_singleton ys' y =>
          rw [mkAppSpine_app_last, mkAppSpine_app_last] at h
          obtain ⟨hf, ha⟩ := LF.Term.app.inj h
          obtain ⟨hc, hxs⟩ := ih hf
          exact ⟨hc, by rw [hxs, ha]⟩

theorem mkTAppSpine_nonApp_inj {h₁ h₂ : TTerm} {xs ys : List TTerm}
    (hn1 : isNonAppTTerm h₁) (hn2 : isNonAppTTerm h₂)
    (heq : mkTAppSpine h₁ xs = mkTAppSpine h₂ ys) : h₁ = h₂ ∧ xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
      cases ys using List.reverseRecOn with
      | nil => exact ⟨heq, rfl⟩
      | append_singleton ys' y =>
          rw [mkTAppSpine_append] at heq; dsimp only [mkTAppSpine] at heq
          rw [heq] at hn1; exact hn1.elim
  | append_singleton xs' x ih =>
      cases ys using List.reverseRecOn with
      | nil =>
          rw [mkTAppSpine_append] at heq; dsimp only [mkTAppSpine] at heq
          rw [← heq] at hn2; exact hn2.elim
      | append_singleton ys' y =>
          rw [mkTAppSpine_append, mkTAppSpine_append] at heq
          dsimp only [mkTAppSpine] at heq
          have ha := (TCalcSpec.Term.app.inj heq).2
          have hf := (List.cons.inj ha).1
          have hx := (List.cons.inj (List.cons.inj ha).2).1
          obtain ⟨hh, hxs⟩ := ih hf
          exact ⟨hh, by rw [hxs, hx]⟩

theorem forall2_append_conv {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hx _ ih => exact .cons hx ih

theorem forall2_split_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys : List β}
    (h : List.Forall₂ R (xs₁ ++ xs₂) ys) :
    ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction xs₁ generalizing ys with
  | nil => exact ⟨[], ys, rfl, .nil, h⟩
  | cons x xs ih =>
      cases h with
      | cons hxy hrest =>
          obtain ⟨ys₁, ys₂, rfl, h1, h2⟩ := ih hrest
          exact ⟨_ :: ys₁, ys₂, rfl, .cons hxy h1, h2⟩

theorem algebraic_app_spine_inv {c : String} {us : List LF.Term}
    (h : algebraic true (mkAppSpine (.con c) us) = true) :
    ∀ u ∈ us, algebraic false u = true := by
  induction us using List.reverseRecOn with
  | nil => intro _ hm; cases hm
  | append_singleton xs x ih =>
      rw [mkAppSpine_app_last] at h
      simp only [algebraic, Bool.and_eq_true] at h
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact ih h.1 u h1
      · simp at h2; subst h2; exact h.2

/-! ## Pass B: Unconditional domain-erased soundness (`ErasedConv`) -/

def ElabSubOk (gs : List Nat) (bs : List (TTerm × TTerm)) : Prop :=
  ∀ k v, lookupBind bs k = some v → closedAtom k = true → ∃ ev, Elab 0 gs v ev

def EAssignMatches (gs : List Nat) (bs : List (TTerm × TTerm)) (τ : Nat → ETerm) : Prop :=
  ∀ k v, lookupBind bs k = some v → closedAtom k = true →
    ∃ lv, Elab 0 gs v lv ∧ erase lv = τ (encTermNat k)

/-- Unconditional domain-erased specification for all 15 Part 6 strategy predicates.
    Requires **zero** confluence, **zero** subject reduction, and **zero** left-linearity! -/
def whenTT (r : TTerm) (P : Prop) : Prop :=
  match r with | .app "tt" [] => P | _ => True
def whenFF (r : TTerm) (P : Prop) : Prop :=
  match r with | .app "ff" [] => P | _ => True
def whenMNo (r : TTerm) (P : Prop) : Prop :=
  match r with | .app "m-no" [] => P | _ => True
def whenRwMiss (r : TTerm) (P : Prop) : Prop :=
  match r with | .app "rw-miss" [] => P | _ => True
def whenMOk (r : TTerm) (P : TTerm → Prop) : Prop :=
  match r with | .app "m-ok" [x] => P x | _ => True
def whenRwHit (r : TTerm) (P : TTerm → TTerm → Prop) : Prop :=
  match r with | .app "rw-hit" [x, y] => P x y | _ => True

def ErasedCore (env : DeduktiEnv) (Γ : List (String × TTerm)) : TTerm → Prop
  | .app "match-pat" [sig, p, t, res] =>
      whenMOk res fun sig' =>
        ∀ bs gs ep et, toTBinds? sig = some bs → ElabSubOk gs bs →
          toLFTerm? 0 [] p = some ep → algebraic false ep = true → Elab 0 gs t et →
          ∃ bs', toTBinds? sig' = some bs' ∧ ExtendsBind bs bs' ∧ ElabSubOk gs bs' ∧
            CoversPVars bs' (patternVars ep) ∧
            ∀ τ, EAssignMatches gs bs' τ → ErasedConv env.toTheory (erase et) (einst τ (erase ep))
  | .app "match-pats" [sig, ps, xs, res] =>
      whenMOk res fun sig' =>
        ∀ bs gs lps lxs eps exs, toTBinds? sig = some bs → ElabSubOk gs bs →
          toTList? ps = some lps → toTList? xs = some lxs →
          List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps →
          (∀ ep ∈ eps, algebraic false ep = true) →
          List.Forall₂ (Elab 0 gs) lxs exs →
          ∃ bs', toTBinds? sig' = some bs' ∧ ExtendsBind bs bs' ∧ ElabSubOk gs bs' ∧
            CoversPVars bs' (eps.map patternVars).flatten ∧
            ∀ τ, EAssignMatches gs bs' τ →
              List.Forall₂ (fun ex ep => ErasedConv env.toTheory (erase ex) (einst τ (erase ep))) exs eps
  | .app "try-rules" [rs, args, res] =>
      whenRwHit res fun rhs2 tail =>
        ∀ (rrs : List RuleRecord) (largs : List TTerm) (gs : List Nat) (eargs : List LF.Term)
          (m c : TTerm),
          rs = mkTList (rrs.map RuleRecord.raw) →
          (∀ rr ∈ rrs, rr ∈ env.allRules ∧ rr.modTok = m ∧ rr.nameTok = c) →
          toTList? args = some largs →
          List.Forall₂ (Elab 0 gs) largs eargs →
          ∃ erhs2 ltail etail,
            Elab 0 gs rhs2 erhs2 ∧
            tail = mkTList ltail ∧
            List.Forall₂ (Elab 0 gs) ltail etail ∧
            ErasedConv env.toTheory (mkEAppSpine (.con (encConst m c)) (eargs.map erase))
              (mkEAppSpine (erase erhs2) (etail.map erase))
  | .app "whnf" [t, out] =>
      ∀ gs et, Elab 0 gs t et →
        ∃ eout, Elab 0 gs out eout ∧ isWhnfTTerm out ∧
          ErasedConv env.toTheory (erase et) (erase eout)
  | .app "whnf-sp" [h, args, out] =>
      ∀ gs largs eh eargs, toTList? args = some largs →
        Elab 0 gs h eh → List.Forall₂ (Elab 0 gs) largs eargs →
        ∃ eout, Elab 0 gs out eout ∧ isWhnfTTerm out ∧
          ErasedConv env.toTheory (mkEAppSpine (erase eh) (eargs.map erase)) (erase eout)
  | .app "typed-conv-b" [T1, T2, t, u, res] =>
      whenTT res (
        ∀ gs eT1 eT2 et eu,
          Elab 0 gs T1 eT1 → Elab 0 gs T2 eT2 → Elab 0 gs t et → Elab 0 gs u eu →
          ErasedConv env.toTheory (erase eT1) (erase eT2) ∧
          ErasedConv env.toTheory (erase et) (erase eu))
  | .app "tcb-after" [tr, t, u, res] =>
      whenTT res (
        tr = .app "tt" [] ∧
        ∀ gs et eu, Elab 0 gs t et → Elab 0 gs u eu →
          ErasedConv env.toTheory (erase et) (erase eu))
  | .app "conv-b" [a, b, res] =>
      whenTT res (
        ∀ gs ea eb, Elab 0 gs a ea → Elab 0 gs b eb →
          ErasedConv env.toTheory (erase ea) (erase eb))
  | .app "cb-after-hd" [sc, as1, as2, a, b, res] =>
      whenTT res (
        ∀ gs ea eb, Elab 0 gs a ea → Elab 0 gs b eb →
          (sc = .app "tt" [] → ∃ h l1 l2,
            toTList? as1 = some l1 ∧ toTList? as2 = some l2 ∧
            a = mkTAppSpine h l1 ∧ b = mkTAppSpine h l2) →
          ErasedConv env.toTheory (erase ea) (erase eb))
  | .app "cb-after-len" [sl, as1, as2, a, b, res] =>
      whenTT res (
        ∀ gs ea eb, Elab 0 gs a ea → Elab 0 gs b eb →
          (sl = .app "tt" [] → ∃ h l1 l2,
            toTList? as1 = some l1 ∧ toTList? as2 = some l2 ∧
            a = mkTAppSpine h l1 ∧ b = mkTAppSpine h l2) →
          ErasedConv env.toTheory (erase ea) (erase eb))
  | .app "cb-after-cong" [cr, a, b, res] =>
      whenTT res (
        ∀ gs ea eb, Elab 0 gs a ea → Elab 0 gs b eb →
          (cr = .app "tt" [] → ErasedConv env.toTheory (erase ea) (erase eb)) →
          ErasedConv env.toTheory (erase ea) (erase eb))
  | .app "cb-force-na" [_, a, b, res] =>
      whenTT res (
        ∀ gs ea eb, Elab 0 gs a ea → Elab 0 gs b eb →
          ErasedConv env.toTheory (erase ea) (erase eb))
  | .app "conv-whnf" [w1, w2, res] =>
      whenTT res (
        ∀ gs ew1 ew2, Elab 0 gs w1 ew1 → Elab 0 gs w2 ew2 →
          ErasedConv env.toTheory (erase ew1) (erase ew2))
  | .app "conv-list" [xs, ys, res] =>
      whenTT res (
        ∀ gs l1 l2 e1 e2, toTList? xs = some l1 → toTList? ys = some l2 →
          List.Forall₂ (Elab 0 gs) l1 e1 → List.Forall₂ (Elab 0 gs) l2 e2 →
          List.Forall₂ (fun x y => ErasedConv env.toTheory (erase x) (erase y)) e1 e2)
  | .app "econv" [a, b] =>
      ∀ gs ea eb (σ : Nat → ETerm),
        Elab 0 gs a ea → Elab 0 gs b eb →
        (∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γ →
          ∃ el er, Elab 0 [] l el ∧ Elab 0 [] r er ∧
            ErasedConv env.toTheory (einst σ (erase el)) (einst σ (erase er))) →
        ErasedConv env.toTheory (einstantiate σ gs.length (erase ea))
          (einstantiate σ gs.length (erase eb))
  | _ => True

private theorem erasedCore_of_non_conv {env Γ h args} (hn : isConvHead h = false) :
    ErasedCore env Γ (.app h args) := by
  unfold ErasedCore
  split <;> (try trivial)
  all_goals
    rename_i heq
    have := (TCalcSpec.Term.app.inj heq).1
    subst this; simp [isConvHead] at hn

private theorem erasedConv_einstantiate_term {θ : Theory} (hcb : θ.ClosedBodies)
    (σ : Nat → ETerm) (d : Nat) {a b : ETerm} (h : ErasedConv θ a b) :
    ErasedConv θ (einstantiate σ d a) (einstantiate σ d b) := by
  have stepI : ∀ {x y : ETerm} (c : Nat), EStep θ x y →
      EStep θ (einstantiate σ c x) (einstantiate σ c y) := by
    intro x y c st
    induction st generalizing c with
    | beta body arg =>
        have hb := congrArg erase (instantiate_subst0 (fun k => fillDummy (σ k)) c
          (fillDummy arg) (fillDummy body))
        simp only [subst0, erase_instantiate, erase_subst, erase_fillDummy] at hb
        change EStep θ (.app (.lam (einstantiate σ (c + 1) body)) (einstantiate σ c arg))
          (einstantiate σ c (esubst 0 arg body))
        rw [hb]; exact .beta _ _
    | delta hd =>
        have hcl := congrArg erase (instantiate_of_wellScoped (hcb _ _ hd)
          (fun k => fillDummy (σ k)) (Nat.zero_le c))
        simp only [erase_instantiate, erase_fillDummy] at hcl
        change EStep θ (.con _) (einstantiate σ c (erase _))
        rw [hcl]; exact .delta hd
    | @rule r τ hr =>
        have hl := congrArg erase (instantiate_inst_above (fun k => fillDummy (σ k))
          (fun k => fillDummy (τ k)) c r.lhs)
        have hr' := congrArg erase (instantiate_inst_above (fun k => fillDummy (σ k))
          (fun k => fillDummy (τ k)) c r.rhs)
        simp only [inst, erase_instantiate, erase_fillDummy] at hl hr'
        change EStep θ (einstantiate σ c (einstantiate τ 0 (erase r.lhs)))
          (einstantiate σ c (einstantiate τ 0 (erase r.rhs)))
        rw [hl, hr']
        exact .rule (fun k => einstantiate σ c (τ k)) hr
    | appL _ ih => exact .appL (ih c)
    | appR _ ih => exact .appR (ih c)
    | piL _ ih => exact .piL (ih c)
    | piR _ ih => exact .piR (ih (c + 1))
    | lamB _ ih => exact .lamB (ih (c + 1))
  induction h with
  | rel _ _ st => exact .rel _ _ (stepI d st)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Construct a `τ : Nat → ETerm` satisfying `EAssignMatches gs bs τ`. -/
private theorem exists_eassign {gs bs} (hok : ElabSubOk gs bs) :
    ∃ τ : Nat → ETerm, EAssignMatches gs bs τ ∧
      ∀ k, lookupBind bs k = none → closedAtom k = true →
        τ (encTermNat k) = .var (gs.length + encTermNat k) := by
  classical
  let τ : Nat → ETerm := fun m =>
    if h : ∃ k v, encTermNat k = m ∧ lookupBind bs k = some v ∧ closedAtom k = true then
      let hk := h.choose_spec.choose_spec
      erase (hok _ _ hk.2.1 hk.2.2).choose
    else .var (gs.length + m)
  refine ⟨τ, ?_, ?_⟩
  · intro k v hlk hkc
    have hex : ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := ⟨k, v, rfl, hlk, hkc⟩
    have hsp := hex.choose_spec.choose_spec
    have hkeq : hex.choose = k := encTermNat_inj hsp.1
    have hlk' : lookupBind bs k = some hex.choose_spec.choose :=
      @Eq.subst TTerm (fun x => lookupBind bs x = some hex.choose_spec.choose) _ _ hkeq hsp.2.1
    have hveq : hex.choose_spec.choose = v := Option.some.inj (hlk'.symm.trans hlk)
    refine ⟨(hok _ _ hsp.2.1 hsp.2.2).choose, ?_, ?_⟩
    · exact @Eq.subst TTerm (fun w => Elab 0 gs w (hok _ _ hsp.2.1 hsp.2.2).choose) _ _ hveq
        (hok _ _ hsp.2.1 hsp.2.2).choose_spec
    · simp only [τ, hex, ↓reduceDIte]
  · intro k hlk hkc
    have hne : ¬ ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := by
      rintro ⟨k', v', hke, hlk', _⟩
      have := encTermNat_inj hke; subst this; rw [hlk] at hlk'; cases hlk'
    simp only [τ, hne, ↓reduceDIte]

private theorem exists_lf_assign_of_toLFTerm {gs bs}
    (hok : ∀ k v, lookupBind bs k = some v → closedAtom k = true → ∃ lv, toLFTerm? 0 gs v = some lv) :
    ∃ τ : Nat → LF.Term,
      (∀ k v, lookupBind bs k = some v → closedAtom k = true →
        toLFTerm? 0 gs v = some (τ (encTermNat k))) ∧
      (∀ k, lookupBind bs k = none → closedAtom k = true →
        τ (encTermNat k) = .var (gs.length + encTermNat k)) := by
  classical
  let τ : Nat → LF.Term := fun m =>
    if h : ∃ k v, encTermNat k = m ∧ lookupBind bs k = some v ∧ closedAtom k = true then
      let hk := h.choose_spec.choose_spec
      (hok _ _ hk.2.1 hk.2.2).choose
    else .var (gs.length + m)
  refine ⟨τ, ?_, ?_⟩
  · intro k v hlk hkc
    have hex : ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := ⟨k, v, rfl, hlk, hkc⟩
    simp only [τ, hex, ↓reduceDIte]
    have hsp := hex.choose_spec.choose_spec
    have hkeq : hex.choose = k := encTermNat_inj hsp.1
    have hlk' : lookupBind bs k = some hex.choose_spec.choose :=
      @Eq.subst TTerm (fun x => lookupBind bs x = some hex.choose_spec.choose) _ _ hkeq hsp.2.1
    have hveq : hex.choose_spec.choose = v := Option.some.inj (hlk'.symm.trans hlk)
    exact @Eq.subst TTerm (fun w => toLFTerm? 0 gs w = some (hok _ _ hsp.2.1 hsp.2.2).choose)
      _ _ hveq (hok _ _ hsp.2.1 hsp.2.2).choose_spec
  · intro k hlk hkc
    have hne : ¬ ∃ k' v', encTermNat k' = encTermNat k ∧ lookupBind bs k' = some v' ∧
        closedAtom k' = true := by
      rintro ⟨k', v', hke, hlk', _⟩
      have := encTermNat_inj hke; subst this; rw [hlk] at hlk'; cases hlk'
    simp only [τ, hne, ↓reduceDIte]

private theorem mk_ctx_ok_of_dkFamHead {Γ : List (String × TTerm)} {f : String} {args : List TTerm}
    (hc : CtxOnlyFamHeads Γ)
    (hf : (f = "G" ∧ args.length = 2) ∨ (f = "E" ∧ args.length = 2) ∨
          (f = "HasE" ∧ args.length = 1) ∨ (f = "M" ∧ args.length = 2)) :
    CtxOnlyFamHeads ((f, .app (dkFamHead f) args) :: Γ) := by
  rcases hf with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · match args, hl with | [x, T], _ => exact ctxOnlyFamHeads_cons_G hc
  · match args, hl with | [u, e], _ => exact ctxOnlyFamHeads_cons_E hc
  · match args, hl with | [u], _ => exact ctxOnlyFamHeads_cons_HasE hc
  · match args, hl with | [u, m], _ => exact ctxOnlyFamHeads_cons_M hc

-- Every `withAssump` occurring anywhere in `dkRules` has a valid declared family head and arity.
mutual
private def premWithValid : PaperPrem → Bool
  | .withAssump f args body =>
      ((f == "G" && args.length == 2) ||
       (f == "E" && args.length == 2) ||
       (f == "HasE" && args.length == 1) ||
       (f == "M" && args.length == 2)) && premListWithValid body
  | .fresh _ bs => premListWithValid bs
  | .reset _ bs => premListWithValid bs
  | .each _ _ _ b => premWithValid b
  | _ => true

private def premListWithValid : List PaperPrem → Bool
  | [] => true
  | p :: ps => premWithValid p && premListWithValid ps
end

private theorem all_dkRules_withValid :
    dkRules.all (fun r => premListWithValid r.prems) = true := by
  decide +kernel

mutual
private theorem lift_prem_withValid {store : TTerm → Prop}
    {M : List (String × TTerm) → TTerm → Prop}
    {wild b τ p ip} (hpi : PremInst store dkFamHead wild b τ p ip) (hv : premWithValid p = true) :
    ∀ {Γ q}, q ∈ ip → CtxOnlyFamHeads Γ →
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ (CtxOnlyFamHeads Γ' → M Γ' j')) Γ q →
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ M Γ' j') Γ q := by
  cases hpi with
  | atom =>
      intro Γ q hq hc hp; simp at hq; subst hq; exact ⟨hp.1, hp.2 hc⟩
  | equal _ | neq _ | absent _ => intro _ _ hq; cases hq
  | empty => intro _ q hq _ hp; simp at hq; subst hq; exact hp
  | @fresh _ _ _ _ _ children opened =>
      simp only [premWithValid] at hv
      intro Γ q hq hc hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
      obtain ⟨L, hL⟩ := hp
      refine ⟨L ++ List.range b, fun k hk => ?_⟩
      have hkL : k ∉ L := fun h => hk (List.mem_append_left _ h)
      have hkb : b ≤ k := by
        by_contra hlt
        exact hk (List.mem_append_right _ (List.mem_range.mpr (by omega)))
      exact lift_premList_withValid (opened k hkb) hv (List.mem_ofFn.mpr ⟨i, rfl⟩) hc (hL k hkL)
  | @withAssump _ _ f args body insts hb =>
      simp only [premWithValid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      intro Γ q hq hc hp
      obtain ⟨q', hq', hqq⟩ := List.mem_map.mp hq
      subst hqq
      have hc' : CtxOnlyFamHeads ((f, .app (dkFamHead f) (args.map (hoSW τ 0))) :: Γ) := by
        apply mk_ctx_ok_of_dkFamHead hc
        rcases hv.1 with ((h1 | h2) | h3) | h4
        · exact Or.inl ⟨h1.1, by simp [h1.2]⟩
        · exact Or.inr (Or.inl ⟨h2.1, by simp [h2.2]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h3.1, by simp [h3.2]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h4.1, by simp [h4.2]⟩))
      exact lift_premList_withValid hb hv.2 (q := q') hq' hc' hp
  | @reset _ _ fams body insts hb =>
      simp only [premWithValid] at hv
      intro Γ q hq hc hp
      obtain ⟨q', hq', hqq⟩ := List.mem_map.mp hq
      subst hqq
      exact lift_premList_withValid hb hv (q := q') hq' (ctxOnlyFamHeads_reset hc) hp
  | @each _ _ _ _ _ _ _ _ _ heach =>
      simp only [premWithValid] at hv
      exact lift_each_withValid heach hv

private theorem lift_each_withValid {store : TTerm → Prop}
    {M : List (String × TTerm) → TTerm → Prop}
    {wild b τ e body ms ip} (hpi : EachPremInst store dkFamHead wild b τ e body ms ip)
    (hv : premWithValid body = true) :
    ∀ {Γ q}, q ∈ ip → CtxOnlyFamHeads Γ →
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ (CtxOnlyFamHeads Γ' → M Γ' j')) Γ q →
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ M Γ' j') Γ q := by
  cases hpi with
  | nil => intro _ _ hq; cases hq
  | cons hm hms =>
      intro Γ q hq hc hp
      rcases List.mem_append.mp hq with h1 | h2
      · exact lift_prem_withValid hm hv h1 hc hp
      · exact lift_each_withValid hms hv h2 hc hp

private theorem lift_premList_withValid {store : TTerm → Prop}
    {M : List (String × TTerm) → TTerm → Prop}
    {wild b τ ps ip} (hpi : PremListInst store dkFamHead wild b τ ps ip) (hv : premListWithValid ps = true) :
    ∀ {Γ q}, q ∈ ip → CtxOnlyFamHeads Γ →
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ (CtxOnlyFamHeads Γ' → M Γ' j')) Γ q →
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ M Γ' j') Γ q := by
  cases hpi with
  | nil => intro _ _ hq; cases hq
  | cons hp hps =>
      simp only [premListWithValid, Bool.and_eq_true] at hv
      intro Γ q hq hc hhold
      rcases List.mem_append.mp hq with h1 | h2
      · exact lift_prem_withValid hp hv.1 h1 hc hhold
      · exact lift_premList_withValid hps hv.2 h2 hc hhold
end

/-- Reusable strong scoped induction on `DeduktiTheory store` preserving both `SDerivable` and
    `CtxOnlyFamHeads` through every `withAssump`, `reset`, and cofinite `fresh` premise! -/
theorem dk_strong_ind {store : TTerm → Prop}
    (M : List (String × TTerm) → TTerm → Prop)
    (hAssump : ∀ Γ f j, CtxOnlyFamHeads Γ → (f, j) ∈ Γ → M Γ j)
    (hStore : ∀ Γ a, CtxOnlyFamHeads Γ → store a → M Γ a)
    (hRule : ∀ Γ r inst, CtxOnlyFamHeads Γ → r ∈ dkRules → InferInst store dkFamHead r inst →
      (∀ p ∈ inst.prems,
        PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ M Γ' j') Γ p) →
      M Γ inst.concl)
    {Γ : List (String × TTerm)} (hΓ : CtxOnlyFamHeads Γ) {j : TTerm}
    (hd : SDerivable (DeduktiTheory store) Γ j) : M Γ j := by
  let M' : List (String × TTerm) → TTerm → Prop :=
    fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ (CtxOnlyFamHeads Γ' → M Γ' j')
  have hgo : M' Γ j := by
    refine sderivable_sound_ctx (M := M')
      (fun Γ' f j' hm => ⟨.assumption hm, fun hc => hAssump Γ' f j' hc hm⟩)
      (fun Γ' inst hr hp => ?_) hd
    have hsp : ∀ p ∈ inst.prems, SPremDerivable (DeduktiTheory store) Γ' p := by
      intro p hpm
      have goP : ∀ {Γ₁ p₁}, PremHoldsCtx M' Γ₁ p₁ → SPremDerivable (DeduktiTheory store) Γ₁ p₁ := by
        intro Γ₁ p₁
        induction p₁ generalizing Γ₁ with
        | req j₁ => intro h; exact .req h.1
        | withAssump f a q ih => intro h; exact .withAssump (ih h)
        | reset fs q ih => intro h; exact .reset (ih h)
        | empty fs => intro h; exact .empty h
        | all q ih => rintro ⟨L, hL⟩; exact .all L (fun k hk => ih k (hL k hk))
      exact goP (hp p hpm)
    refine ⟨.rule hr hsp, fun hc => ?_⟩
    cases hr with
    | storeFact hs => exact hStore Γ' _ hc hs
    | inferRule hrm hi =>
        have hi' := hi
        obtain ⟨_, _, _, _, _, _, hpi, _⟩ := hi'
        have hv := List.all_eq_true.mp all_dkRules_withValid _ hrm
        exact hRule Γ' _ inst hc hrm hi
          (fun p hpm => lift_premList_withValid hpi hv hpm hc (hp p hpm))
  exact hgo.2 hΓ

private theorem algebraic_mkAppSpine_con_inv {c : String} {us : List LF.Term} {b : Bool}
    (h : algebraic b (mkAppSpine (.con c) us) = true) :
    ∀ u ∈ us, algebraic false u = true := by
  induction us using List.reverseRecOn generalizing b with
  | nil => intro _ hm; cases hm
  | append_singleton xs x ih =>
      rw [mkAppSpine_app_last] at h
      simp only [algebraic, Bool.and_eq_true] at h
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact ih h.1 u h1
      · simp at h2; subst h2; exact h.2

private theorem elift_einst_comm_aux (σ : Nat → ETerm) (d : Nat) :
    ∀ (u : ETerm) (c : Nat),
      einstantiate σ (d + c) (elift d c u) = elift d c (einstantiate σ c u)
  | .var i, c => by
      by_cases hi : i < c
      · have h1 : i < d + c := by omega
        simp [elift, einstantiate, hi, h1]
      · have h1 : ¬ i + d < d + c := by omega
        simp only [elift, einstantiate, hi, h1, ↓reduceIte]
        have hsub : i + d - (d + c) = i - c := by omega
        rw [hsub]
        have hm := congrArg erase (lift_lift_merge (fillDummy (σ (i - c))) d c c 0 (by omega))
        simp only [Nat.add_zero, erase_lift, erase_fillDummy] at hm
        exact hm.symm
  | .srt _, _ | .con _, _ => rfl
  | .app f a, c => by
      simp [elift, einstantiate, elift_einst_comm_aux σ d f c, elift_einst_comm_aux σ d a c]
  | .pi a b, c => by
      simp only [elift, einstantiate, elift_einst_comm_aux σ d a c]
      congr 1; exact elift_einst_comm_aux σ d b (c + 1)
  | .lam b, c => by
      simp only [elift, einstantiate]
      congr 1; exact elift_einst_comm_aux σ d b (c + 1)

private theorem elift_einst_comm (σ : Nat → ETerm) (d : Nat) (u : ETerm) :
    einstantiate σ d (elift d 0 u) = elift d 0 (einst σ u) := by
  simpa [einst] using elift_einst_comm_aux σ d u 0

private theorem erasedConv_elift {θ : Theory} (hcb : θ.ClosedBodies) (d c : Nat)
    {a b : ETerm} (h : ErasedConv θ a b) : ErasedConv θ (elift d c a) (elift d c b) := by
  induction h with
  | rel _ _ st => exact .rel _ _ (EStep.elift_step hcb st d c)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem erasedCore_of_non_conv_rule {env store Γ r inst}
    (hr : ruleHasNonConvHead r = true) (hi : InferInst store dkFamHead r inst) :
    ErasedCore env Γ inst.concl := by
  obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
  unfold ruleHasNonConvHead at hr
  simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hr
  cases c with
  | app h args =>
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hr
      rw [hceq, hoSW_app_of_ne hr.1]
      exact erasedCore_of_non_conv hr.2
  | _ => simp at hr

private theorem forall2_map_erased {α β : Type} {f : α → ETerm} {g : β → ETerm} {R : ETerm → ETerm → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ (fun x y => R (f x) (g y)) xs ys) :
    List.Forall₂ R (xs.map f) (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons hx ih

private theorem erased_part6a_mp {env : DeduktiEnv} {store : TTerm → Prop} (hS : StoreOk env store)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ (dkRulesPart6a.drop 15).take 17)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ErasedCore env Γ' j') Γ p) :
    ErasedCore env Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ErasedCore]
  -- 1. mp/pv-new
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hlk := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    dsimp only [List.map, StructCore] at hlk
    intro bs gs ep et hbs hok hep _ het
    rcases hlk bs hbs with ⟨_, hnone⟩ | ⟨_, hbad, _⟩
    · obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
      refine ⟨(hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2)) :: bs, by simp [toTBinds?, hbs],
        extendsBind_cons_none hnone, ?_, ?_, ?_⟩
      · intro j v hjv hjc
        unfold lookupBind at hjv
        by_cases hjk : j = hoSW τ 0 (.loc 1)
        · subst hjk; simp [(termEqB_iff _ _).mpr rfl] at hjv; subst hjv; exact ⟨et, het⟩
        · have hf : termEqB j (hoSW τ 0 (.loc 1)) = false := by
            cases hb : termEqB j _ <;> [rfl; exact (hjk ((termEqB_iff _ _).mp hb)).elim]
          simp [hf] at hjv; exact hok j v hjv hjc
      · intro i hi; simp [patternVars] at hi; subst hi
        exact ⟨hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2), hkc, rfl,
          by simp [lookupBind, (termEqB_iff _ _).mpr rfl]⟩
      · intro ρ hρ
        have hhit : lookupBind ((hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2)) :: bs)
            (hoSW τ 0 (.loc 1)) = some (hoSW τ 0 (.loc 2)) := by
          simp [lookupBind, (termEqB_iff _ _).mpr rfl]
        obtain ⟨lv, hlv, hler⟩ := hρ _ _ hhit hkc
        have heq := Elab.erase_eq het hlv
        simpa [einst, einstantiate, erase, elift_zero, Nat.zero_add, List.length_nil, heq, hler] using
          Relation.EqvGen.refl (ρ (encTermNat (hoSW τ 0 (.loc 1))))
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
  -- 2. mp/pv-eq
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hlk := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hcb := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, ErasedCore] at hlk hcb
    intro bs gs ep et hbs hok hep _ het
    rcases hlk bs hbs with ⟨hbad, _⟩ | ⟨prev, hpeq, hsome⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
    · have hp : prev = hoSW τ 0 (.loc 2) := (List.cons.inj (TCalcSpec.Term.app.inj hpeq).2).1.symm
      subst hp
      obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
      obtain ⟨eprev, hprev⟩ := hok _ _ hsome hkc
      have hcv := hcb gs eprev et hprev het
      refine ⟨bs, hbs, extendsBind_refl bs, hok, ?_, ?_⟩
      · intro i hi; simp [patternVars] at hi; subst hi
        exact ⟨_, _, hkc, rfl, hsome⟩
      · intro ρ hρ
        obtain ⟨lv, hlv, hler⟩ := hρ _ _ hsome hkc
        have heq := Elab.erase_eq hprev hlv
        simpa [einst, einstantiate, erase, elift_zero, Nat.zero_add, List.length_nil, heq, hler] using
          hcv.symm
  -- 3. mp/pv-neq
  · trivial
  -- 4. mp/const-hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hw := (hprems _ List.mem_cons_self).2
    have hsp := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, ErasedCore] at hw hsp
    intro bs gs ep et hbs hok hep _ het
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hep).inv_const
    obtain ⟨etw, hetw, _, hcv⟩ := hw gs et het
    obtain ⟨hh, hall, hspeq, _, htw⟩ := hsp [] rfl
    have hspA := (TCalcSpec.Term.app.inj hspeq).2
    have hheq : hh = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj hspA).1.symm
    have hnil : mkTList hall = .app "nil" [] := (List.cons.inj (List.cons.inj hspA).2).1.symm
    cases hall with
    | cons _ _ => exact absurd (TCalcSpec.Term.app.inj hnil).1 (by decide)
    | nil =>
        subst hheq; dsimp only [mkTAppSpine] at htw; rw [htw] at hetw
        obtain ⟨_, _, rfl⟩ := hetw.inv_const
        exact ⟨bs, hbs, extendsBind_refl bs, hok, fun _ hi => by simp [patternVars] at hi,
          fun _ _ => hcv⟩
  -- 5. mp/const-ar
  · trivial
  -- 6. mp/const-hd
  · trivial
  -- 7. mp/app-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsp1 := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsp2 := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have hmps := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, ErasedCore] at hsp1 hw hsp2 hmps
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i sig' hres
      rw [hres] at hmps; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at hmps
      intro bs gs ep et hbs hok hep halg het
      obtain ⟨h1, lps, hsp1eq, _, hp_eq⟩ := hsp1 [] rfl
      have h1a := (TCalcSpec.Term.app.inj hsp1eq).2
      have hh1 : h1 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h1a).1.symm
      have hlps : hoSW τ 0 (.loc 4) = mkTList lps := (List.cons.inj (List.cons.inj h1a).2).1
      subst hh1; dsimp only [mkTAppSpine] at hp_eq; rw [hp_eq] at hep
      obtain ⟨ehp, eps, hehp, hpsEl, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hep
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hehp).inv_const
      have halg' := algebraic_mkAppSpine_con_inv halg
      obtain ⟨etw, hetw, _, hcv⟩ := hw gs et het
      obtain ⟨h2, largs, hsp2eq, _, htw_eq⟩ := hsp2 [] rfl
      have h2a := (TCalcSpec.Term.app.inj hsp2eq).2
      have hh2 : h2 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h2a).1.symm
      have hlargs : hoSW τ 0 (.loc 7) = mkTList largs := (List.cons.inj (List.cons.inj h2a).2).1
      subst hh2; dsimp only [mkTAppSpine] at htw_eq; rw [htw_eq] at hetw
      obtain ⟨ehtw, eargs, hehtw, heargs, rfl⟩ := elab_mkTAppSpine_iff.mp hetw
      obtain ⟨_, _, rfl⟩ := hehtw.inv_const
      obtain ⟨bs', hbs', hext, hok', hcov, hmatch⟩ :=
        hmps bs gs lps largs eps eargs hbs hok (hlps ▸ toTList?_mkTList lps)
          (hlargs ▸ toTList?_mkTList largs) hpsEl halg' heargs
      refine ⟨bs', hbs', hext, hok', ?_, ?_⟩
      · simpa [patternVars_mkAppSpine, patternVars] using hcov
      · intro ρ hρ
        have h1' := erase_mkAppSpine_eq (.con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)))) eargs
        have h2' := erase_mkAppSpine_eq (.con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)))) eps
        rw [h1'] at hcv; rw [h2', einst_mkEAppSpine]
        have hfa : List.Forall₂ (ErasedConv env.toTheory) (eargs.map erase)
            ((eps.map erase).map (einst ρ)) := by
          rw [List.map_map]; exact forall2_map_erased (hmatch ρ hρ)
        exact .trans _ _ _ hcv (erasedConv_mkEAppSpine (.refl _) hfa)
    · trivial
  -- 8. mp/app-hd
  · trivial
  -- 9. mps/nil
  · intro bs gs lps lxs eps exs hbs hok hps hxs hpe _ hxe
    cases hps; cases hxs; cases hpe; cases hxe
    exact ⟨bs, hbs, extendsBind_refl bs, hok, fun _ h => by simp at h, fun _ _ => .nil⟩
  -- 10..11. mps/len1, mps/len2
  · trivial
  · trivial
  -- 12. mps/step-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      ErasedCore] at ih1 ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i sig' hres
      rw [hres] at ih2; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro bs gs lps lxs eps exs hbs hok hps hxs hpe halg hxe
      simp only [toTList?, Option.map_eq_some_iff] at hps hxs
      obtain ⟨rps, hrps, rfl⟩ := hps; obtain ⟨rxs, hrxs, rfl⟩ := hxs
      cases hpe with | cons hp hpe' =>
      cases hxe with | cons hx hxe' =>
      obtain ⟨bs1, hbs1, hext1, hok1, hcov1, hm1⟩ :=
        ih1 bs gs _ _ hbs hok hp (halg _ List.mem_cons_self) hx
      obtain ⟨bs2, hbs2, hext2, hok2, hcov2, hm2⟩ :=
        ih2 bs1 gs rps rxs _ _ hbs1 hok1 hrps hrxs hpe'
          (fun u hu => halg u (List.mem_cons_of_mem _ hu)) hxe'
      refine ⟨bs2, hbs2, extendsBind_trans hext1 hext2, hok2, ?_, ?_⟩
      · intro i hi
        simp only [List.map_cons, List.flatten_cons, List.mem_append] at hi
        rcases hi with h1 | h2
        · exact coversPVars_mono hext2 hcov1 i h1
        · exact hcov2 i h2
      · intro ρ hρ
        have hρ1 : EAssignMatches gs bs1 ρ := fun k v hlk => hρ k v (hext2 k v hlk)
        exact .cons (hm1 ρ hρ1) (hm2 ρ hρ)
    · trivial
  -- 13. mps/step-no
  · trivial
  -- 14. tr/nil
  · trivial
  -- 15. tr/short
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, ErasedCore] at ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i rhs2 tail hout
      rw [hout] at ih2; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro rrs largs gs eargs m c hrs hall hargs heargs
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons rr rrs' =>
          simp only [List.map_cons, mkTList] at hrs
          have htl : hoSW τ 0 (.loc 2) = mkTList (rrs'.map RuleRecord.raw) :=
            (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).2).1
          exact ih2 rrs' largs gs eargs m c htl
            (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) hargs heargs
    · trivial
  -- 16. tr/hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hpfx := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hmps := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hspv := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, ErasedCore] at hpfx hmps hspv
    intro rrs largs gs eargs m c hrs hall hargs heargs
    cases rrs with
    | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
    | cons rr rrs' =>
        simp only [List.map_cons, mkTList] at hrs
        have hhd := (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).1
        rw [rr.rawEq] at hhd
        have hra := (TCalcSpec.Term.app.inj hhd).2
        have hsp_eq := (List.cons.inj (List.cons.inj hra).2).1
        have hrhs_eq : hoSW τ 0 (.loc 5) = rr.rhs :=
          (List.cons.inj (List.cons.inj (List.cons.inj hra).2).2).1
        have hps_eq : hoSW τ 0 (.loc 0) = mkTList rr.ps :=
          (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hsp_eq).2).2).1
        obtain ⟨hrr_mem, hrm, hrc⟩ := hall rr List.mem_cons_self
        subst hrm; subst hrc
        rcases hpfx rr.ps largs (hps_eq ▸ toTList?_mkTList rr.ps) hargs with
          ⟨hbad, _⟩ | ⟨lpre, ltail, hok_eq, _, hlargs_eq⟩
        · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
        · have hoa := (TCalcSpec.Term.app.inj hok_eq).2
          have hpre_eq : hoSW τ 0 (.loc 2) = mkTList lpre := (List.cons.inj hoa).1
          have htail_eq : hoSW τ 0 (.loc 3) = mkTList ltail := (List.cons.inj (List.cons.inj hoa).2).1
          rw [hlargs_eq] at heargs
          obtain ⟨epre, etail, rfl, hpreEl, htailEl⟩ := forall2_split_append heargs
          obtain ⟨bs', hbs', _, hok', _, hmatch⟩ :=
            hmps [] gs rr.ps lpre rr.eps epre rfl (fun _ _ h => by cases h)
              (hps_eq ▸ toTList?_mkTList rr.ps) (hpre_eq ▸ toTList?_mkTList lpre)
              rr.psElab (algebraic_mkAppSpine_con_inv rr.isAlgebraic) hpreEl
          obtain ⟨ρ, hρm, hρmiss⟩ := exists_eassign hok'
          have hrhs_w : Elab 0 gs rr.rhs (lift gs.length 0 rr.erhs) := rr.rhsElab.weaken_nil gs
          rw [← hrhs_eq] at hrhs_w
          obtain ⟨erhs2, herhs2, her_eq⟩ := hspv.toETerm_of_elab hbs' hrhs_w hρm hρmiss
          rw [erase_lift, einstAbove_elift_eq_einst] at her_eq
          refine ⟨erhs2, ltail, etail, herhs2, htail_eq, htailEl, ?_⟩
          rw [List.map_append, mkEAppSpine_append]
          have hfa : List.Forall₂ (ErasedConv env.toTheory) (epre.map erase)
              ((rr.eps.map erase).map (einst ρ)) := by
            rw [List.map_map]; exact forall2_map_erased (hmatch ρ hρm)
          have hstep1 : ErasedConv env.toTheory
              (mkEAppSpine (.con (encConst rr.modTok rr.nameTok)) (epre.map erase))
              (einst ρ (erase rr.lfRule.lhs)) := by
            show ErasedConv env.toTheory _ (einst ρ (erase (mkAppSpine (.con rr.headName) rr.eps)))
            rw [erase_mkAppSpine_eq, einst_mkEAppSpine]
            exact erasedConv_mkEAppSpine (.refl _) hfa
          have hrule_mem : env.toTheory.rule rr.lfRule :=
            List.mem_map.mpr ⟨rr, hrr_mem, rfl⟩
          have hstep2 : ErasedConv env.toTheory
              (einst ρ (erase rr.lfRule.lhs)) (erase erhs2) := by
            rw [her_eq]; exact .rel _ _ (.rule ρ hrule_mem)
          have htail_refl : List.Forall₂ (ErasedConv env.toTheory) (etail.map erase) (etail.map erase) :=
            List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl _⟩
          exact erasedConv_mkEAppSpine (.trans _ _ _ hstep1 hstep2) htail_refl
  -- 17. tr/miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have ih3 := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    simp only [List.map, ErasedCore] at ih3
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i rhs2 tail hout
      rw [hout] at ih3; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih3
      intro rrs largs gs eargs m c hrs hall hargs heargs
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons rr rrs' =>
          simp only [List.map_cons, mkTList] at hrs
          have htl : hoSW τ 0 (.loc 4) = mkTList (rrs'.map RuleRecord.raw) :=
            (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).2).1
          exact ih3 rrs' largs gs eargs m c htl
            (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) hargs heargs
    · trivial

private theorem erased_part6a_whnf {env : DeduktiEnv} {store : TTerm → Prop} (hS : StoreOk env store)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ dkRulesPart6a.drop 32)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ErasedCore env Γ' j') Γ p) :
    ErasedCore env Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ErasedCore]
  -- 1. whnf/root
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, ErasedCore] at hsp iw
    intro gs et het
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp [] rfl
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 1) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 2) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    dsimp only [mkTAppSpine] at hteq; rw [hteq] at het
    obtain ⟨eh, eargs, heh, heargs, rfl⟩ := elab_mkTAppSpine_iff.mp het
    rw [erase_mkAppSpine_eq]
    exact iw gs lall eh eargs (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh) heargs
  -- 2. wsp/app
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, ErasedCore] at hsp iw
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp largs hargs
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 3) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 4) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    have hcomb : Elab 0 gs (mkTAppSpine hh lall) (mkAppSpine eh eargs) :=
      hteq ▸ elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩
    obtain ⟨eh', eall, heh', heall, heq⟩ := elab_mkTAppSpine_iff.mp hcomb
    rw [← erase_mkAppSpine_eq, heq, erase_mkAppSpine_eq]
    exact iw gs lall eh' eall (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh') heall
  -- 3. wsp/beta-l
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have iw := (hprems _ List.mem_cons_self).2
    dsimp only [List.map, ErasedCore] at iw
    intro gs largs eh eargs hargs heh heargs
    simp only [toTList?, Option.map_eq_some_iff] at hargs
    obtain ⟨rest, hrest, rfl⟩ := hargs
    cases heargs with | @cons _ eu _ _ hu hrestE =>
    obtain ⟨bb, eA, eb, hbeq, _, hb, rfl⟩ := heh.inv_lam
    have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
    rw [hoSW_beta1 hτb] at iw
    have hsub : Elab 0 gs (hoSubst (hoBetaMap 0 [hoSW τ 0 (.loc 1)]) bb) (subst0 eu eb) :=
      elab_subst0 hb hu
    obtain ⟨eout, heout, hw, hcv⟩ := iw gs rest _ _ hrest hsub hrestE
    refine ⟨eout, heout, hw, .trans _ _ _ ?_ hcv⟩
    rw [List.map_cons, mkEAppSpine_cons, erase]
    have hbstep : ErasedConv env.toTheory (.app (.lam (erase eb)) (erase eu)) (erase (subst0 eu eb)) := by
      rw [subst0, erase_subst]; exact .rel _ _ (.beta _ _)
    exact erasedConv_mkEAppSpine hbstep (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl _⟩)
  -- 4. wsp/beta-u
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have iw := (hprems _ List.mem_cons_self).2
    dsimp only [List.map, ErasedCore] at iw
    intro gs largs eh eargs hargs heh heargs
    simp only [toTList?, Option.map_eq_some_iff] at hargs
    obtain ⟨rest, hrest, rfl⟩ := hargs
    cases heargs with | @cons _ eu _ _ hu hrestE =>
    obtain ⟨bb, eA, eb, hbeq, hb, rfl⟩ := heh.inv_ulam
    have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
    rw [hoSW_beta1 hτb] at iw
    have hsub : Elab 0 gs (hoSubst (hoBetaMap 0 [hoSW τ 0 (.loc 1)]) bb) (subst0 eu eb) :=
      elab_subst0 hb hu
    obtain ⟨eout, heout, hw, hcv⟩ := iw gs rest _ _ hrest hsub hrestE
    refine ⟨eout, heout, hw, .trans _ _ _ ?_ hcv⟩
    rw [List.map_cons, mkEAppSpine_cons, erase]
    have hbstep : ErasedConv env.toTheory (.app (.lam (erase eb)) (erase eu)) (erase (subst0 eu eb)) := by
      rw [subst0, erase_subst]; exact .rel _ _ (.beta _ _)
    exact erasedConv_mkEAppSpine hbstep (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl _⟩)
  -- 5. wsp/lam-v
  · intro gs largs eh eargs hargs heh heargs
    cases hargs; cases heargs; exact ⟨eh, heh, trivial, .refl _⟩
  -- 6. wsp/ulam-v
  · intro gs largs eh eargs hargs heh heargs
    cases hargs; cases heargs; exact ⟨eh, heh, trivial, .refl _⟩
  -- 7. wsp/srt
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      by rw [erase_mkAppSpine_eq]; exact .refl _⟩
  -- 8. wsp/pi
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      by rw [erase_mkAppSpine_eq]; exact .refl _⟩
  -- 9. wsp/fv
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      by rw [erase_mkAppSpine_eq]; exact .refl _⟩
  -- 10. wsp/pvar
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      by rw [erase_mkAppSpine_eq]; exact .refl _⟩
  -- 11. wsp/plam (unreachable in `Elab`)
  · intro gs _ eh _ _ heh _
    generalize ht : TCalcSpec.Term.app "PatLam" _ = t at heh
    cases heh with
    | bvar _ => cases ht
    | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
  -- 12. wsp/delta
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsd := derivable_store_head hctx (by decide) (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsd
    obtain ⟨sym, hsym, hceq', hdeq⟩ := hS.symDef_iff.mp hsd
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map, ErasedCore] at iw
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨_, _, rfl⟩ := heh.inv_const
    have hca := (TCalcSpec.Term.app.inj hceq').2
    have hm : hoSW τ 0 (.loc 0) = sym.modTok := (List.cons.inj hca).1
    have hc : hoSW τ 0 (.loc 1) = sym.nameTok := (List.cons.inj (List.cons.inj hca).2).1
    cases hdr : sym.defRaw with
    | none => rw [hdr] at hdeq; exact absurd (TCalcSpec.Term.app.inj hdeq).1 (by decide)
    | some body =>
        rw [hdr] at hdeq
        have hbody : hoSW τ 0 (.loc 2) = body := (List.cons.inj (TCalcSpec.Term.app.inj hdeq).2).1
        have hdm := sym.defMatch; rw [hdr] at hdm
        cases hdl : sym.defLF with
        | none => rw [hdl] at hdm; exact hdm.elim
        | some bLF =>
            rw [hdl] at hdm
            have hbw : Elab 0 gs body bLF := by
              have hw := hdm.1.weaken_nil gs
              rwa [lift_of_wellScoped hdm.2.2 (Nat.zero_le _)] at hw
            obtain ⟨eout, heout, hwo, hcv⟩ := iw gs largs bLF eargs hargs (hbody ▸ hbw) heargs
            have hlb : env.toTheory.body (encConst (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1))) = some bLF := by
              rw [hm, hc]; change lookupBody env.toSig sym.constName = some bLF
              rw [env.lookupBody_of_mem hsym, hdl]
            refine ⟨eout, heout, hwo, .trans _ _ _ ?_ hcv⟩
            exact erasedConv_mkEAppSpine (.rel _ _ (.delta hlb))
              (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl _⟩)
  -- 13. wsp/rw-nil
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hrb := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      by rw [erase_mkAppSpine_eq]; exact .refl _⟩
  -- 14. wsp/rw-hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsr := derivable_store_head hctx (by decide) (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have itr := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    have iw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      ErasedCore] at hsr itr iw
    obtain ⟨sym, hsym, hceq', hrs_eq⟩ := hS.symRules_iff.mp hsr
    have hca := (TCalcSpec.Term.app.inj hceq').2
    have hm : hoSW τ 0 (.loc 0) = sym.modTok := (List.cons.inj hca).1
    have hc : hoSW τ 0 (.loc 1) = sym.nameTok := (List.cons.inj (List.cons.inj hca).2).1
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨_, _, rfl⟩ := heh.inv_const
    obtain ⟨erhs2, ltail, etail, herhs2, htail_eq, hetail, hcv1⟩ :=
      itr sym.rules largs gs eargs (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1)) hrs_eq
        (fun rr hrr => ⟨env.rulesSynced sym hsym rr hrr,
          (sym.rulesHead rr hrr).1.trans hm.symm, (sym.rulesHead rr hrr).2.trans hc.symm⟩)
        hargs heargs
    obtain ⟨eout, heout, hwo, hcv2⟩ :=
      iw gs ltail erhs2 etail (htail_eq ▸ toTList?_mkTList ltail) herhs2 hetail
    exact ⟨eout, heout, hwo, .trans _ _ _ hcv1 hcv2⟩
  -- 15. wsp/rw-miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hrb := struct_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, elab_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      by rw [erase_mkAppSpine_eq]; exact .refl _⟩

private theorem erased_part6b_top {env : DeduktiEnv} {store : TTerm → Prop} (hS : StoreOk env store)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ dkRulesPart6b.take 14)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ErasedCore env Γ' j') Γ p) :
    ErasedCore env Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ErasedCore]
  -- 1. tcb/go
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map] at ih1 ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih2; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      obtain ⟨htr, hbody⟩ := ih2
      rw [htr] at ih1; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih1
      intro gs eT1 eT2 et eu hT1 hT2 ht hu
      exact ⟨ih1 gs eT1 eT2 hT1 hT2, hbody gs et eu ht hu⟩
    · trivial
  -- 2. tcba/ff
  · trivial
  -- 3. tcba/tt
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := (hprems _ List.mem_cons_self).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; exact ⟨trivial, ih⟩
    · trivial
  -- 4. cb/refl
  · intro gs ea eb ha hb; rw [Elab.erase_eq ha hb]; exact .refl _
  -- 5. cb/app
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps3, rfl, hpi4⟩ := inv_prem_atom hpi3
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi4
    have hsp1 := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hsp2 := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hsc := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have ih := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore] at hsp1 hsp2 hsc ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih
      intro gs ea eb ha hb
      refine ih gs ea eb ha hb (fun hstt => ?_)
      rcases hsc with ⟨_, m, c, hh1, hh2⟩ | hbad
      · obtain ⟨hd1, l1, hs1, _, ha_eq⟩ := hsp1 [] rfl
        obtain ⟨hd2, l2, hs2, _, hb_eq⟩ := hsp2 [] rfl
        have h1a := (TCalcSpec.Term.app.inj hs1).2
        have h2a := (TCalcSpec.Term.app.inj hs2).2
        have e1 : hd1 = .app "Const" [m, c] := ((List.cons.inj h1a).1.symm).trans hh1
        have e2 : hd2 = .app "Const" [m, c] := ((List.cons.inj h2a).1.symm).trans hh2
        have hl1 : hoSW τ 0 (.loc 5) = mkTList l1 := (List.cons.inj (List.cons.inj h1a).2).1
        have hl2 : hoSW τ 0 (.loc 7) = mkTList l2 := (List.cons.inj (List.cons.inj h2a).2).1
        exact ⟨.app "Const" [m, c], l1, l2, hl1 ▸ toTList?_mkTList l1, hl2 ▸ toTList?_mkTList l2,
          by simpa [mkTAppSpine, e1] using ha_eq, by simpa [mkTAppSpine, e2] using hb_eq⟩
      · exact absurd (TCalcSpec.Term.app.inj (hstt.symm.trans hbad)).1 (by decide)
    · trivial
  -- 6. cbh/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih
      intro gs ea eb ha hb hinfo; exact ih gs ea eb ha hb (fun _ => hinfo trivial)
    · trivial
  -- 7. cbh/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, ErasedCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb _
      obtain ⟨ew1, hew1, _, hc1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hc2⟩ := iw2 gs eb hb
      exact .trans _ _ _ hc1 (.trans _ _ _ (icw gs ew1 ew2 hew1 hew2) hc2.symm)
    · trivial
  -- 8. cbl/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have icl := (hprems _ List.mem_cons_self).2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map] at icl ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih
      intro gs ea eb ha hb hinfo
      refine ih gs ea eb ha hb (fun hcr => ?_)
      rw [hcr] at icl; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icl
      obtain ⟨h, l1, l2, hl1, hl2, ha_eq, hb_eq⟩ := hinfo trivial
      rw [ha_eq] at ha; rw [hb_eq] at hb
      obtain ⟨eh1, e1, heh1, he1, rfl⟩ := elab_mkTAppSpine_iff.mp ha
      obtain ⟨eh2, e2, heh2, he2, rfl⟩ := elab_mkTAppSpine_iff.mp hb
      rw [erase_mkAppSpine_eq, erase_mkAppSpine_eq, Elab.erase_eq heh1 heh2]
      exact erasedConv_mkEAppSpine (.refl _) (forall2_map_erased (icl gs l1 l2 e1 e2 hl1 hl2 he1 he2))
    · trivial
  -- 9. cbl/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, ErasedCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb _
      obtain ⟨ew1, hew1, _, hc1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hc2⟩ := iw2 gs eb hb
      exact .trans _ _ _ hc1 (.trans _ _ _ (icw gs ew1 ew2 hew1 hew2) hc2.symm)
    · trivial
  -- 10. cbc/tt
  · intro _ _ _ _ _ h; exact h trivial
  -- 11. cbc/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, ErasedCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb _
      obtain ⟨ew1, hew1, _, hc1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hc2⟩ := iw2 gs eb hb
      exact .trans _ _ _ hc1 (.trans _ _ _ (icw gs ew1 ew2 hew1 hew2) hc2.symm)
    · trivial
  -- 12. cb/non-app-l
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; exact ih
    · trivial
  -- 13. cb/non-app-r
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; exact ih
    · trivial
  -- 14. cbfn/go
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, ErasedCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb
      obtain ⟨ew1, hew1, _, hc1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hc2⟩ := iw2 gs eb hb
      exact .trans _ _ _ hc1 (.trans _ _ _ (icw gs ew1 ew2 hew1 hew2) hc2.symm)
    · trivial

private theorem erased_open_pair_conv {env : DeduktiEnv} {τ : HOSolution}
    {x i1 i2 bound : Nat} {b1 b2 : TTerm} {gs : List Nat} {eb1 eb2 : LF.Term}
    (hsol : solWf (max (max i1 i2) x + 1) bound τ)
    (h1x : i1 ≠ x) (h2x : i2 ≠ x)
    (ht1 : τ (.vLocal i1) = some (.lam b1))
    (ht2 : τ (.vLocal i2) = some (.lam b2))
    (hb1 : Elab 1 gs b1 eb1) (hb2 : Elab 1 gs b2 eb2)
    (hfr : ∃ L : List Nat, ∀ k, bound ≤ k → k ∉ L →
      ∀ gs' e1 e2,
        Elab 0 gs' (hoSW (updLoc τ x (freshAtom k)) 0 (.app "@apply" [.loc i1, .loc x])) e1 →
        Elab 0 gs' (hoSW (updLoc τ x (freshAtom k)) 0 (.app "@apply" [.loc i2, .loc x])) e2 →
        ErasedConv env.toTheory (erase e1) (erase e2)) :
    ErasedConv env.toTheory (erase eb1) (erase eb2) := by
  obtain ⟨L, hL⟩ := hfr
  let k := freshAbove bound (gs ++ L)
  have hbk : bound ≤ k := le_freshAbove _ _
  have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
  have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
  have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
  have h1 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by omega) ht1 hbk)).mpr hb1
  have h2 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by omega) ht2 hbk)).mpr hb2
  rw [← hoSW_beta1_updLoc ht1 h1x] at h1
  rw [← hoSW_beta1_updLoc ht2 h2x] at h2
  exact hL k hbk hkL (k :: gs) eb1 eb2 h1 h2

private theorem erased_part6b_cw {env : DeduktiEnv} {store : TTerm → Prop}
    {Γ r prems concl}
    (hr : r ∈ (dkRulesPart6b.drop 32).take 10)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ErasedCore env Γ' j') Γ p) :
    ErasedCore env Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ErasedCore]
  -- 1. cw/refl
  · intro gs ea eb ha hb; rw [Elab.erase_eq ha hb]; exact .refl _
  -- 2. cw/app-tt
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ErasedCore] at ih1
    dsimp only [List.map] at ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih2; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro gs ew1 ew2 h1 h2
      obtain ⟨ef1, eu1, hf1, hu1, rfl⟩ := h1.inv_app
      obtain ⟨ef2, eu2, hf2, hu2, rfl⟩ := h2.inv_app
      exact ErasedConv.app (ih1 gs ef1 ef2 hf1 hf2) (ih2 gs eu1 eu2 hu1 hu2)
    · trivial
  -- 3. cw/app-ff
  · trivial
  -- 4. cw/pi-tt
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ErasedCore] at ih1
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi2 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt
      intro gs ew1 ew2 h1 h2
      obtain ⟨b1, eA1, eB1, hbe1, hA1, hB1, rfl⟩ := h1.inv_pi
      obtain ⟨b2, eA2, eB2, hbe2, hA2, hB2, rfl⟩ := h2.inv_pi
      have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hB1))
      have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hB2))
      have hBcv := erased_open_pair_conv (x := 4) (fun i hi => hsol i (Nat.lt_of_lt_of_le hi (by decide)))
        (by decide) (by decide) ht1 ht2 hB1 hB2
        ⟨L, fun k hbk hkL => by
          have hk := (hL k hbk hkL).2
          dsimp only [List.map] at hk
          rw [hoSW_updLoc_ne (by decide), hrtt] at hk
          exact hk⟩
      exact ErasedConv.pi (ih1 gs eA1 eA2 hA1 hA2) hBcv
    · trivial
  -- 5. cw/pi-ff
  · trivial
  -- 6. cw/lam-ll
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 hprems
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt
      intro gs ew1 ew2 h1 h2
      obtain ⟨b1, _, eb1, hbe1, _, hb1, rfl⟩ := h1.inv_lam
      obtain ⟨b2, _, eb2, hbe2, _, hb2, rfl⟩ := h2.inv_lam
      have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1))
      have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2))
      exact ErasedConv.lam (erased_open_pair_conv (x := 4) (fun i hi => hsol i (Nat.lt_of_lt_of_le hi (by decide)))
        (by decide) (by decide) ht1 ht2 hb1 hb2
        ⟨L, fun k hbk hkL => by
          have hk := (hL k hbk hkL).2; dsimp only [List.map] at hk
          rw [hoSW_updLoc_ne (by decide), hrtt] at hk; exact hk⟩)
    · trivial
  -- 7. cw/lam-lu
  · obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hprems
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt
      intro gs ew1 ew2 h1 h2
      obtain ⟨b1, _, eb1, hbe1, _, hb1, rfl⟩ := h1.inv_lam
      obtain ⟨b2, _, eb2, hbe2, hb2, rfl⟩ := h2.inv_ulam
      have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1))
      have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2))
      exact ErasedConv.lam (erased_open_pair_conv (x := 0) (fun i hi => hsol i (Nat.lt_of_lt_of_le hi (by decide)))
        (by decide) (by decide) ht1 ht2 hb1 hb2
        ⟨L, fun k hbk hkL => by
          have hk := (hL k hbk hkL).2; dsimp only [List.map] at hk
          rw [hoSW_updLoc_ne (by decide), hrtt] at hk; exact hk⟩)
    · trivial
  -- 8. cw/lam-ul
  · obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi hprems
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt
      intro gs ew1 ew2 h1 h2
      obtain ⟨b1, _, eb1, hbe1, hb1, rfl⟩ := h1.inv_ulam
      obtain ⟨b2, _, eb2, hbe2, _, hb2, rfl⟩ := h2.inv_lam
      have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1))
      have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2))
      exact ErasedConv.lam (erased_open_pair_conv (x := 0) (fun i hi => hsol i (Nat.lt_of_lt_of_le hi (by decide)))
        (by decide) (by decide) ht1 ht2 hb1 hb2
        ⟨L, fun k hbk hkL => by
          have hk := (hL k hbk hkL).2; dsimp only [List.map] at hk
          rw [hoSW_updLoc_ne (by decide), hrtt] at hk; exact hk⟩)
    · trivial
  -- 9. cw/lam-uu
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 hprems
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt
      intro gs ew1 ew2 h1 h2
      obtain ⟨b1, _, eb1, hbe1, hb1, rfl⟩ := h1.inv_ulam
      obtain ⟨b2, _, eb2, hbe2, hb2, rfl⟩ := h2.inv_ulam
      have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1))
      have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2))
      exact ErasedConv.lam (erased_open_pair_conv (x := 2) (fun i hi => hsol i (Nat.lt_of_lt_of_le hi (by decide)))
        (by decide) (by decide) ht1 ht2 hb1 hb2
        ⟨L, fun k hbk hkL => by
          have hk := (hL k hbk hkL).2; dsimp only [List.map] at hk
          rw [hoSW_updLoc_ne (by decide), hrtt] at hk; exact hk⟩)
    · trivial
  -- 10. cw/clash
  · trivial

private theorem erased_part6b_ec {env : DeduktiEnv} {store : TTerm → Prop} (hS : StoreOk env store)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ dkRulesPart6b.drop 56)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ErasedCore env Γ' j') Γ p) :
    ErasedCore env Γ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ErasedCore]
  -- 1. cl/nil
  · intro _ _ _ _ _ h1 h2 he1 he2; cases h1; cases h2; cases he1; cases he2; exact .nil
  -- 2..3. cl/len1, cl/len2
  · trivial
  · trivial
  -- 4. cl/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ErasedCore] at ih1
    dsimp only [List.map] at ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih2; dsimp only [ErasedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro gs l1 l2 e1 e2 hl1 hl2 he1 he2
      simp only [toTList?, Option.map_eq_some_iff] at hl1 hl2
      obtain ⟨r1, hr1, rfl⟩ := hl1; obtain ⟨r2, hr2, rfl⟩ := hl2
      cases he1 with | cons hx he1' =>
      cases he2 with | cons hy he2' =>
      exact .cons (ih1 gs _ _ hx hy) (ih2 gs r1 r2 _ _ hr1 hr2 he1' he2')
    · trivial
  -- 5. cl/ff
  · trivial
  -- 6. ec/conv
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_reset1 hpi
    have ic := (hprems _ List.mem_cons_self).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ErasedCore] at ic
    intro gs ea eb σ ha hb _
    exact erasedConv_einstantiate_term env.closedBodies σ gs.length (ic gs ea eb ha hb)
  -- 7. ec/hyp
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
    obtain ⟨ps5, rfl, _⟩ := inv_prem_reset1 hpi4
    have heqmem := struct_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have ica := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    have icb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, ErasedCore] at heqmem ica icb
    intro gs ea eb σ ha hb heqs
    obtain ⟨el0, er0, hel0, her0, hlr⟩ := heqs _ _ heqmem
    have hca := erasedConv_einstantiate_term env.closedBodies σ gs.length
      (ica gs ea _ ha (hel0.weaken_nil gs))
    have hcb := erasedConv_einstantiate_term env.closedBodies σ gs.length
      (icb gs eb _ hb (her0.weaken_nil gs))
    rw [erase_lift, elift_einst_comm] at hca hcb
    have hmid := erasedConv_elift env.closedBodies gs.length 0 hlr
    exact .trans _ _ _ hca (.trans _ _ _ hmid hcb.symm)
  -- 8. ec/app
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
    obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
    obtain ⟨ps5, rfl, hpi5⟩ := inv_prem_atom hpi4
    obtain ⟨ps6, rfl, _⟩ := inv_prem_atom hpi5
    have iwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    have iwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    have ief := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
    have ieu := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ErasedCore] at iwa iwb ief ieu
    intro gs ea eb σ ha hb heqs
    obtain ⟨ew1, hew1, _, hca⟩ := iwa gs ea ha
    obtain ⟨ew2, hew2, _, hcb⟩ := iwb gs eb hb
    obtain ⟨ef1, eu1, hf1, hu1, rfl⟩ := hew1.inv_app
    obtain ⟨ef2, eu2, hf2, hu2, rfl⟩ := hew2.inv_app
    have hc1 := erasedConv_einstantiate_term env.closedBodies σ gs.length hca
    have hc2 := erasedConv_einstantiate_term env.closedBodies σ gs.length hcb
    exact .trans _ _ _ hc1 (.trans _ _ _
      (ErasedConv.app (ief gs ef1 ef2 σ hf1 hf2 heqs) (ieu gs eu1 eu2 σ hu1 hu2 heqs)) hc2.symm)
  -- 9. ec/pi
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
    obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
    obtain ⟨ps5, rfl, hpi5⟩ := inv_prem_atom hpi4
    have iwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    have iwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    have iea := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi5 (fun q hq =>
      hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))))
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ErasedCore] at iwa iwb iea
    intro gs ea eb σ ha hb heqs
    obtain ⟨ew1, hew1, _, hca⟩ := iwa gs ea ha
    obtain ⟨ew2, hew2, _, hcb⟩ := iwb gs eb hb
    obtain ⟨b1, eA1, eB1, hbe1, hA1, hB1, rfl⟩ := hew1.inv_pi
    obtain ⟨b2, eA2, eB2, hbe2, hA2, hB2, rfl⟩ := hew2.inv_pi
    have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hB1))
    have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hB2))
    let k := freshAbove bound (gs ++ L)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
    have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
    have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
    have h1 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1 hbk)).mpr hB1
    have h2 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2 hbk)).mpr hB2
    rw [← hoSW_beta1_updLoc (x := 6) ht1 (by decide)] at h1
    rw [← hoSW_beta1_updLoc (x := 6) ht2 (by decide)] at h2
    have hBcv := (hL k hbk hkL).2 (k :: gs) eB1 eB2 σ h1 h2 heqs
    have hc1 := erasedConv_einstantiate_term env.closedBodies σ gs.length hca
    have hc2 := erasedConv_einstantiate_term env.closedBodies σ gs.length hcb
    exact .trans _ _ _ hc1 (.trans _ _ _
      (ErasedConv.pi (iea gs eA1 eA2 σ hA1 hA2 heqs) (by simpa [List.length_cons] using hBcv))
      hc2.symm)
  -- 10. ec/lam
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
    obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
    have iwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    have iwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi4 (fun q hq =>
      hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hq)))))
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ErasedCore] at iwa iwb
    intro gs ea eb σ ha hb heqs
    obtain ⟨ew1, hew1, _, hca⟩ := iwa gs ea ha
    obtain ⟨ew2, hew2, _, hcb⟩ := iwb gs eb hb
    obtain ⟨b1, _, eb1, hbe1, _, hb1, rfl⟩ := hew1.inv_lam
    obtain ⟨b2, _, eb2, hbe2, _, hb2, rfl⟩ := hew2.inv_lam
    have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1))
    have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2))
    let k := freshAbove bound (gs ++ L)
    have hbk : bound ≤ k := le_freshAbove _ _
    have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
    have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
    have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
    have h1 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1 hbk)).mpr hb1
    have h2 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2 hbk)).mpr hb2
    rw [← hoSW_beta1_updLoc (x := 6) ht1 (by decide)] at h1
    rw [← hoSW_beta1_updLoc (x := 6) ht2 (by decide)] at h2
    have hBcv := (hL k hbk hkL).2 (k :: gs) eb1 eb2 σ h1 h2 heqs
    have hc1 := erasedConv_einstantiate_term env.closedBodies σ gs.length hca
    have hc2 := erasedConv_einstantiate_term env.closedBodies σ gs.length hcb
    exact .trans _ _ _ hc1 (.trans _ _ _
      (ErasedConv.lam (by simpa [List.length_cons] using hBcv)) hc2.symm)

/-- **Unconditional domain-erased soundness** of all 15 Part 6 strategy predicates
    (**zero** confluence, **zero** subject reduction, **zero** left-linearity). -/
theorem erased_conv_sound {env : DeduktiEnv} {store : TTerm → Prop} (hS : StoreOk env store)
    {Γ : List (String × TTerm)} (hΓ : CtxOnlyFamHeads Γ) {j : TTerm}
    (hd : SDerivable (DeduktiTheory store) Γ j) : ErasedCore env Γ j := by
  refine dk_strong_ind (ErasedCore env)
    (fun Γ f j hc hm => ?_)
    (fun Γ a _ ha => ?_)
    (fun Γ r inst hc hr hi hprems => ?_) hΓ hd
  · rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      exact erasedCore_of_non_conv (by decide)
  · obtain ⟨p, x, y, rfl, hmem⟩ := hS.only_tables ha
    apply erasedCore_of_non_conv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · cases inst with
    | mk prems concl =>
      by_cases hnc : ruleHasNonConvHead r = true
      · exact erasedCore_of_non_conv_rule hnc hi
      · have hncf : ruleHasNonConvHead r = false := by cases hb : ruleHasNonConvHead r <;> simp_all
        simp only [dkRules, List.mem_append] at hr
        rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h2]))).elim
        · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h3]))).elim
        · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h4]))).elim
        · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h5]))).elim
        · have hd15 := part6a_mem_drop15 h6a hncf
          rcases List.mem_append.mp ((List.take_append_drop 17 (dkRulesPart6a.drop 15)).symm ▸ hd15) with
            hmp | hw
          · exact erased_part6a_mp hS hc hmp hi hprems
          · rw [List.drop_drop] at hw
            exact erased_part6a_whnf hS hc hw hi hprems
        · rcases part6b_mem_conv h6b hncf with htop | hcw | hec
          · exact erased_part6b_top hS hc htop hi hprems
          · exact erased_part6b_cw hcw hi hprems
          · exact erased_part6b_ec hS hc hec hi hprems

theorem whnf_erased_sound {env store} (hS : StoreOk env store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {t out gs et} (hd : SDerivable (DeduktiTheory store) Γ (.app "whnf" [t, out]))
    (het : Elab 0 gs t et) :
    ∃ eout, Elab 0 gs out eout ∧ isWhnfTTerm out ∧ ErasedConv env.toTheory (erase et) (erase eout) :=
  erased_conv_sound hS hΓ hd gs et het

theorem conv_b_erased_sound {env store} (hS : StoreOk env store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b gs ea eb} (hd : SDerivable (DeduktiTheory store) Γ (.app "conv-b" [a, b, .app "tt" []]))
    (ha : Elab 0 gs a ea) (hb : Elab 0 gs b eb) :
    ErasedConv env.toTheory (erase ea) (erase eb) :=
  erased_conv_sound hS hΓ hd gs ea eb ha hb

theorem typed_conv_b_erased_sound {env store} (hS : StoreOk env store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {T1 T2 t u gs eT1 eT2 et eu}
    (hd : SDerivable (DeduktiTheory store) Γ (.app "typed-conv-b" [T1, T2, t, u, .app "tt" []]))
    (hT1 : Elab 0 gs T1 eT1) (hT2 : Elab 0 gs T2 eT2) (ht : Elab 0 gs t et) (hu : Elab 0 gs u eu) :
    ErasedConv env.toTheory (erase eT1) (erase eT2) ∧ ErasedConv env.toTheory (erase et) (erase eu) :=
  erased_conv_sound hS hΓ hd gs eT1 eT2 et eu hT1 hT2 ht hu

theorem econv_erased_sound {env store} (hS : StoreOk env store) {Γ} (hΓ : CtxOnlyFamHeads Γ)
    {a b gs ea eb} {σ : Nat → ETerm}
    (hd : SDerivable (DeduktiTheory store) Γ (.app "econv" [a, b]))
    (ha : Elab 0 gs a ea) (hb : Elab 0 gs b eb)
    (heqs : ∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γ →
      ∃ el er, Elab 0 [] l el ∧ Elab 0 [] r er ∧
        ErasedConv env.toTheory (einst σ (erase el)) (einst σ (erase er))) :
    ErasedConv env.toTheory (einstantiate σ gs.length (erase ea))
      (einstantiate σ gs.length (erase eb)) :=
  erased_conv_sound hS hΓ hd gs ea eb σ ha hb heqs

/-! ## Pass C: Left-linear forward reduction soundness (`whnf_reduces_sound`) -/

def LFSubOk (gs : List Nat) (bs : List (TTerm × TTerm)) : Prop :=
  ∀ k v, lookupBind bs k = some v → closedAtom k = true → ∃ lv, toLFTerm? 0 gs v = some lv

def LFAssignMatches (gs : List Nat) (bs : List (TTerm × TTerm)) (τ : Nat → LF.Term) : Prop :=
  ∀ k v, lookupBind bs k = some v → closedAtom k = true →
    toLFTerm? 0 gs v = some (τ (encTermNat k))

def DisjBind (bs : List (TTerm × TTerm)) (vs : List Nat) : Prop :=
  ∀ i ∈ vs, ∀ k, closedAtom k = true → encTermNat k = i → lookupBind bs k = none

def BindsWithin (bs bs' : List (TTerm × TTerm)) (vs : List Nat) : Prop :=
  ∀ k v, lookupBind bs' k = some v → closedAtom k = true →
    lookupBind bs k = some v ∨ encTermNat k ∈ vs

private theorem bindsWithin_refl (bs : List (TTerm × TTerm)) (vs : List Nat) :
    BindsWithin bs bs vs := fun _ _ h _ => Or.inl h

private theorem bindsWithin_trans {b0 b1 b2 v1 v2}
    (h1 : BindsWithin b0 b1 v1) (h2 : BindsWithin b1 b2 v2) :
    BindsWithin b0 b2 (v1 ++ v2) := by
  intro k v hlk hkc
  rcases h2 k v hlk hkc with h1' | hv2
  · rcases h1 k v h1' hkc with h0 | hv1
    · exact Or.inl h0
    · exact Or.inr (List.mem_append_left _ hv1)
  · exact Or.inr (List.mem_append_right _ hv2)

private theorem disjBind_step {b0 b1 v1 v2}
    (hd : DisjBind b0 (v1 ++ v2)) (hb : BindsWithin b0 b1 v1)
    (hdisj : ∀ i ∈ v1, i ∉ v2) : DisjBind b1 v2 := by
  intro i hi k hkc hki
  cases hlk : lookupBind b1 k with
  | none => rfl
  | some v =>
      rcases hb k v hlk hkc with h0 | hv1
      · rw [hd i (List.mem_append_right _ hi) k hkc hki] at h0; cases h0
      · exact (hdisj i (hki ▸ hv1) hi).elim

/-- Forward reduction specification for the 5 weak-head strategy predicates (`dkRulesPart6a.drop 15`).
    Under `env.allLeftLinear` and `env.allTransparentNoULam`, `mp/pv-eq` and `ULam` rules are
    unreachable and `whnf` produces genuine Church-style `Reduces env.toTheory` with **zero**
    confluence and **zero** subject reduction! -/
def WhnfRedCore (env : DeduktiEnv) : TTerm → Prop
  | .app "match-pat" [sig, p, t, res] =>
      whenMOk res fun sig' =>
        ∀ bs gs ep et, toTBinds? sig = some bs → LFSubOk gs bs →
          toLFTerm? 0 [] p = some ep → algebraic false ep = true →
          (patternVars ep).Nodup → DisjBind bs (patternVars ep) →
          toLFTerm? 0 gs t = some et →
          ∃ bs', toTBinds? sig' = some bs' ∧ ExtendsBind bs bs' ∧ LFSubOk gs bs' ∧
            BindsWithin bs bs' (patternVars ep) ∧ CoversPVars bs' (patternVars ep) ∧
            ∀ τ, LFAssignMatches gs bs' τ → Reduces env.toTheory et (inst τ ep)
  | .app "match-pats" [sig, ps, xs, res] =>
      whenMOk res fun sig' =>
        ∀ bs gs lps lxs eps exs, toTBinds? sig = some bs → LFSubOk gs bs →
          toTList? ps = some lps → toTList? xs = some lxs →
          List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps →
          (∀ ep ∈ eps, algebraic false ep = true) →
          (eps.map patternVars).flatten.Nodup → DisjBind bs (eps.map patternVars).flatten →
          List.Forall₂ (fun x ex => toLFTerm? 0 gs x = some ex) lxs exs →
          ∃ bs', toTBinds? sig' = some bs' ∧ ExtendsBind bs bs' ∧ LFSubOk gs bs' ∧
            BindsWithin bs bs' (eps.map patternVars).flatten ∧
            CoversPVars bs' (eps.map patternVars).flatten ∧
            ∀ τ, LFAssignMatches gs bs' τ →
              List.Forall₂ (fun ex ep => Reduces env.toTheory ex (inst τ ep)) exs eps
  | .app "try-rules" [rs, args, res] =>
      whenRwHit res fun rhs2 tail =>
        ∀ (rrs : List RuleRecord) (largs : List TTerm) (gs : List Nat) (eargs : List LF.Term)
          (m c : TTerm),
          rs = mkTList (rrs.map RuleRecord.raw) →
          (∀ rr ∈ rrs, rr ∈ env.allRules ∧ rr.modTok = m ∧ rr.nameTok = c) →
          toTList? args = some largs →
          List.Forall₂ (fun a ea => toLFTerm? 0 gs a = some ea) largs eargs →
          ∃ erhs2 ltail etail,
            toLFTerm? 0 gs rhs2 = some erhs2 ∧
            tail = mkTList ltail ∧
            List.Forall₂ (fun a ea => toLFTerm? 0 gs a = some ea) ltail etail ∧
            Reduces env.toTheory (mkAppSpine (.con (encConst m c)) eargs) (mkAppSpine erhs2 etail)
  | .app "whnf" [t, out] =>
      ∀ gs et, toLFTerm? 0 gs t = some et →
        ∃ eout, toLFTerm? 0 gs out = some eout ∧ isWhnfTTerm out ∧ Reduces env.toTheory et eout
  | .app "whnf-sp" [h, args, out] =>
      ∀ gs largs eh eargs, toTList? args = some largs →
        toLFTerm? 0 gs h = some eh →
        List.Forall₂ (fun a ea => toLFTerm? 0 gs a = some ea) largs eargs →
        ∃ eout, toLFTerm? 0 gs out = some eout ∧ isWhnfTTerm out ∧
          Reduces env.toTheory (mkAppSpine eh eargs) eout
  | _ => True

private theorem whnfRedCore_of_non_whnf {env h args} (hn : isWhnfHead h = false) :
    WhnfRedCore env (.app h args) := by
  unfold WhnfRedCore
  split <;> (try trivial)
  all_goals
    rename_i heq
    have := (TCalcSpec.Term.app.inj heq).1
    subst this; simp [isWhnfHead] at hn

private theorem whnfRedCore_of_non_whnf_rule {env store r inst}
    (hr : ruleHasNonWhnfHead r = true) (hi : InferInst store dkFamHead r inst) :
    WhnfRedCore env inst.concl := by
  obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
  unfold ruleHasNonWhnfHead at hr
  simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hr
  cases c with
  | app h args =>
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hr
      rw [hceq, hoSW_app_of_ne hr.1]
      exact whnfRedCore_of_non_whnf hr.2
  | _ => simp at hr

private theorem part6a_mem_drop15_whnf {r : PaperRule} (h6a : r ∈ dkRulesPart6a)
    (hc : ruleHasNonWhnfHead r = false) : r ∈ dkRulesPart6a.drop 15 := by
  have h15 : (dkRulesPart6a.take 15).all ruleHasNonWhnfHead = true := by decide +kernel
  rcases List.mem_append.mp ((List.take_append_drop 15 dkRulesPart6a).symm ▸ h6a) with ht | hd
  · have := List.all_eq_true.mp h15 r ht; rw [this] at hc; cases hc
  · exact hd

private theorem forall2_map_right_lf {β : Type} {g : β → LF.Term} {R : LF.Term → LF.Term → Prop}
    {xs : List LF.Term} {ys : List β} (h : List.Forall₂ (fun x y => R x (g y)) xs ys) :
    List.Forall₂ R xs (ys.map g) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons hx ih

private theorem whnf_red_part6a_mp {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ (dkRulesPart6a.drop 15).take 17)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ WhnfRedCore env j') Γ p) :
    WhnfRedCore env concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [WhnfRedCore]
  -- 1. mp/pv-new
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hlk := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    dsimp only [List.map, StructCore] at hlk
    intro bs gs ep et hbs hok hep _ _ _ het
    rcases hlk bs hbs with ⟨_, hnone⟩ | ⟨_, hbad, _⟩
    · obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
      refine ⟨(hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2)) :: bs, by simp [toTBinds?, hbs],
        extendsBind_cons_none hnone, ?_, ?_, ?_, ?_⟩
      · intro j v hjv hjc
        unfold lookupBind at hjv
        by_cases hjk : j = hoSW τ 0 (.loc 1)
        · subst hjk; simp [(termEqB_iff _ _).mpr rfl] at hjv; subst hjv; exact ⟨et, het⟩
        · have hf : termEqB j (hoSW τ 0 (.loc 1)) = false := by
            cases hb : termEqB j _ <;> [rfl; exact (hjk ((termEqB_iff _ _).mp hb)).elim]
          simp [hf] at hjv; exact hok j v hjv hjc
      · intro j v hjv _
        unfold lookupBind at hjv
        by_cases hjk : j = hoSW τ 0 (.loc 1)
        · subst hjk; exact Or.inr (by simp [patternVars])
        · have hf : termEqB j (hoSW τ 0 (.loc 1)) = false := by
            cases hb : termEqB j _ <;> [rfl; exact (hjk ((termEqB_iff _ _).mp hb)).elim]
          simp [hf] at hjv; exact Or.inl hjv
      · intro i hi; simp [patternVars] at hi; subst hi
        exact ⟨hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2), hkc, rfl,
          by simp [lookupBind, (termEqB_iff _ _).mpr rfl]⟩
      · intro ρ hρ
        have hhit : lookupBind ((hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2)) :: bs)
            (hoSW τ 0 (.loc 1)) = some (hoSW τ 0 (.loc 2)) := by
          simp [lookupBind, (termEqB_iff _ _).mpr rfl]
        have htv := hρ _ _ hhit hkc
        have heq : et = ρ (encTermNat (hoSW τ 0 (.loc 1))) := Option.some.inj (het.symm.trans htv)
        simp only [Nat.zero_add, List.length_nil, inst_var, heq]; exact .refl
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
  -- 2. mp/pv-eq (UNREACHABLE under left-linearity!)
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hlk := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hlk
    intro bs gs ep _ hbs _ hep _ _ hdisj _
    rcases hlk bs hbs with ⟨hbad, _⟩ | ⟨prev, _, hsome⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
    · obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
      have hnone := hdisj (encTermNat (hoSW τ 0 (.loc 1))) (by simp [patternVars])
        (hoSW τ 0 (.loc 1)) hkc rfl
      rw [hnone] at hsome; cases hsome
  -- 3. mp/pv-neq
  · trivial
  -- 4. mp/const-hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hw := (hprems _ List.mem_cons_self).2
    have hsp := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfRedCore] at hw hsp
    intro bs gs ep et hbs hok hep _ _ _ het
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hep).inv_const
    obtain ⟨etw, hetw, _, hred⟩ := hw gs et het
    obtain ⟨hh, hall, hspeq, _, htw⟩ := hsp [] rfl
    have hspA := (TCalcSpec.Term.app.inj hspeq).2
    have hheq : hh = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj hspA).1.symm
    have hnil : mkTList hall = .app "nil" [] := (List.cons.inj (List.cons.inj hspA).2).1.symm
    cases hall with
    | cons _ _ => exact absurd (TCalcSpec.Term.app.inj hnil).1 (by decide)
    | nil =>
        subst hheq; dsimp only [mkTAppSpine] at htw; rw [htw] at hetw
        obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hetw).inv_const
        exact ⟨bs, hbs, extendsBind_refl bs, hok, bindsWithin_refl bs _,
          fun _ hi => by simp [patternVars] at hi, fun _ _ => hred⟩
  -- 5..6. mp/const-ar, mp/const-hd
  · trivial
  · trivial
  -- 7. mp/app-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsp1 := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsp2 := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have hmps := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfRedCore] at hsp1 hw hsp2 hmps
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i sig' hres
      rw [hres] at hmps; dsimp only [WhnfRedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at hmps
      intro bs gs ep et hbs hok hep halg hnd hdisj het
      obtain ⟨h1, lps, hsp1eq, _, hp_eq⟩ := hsp1 [] rfl
      have h1a := (TCalcSpec.Term.app.inj hsp1eq).2
      have hh1 : h1 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h1a).1.symm
      have hlps : hoSW τ 0 (.loc 4) = mkTList lps := (List.cons.inj (List.cons.inj h1a).2).1
      subst hh1; dsimp only [mkTAppSpine] at hp_eq; rw [hp_eq] at hep
      obtain ⟨ehp, eps, hehp, hpsEl, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hep
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hehp).inv_const
      simp only [patternVars_mkAppSpine, patternVars, List.nil_append] at hnd hdisj
      obtain ⟨etw, hetw, _, hred⟩ := hw gs et het
      obtain ⟨h2, largs, hsp2eq, _, htw_eq⟩ := hsp2 [] rfl
      have h2a := (TCalcSpec.Term.app.inj hsp2eq).2
      have hh2 : h2 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h2a).1.symm
      have hlargs : hoSW τ 0 (.loc 7) = mkTList largs := (List.cons.inj (List.cons.inj h2a).2).1
      subst hh2; dsimp only [mkTAppSpine] at htw_eq; rw [htw_eq] at hetw
      obtain ⟨ehtw, eargs, hehtw, heargs, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hetw
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hehtw).inv_const
      obtain ⟨bs', hbs', hext, hok', hbw, hcov, hmatch⟩ :=
        hmps bs gs lps largs eps eargs hbs hok (hlps ▸ toTList?_mkTList lps)
          (hlargs ▸ toTList?_mkTList largs) hpsEl (algebraic_mkAppSpine_con_inv halg) hnd hdisj heargs
      refine ⟨bs', hbs', hext, hok', ?_, ?_, ?_⟩
      · simpa [patternVars_mkAppSpine, patternVars] using hbw
      · simpa [patternVars_mkAppSpine, patternVars] using hcov
      · intro ρ hρ
        rw [inst, instantiate_mkAppSpine]
        exact hred.trans (reduces_mkAppSpine .refl (forall2_map_right_lf (hmatch ρ hρ)))
    · trivial
  -- 8. mp/app-hd
  · trivial
  -- 9. mps/nil
  · intro bs gs lps lxs eps exs hbs hok hps hxs hpe _ _ _ hxe
    cases hps; cases hxs; cases hpe; cases hxe
    exact ⟨bs, hbs, extendsBind_refl bs, hok, bindsWithin_refl bs _,
      fun _ h => by simp at h, fun _ _ => .nil⟩
  -- 10..11. mps/len1, mps/len2
  · trivial
  · trivial
  -- 12. mps/step-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      WhnfRedCore] at ih1 ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i sig' hres
      rw [hres] at ih2; dsimp only [WhnfRedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro bs gs lps lxs eps exs hbs hok hps hxs hpe halg hnd hdisj hxe
      simp only [toTList?, Option.map_eq_some_iff] at hps hxs
      obtain ⟨rps, hrps, rfl⟩ := hps; obtain ⟨rxs, hrxs, rfl⟩ := hxs
      cases hpe with | cons hp hpe' =>
      cases hxe with | cons hx hxe' =>
      simp only [List.map_cons, List.flatten_cons] at hnd hdisj
      rw [List.nodup_append] at hnd
      have hdisj1 : DisjBind bs (patternVars _) :=
        fun i hi => hdisj i (List.mem_append_left _ hi)
      obtain ⟨bs1, hbs1, hext1, hok1, hbw1, hcov1, hm1⟩ :=
        ih1 bs gs _ _ hbs hok hp (halg _ List.mem_cons_self) hnd.1 hdisj1 hx
      have hdisj2 := disjBind_step hdisj hbw1 (fun i hi1 hi2 => hnd.2.2 i hi1 i hi2 rfl)
      obtain ⟨bs2, hbs2, hext2, hok2, hbw2, hcov2, hm2⟩ :=
        ih2 bs1 gs rps rxs _ _ hbs1 hok1 hrps hrxs hpe'
          (fun u hu => halg u (List.mem_cons_of_mem _ hu)) hnd.2.1 hdisj2 hxe'
      refine ⟨bs2, hbs2, extendsBind_trans hext1 hext2, hok2, ?_, ?_, ?_⟩
      · simpa [List.map_cons, List.flatten_cons] using bindsWithin_trans hbw1 hbw2
      · intro i hi
        simp only [List.map_cons, List.flatten_cons, List.mem_append] at hi
        rcases hi with h1 | h2
        · exact coversPVars_mono hext2 hcov1 i h1
        · exact hcov2 i h2
      · intro ρ hρ
        have hρ1 : LFAssignMatches gs bs1 ρ := fun k v hlk => hρ k v (hext2 k v hlk)
        exact .cons (hm1 ρ hρ1) (hm2 ρ hρ)
    · trivial
  -- 13..14. mps/step-no, tr/nil
  · trivial
  · trivial
  -- 15. tr/short
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, WhnfRedCore] at ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i rhs2 tail hout
      rw [hout] at ih2; dsimp only [WhnfRedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro rrs largs gs eargs m c hrs hall hargs heargs
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons rr rrs' =>
          simp only [List.map_cons, mkTList] at hrs
          have htl : hoSW τ 0 (.loc 2) = mkTList (rrs'.map RuleRecord.raw) :=
            (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).2).1
          exact ih2 rrs' largs gs eargs m c htl
            (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) hargs heargs
    · trivial
  -- 16. tr/hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hpfx := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hmps := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hspv := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfRedCore] at hpfx hmps hspv
    intro rrs largs gs eargs m c hrs hall hargs heargs
    cases rrs with
    | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
    | cons rr rrs' =>
        simp only [List.map_cons, mkTList] at hrs
        have hhd := (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).1
        rw [rr.rawEq] at hhd
        have hra := (TCalcSpec.Term.app.inj hhd).2
        have hsp_eq := (List.cons.inj (List.cons.inj hra).2).1
        have hrhs_eq : hoSW τ 0 (.loc 5) = rr.rhs :=
          (List.cons.inj (List.cons.inj (List.cons.inj hra).2).2).1
        have hps_eq : hoSW τ 0 (.loc 0) = mkTList rr.ps :=
          (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hsp_eq).2).2).1
        obtain ⟨hrr_mem, hrm, hrc⟩ := hall rr List.mem_cons_self
        subst hrm; subst hrc
        rcases hpfx rr.ps largs (hps_eq ▸ toTList?_mkTList rr.ps) hargs with
          ⟨hbad, _⟩ | ⟨lpre, ltail, hok_eq, _, hlargs_eq⟩
        · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
        · have hoa := (TCalcSpec.Term.app.inj hok_eq).2
          have hpre_eq : hoSW τ 0 (.loc 2) = mkTList lpre := (List.cons.inj hoa).1
          have htail_eq : hoSW τ 0 (.loc 3) = mkTList ltail := (List.cons.inj (List.cons.inj hoa).2).1
          rw [hlargs_eq] at heargs
          obtain ⟨epre, etail, rfl, hpreEl, htailEl⟩ := forall2_split_append heargs
          have hnd : (rr.eps.map patternVars).flatten.Nodup := by
            have := of_decide_eq_true (hll rr hrr_mem)
            simpa [RuleRecord.lhsLF, patternVars_mkAppSpine, patternVars] using this
          obtain ⟨bs', hbs', _, hok', _, _, hmatch⟩ :=
            hmps [] gs rr.ps lpre rr.eps epre rfl (fun _ _ h => by cases h)
              (hps_eq ▸ toTList?_mkTList rr.ps) (hpre_eq ▸ toTList?_mkTList lpre)
              rr.psElab (algebraic_mkAppSpine_con_inv rr.isAlgebraic) hnd
              (fun _ _ _ _ _ => rfl) hpreEl
          obtain ⟨ρ, hρm, hρmiss⟩ := exists_lf_assign_of_toLFTerm hok'
          have hrhs_lf : toLFTerm? 0 [] rr.rhs = some rr.erhs :=
            toLFTerm?_of_elab_noULam rr.rhsElab (hnu.2 rr hrr_mem)
          have hrhs_w : toLFTerm? 0 gs rr.rhs = some (lift gs.length 0 rr.erhs) :=
            toLFTerm?_weaken_nil hrhs_lf gs
          have hrhs2_lf := (hspv bs' hbs').2 gs _ ρ (hrhs_eq ▸ hrhs_w) hρm hρmiss
          rw [instAbove_lift_eq_inst] at hrhs2_lf
          refine ⟨inst ρ rr.erhs, ltail, etail, hrhs2_lf, htail_eq, htailEl, ?_⟩
          rw [mkAppSpine_append]
          have hstep1 : Reduces env.toTheory
              (mkAppSpine (.con (encConst rr.modTok rr.nameTok)) epre)
              (inst ρ rr.lfRule.lhs) := by
            show Reduces env.toTheory _ (inst ρ (mkAppSpine (.con rr.headName) rr.eps))
            rw [inst, instantiate_mkAppSpine]
            exact reduces_mkAppSpine .refl (forall2_map_right_lf (hmatch ρ hρm))
          have hrule_mem : env.toTheory.rule rr.lfRule :=
            List.mem_map.mpr ⟨rr, hrr_mem, rfl⟩
          have hstep2 : Reduces env.toTheory (inst ρ rr.lfRule.lhs) (inst ρ rr.erhs) :=
            .single (Step.root (.rule ρ hrule_mem))
          exact reduces_mkAppSpine (hstep1.trans hstep2)
            (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl⟩)
  -- 17. tr/miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have ih3 := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    simp only [List.map, WhnfRedCore] at ih3
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i rhs2 tail hout
      rw [hout] at ih3; dsimp only [WhnfRedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih3
      intro rrs largs gs eargs m c hrs hall hargs heargs
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons rr rrs' =>
          simp only [List.map_cons, mkTList] at hrs
          have htl : hoSW τ 0 (.loc 4) = mkTList (rrs'.map RuleRecord.raw) :=
            (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hrs).2).2).1
          exact ih3 rrs' largs gs eargs m c htl
            (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) hargs heargs
    · trivial

private theorem whnf_red_part6a_wsp {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hnu : env.allTransparentNoULam)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ dkRulesPart6a.drop 32)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ WhnfRedCore env j') Γ p) :
    WhnfRedCore env concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [WhnfRedCore]
  -- 1. whnf/root
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfRedCore] at hsp iw
    intro gs et het
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp [] rfl
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 1) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 2) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    dsimp only [mkTAppSpine] at hteq; rw [hteq] at het
    obtain ⟨eh, eargs, heh, heargs, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp het
    exact iw gs lall eh eargs (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh) heargs
  -- 2. wsp/app
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, WhnfRedCore] at hsp iw
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp largs hargs
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 3) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 4) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    have hcomb : toLFTerm? 0 gs (mkTAppSpine hh lall) = some (mkAppSpine eh eargs) :=
      hteq ▸ toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩
    obtain ⟨eh', eall, heh', heall, heq⟩ := toLFTerm?_mkTAppSpine_iff.mp hcomb
    rw [heq]; exact iw gs lall eh' eall (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh') heall
  -- 3. wsp/beta-l
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have iw := (hprems _ List.mem_cons_self).2; dsimp only [List.map, WhnfRedCore] at iw
    intro gs largs eh eargs hargs heh heargs
    simp only [toTList?, Option.map_eq_some_iff] at hargs
    obtain ⟨rest, hrest, rfl⟩ := hargs
    cases heargs with | cons hu hrestE =>
    have hnul := toLFTerm?_noULam heh
    obtain ⟨bb, eA, eb, hbeq, _, hb, rfl⟩ := (elab_of_toLFTerm? heh).inv_lam
    rw [hbeq] at hnul; simp only [noULam, Bool.and_eq_true] at hnul
    have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
    rw [hoSW_beta1 hτb] at iw
    have hsub := toLFTerm?_subst0 (toLFTerm?_of_elab_noULam hb hnul.2) hu
    obtain ⟨eout, heout, hwo, hred⟩ := iw gs rest _ _ hrest hsub hrestE
    refine ⟨eout, heout, hwo, .trans ?_ hred⟩
    rw [mkAppSpine_cons]
    exact reduces_mkAppSpine (.single (Step.root (.beta eA eb _)))
      (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl⟩)
  -- 4. wsp/beta-u (unreachable for `toLFTerm?`)
  · intro _ _ _ _ _ heh _; simp [toLFTerm?] at heh
  -- 5. wsp/lam-v
  · intro _ _ eh _ hargs heh heargs; cases hargs; cases heargs; exact ⟨eh, heh, trivial, .refl⟩
  -- 6. wsp/ulam-v (unreachable for `toLFTerm?`)
  · intro _ _ _ _ _ heh _; simp [toLFTerm?] at heh
  -- 7..10. wsp/srt, wsp/pi, wsp/fv, wsp/pvar
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl⟩
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl⟩
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl⟩
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl⟩
  -- 11. wsp/plam (unreachable)
  · intro _ _ _ _ _ heh _; simp [toLFTerm?] at heh
  -- 12. wsp/delta
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsd := derivable_store_head hctx (by decide) (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsd
    obtain ⟨sym, hsym, hceq', hdeq⟩ := hS.symDef_iff.mp hsd
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map, WhnfRedCore] at iw
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
    have hca := (TCalcSpec.Term.app.inj hceq').2
    have hm : hoSW τ 0 (.loc 0) = sym.modTok := (List.cons.inj hca).1
    have hc : hoSW τ 0 (.loc 1) = sym.nameTok := (List.cons.inj (List.cons.inj hca).2).1
    cases hdr : sym.defRaw with
    | none => rw [hdr] at hdeq; exact absurd (TCalcSpec.Term.app.inj hdeq).1 (by decide)
    | some body =>
        rw [hdr] at hdeq
        have hbody : hoSW τ 0 (.loc 2) = body := (List.cons.inj (TCalcSpec.Term.app.inj hdeq).2).1
        have hdm := sym.defMatch; rw [hdr] at hdm
        cases hdl : sym.defLF with
        | none => rw [hdl] at hdm; exact hdm.elim
        | some bLF =>
            rw [hdl] at hdm
            have hblf : toLFTerm? 0 [] body = some bLF :=
              toLFTerm?_of_elab_noULam hdm.1 ((hnu.1 sym hsym).2 body hdr)
            have hbw : toLFTerm? 0 gs body = some bLF := by
              have hw := toLFTerm?_weaken_nil hblf gs
              rwa [lift_of_wellScoped hdm.2.2 (Nat.zero_le _)] at hw
            obtain ⟨eout, heout, hwo, hred⟩ := iw gs largs bLF eargs hargs (hbody ▸ hbw) heargs
            have hlb : env.toTheory.body (encConst (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1))) = some bLF := by
              rw [hm, hc]; change lookupBody env.toSig sym.constName = some bLF
              rw [env.lookupBody_of_mem hsym, hdl]
            refine ⟨eout, heout, hwo, .trans ?_ hred⟩
            exact reduces_mkAppSpine (.single (Step.root (.delta hlb)))
              (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl⟩)
  -- 13. wsp/rw-nil
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hrb := struct_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl⟩
  -- 14. wsp/rw-hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsr := derivable_store_head hctx (by decide) (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have itr := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    have iw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      WhnfRedCore] at hsr itr iw
    obtain ⟨sym, hsym, hceq', hrs_eq⟩ := hS.symRules_iff.mp hsr
    have hca := (TCalcSpec.Term.app.inj hceq').2
    have hm : hoSW τ 0 (.loc 0) = sym.modTok := (List.cons.inj hca).1
    have hc : hoSW τ 0 (.loc 1) = sym.nameTok := (List.cons.inj (List.cons.inj hca).2).1
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
    obtain ⟨erhs2, ltail, etail, herhs2, htail_eq, hetail, hred1⟩ :=
      itr sym.rules largs gs eargs (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1)) hrs_eq
        (fun rr hrr => ⟨env.rulesSynced sym hsym rr hrr,
          (sym.rulesHead rr hrr).1.trans hm.symm, (sym.rulesHead rr hrr).2.trans hc.symm⟩)
        hargs heargs
    obtain ⟨eout, heout, hwo, hred2⟩ :=
      iw gs ltail erhs2 etail (htail_eq ▸ toTList?_mkTList ltail) herhs2 hetail
    exact ⟨eout, heout, hwo, hred1.trans hred2⟩
  -- 15. wsp/rw-miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hrb := struct_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs
    rw [hrb largs hargs]
    exact ⟨mkAppSpine eh eargs, toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl⟩

/-- **Left-linear forward reduction soundness** of `whnf` (**zero** confluence, **zero** SR). -/
theorem whnf_reduces_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    {Γ : List (String × TTerm)} (hΓ : CtxOnlyFamHeads Γ) {t out : TTerm} {gs : List Nat} {et : LF.Term}
    (hd : SDerivable (DeduktiTheory store) Γ (.app "whnf" [t, out]))
    (het : toLFTerm? 0 gs t = some et) :
    ∃ eout, toLFTerm? 0 gs out = some eout ∧ isWhnfTTerm out ∧ Reduces env.toTheory et eout := by
  have hall : WhnfRedCore env (.app "whnf" [t, out]) := by
    refine dk_strong_ind (fun _ j => WhnfRedCore env j)
      (fun _ _ _ hc hm => ?_)
      (fun _ _ _ ha => ?_)
      (fun Γ r inst hc hr hi hprems => ?_) hΓ hd
    · rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        exact whnfRedCore_of_non_whnf (by decide)
    · obtain ⟨p, x, y, rfl, hmem⟩ := hS.only_tables ha
      apply whnfRedCore_of_non_whnf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · cases inst with
      | mk prems concl =>
        by_cases hnw : ruleHasNonWhnfHead r = true
        · exact whnfRedCore_of_non_whnf_rule hnw hi
        · have hnwf : ruleHasNonWhnfHead r = false := by cases hb : ruleHasNonWhnfHead r <;> simp_all
          simp only [dkRules, List.mem_append] at hr
          rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
          · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h2]))).elim
          · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h3]))).elim
          · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h4]))).elim
          · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h5]))).elim
          · have hd15 := part6a_mem_drop15_whnf h6a hnwf
            rcases List.mem_append.mp ((List.take_append_drop 17 (dkRulesPart6a.drop 15)).symm ▸ hd15) with
              hmp | hw
            · exact whnf_red_part6a_mp hS hll hnu hc hmp hi hprems
            · rw [List.drop_drop] at hw
              exact whnf_red_part6a_wsp hS hnu hc hw hi hprems
          · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h6b]))).elim
  exact hall gs et het

/-- Transfer `Reduces θ₁` to `ReducesSub θ₂ P` whenever `θ₁.Extends θ₂` and `θ₁`'s rules satisfy `P`. -/
theorem reduces_to_reducesSub {θ₁ θ₂ : Theory} {P : RewriteRule → Prop}
    (hext : θ₁.Extends θ₂) (hP : ∀ r, θ₁.rule r → P r) {a b : LF.Term}
    (h : Reduces θ₁ a b) : ReducesSub θ₂ P a b := by
  induction h with
  | refl => exact .refl
  | tail _ st ih =>
      refine ih.tail ?_
      cases st with
      | inContext ctx rs =>
          refine .inContext ctx ?_
          cases rs with
          | beta d b a => exact .beta d b a
          | delta hd => exact .delta (hext.body _ _ hd)
          | rule σ hr => exact .rule σ (hext.rule _ hr) (hP _ hr)

/-! ## Pass D: Typed Church-style conversion lifting (`conv_b_tt_sound`, `econv_tt_sound`) -/

theorem instantiate_var_id : ∀ (d : Nat) (t : LF.Term), instantiate LF.Term.var d t = t
  | d, .var i => by
      by_cases hi : i < d
      · simp [instantiate, hi]
      · simp [instantiate, hi, lift]; omega
  | _, .srt _ => rfl
  | _, .con _ => rfl
  | d, .app f u => by simp [instantiate, instantiate_var_id d f, instantiate_var_id d u]
  | d, .pi a b => by simp [instantiate, instantiate_var_id d a, instantiate_var_id (d + 1) b]
  | d, .lam a b => by simp [instantiate, instantiate_var_id d a, instantiate_var_id (d + 1) b]

theorem hasType_mkAppSpine_con_conv {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) {Γ : Ctx} {c : String} {xs ys : List LF.Term}
    {Tx Ty : LF.Term}
    (hx : HasType p θ Γ (mkAppSpine (.con c) xs) Tx)
    (hy : HasType p θ Γ (mkAppSpine (.con c) ys) Ty)
    (hxy : List.Forall₂ (fun x y => ∀ Ux Uy, HasType p θ Γ x Ux → HasType p θ Γ y Uy →
      Conv θ Ux Uy → Conv θ x y) xs ys) :
    Conv θ (mkAppSpine (.con c) xs) (mkAppSpine (.con c) ys) ∧ Conv θ Tx Ty := by
  induction xs using List.reverseRecOn generalizing ys Tx Ty with
  | nil =>
      cases hxy
      exact ⟨.refl _, HasType.unique hfun hcr hhead hcb _ hx hy⟩
  | append_singleton xs' x ih =>
      obtain ⟨ys', ys1, rfl, h1, h2⟩ := forall2_split_append hxy
      cases h2 with
      | cons hlast hnil =>
          cases hnil
          rw [mkAppSpine_app_last] at hx hy
          rw [mkAppSpine_app_last, mkAppSpine_app_last]
          obtain ⟨dx, bx, hfx, hax, hcx⟩ := hx.app_inv
          obtain ⟨dy, by_, hfy, hay, hcy⟩ := hy.app_inv
          obtain ⟨hcf, hcpi⟩ := ih hfx hfy h1
          obtain ⟨hcd, hcb'⟩ := Conv.pi_injective hcr hhead hcpi
          have hca := hlast dx dy hax hay hcd
          exact ⟨Conv.app hcf hca,
            .trans _ _ _ (.symm _ _ hcx)
              (.trans _ _ _ (Conv.subst0_both hcb hca hcb') hcy)⟩

private theorem not_lam_of_srt_inst {p : Profile} {θ : Theory}
    (hcr : Confluent (Step θ)) (hhead : θ.Headed) {Γ : Ctx} {d : Nat} {σ : Nat → LF.Term}
    {e : LF.Term} {s : Srt} (hl : isLamTerm e = true)
    (ht : HasType p θ Γ (instantiate σ d e) (.srt s)) : False := by
  cases e <;> simp [isLamTerm] at hl
  simp only [instantiate] at ht
  obtain ⟨_, _, _, _, _, _, _, _, hbad⟩ := ht.lam_inv
  exact Conv.srt_ne_pi hcr hhead (.symm _ _ hbad)

private theorem isLamTerm_false_of_whnf_app_lf {gs f u ef eu}
    (hw : isWhnfTTerm (.app "App" [f, u]))
    (hf : toLFTerm? 0 gs f = some ef) (hu : toLFTerm? 0 gs u = some eu) :
    isLamTerm ef = false := by
  have _ := hu
  cases h : ef with
  | lam _ _ =>
      subst h
      have hel := elab_of_toLFTerm? hf
      cases hel with
      | lam => exact (hw.1 _ _ rfl).elim
      | ulam => exact (hw.2.1 _ rfl).elim
  | _ => rfl

/-- Typed Church-style conversion motive (parameterized by an instantiating substitution `σ`
    and an ambient theory `θ` extending `env.toTheory` for uncircular stage induction!). -/
def ConvCore (p : Profile) (θ : Theory) : TTerm → Prop
  | .app "typed-conv-b" [T1, T2, t, u, res] =>
      whenTT res (
        ∀ gs Γ σ eT1 eT2 et eu s1 s2,
          WellFormedCtx p θ Γ →
          toLFTerm? 0 gs T1 = some eT1 → toLFTerm? 0 gs T2 = some eT2 →
          toLFTerm? 0 gs t = some et → toLFTerm? 0 gs u = some eu →
          HasType p θ Γ (instantiate σ gs.length eT1) (.srt s1) →
          HasType p θ Γ (instantiate σ gs.length eT2) (.srt s2) →
          HasType p θ Γ (instantiate σ gs.length et) (instantiate σ gs.length eT1) →
          HasType p θ Γ (instantiate σ gs.length eu) (instantiate σ gs.length eT2) →
          Conv θ (instantiate σ gs.length eT1) (instantiate σ gs.length eT2) ∧
          Conv θ (instantiate σ gs.length et) (instantiate σ gs.length eu))
  | .app "tcb-after" [tr, t, u, res] =>
      whenTT res (
        tr = .app "tt" [] ∧
        ∀ gs Γ σ et eu Tt Tu,
          WellFormedCtx p θ Γ →
          toLFTerm? 0 gs t = some et → toLFTerm? 0 gs u = some eu →
          HasType p θ Γ (instantiate σ gs.length et) Tt →
          HasType p θ Γ (instantiate σ gs.length eu) Tu →
          (Conv θ Tt Tu ∨ ∃ s1 s2, Tt = .srt s1 ∧ Tu = .srt s2) →
          Conv θ (instantiate σ gs.length et) (instantiate σ gs.length eu))
  | .app "conv-b" [a, b, res] =>
      whenTT res (
        ∀ gs Γ σ ea eb Ta Tb,
          WellFormedCtx p θ Γ →
          toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          HasType p θ Γ (instantiate σ gs.length ea) Ta →
          HasType p θ Γ (instantiate σ gs.length eb) Tb →
          (Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) →
          Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb))
  | .app "cb-after-hd" [sc, as1, as2, a, b, res] =>
      whenTT res (
        ∀ gs Γ σ ea eb Ta Tb,
          WellFormedCtx p θ Γ →
          toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          HasType p θ Γ (instantiate σ gs.length ea) Ta →
          HasType p θ Γ (instantiate σ gs.length eb) Tb →
          (Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) →
          (sc = .app "tt" [] → ∃ m c l1 l2,
            toTList? as1 = some l1 ∧ toTList? as2 = some l2 ∧
            a = mkTAppSpine (.app "Const" [m, c]) l1 ∧
            b = mkTAppSpine (.app "Const" [m, c]) l2) →
          Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb))
  | .app "cb-after-len" [sl, as1, as2, a, b, res] =>
      whenTT res (
        ∀ gs Γ σ ea eb Ta Tb,
          WellFormedCtx p θ Γ →
          toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          HasType p θ Γ (instantiate σ gs.length ea) Ta →
          HasType p θ Γ (instantiate σ gs.length eb) Tb →
          (Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) →
          (sl = .app "tt" [] → ∃ m c l1 l2,
            toTList? as1 = some l1 ∧ toTList? as2 = some l2 ∧
            a = mkTAppSpine (.app "Const" [m, c]) l1 ∧
            b = mkTAppSpine (.app "Const" [m, c]) l2) →
          Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb))
  | .app "cb-after-cong" [cr, a, b, res] =>
      whenTT res (
        ∀ gs Γ σ ea eb Ta Tb,
          WellFormedCtx p θ Γ →
          toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          HasType p θ Γ (instantiate σ gs.length ea) Ta →
          HasType p θ Γ (instantiate σ gs.length eb) Tb →
          (Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) →
          (cr = .app "tt" [] → Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb)) →
          Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb))
  | .app "cb-force-na" [_, a, b, res] =>
      whenTT res (
        ∀ gs Γ σ ea eb Ta Tb,
          WellFormedCtx p θ Γ →
          toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          HasType p θ Γ (instantiate σ gs.length ea) Ta →
          HasType p θ Γ (instantiate σ gs.length eb) Tb →
          (Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) →
          Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb))
  | .app "conv-whnf" [w1, w2, res] =>
      whenTT res (
        ∀ gs Γ σ ew1 ew2 Ta Tb,
          WellFormedCtx p θ Γ →
          isWhnfTTerm w1 → isWhnfTTerm w2 →
          toLFTerm? 0 gs w1 = some ew1 → toLFTerm? 0 gs w2 = some ew2 →
          HasType p θ Γ (instantiate σ gs.length ew1) Ta →
          HasType p θ Γ (instantiate σ gs.length ew2) Tb →
          ((isLamTerm ew1 = true ∨ isLamTerm ew2 = true) → Conv θ Ta Tb) →
          Conv θ (instantiate σ gs.length ew1) (instantiate σ gs.length ew2) ∧
          ((∃ d1 b1 d2 b2, Ta = .pi d1 b1 ∧ Tb = .pi d2 b2) → Conv θ Ta Tb))
  | .app "conv-list" [xs, ys, res] =>
      whenTT res (
        ∀ gs Γ σ l1 l2 e1 e2,
          WellFormedCtx p θ Γ →
          toTList? xs = some l1 → toTList? ys = some l2 →
          List.Forall₂ (fun x ex => toLFTerm? 0 gs x = some ex) l1 e1 →
          List.Forall₂ (fun y ey => toLFTerm? 0 gs y = some ey) l2 e2 →
          List.Forall₂ (fun x y => ∀ Ux Uy,
            HasType p θ Γ (instantiate σ gs.length x) Ux →
            HasType p θ Γ (instantiate σ gs.length y) Uy →
            Conv θ Ux Uy →
            Conv θ (instantiate σ gs.length x) (instantiate σ gs.length y)) e1 e2)
  | _ => True

private theorem convCore_of_non_6b {p θ h args} (hn : isPart6bConvHead h = false) :
    ConvCore p θ (.app h args) := by
  unfold ConvCore
  split <;> (try trivial)
  all_goals
    rename_i heq
    have := (TCalcSpec.Term.app.inj heq).1
    subst this; simp [isPart6bConvHead] at hn

private theorem convCore_of_non_6b_rule {p θ store r inst}
    (hr : ruleHasNonPart6bConvHead r = true) (hi : InferInst store dkFamHead r inst) :
    ConvCore p θ inst.concl := by
  obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
  unfold ruleHasNonPart6bConvHead at hr
  simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hr
  cases c with
  | app h args =>
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hr
      rw [hceq, hoSW_app_of_ne hr.1]
      exact convCore_of_non_6b hr.2
  | _ => simp at hr

private theorem whnf_pair_to_conv {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hcr : Confluent (Step θ)) (hhead : θ.Headed) (hcb : θ.ClosedBodies)
    (hsr : SubjectReductionSub p θ P)
    {Γctx} (hctx : CtxOnlyFamHeads Γctx) {a w1 b w2}
    (hd1 : SDerivable (DeduktiTheory store) Γctx (.app "whnf" [a, w1]))
    (hd2 : SDerivable (DeduktiTheory store) Γctx (.app "whnf" [b, w2]))
    (icw : ConvCore p θ (.app "conv-whnf" [w1, w2, .app "tt" []]))
    {gs Γ σ ea eb Ta Tb}
    (hwf : WellFormedCtx p θ Γ)
    (ha : toLFTerm? 0 gs a = some ea) (hb : toLFTerm? 0 gs b = some eb)
    (hta : HasType p θ Γ (instantiate σ gs.length ea) Ta)
    (htb : HasType p θ Γ (instantiate σ gs.length eb) Tb)
    (hty : Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) :
    Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb) := by
  obtain ⟨ew1, hew1, hw1, hred1⟩ := whnf_reduces_sound hS hll hnu hctx hd1 ha
  obtain ⟨ew2, hew2, hw2, hred2⟩ := whnf_reduces_sound hS hll hnu hctx hd2 hb
  have hr1 := ReducesSub.instantiate_term hcb σ gs.length (reduces_to_reducesSub hext hP hred1)
  have hr2 := ReducesSub.instantiate_term hcb σ gs.length (reduces_to_reducesSub hext hP hred2)
  have htw1 := hsr.reduces hwf hta hr1
  have htw2 := hsr.reduces hwf htb hr2
  have hlam : (isLamTerm ew1 = true ∨ isLamTerm ew2 = true) → Conv θ Ta Tb := by
    intro hl
    rcases hty with hc | ⟨s1, s2, rfl, rfl⟩
    · exact hc
    · rcases hl with h1 | h2
      · exact (not_lam_of_srt_inst hcr hhead h1 htw1).elim
      · exact (not_lam_of_srt_inst hcr hhead h2 htw2).elim
  have hcw := (icw gs Γ σ ew1 ew2 Ta Tb hwf hw1 hw2 hew1 hew2 htw1 htw2 hlam).1
  exact .trans _ _ _ (Reduces.conv hr1.toReduces) (.trans _ _ _ hcw (.symm _ _ (Reduces.conv hr2.toReduces)))

private theorem conv_part6b_top {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hsr : SubjectReductionSub p θ P)
    {Γctx r prems concl} (hctx : CtxOnlyFamHeads Γctx)
    (hr : r ∈ dkRulesPart6b.take 14)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ q ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ConvCore p θ j') Γctx q) :
    ConvCore p θ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ConvCore]
  -- 1. tcb/go
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map] at ih1 ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih2; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      obtain ⟨htr, hbody⟩ := ih2
      rw [htr] at ih1; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih1
      intro gs Γ σ eT1 eT2 et eu s1 s2 hwf hT1 hT2 ht hu htT1 htT2 htt htu
      have hcT := ih1 gs Γ σ eT1 eT2 (.srt s1) (.srt s2) hwf hT1 hT2 htT1 htT2
        (Or.inr ⟨s1, s2, rfl, rfl⟩)
      exact ⟨hcT, hbody gs Γ σ et eu _ _ hwf ht hu htt htu (Or.inl hcT)⟩
    · trivial
  -- 2. tcba/ff
  · trivial
  -- 3. tcba/tt
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := (hprems _ List.mem_cons_self).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; exact ⟨trivial, ih⟩
    · trivial
  -- 4. cb/refl
  · intro gs Γ σ ea eb _ _ _ ha hb _ _ _; cases ha.symm.trans hb; exact .refl _
  -- 5. cb/app
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps3, rfl, hpi4⟩ := inv_prem_atom hpi3
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi4
    have hsp1 := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have hsp2 := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hsc := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have ih := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore] at hsp1 hsp2 hsc ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih
      intro gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty
      refine ih gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty (fun hstt => ?_)
      rcases hsc with ⟨_, m, c, hh1, hh2⟩ | hbad
      · obtain ⟨hd1, l1, hs1, _, ha_eq⟩ := hsp1 [] rfl
        obtain ⟨hd2, l2, hs2, _, hb_eq⟩ := hsp2 [] rfl
        have h1a := (TCalcSpec.Term.app.inj hs1).2
        have h2a := (TCalcSpec.Term.app.inj hs2).2
        have e1 : hd1 = .app "Const" [m, c] := ((List.cons.inj h1a).1.symm).trans hh1
        have e2 : hd2 = .app "Const" [m, c] := ((List.cons.inj h2a).1.symm).trans hh2
        have hl1 : hoSW τ 0 (.loc 5) = mkTList l1 := (List.cons.inj (List.cons.inj h1a).2).1
        have hl2 : hoSW τ 0 (.loc 7) = mkTList l2 := (List.cons.inj (List.cons.inj h2a).2).1
        exact ⟨m, c, l1, l2, hl1 ▸ toTList?_mkTList l1, hl2 ▸ toTList?_mkTList l2,
          by simpa [mkTAppSpine, e1] using ha_eq, by simpa [mkTAppSpine, e2] using hb_eq⟩
      · exact absurd (TCalcSpec.Term.app.inj (hstt.symm.trans hbad)).1 (by decide)
    · trivial
  -- 6. cbh/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih
      intro gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty hinfo
      exact ih gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty (fun _ => hinfo trivial)
    · trivial
  -- 7. cbh/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hd1 := (hprems _ List.mem_cons_self).1
    have hd2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map] at hd1 hd2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw
      intro gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty _
      exact whnf_pair_to_conv hS hll hnu hext hP hcr hhead hcb hsr hctx hd1 hd2 icw hwf ha hb hta htb hty
    · trivial
  -- 8. cbl/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have icl := (hprems _ List.mem_cons_self).2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map] at icl ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih
      intro gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty hinfo
      refine ih gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty (fun hcr' => ?_)
      rw [hcr'] at icl; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icl
      obtain ⟨m, c, l1, l2, hl1, hl2, ha_eq, hb_eq⟩ := hinfo trivial
      rw [ha_eq] at ha; rw [hb_eq] at hb
      obtain ⟨eh1, e1, heh1, he1, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp ha
      obtain ⟨eh2, e2, heh2, he2, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hb
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh1).inv_const
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh2).inv_const
      rw [instantiate_mkAppSpine] at hta htb
      rw [instantiate_mkAppSpine, instantiate_mkAppSpine]
      dsimp only [instantiate] at hta htb ⊢
      have hfa := icl gs Γ σ l1 l2 e1 e2 hwf hl1 hl2 he1 he2
      have hfa' : List.Forall₂ (fun x y => ∀ Ux Uy, HasType p θ Γ x Ux → HasType p θ Γ y Uy →
          Conv θ Ux Uy → Conv θ x y)
          (e1.map (instantiate σ gs.length)) (e2.map (instantiate σ gs.length)) := by
        clear hta htb ha hb he1 he2; induction hfa with
        | nil => exact .nil
        | cons hxy _ ih' => exact .cons hxy ih'
      exact (hasType_mkAppSpine_con_conv hfun hcr hhead hcb hta htb hfa').1
    · trivial
  -- 9. cbl/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hd1 := (hprems _ List.mem_cons_self).1
    have hd2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map] at hd1 hd2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw
      intro gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty _
      exact whnf_pair_to_conv hS hll hnu hext hP hcr hhead hcb hsr hctx hd1 hd2 icw hwf ha hb hta htb hty
    · trivial
  -- 10. cbc/tt
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h trivial
  -- 11. cbc/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hd1 := (hprems _ List.mem_cons_self).1
    have hd2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map] at hd1 hd2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw
      intro gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty _
      exact whnf_pair_to_conv hS hll hnu hext hP hcr hhead hcb hsr hctx hd1 hd2 icw hwf ha hb hta htb hty
    · trivial
  -- 12. cb/non-app-l
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; exact ih
    · trivial
  -- 13. cb/non-app-r
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih; exact ih
    · trivial
  -- 14. cbfn/go
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hd1 := (hprems _ List.mem_cons_self).1
    have hd2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map] at hd1 hd2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at icw
      intro gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty
      exact whnf_pair_to_conv hS hll hnu hext hP hcr hhead hcb hsr hctx hd1 hd2 icw hwf ha hb hta htb hty
    · trivial

private theorem conv_part6b_cw {store : TTerm → Prop} {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes)
    {Γctx r prems concl}
    (hr : r ∈ (dkRulesPart6b.drop 32).take 10)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ q ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ConvCore p θ j') Γctx q) :
    ConvCore p θ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ConvCore]
  -- 1. cw/refl
  · intro gs Γ σ ew1 ew2 Ta Tb _ _ _ h1 h2 ht1 ht2 _
    cases h1.symm.trans h2
    exact ⟨.refl _, fun _ => HasType.unique hfun hcr hhead hcb _ ht1 ht2⟩
  -- 2. cw/app-tt
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ConvCore] at ih1
    dsimp only [List.map] at ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih2; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro gs Γ σ ew1 ew2 Ta Tb hwf hw1 hw2 h1 h2 ht1 ht2 _
      have hnu1 := toLFTerm?_noULam h1; simp only [noULam, Bool.and_eq_true] at hnu1
      have hnu2 := toLFTerm?_noULam h2; simp only [noULam, Bool.and_eq_true] at hnu2
      obtain ⟨ef1, eu1, hf1e, hu1e, rfl⟩ := (elab_of_toLFTerm? h1).inv_app
      obtain ⟨ef2, eu2, hf2e, hu2e, rfl⟩ := (elab_of_toLFTerm? h2).inv_app
      have hf1 := toLFTerm?_of_elab_noULam hf1e hnu1.1
      have hu1 := toLFTerm?_of_elab_noULam hu1e hnu1.2
      have hf2 := toLFTerm?_of_elab_noULam hf2e hnu2.1
      have hu2 := toLFTerm?_of_elab_noULam hu2e hnu2.2
      have hnl1 := isLamTerm_false_of_whnf_app_lf hw1 hf1 hu1
      have hnl2 := isLamTerm_false_of_whnf_app_lf hw2 hf2 hu2
      simp only [instantiate] at ht1 ht2 ⊢
      obtain ⟨d1, b1, htf1, htu1, hcv1⟩ := ht1.app_inv
      obtain ⟨d2, b2, htf2, htu2, hcv2⟩ := ht2.app_inv
      obtain ⟨hcf, hcpiFn⟩ := ih1 gs Γ σ ef1 ef2 (.pi d1 b1) (.pi d2 b2)
        hwf hw1.2.2 hw2.2.2 hf1 hf2 htf1 htf2 (by simp [hnl1, hnl2])
      have hcpi := hcpiFn ⟨d1, b1, d2, b2, rfl, rfl⟩
      obtain ⟨hcd, hcb'⟩ := Conv.pi_injective hcr hhead hcpi
      have hcu := ih2 gs Γ σ eu1 eu2 d1 d2 hwf hu1 hu2 htu1 htu2 (Or.inl hcd)
      exact ⟨Conv.app hcf hcu, fun _ =>
        .trans _ _ _ (.symm _ _ hcv1) (.trans _ _ _ (Conv.subst0_both hcb hcu hcb') hcv2)⟩
    · trivial
  -- 3. cw/app-ff
  · trivial
  -- 4. cw/pi-tt
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ConvCore] at ih1
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi2 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt
      intro gs Γ σ ew1 ew2 Ta Tb hwf _ _ h1 h2 ht1 ht2 _
      have hnu1 := toLFTerm?_noULam h1
      have hnu2 := toLFTerm?_noULam h2
      obtain ⟨b1, eA1, eB1, hbe1, hA1e, hB1e, rfl⟩ := (elab_of_toLFTerm? h1).inv_pi
      obtain ⟨b2, eA2, eB2, hbe2, hA2e, hB2e, rfl⟩ := (elab_of_toLFTerm? h2).inv_pi
      rw [hbe1] at hnu1; rw [hbe2] at hnu2
      simp only [noULam, Bool.and_eq_true] at hnu1 hnu2
      have hA1 := toLFTerm?_of_elab_noULam hA1e hnu1.1
      have hB1 := toLFTerm?_of_elab_noULam hB1e hnu1.2
      have hA2 := toLFTerm?_of_elab_noULam hA2e hnu2.1
      have hB2 := toLFTerm?_of_elab_noULam hB2e hnu2.2
      simp only [instantiate] at ht1 ht2 ⊢
      obtain ⟨d1, c1, r1, htA1, htB1, _, hcv1⟩ := ht1.pi_inv
      obtain ⟨d2, c2, _, htA2, htB2, _, _⟩ := ht2.pi_inv
      have hcA := ih1 gs Γ σ eA1 eA2 (.srt d1) (.srt d2) hwf hA1 hA2 htA1 htA2
        (Or.inr ⟨d1, d2, rfl, rfl⟩)
      have htB2' := htB2.convertHead hcb hct (.symm _ _ hcA) htA2
      have ht1l := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hB1e))
      have ht2l := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hB2e))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have hBo1 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1l hbk)).mpr hB1
      have hBo2 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2l hbk)).mpr hB2
      rw [← hoSW_beta1_updLoc (x := 4) ht1l (by decide)] at hBo1
      rw [← hoSW_beta1_updLoc (x := 4) ht2l (by decide)] at hBo2
      have hkb := (hL k hbk hkL).2; dsimp only [List.map] at hkb
      rw [hoSW_updLoc_ne (by decide), hrtt] at hkb; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at hkb
      have hcB := hkb (k :: gs) (instantiate σ gs.length eA1 :: Γ) σ eB1 eB2 (.srt c1) (.srt c2)
        (.cons hwf htA1) hBo1 hBo2 (by simpa [List.length_cons] using htB1)
        (by simpa [List.length_cons] using htB2') (Or.inr ⟨c1, c2, rfl, rfl⟩)
      refine ⟨Conv.pi hcA (by simpa [List.length_cons] using hcB), ?_⟩
      rintro ⟨_, _, _, _, rfl, _⟩
      exact (Conv.srt_ne_pi hcr hhead hcv1).elim
    · trivial
  -- 5. cw/pi-ff
  · trivial
  -- 6. cw/lam-ll (lifted to full Church-style `Conv.lam`!)
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 hprems
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt
      intro gs Γ σ ew1 ew2 Ta Tb hwf _ _ h1 h2 ht1 ht2 hlam
      have hnu1 := toLFTerm?_noULam h1
      have hnu2 := toLFTerm?_noULam h2
      obtain ⟨b1, eA1, eb1, hbe1, _, hb1e, rfl⟩ := (elab_of_toLFTerm? h1).inv_lam
      obtain ⟨b2, eA2, eb2, hbe2, _, hb2e, rfl⟩ := (elab_of_toLFTerm? h2).inv_lam
      rw [hbe1] at hnu1; rw [hbe2] at hnu2
      simp only [noULam, Bool.and_eq_true] at hnu1 hnu2
      have hb1 := toLFTerm?_of_elab_noULam hb1e hnu1.2
      have hb2 := toLFTerm?_of_elab_noULam hb2e hnu2.2
      have hT : Conv θ Ta Tb := hlam (Or.inl rfl)
      simp only [instantiate] at ht1 ht2 ⊢
      obtain ⟨bt1, _, _, _, htA1, _, _, htb1, hcv1⟩ := ht1.lam_inv
      obtain ⟨bt2, _, _, _, htA2, _, _, htb2, hcv2⟩ := ht2.lam_inv
      have hpi : Conv θ (.pi (instantiate σ gs.length eA1) bt1) (.pi (instantiate σ gs.length eA2) bt2) :=
        .trans _ _ _ hcv1 (.trans _ _ _ hT (.symm _ _ hcv2))
      obtain ⟨hcA, hcbt⟩ := Conv.pi_injective hcr hhead hpi
      have htb2' := htb2.convertHead hcb hct (.symm _ _ hcA) htA2
      have ht1l := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1e))
      have ht2l := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2e))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have hbo1 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1l hbk)).mpr hb1
      have hbo2 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2l hbk)).mpr hb2
      rw [← hoSW_beta1_updLoc (x := 4) ht1l (by decide)] at hbo1
      rw [← hoSW_beta1_updLoc (x := 4) ht2l (by decide)] at hbo2
      have hkb := (hL k hbk hkL).2; dsimp only [List.map] at hkb
      rw [hoSW_updLoc_ne (by decide), hrtt] at hkb; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at hkb
      have hcb' := hkb (k :: gs) (instantiate σ gs.length eA1 :: Γ) σ eb1 eb2 bt1 bt2
        (.cons hwf htA1) hbo1 hbo2 (by simpa [List.length_cons] using htb1)
        (by simpa [List.length_cons] using htb2') (Or.inl hcbt)
      exact ⟨Conv.lam hcA (by simpa [List.length_cons] using hcb'), fun _ => hT⟩
    · trivial
  -- 7..9. cw/lam-lu, cw/lam-ul, cw/lam-uu (unreachable for `toLFTerm?`)
  · dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · intro _ _ _ _ _ _ _ _ _ _ _ h2; simp [toLFTerm?] at h2
    · trivial
  · dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · intro _ _ _ _ _ _ _ _ _ _ h1; simp [toLFTerm?] at h1
    · trivial
  · dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · intro _ _ _ _ _ _ _ _ _ _ h1; simp [toLFTerm?] at h1
    · trivial
  -- 10. cw/clash
  · trivial

private theorem conv_part6b_cl {store : TTerm → Prop} {p : Profile} {θ : Theory}
    {Γctx r prems concl}
    (hr : r ∈ dkRulesPart6b.drop 56)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ q ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ ConvCore p θ j') Γctx q) :
    ConvCore p θ concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [ConvCore]
  -- 1. cl/nil
  · intro _ _ _ _ _ _ _ _ h1 h2 he1 he2; cases h1; cases h2; cases he1; cases he2; exact .nil
  -- 2..3. cl/len1, cl/len2
  · trivial
  · trivial
  -- 4. cl/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, ConvCore] at ih1
    dsimp only [List.map] at ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrtt; rw [hrtt] at ih2; dsimp only [ConvCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro gs Γ σ l1 l2 e1 e2 hwf hl1 hl2 he1 he2
      simp only [toTList?, Option.map_eq_some_iff] at hl1 hl2
      obtain ⟨r1, hr1, rfl⟩ := hl1; obtain ⟨r2, hr2, rfl⟩ := hl2
      cases he1 with | cons hx he1' =>
      cases he2 with | cons hy he2' =>
      exact .cons (fun Ux Uy htx hty hcU => ih1 gs Γ σ _ _ Ux Uy hwf hx hy htx hty (Or.inl hcU))
        (ih2 gs Γ σ r1 r2 _ _ hwf hr1 hr2 he1' he2')
    · trivial
  -- 5..10. cl/ff, ec/* (`ConvCore` is `True`)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

private theorem conv_core_sound {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hsr : SubjectReductionSub p θ P)
    {Γctx : List (String × TTerm)} (hΓ : CtxOnlyFamHeads Γctx) {j : TTerm}
    (hd : SDerivable (DeduktiTheory store) Γctx j) : ConvCore p θ j := by
  refine dk_strong_ind (fun _ j => ConvCore p θ j)
    (fun _ _ _ hc hm => ?_)
    (fun _ _ _ ha => ?_)
    (fun Γ r inst hc hr hi hprems => ?_) hΓ hd
  · rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      exact convCore_of_non_6b (by decide)
  · obtain ⟨_, _, _, rfl, hmem⟩ := hS.only_tables ha
    apply convCore_of_non_6b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · cases inst with
    | mk prems concl =>
      by_cases hn : ruleHasNonPart6bConvHead r = true
      · exact convCore_of_non_6b_rule hn hi
      · have hnf : ruleHasNonPart6bConvHead r = false := by cases hb : ruleHasNonPart6bConvHead r <;> simp_all
        simp only [dkRules, List.mem_append] at hr
        rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
        · exact (hn (List.all_eq_true.mp parts23456a_non_6bconv _ (by simp [h2]))).elim
        · exact (hn (List.all_eq_true.mp parts23456a_non_6bconv _ (by simp [h3]))).elim
        · exact (hn (List.all_eq_true.mp parts23456a_non_6bconv _ (by simp [h4]))).elim
        · exact (hn (List.all_eq_true.mp parts23456a_non_6bconv _ (by simp [h5]))).elim
        · exact (hn (List.all_eq_true.mp parts23456a_non_6bconv _ (by simp [h6a]))).elim
        · have hall6b : dkRulesPart6b.all (fun r => ruleHasNonPart6bConvHead r || !ruleHasNonConvHead r) = true := by
            decide +kernel
          have hncf : ruleHasNonConvHead r = false := by
            have := List.all_eq_true.mp hall6b r h6b
            simpa [hnf] using this
          rcases part6b_mem_conv h6b hncf with htop | hcw | hec
          · exact conv_part6b_top hS hll hnu hext hP hfun hcr hhead hcb hsr hc htop hi hprems
          · exact conv_part6b_cw hfun hcr hhead hcb hct hcw hi hprems
          · exact conv_part6b_cl hec hi hprems

/-- **Instantiated Church-style conversion lifting** (unmodified `cw/lam-ll`, zero `BetaNormalizing`). -/
theorem conv_b_tt_inst_sound {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hsr : SubjectReductionSub p θ P)
    {Γctx} (hΓ : CtxOnlyFamHeads Γctx) {a b}
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "conv-b" [a, b, .app "tt" []]))
    {gs Γ σ ea eb Ta Tb} (hwf : WellFormedCtx p θ Γ)
    (ha : toLFTerm? 0 gs a = some ea) (hb : toLFTerm? 0 gs b = some eb)
    (hta : HasType p θ Γ (instantiate σ gs.length ea) Ta)
    (htb : HasType p θ Γ (instantiate σ gs.length eb) Tb)
    (hty : Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) :
    Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb) :=
  conv_core_sound hS hll hnu hext hP hfun hcr hhead hcb hct hsr hΓ hd
    gs Γ σ ea eb Ta Tb hwf ha hb hta htb hty

/-- **Church-style conversion lifting** for `conv-b a b tt` (`σ = id`, zero `BetaNormalizing`). -/
theorem conv_b_tt_sound {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hsr : SubjectReductionSub p θ P)
    {Γctx} (hΓ : CtxOnlyFamHeads Γctx) {a b}
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "conv-b" [a, b, .app "tt" []]))
    {gs Γ ea eb Ta Tb} (hwf : WellFormedCtx p θ Γ)
    (ha : toLFTerm? 0 gs a = some ea) (hb : toLFTerm? 0 gs b = some eb)
    (hta : HasType p θ Γ ea Ta) (htb : HasType p θ Γ eb Tb)
    (hty : Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) :
    Conv θ ea eb := by
  have h := conv_b_tt_inst_sound hS hll hnu hext hP hfun hcr hhead hcb hct hsr hΓ hd
    (σ := LF.Term.var) hwf ha hb (by rwa [instantiate_var_id]) (by rwa [instantiate_var_id]) hty
  rwa [instantiate_var_id, instantiate_var_id] at h

/-- **Church-style conversion lifting** for `typed-conv-b T1 T2 t u tt` (zero `BetaNormalizing`). -/
theorem typed_conv_b_tt_sound {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hsr : SubjectReductionSub p θ P)
    {Γctx} (hΓ : CtxOnlyFamHeads Γctx) {T1 T2 t u}
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "typed-conv-b" [T1, T2, t, u, .app "tt" []]))
    {gs Γ eT1 eT2 et eu s1 s2} (hwf : WellFormedCtx p θ Γ)
    (hT1 : toLFTerm? 0 gs T1 = some eT1) (hT2 : toLFTerm? 0 gs T2 = some eT2)
    (ht : toLFTerm? 0 gs t = some et) (hu : toLFTerm? 0 gs u = some eu)
    (htT1 : HasType p θ Γ eT1 (.srt s1)) (htT2 : HasType p θ Γ eT2 (.srt s2))
    (htt : HasType p θ Γ et eT1) (htu : HasType p θ Γ eu eT2) :
    Conv θ eT1 eT2 ∧ Conv θ et eu := by
  have h := conv_core_sound hS hll hnu hext hP hfun hcr hhead hcb hct hsr hΓ hd
    gs Γ LF.Term.var eT1 eT2 et eu s1 s2 hwf hT1 hT2 ht hu
    (by rwa [instantiate_var_id]) (by rwa [instantiate_var_id])
    (by rwa [instantiate_var_id, instantiate_var_id])
    (by rwa [instantiate_var_id, instantiate_var_id])
  simpa [instantiate_var_id] using h

private theorem econv_only_ec_rules :
    (dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++ dkRulesPart6a ++
      dkRulesPart6b.take 61).all (fun r => r.kind != .infer ||
        match r.concls with | [.app h _] => h != "econv" && h != "@apply" | _ => false) = true := by
  decide +kernel

/-- When `has-e unit` is absent from `Γctx`, `econv a b` must come from `ec/conv` alone
    (zero `BetaNormalizing`, zero equation hypotheses!). -/
theorem econv_tt_sound_empty {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hS : StoreOk env store) (hll : env.allLeftLinear) (hnu : env.allTransparentNoULam)
    (hext : env.toTheory.Extends θ) (hP : ∀ r, env.toTheory.rule r → P r)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hsr : SubjectReductionSub p θ P)
    {Γctx} (hΓ : CtxOnlyFamHeads Γctx)
    (hnoE : ∀ f, (f, .app "has-e" [.app "unit" []]) ∉ Γctx) {a b}
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]))
    {gs Γ σ ea eb Ta Tb} (hwf : WellFormedCtx p θ Γ)
    (ha : toLFTerm? 0 gs a = some ea) (hb : toLFTerm? 0 gs b = some eb)
    (hta : HasType p θ Γ (instantiate σ gs.length ea) Ta)
    (htb : HasType p θ Γ (instantiate σ gs.length eb) Tb)
    (hty : Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2) :
    Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb) := by
  generalize hj : TCalcSpec.Term.app "econv" [a, b] = j at hd
  cases hd with
  | assumption hm => subst hj; exact (hΓ.not_mem_other (by decide) hm).elim
  | rule hr hsp =>
      cases hr with
      | storeFact hs => subst hj; exact (hS.not_mem_other (by decide) hs).elim
      | inferRule hrm hi =>
          rename_i r
          have hmem : r ∈ dkRulesPart6b.drop 61 := by
            by_contra hnot
            have hprefix : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
                dkRulesPart6a ++ dkRulesPart6b.take 61 := by
              simp only [dkRules, List.mem_append] at hrm ⊢
              rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
              · exact Or.inl (Or.inl (Or.inr h5))
              · exact Or.inl (Or.inr h6a)
              · rcases List.mem_append.mp ((List.take_append_drop 61 dkRulesPart6b).symm ▸ h6b) with h | h
                · exact Or.inr h
                · exact (hnot h).elim
            have hall := List.all_eq_true.mp econv_only_ec_rules r hprefix
            obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
            rw [← hj] at hceq
            simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall
            cases c with
            | app ch _ =>
                simp only [Bool.and_eq_true, bne_iff_ne] at hall
                rw [hoSW_app_of_ne hall.2] at hceq
                exact hall.1 (TCalcSpec.Term.app.inj hceq).1.symm
            | _ => simp at hall
          obtain ⟨c, τ, _, _, hconcls, _, hpi, hceq⟩ := hi
          rw [← hj] at hceq
          simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.mem_cons,
            List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · -- ec/conv
            cases hconcls; dsimp only at hpi hceq
            simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map] at hceq
            have haa := (TCalcSpec.Term.app.inj hceq).2
            have ha_eq : a = hoSW τ 0 (.loc 0) := (List.cons.inj haa).1
            have hb_eq : b = hoSW τ 0 (.loc 1) := (List.cons.inj (List.cons.inj haa).2).1
            obtain ⟨ps', hps', _⟩ := inv_prem_reset1 hpi
            have hpr := hsp _ (hps' ▸ List.mem_cons_self)
            cases hpr with | reset hreq =>
            cases hreq with | req hcb_d =>
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hcb_d
            exact conv_b_tt_inst_sound hS hll hnu hext hP hfun hcr hhead hcb hct hsr
              (ctxOnlyFamHeads_reset hΓ) (ha_eq ▸ hb_eq ▸ hcb_d) hwf ha hb hta htb hty
          · -- ec/hyp
            cases hconcls; dsimp only at hpi
            obtain ⟨ps', hps', _⟩ := inv_prem_atom hpi
            have hpr := hsp _ (hps' ▸ List.mem_cons_self)
            cases hpr with | req hhe =>
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hhe
            obtain ⟨f, hf⟩ := derivable_fam_head hS (by decide) hhe
            exact (hnoE f hf).elim
          · -- ec/app
            cases hconcls; dsimp only at hpi
            obtain ⟨ps', hps', _⟩ := inv_prem_atom hpi
            have hpr := hsp _ (hps' ▸ List.mem_cons_self)
            cases hpr with | req hhe =>
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hhe
            obtain ⟨f, hf⟩ := derivable_fam_head hS (by decide) hhe
            exact (hnoE f hf).elim
          · -- ec/pi
            cases hconcls; dsimp only at hpi
            obtain ⟨ps', hps', _⟩ := inv_prem_atom hpi
            have hpr := hsp _ (hps' ▸ List.mem_cons_self)
            cases hpr with | req hhe =>
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hhe
            obtain ⟨f, hf⟩ := derivable_fam_head hS (by decide) hhe
            exact (hnoE f hf).elim
          · -- ec/lam
            cases hconcls; dsimp only at hpi
            obtain ⟨ps', hps', _⟩ := inv_prem_atom hpi
            have hpr := hsp _ (hps' ▸ List.mem_cons_self)
            cases hpr with | req hhe =>
            simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hhe
            obtain ⟨f, hf⟩ := derivable_fam_head hS (by decide) hhe
            exact (hnoE f hf).elim

/-- `ErasedConv` soundness of `econv` directly inside any ambient theory `θ` extending `env.toTheory`. -/
theorem econv_erased_sound_ext {env : DeduktiEnv} {store : TTerm → Prop} {θ : Theory}
    (hS : StoreOk env store) (hext : env.toTheory.Extends θ) (hcbθ : θ.ClosedBodies)
    {Γctx} (hΓ : CtxOnlyFamHeads Γctx) {a b}
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]))
    {gs ea eb} {σ : Nat → ETerm}
    (ha : Elab 0 gs a ea) (hb : Elab 0 gs b eb)
    (heqs : ∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γctx →
      ∃ el er, Elab 0 [] l el ∧ Elab 0 [] r er ∧
        ErasedConv θ (einst σ (erase el)) (einst σ (erase er))) :
    ErasedConv θ (einstantiate σ gs.length (erase ea)) (einstantiate σ gs.length (erase eb)) := by
  let M : List (String × TTerm) → TTerm → Prop := fun Γ' j' =>
    match j' with
    | .app "econv" [x, y] =>
        ∀ gs ex ey (σ : Nat → ETerm), Elab 0 gs x ex → Elab 0 gs y ey →
          (∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γ' →
            ∃ el er, Elab 0 [] l el ∧ Elab 0 [] r er ∧
              ErasedConv θ (einst σ (erase el)) (einst σ (erase er))) →
          ErasedConv θ (einstantiate σ gs.length (erase ex)) (einstantiate σ gs.length (erase ey))
    | _ => True
  have hall : M Γctx (.app "econv" [a, b]) := by
    refine dk_strong_ind M
      (fun Γ' _ _ hc hm => by
        rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial)
      (fun _ _ _ hsa => by
        obtain ⟨p, _, _, rfl, hmem⟩ := hS.only_tables hsa
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
      (fun Γ' r inst hc hrm hi hprems => ?_) hΓ hd
    cases inst with
    | mk prems concl =>
      by_cases hmem : r ∈ dkRulesPart6b.drop 61
      · obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
        simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        all_goals
          cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
          simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
          dsimp only [M]
        -- ec/conv
        · obtain ⟨ps1, rfl, _⟩ := inv_prem_reset1 hpi
          have hdc := (hprems _ List.mem_cons_self).1
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hdc
          intro gs ex ey σ hx hy _
          exact erasedConv_einstantiate_term hcbθ σ gs.length
            (ErasedConv.mono hext (conv_b_erased_sound hS (ctxOnlyFamHeads_reset hc) hdc hx hy))
        -- ec/hyp
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
          obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
          obtain ⟨ps5, rfl, _⟩ := inv_prem_reset1 hpi4
          have hmemE := struct_sound hS hc
            (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hdca := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
          have hdcb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
            StructCore] at hmemE hdca hdcb
          intro gs ex ey σ hx hy heqs'
          obtain ⟨el0, er0, hel0, her0, hlr⟩ := heqs' _ _ hmemE
          have hca := erasedConv_einstantiate_term hcbθ σ gs.length
            (ErasedConv.mono hext (conv_b_erased_sound hS (ctxOnlyFamHeads_reset hc) hdca hx (hel0.weaken_nil gs)))
          have hcb := erasedConv_einstantiate_term hcbθ σ gs.length
            (ErasedConv.mono hext (conv_b_erased_sound hS (ctxOnlyFamHeads_reset hc) hdcb hy (her0.weaken_nil gs)))
          rw [erase_lift, elift_einst_comm] at hca hcb
          exact .trans _ _ _ hca (.trans _ _ _ (erasedConv_elift hcbθ gs.length 0 hlr) hcb.symm)
        -- ec/app
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
          obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
          obtain ⟨ps5, rfl, hpi5⟩ := inv_prem_atom hpi4
          obtain ⟨ps6, rfl, _⟩ := inv_prem_atom hpi5
          have hwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
          have ief := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
          have ieu := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))).2
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, M] at hwa hwb ief ieu
          intro gs ex ey σ hx hy heqs'
          obtain ⟨ew1, hew1, _, hca⟩ := whnf_erased_sound hS (ctxOnlyFamHeads_reset hc) hwa hx
          obtain ⟨ew2, hew2, _, hcb⟩ := whnf_erased_sound hS (ctxOnlyFamHeads_reset hc) hwb hy
          obtain ⟨ef1, eu1, hf1, hu1, rfl⟩ := hew1.inv_app
          obtain ⟨ef2, eu2, hf2, hu2, rfl⟩ := hew2.inv_app
          exact .trans _ _ _ (erasedConv_einstantiate_term hcbθ σ gs.length (ErasedConv.mono hext hca))
            (.trans _ _ _ (ErasedConv.app (ief gs ef1 ef2 σ hf1 hf2 heqs') (ieu gs eu1 eu2 σ hu1 hu2 heqs'))
              (erasedConv_einstantiate_term hcbθ σ gs.length (ErasedConv.mono hext hcb)).symm)
        -- ec/pi
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
          obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
          obtain ⟨ps5, rfl, hpi5⟩ := inv_prem_atom hpi4
          have hwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
          have iea := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))).2
          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi5 (fun q hq =>
            hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))))
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, M] at hwa hwb iea
          intro gs ex ey σ hx hy heqs'
          obtain ⟨ew1, hew1, _, hca⟩ := whnf_erased_sound hS (ctxOnlyFamHeads_reset hc) hwa hx
          obtain ⟨ew2, hew2, _, hcb⟩ := whnf_erased_sound hS (ctxOnlyFamHeads_reset hc) hwb hy
          obtain ⟨b1, eA1, eB1, hbe1, hA1, hB1, rfl⟩ := hew1.inv_pi
          obtain ⟨b2, eA2, eB2, hbe2, hA2, hB2, rfl⟩ := hew2.inv_pi
          have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hB1))
          have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hB2))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
          have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
          have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
          have h1 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1 hbk)).mpr hB1
          have h2 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2 hbk)).mpr hB2
          rw [← hoSW_beta1_updLoc (x := 6) ht1 (by decide)] at h1
          rw [← hoSW_beta1_updLoc (x := 6) ht2 (by decide)] at h2
          have hBcv := (hL k hbk hkL).2 (k :: gs) eB1 eB2 σ h1 h2 heqs'
          exact .trans _ _ _ (erasedConv_einstantiate_term hcbθ σ gs.length (ErasedConv.mono hext hca))
            (.trans _ _ _ (ErasedConv.pi (iea gs eA1 eA2 σ hA1 hA2 heqs')
              (by simpa [List.length_cons] using hBcv))
              (erasedConv_einstantiate_term hcbθ σ gs.length (ErasedConv.mono hext hcb)).symm)
        -- ec/lam
        · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
          obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_reset1 hpi1
          obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_reset1 hpi2
          obtain ⟨ps4, rfl, hpi4⟩ := inv_prem_reset1 hpi3
          have hwa := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hwb := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
          obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi4 (fun q hq =>
            hprems q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hq)))))
          simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hwa hwb
          intro gs ex ey σ hx hy heqs'
          obtain ⟨ew1, hew1, _, hca⟩ := whnf_erased_sound hS (ctxOnlyFamHeads_reset hc) hwa hx
          obtain ⟨ew2, hew2, _, hcb⟩ := whnf_erased_sound hS (ctxOnlyFamHeads_reset hc) hwb hy
          obtain ⟨b1, _, eb1, hbe1, _, hb1, rfl⟩ := hew1.inv_lam
          obtain ⟨b2, _, eb2, hbe2, _, hb2, rfl⟩ := hew2.inv_lam
          have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1))
          have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2))
          let k := freshAbove bound (gs ++ L)
          have hbk : bound ≤ k := le_freshAbove _ _
          have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
          have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
          have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
          have h1 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1 hbk)).mpr hb1
          have h2 := (elab_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2 hbk)).mpr hb2
          rw [← hoSW_beta1_updLoc (x := 6) ht1 (by decide)] at h1
          rw [← hoSW_beta1_updLoc (x := 6) ht2 (by decide)] at h2
          have hBcv := (hL k hbk hkL).2 (k :: gs) eb1 eb2 σ h1 h2 heqs'
          exact .trans _ _ _ (erasedConv_einstantiate_term hcbθ σ gs.length (ErasedConv.mono hext hca))
            (.trans _ _ _ (ErasedConv.lam (by simpa [List.length_cons] using hBcv))
              (erasedConv_einstantiate_term hcbθ σ gs.length (ErasedConv.mono hext hcb)).symm)
      · have hprefix : r ∈ dkRulesPart2 ++ dkRulesPart3 ++ dkRulesPart4 ++ dkRulesPart5 ++
            dkRulesPart6a ++ dkRulesPart6b.take 61 := by
          simp only [dkRules, List.mem_append] at hrm ⊢
          rcases hrm with ((((h2 | h3) | h4) | h5) | h6a) | h6b
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
          · exact Or.inl (Or.inl (Or.inr h5))
          · exact Or.inl (Or.inr h6a)
          · rcases List.mem_append.mp ((List.take_append_drop 61 dkRulesPart6b).symm ▸ h6b) with h | h
            · exact Or.inr h
            · exact (hmem h).elim
        have hall' := List.all_eq_true.mp econv_only_ec_rules r hprefix
        obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
        dsimp only at hceq; simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hall'
        cases c with
        | app ch _ =>
            simp only [Bool.and_eq_true, bne_iff_ne] at hall'
            rw [hceq, hoSW_app_of_ne hall'.2]
            dsimp only [M]; split
            · rename_i heq; exact (hall'.1 (TCalcSpec.Term.app.inj heq).1).elim
            · trivial
        | _ => simp at hall'
  exact hall gs ea eb σ ha hb heqs

/-- General `econv a b` lifting with arbitrary residual `E` equations under `BetaNormalizing p θ`
    (works even for transparent `ULam` and higher-order lambda equations!). -/
theorem econv_tt_sound_betaWN {env : DeduktiEnv} {store : TTerm → Prop}
    {p : Profile} {θ : Theory}
    (hS : StoreOk env store) (hext : env.toTheory.Extends θ)
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes)
    (halg : θ.LeftAlgebraic) (hllθ : ∀ r, θ.rule r → (patternVars r.lhs).Nodup)
    (hsr : SubjectReductionSub p θ (fun _ => True)) (hbn : BetaNormalizing p θ)
    {Γctx} (hΓ : CtxOnlyFamHeads Γctx) {a b}
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "econv" [a, b]))
    {gs Γ σ ea eb Ta Tb} (hwf : WellFormedCtx p θ Γ)
    (ha : Elab 0 gs a ea) (hb : Elab 0 gs b eb)
    (hta : HasType p θ Γ (instantiate σ gs.length ea) Ta)
    (htb : HasType p θ Γ (instantiate σ gs.length eb) Tb)
    (hty : Conv θ Ta Tb ∨ ∃ s1 s2, Ta = .srt s1 ∧ Tb = .srt s2)
    (heqs : ∀ l r, ("E", .app "eq-hyp" [.app "unit" [], .app "eqn" [l, r]]) ∈ Γctx →
      ∃ el er, Elab 0 [] l el ∧ Elab 0 [] r er ∧ Conv θ (inst σ el) (inst σ er)) :
    Conv θ (instantiate σ gs.length ea) (instantiate σ gs.length eb) := by
  have hec := econv_erased_sound_ext hS hext hcb hΓ hd (σ := fun k => erase (σ k)) ha hb
    (fun l r hm => by
      obtain ⟨el, er, hel, her, hcv⟩ := heqs l r hm
      refine ⟨el, er, hel, her, ?_⟩
      have h' := conv_to_erasedConv hcv
      simpa [inst, erase_instantiate] using h')
  rw [← erase_instantiate, ← erase_instantiate] at hec
  refine erasedConv_implies_conv_of_betaWN hfun hcr hhead hcb hct halg hllθ hsr hbn
    hwf hta htb ?_ hec
  intro hns
  rcases hty with hc | ⟨s1, s2, h1, h2⟩
  · exact hc
  · exact (hns s1 s2 h1 h2).elim

/-! ## Pass E: Negative convertibility (`#ASSERTNOT`) soundness for orthogonal & rule-free theories -/

/-- A term is spine-stuck if it and every left-nested application prefix is weak-head stuck. -/
def SpineStuck (θ : Theory) : LF.Term → Prop
  | .app f a => Stuck θ (.app f a) ∧ SpineStuck θ f
  | t => Stuck θ t

theorem SpineStuck.stuck {θ : Theory} : ∀ {t : LF.Term}, SpineStuck θ t → Stuck θ t
  | .app _ _, h => h.1
  | .var _, h | .srt _, h | .con _, h | .pi _ _, h | .lam _ _, h => h

theorem reduces_mkAppSpine_of_spineStuck {θ : Theory} {h : LF.Term} {xs : List LF.Term}
    (hss : SpineStuck θ (mkAppSpine h xs)) {u : LF.Term}
    (hr : Reduces θ (mkAppSpine h xs) u) :
    ∃ h' xs', u = mkAppSpine h' xs' ∧ Reduces θ h h' ∧ List.Forall₂ (Reduces θ) xs xs' := by
  induction xs using List.reverseRecOn generalizing u with
  | nil => exact ⟨u, [], rfl, hr, .nil⟩
  | append_singleton xs' x ih =>
      rw [mkAppSpine_app_last] at hss hr
      obtain ⟨f', a', rfl, hf, ha⟩ := reduces_app_of_stuck hss.1 hr
      obtain ⟨h', ys, rfl, hh, hys⟩ := ih hss.2 hf
      exact ⟨h', ys ++ [a'], (mkAppSpine_app_last h' ys a').symm, hh,
        forall2_append_conv hys (.cons ha .nil)⟩

theorem spineStuck_mkAppSpine_of_prefixes {θ : Theory} {h : LF.Term} {xs : List LF.Term}
    (hh : SpineStuck θ h)
    (hpre : ∀ k, 1 ≤ k → k ≤ xs.length → Stuck θ (mkAppSpine h (xs.take k))) :
    SpineStuck θ (mkAppSpine h xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact hh
  | append_singleton xs' x ih =>
      rw [mkAppSpine_app_last]
      refine ⟨?_, ih (fun k h1 hk => ?_)⟩
      · have h := hpre (xs'.length + 1) (by omega) (by simp)
        rw [show xs'.length + 1 = (xs' ++ [x]).length by simp, List.take_length] at h
        simpa [mkAppSpine_app_last] using h
      · have h := hpre k h1 (by simp; omega)
        rwa [List.take_append_of_le_length hk] at h

theorem spineStuck_mkAppSpine_srt {θ : Theory} (hhead : θ.Headed) (s : Srt) (xs : List LF.Term) :
    SpineStuck θ (mkAppSpine (.srt s) xs) :=
  spineStuck_mkAppSpine_of_prefixes (stuck_of_srt hhead s)
    (fun k _ _ => stuck_mkAppSpine_srt hhead s (xs.take k))

theorem spineStuck_mkAppSpine_var {θ : Theory} (hhead : θ.Headed) (i : Nat) (xs : List LF.Term) :
    SpineStuck θ (mkAppSpine (.var i) xs) :=
  spineStuck_mkAppSpine_of_prefixes (stuck_of_var hhead i)
    (fun k _ _ => stuck_mkAppSpine_var hhead i (xs.take k))

theorem spineStuck_mkAppSpine_pi {θ : Theory} (hhead : θ.Headed) (a b : LF.Term) (xs : List LF.Term) :
    SpineStuck θ (mkAppSpine (.pi a b) xs) :=
  spineStuck_mkAppSpine_of_prefixes (stuck_of_pi hhead a b)
    (fun k _ _ => stuck_mkAppSpine_pi hhead a b (xs.take k))

theorem spineStuck_mkAppSpine_rigid {θ : Theory} (hhead : θ.Headed) {c : String}
    (hrigid : ¬ θ.Defines c) (xs : List LF.Term) :
    SpineStuck θ (mkAppSpine (.con c) xs) :=
  spineStuck_mkAppSpine_of_prefixes (stuck_of_rigid_head hhead hrigid rfl)
    (fun k _ _ => stuck_of_rigid_head hhead hrigid (headConst_mkAppSpine (.con c) (xs.take k)))

/-- Every headed part of `p` (including `p` itself if headed) is `Inert θ`. -/
def InertAll (θ : Theory) (p : LF.Term) : Prop :=
  ∀ q, (q = p ∨ q ∈ subpatterns p) → algebraic true q = true → Inert θ q

private theorem inertAll_app_left {θ f a} (h : InertAll θ (.app f a)) : InertAll θ f := by
  intro q hq hqa
  apply h q _ hqa
  rcases hq with rfl | hm
  · exact Or.inr (by simp [subpatterns])
  · exact Or.inr (by simp [subpatterns, hm])

private theorem inertAll_app_right {θ f a} (h : InertAll θ (.app f a)) : InertAll θ a := by
  intro q hq hqa
  apply h q _ hqa
  rcases hq with rfl | hm
  · exact Or.inr (by simp [subpatterns])
  · exact Or.inr (by simp [subpatterns, hm])

private theorem inertAll_of_orth_arg {θ : Theory} (horth : θ.Orthogonal)
    {r : RewriteRule} (hr : θ.rule r) {c : String} {ps : List LF.Term}
    (hlhs : r.lhs = mkAppSpine (.con c) ps) {p : LF.Term} (hp : p ∈ ps) :
    InertAll θ p := by
  have hsub : ∀ {h : LF.Term} {us : List LF.Term} {u : LF.Term},
      u ∈ us → u ∈ subpatterns (mkAppSpine h us) := by
    intro h us
    induction us using List.reverseRecOn with
    | nil => intro _ hm; cases hm
    | append_singleton xs x ih =>
        intro u hu; rw [mkAppSpine_app_last]
        simp only [subpatterns, List.mem_cons, List.mem_append]
        rcases List.mem_append.mp hu with h1 | h2
        · exact Or.inr (Or.inr (Or.inl (ih h1)))
        · simp at h2; subst h2; exact Or.inr (Or.inl rfl)
  intro q hq hqa
  have qmem : q ∈ subpatterns r.lhs := by
    rw [hlhs]
    rcases hq with rfl | hm
    · exact hsub hp
    · exact subpatterns_subset (hsub hp) q hm
  exact horth.nonOverlapping r hr q qmem hqa

private theorem rootStep_con_cases {θ : Theory} {c : String} {u : LF.Term}
    (h : RootStep θ (.con c) u) :
    (θ.body c = some u) ∨ (∃ r σ, θ.rule r ∧ inst σ r.lhs = .con c ∧ u = inst σ r.rhs) := by
  have go : ∀ s, RootStep θ s u → s = .con c →
      (θ.body c = some u) ∨ (∃ r σ, θ.rule r ∧ inst σ r.lhs = .con c ∧ u = inst σ r.rhs) := by
    intro s hs heq
    cases hs with
    | beta _ _ _ => cases heq
    | delta hd => cases LF.Term.con.inj heq; exact Or.inl hd
    | @rule r σ hrm => exact Or.inr ⟨r, σ, hrm, heq, rfl⟩
  exact go _ h rfl

private theorem rootStep_app_cases {θ : Theory} {f a u : LF.Term}
    (h : RootStep θ (.app f a) u) :
    (∃ d body, f = .lam d body ∧ u = subst0 a body) ∨
    (∃ r σ, θ.rule r ∧ inst σ r.lhs = .app f a ∧ u = inst σ r.rhs) := by
  have go : ∀ s, RootStep θ s u → s = .app f a →
      (∃ d body, f = .lam d body ∧ u = subst0 a body) ∨
      (∃ r σ, θ.rule r ∧ inst σ r.lhs = .app f a ∧ u = inst σ r.rhs) := by
    intro s hs heq
    cases hs with
    | beta d body arg =>
        obtain ⟨hf, ha⟩ := LF.Term.app.inj heq
        exact Or.inl ⟨d, body, hf.symm, by rw [ha]⟩
    | delta _ => cases heq
    | @rule r σ hrm => exact Or.inr ⟨r, σ, hrm, heq, rfl⟩
  exact go _ h rfl

private theorem SpineStuck.head {θ : Theory} {h : LF.Term} {xs : List LF.Term}
    (hss : SpineStuck θ (mkAppSpine h xs)) : Stuck θ h := by
  induction xs using List.reverseRecOn with
  | nil => exact hss.stuck
  | append_singleton ys y ih => rw [mkAppSpine_app_last] at hss; exact ih hss.2

private theorem reduces_inert_inst_step {θ : Theory} (hhead : θ.Headed) :
    ∀ {p : LF.Term} {b : Bool},
      algebraic b p = true → (patternVars p).Nodup → InertAll θ p →
      ∀ {σ : Nat → LF.Term} {u : LF.Term},
        Step θ (inst σ p) u →
        ∃ σ' : Nat → LF.Term, u = inst σ' p ∧
          ∀ i ∈ patternVars p, Reduces θ (σ i) (σ' i) := by
  intro p
  induction p with
  | var j =>
      intro _ _ _ _ σ u hst
      refine ⟨fun i => if i = j then u else σ i, by simp [inst_var], fun i hi => ?_⟩
      simp [patternVars] at hi; subst hi; simp
      exact .single (by simpa [inst_var] using hst)
  | srt s =>
      intro _ _ _ _ σ u hst
      exact (srt_normal hhead s u hst).elim
  | con c =>
      intro _ _ _ hin σ u hst
      have hic := hin (.con c) (Or.inl rfl) rfl
      rcases rootStep_con_cases hst.con_inv with hd | ⟨r, τ, hrm, heq, _⟩
      · rw [hic.undefined c rfl] at hd; cases hd
      · exact (hic.unmatched r σ τ hrm heq.symm).elim
  | pi _ _ _ _ => intro _ ha; simp [algebraic] at ha
  | lam _ _ _ _ => intro _ ha; simp [algebraic] at ha
  | app f a ihf iha =>
      intro _ ha hnd hin σ u hst
      simp only [algebraic, Bool.and_eq_true] at ha
      simp only [patternVars, List.nodup_append] at hnd
      rw [inst_app] at hst
      rcases hst.app_inv with root | ⟨f', sf, rfl⟩ | ⟨a', sa, rfl⟩
      · have hia := hin (.app f a) (Or.inl rfl) (by simp [algebraic, ha.1, ha.2])
        rcases rootStep_app_cases root with ⟨d, body, heq, _⟩ | ⟨r, τ, hrm, heq, _⟩
        · obtain ⟨cn, hcn⟩ := headConst_of_algebraic ha.1
          have h1 := headConst_instantiate σ 0 hcn
          change headConst (inst σ f) = some cn at h1
          rw [heq] at h1; simp [headConst] at h1
        · exact (hia.unmatched r σ τ hrm (by rw [inst_app]; exact heq.symm)).elim
      · obtain ⟨σf, hf', hrf⟩ := ihf ha.1 hnd.1 (inertAll_app_left hin) sf
        let σ' : Nat → LF.Term := fun i => if i ∈ patternVars f then σf i else σ i
        refine ⟨σ', ?_, ?_⟩
        · rw [inst_app, hf']
          congr 1
          · exact inst_congr_patternVars (algebraic_of_headed ha.1) (fun i hi => by simp [σ', hi])
          · exact inst_congr_patternVars ha.2 (fun i hi => by
              have hni : i ∉ patternVars f := fun h => hnd.2.2 i h i hi rfl
              simp [σ', hni])
        · intro i hi; simp only [patternVars, List.mem_append] at hi
          rcases hi with h1 | h2
          · simpa [σ', h1] using hrf i h1
          · have hni : i ∉ patternVars f := fun h => hnd.2.2 i h i h2 rfl
            simp [σ', hni]; exact .refl
      · obtain ⟨σa, ha', hra⟩ := iha ha.2 hnd.2.1 (inertAll_app_right hin) sa
        let σ' : Nat → LF.Term := fun i => if i ∈ patternVars a then σa i else σ i
        refine ⟨σ', ?_, ?_⟩
        · rw [inst_app, ha']
          congr 1
          · exact inst_congr_patternVars (algebraic_of_headed ha.1) (fun i hi => by
              have hni : i ∉ patternVars a := fun h => hnd.2.2 i hi i h rfl
              simp [σ', hni])
          · exact inst_congr_patternVars ha.2 (fun i hi => by simp [σ', hi])
        · intro i hi; simp only [patternVars, List.mem_append] at hi
          rcases hi with h1 | h2
          · have hni : i ∉ patternVars a := fun h => hnd.2.2 i h1 i h rfl
            simp [σ', hni]; exact .refl
          · simpa [σ', h2] using hra i h2

/-- Any reduct of an instance of a linear, inert-everywhere algebraic pattern is still an
    instance of the same pattern via pointwise-reduced variable assignments! -/
theorem reduces_inert_inst {θ : Theory} (hhead : θ.Headed) {p : LF.Term} {b : Bool}
    (ha : algebraic b p = true) (hnd : (patternVars p).Nodup) (hin : InertAll θ p)
    {σ : Nat → LF.Term} {u : LF.Term} (hr : Reduces θ (inst σ p) u) :
    ∃ σ' : Nat → LF.Term, u = inst σ' p ∧ ∀ i ∈ patternVars p, Reduces θ (σ i) (σ' i) := by
  generalize ht : inst σ p = t at hr
  induction hr generalizing σ with
  | refl => exact ⟨σ, ht.symm, fun _ _ => .refl⟩
  | tail _ st ih =>
      obtain ⟨σ1, rfl, hr1⟩ := ih ht
      obtain ⟨σ2, rfl, hr2⟩ := reduces_inert_inst_step hhead ha hnd hin st
      exact ⟨σ2, rfl, fun i hi => (hr1 i hi).trans (hr2 i hi)⟩

/-- Negative convertibility and stuckness motive for orthogonal (incl. rule-free) documents. -/
def NegCore (env : DeduktiEnv) : TTerm → Prop
  | .app "match-pat" [sig, p, t, res] =>
      whenMNo res (
        ∀ bs gs ep et, toTBinds? sig = some bs → LFSubOk gs bs →
          toLFTerm? 0 [] p = some ep → algebraic false ep = true →
          (patternVars ep).Nodup → DisjBind bs (patternVars ep) →
          InertAll env.toTheory ep →
          toLFTerm? 0 gs t = some et →
          ∀ σ : Nat → LF.Term, ¬ Conv env.toTheory et (inst σ ep))
  | .app "match-pats" [sig, ps, xs, res] =>
      whenMNo res (
        ∀ bs gs lps lxs eps exs, toTBinds? sig = some bs → LFSubOk gs bs →
          toTList? ps = some lps → toTList? xs = some lxs →
          List.Forall₂ (fun p ep => toLFTerm? 0 [] p = some ep) lps eps →
          (∀ ep ∈ eps, algebraic false ep = true) →
          (eps.map patternVars).flatten.Nodup → DisjBind bs (eps.map patternVars).flatten →
          (∀ ep ∈ eps, InertAll env.toTheory ep) →
          List.Forall₂ (fun x ex => toLFTerm? 0 gs x = some ex) lxs exs →
          ∀ σ : Nat → LF.Term,
            ¬ List.Forall₂ (fun ex ep => Conv env.toTheory ex (inst σ ep)) exs eps)
  | .app "try-rules" [rs, args, res] =>
      whenRwMiss res (
        ∀ (rrs : List RuleRecord) (largs : List TTerm) (gs : List Nat) (eargs : List LF.Term)
          (m c : TTerm),
          rs = mkTList (rrs.map RuleRecord.raw) →
          (∀ rr ∈ rrs, rr ∈ env.allRules ∧ rr.modTok = m ∧ rr.nameTok = c) →
          toTList? args = some largs →
          List.Forall₂ (fun a ea => toLFTerm? 0 gs a = some ea) largs eargs →
          ∀ rr ∈ rrs, ∀ k ≤ eargs.length, ∀ σ : Nat → LF.Term,
            ¬ List.Forall₂ (fun ex ep => Conv env.toTheory ex (inst σ ep)) (eargs.take k) rr.eps)
  | .app "whnf" [t, out] =>
      ∀ gs et, toLFTerm? 0 gs t = some et →
        ∃ eout, toLFTerm? 0 gs out = some eout ∧ isWhnfTTerm out ∧
          Reduces env.toTheory et eout ∧ SpineStuck env.toTheory eout
  | .app "whnf-sp" [h, args, out] =>
      ∀ gs largs eh eargs, toTList? args = some largs →
        toLFTerm? 0 gs h = some eh →
        List.Forall₂ (fun a ea => toLFTerm? 0 gs a = some ea) largs eargs →
        ∃ eout, toLFTerm? 0 gs out = some eout ∧ isWhnfTTerm out ∧
          Reduces env.toTheory (mkAppSpine eh eargs) eout ∧ SpineStuck env.toTheory eout
  | .app "conv-b" [a, b, res] =>
      whenFF res (
        ∀ gs ea eb, toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          ¬ Conv env.toTheory ea eb)
  | .app "cb-after-hd" [_, _, _, a, b, res] =>
      whenFF res (
        ∀ gs ea eb, toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          ¬ Conv env.toTheory ea eb)
  | .app "cb-after-len" [_, _, _, a, b, res] =>
      whenFF res (
        ∀ gs ea eb, toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          ¬ Conv env.toTheory ea eb)
  | .app "cb-after-cong" [_, a, b, res] =>
      whenFF res (
        ∀ gs ea eb, toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          ¬ Conv env.toTheory ea eb)
  | .app "cb-force-na" [_, a, b, res] =>
      whenFF res (
        ∀ gs ea eb, toLFTerm? 0 gs a = some ea → toLFTerm? 0 gs b = some eb →
          ¬ Conv env.toTheory ea eb)
  | .app "conv-whnf" [w1, w2, res] =>
      whenFF res (
        ∀ gs ew1 ew2, toLFTerm? 0 gs w1 = some ew1 → toLFTerm? 0 gs w2 = some ew2 →
          SpineStuck env.toTheory ew1 → SpineStuck env.toTheory ew2 →
          ¬ Conv env.toTheory ew1 ew2)
  | .app "typed-conv-b" [T1, T2, t, u, res] =>
      whenFF res (
        ∀ gs eT1 eT2 et eu,
          toLFTerm? 0 gs T1 = some eT1 → toLFTerm? 0 gs T2 = some eT2 →
          toLFTerm? 0 gs t = some et → toLFTerm? 0 gs u = some eu →
          ¬ Conv env.toTheory eT1 eT2 ∨ ¬ Conv env.toTheory et eu)
  | .app "tcb-after" [tr, t, u, res] =>
      whenFF res (
        tr = .app "ff" [] ∨
        ∀ gs et eu, toLFTerm? 0 gs t = some et → toLFTerm? 0 gs u = some eu →
          ¬ Conv env.toTheory et eu)
  | _ => True

private theorem negCore_of_non_conv {env h args} (hn : isConvHead h = false) :
    NegCore env (.app h args) := by
  unfold NegCore
  split <;> (try trivial)
  all_goals
    rename_i heq
    have := (TCalcSpec.Term.app.inj heq).1
    subst this; simp [isConvHead] at hn

private theorem negCore_of_non_conv_rule {env store r inst}
    (hr : ruleHasNonConvHead r = true) (hi : InferInst store dkFamHead r inst) :
    NegCore env inst.concl := by
  obtain ⟨c, τ, _, hkind, hconcls, _, _, hceq⟩ := hi
  unfold ruleHasNonConvHead at hr
  simp only [hkind, hconcls, bne_self_eq_false, Bool.false_or] at hr
  cases c with
  | app h args =>
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hr
      rw [hceq, hoSW_app_of_ne hr.1]
      exact negCore_of_non_conv hr.2
  | _ => simp at hr

private theorem not_conv_spine_of_head_ne {θ : Theory} (hcr : Confluent (Step θ))
    (hhead : θ.Headed) {h : LF.Term} {xs : List LF.Term} {c : String} {ps : List LF.Term}
    (hnapp : ∀ f a, h ≠ .app f a)
    (hss : SpineStuck θ (mkAppSpine h xs))
    (hinc : InertAll θ (mkAppSpine (.con c) ps))
    (halg : algebraic true (mkAppSpine (.con c) ps) = true)
    (hnd : (patternVars (mkAppSpine (.con c) ps)).Nodup)
    (hneq : h ≠ .con c)
    (σ : Nat → LF.Term) :
    ¬ Conv θ (mkAppSpine h xs) (inst σ (mkAppSpine (.con c) ps)) := by
  intro hcv
  obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcv
  obtain ⟨h', xs', hw1, hh, _⟩ := reduces_mkAppSpine_of_spineStuck hss h1
  obtain ⟨σ', hw2, _⟩ := reduces_inert_inst hhead halg hnd hinc h2
  rw [inst, instantiate_mkAppSpine] at hw2
  dsimp only [instantiate] at hw2
  have hsh : Stuck θ h := hss.head
  have heq : mkAppSpine h' xs' = mkAppSpine (.con c) (ps.map (instantiate σ' 0)) := hw1.symm.trans hw2
  have htag := lfTag_preserved_of_stuck hhead hsh hh
  have hnapp' : ∀ f a, h' ≠ .app f a := by
    intro f a hf; rw [hf] at htag
    cases h <;> simp [lfTag] at htag
    exact hnapp _ _ rfl
  have hhc : h' = .con c := by
    have go : ∀ {u v : LF.Term} {as bs : List LF.Term},
        (∀ f a, u ≠ .app f a) → (∀ f a, v ≠ .app f a) →
        mkAppSpine u as = mkAppSpine v bs → u = v := by
      intro u v as
      induction as using List.reverseRecOn with
      | nil =>
          intro bs hu hv he
          cases bs using List.reverseRecOn with
          | nil => exact he
          | append_singleton bs' b => rw [mkAppSpine_app_last] at he; exact (hu _ _ he).elim
      | append_singleton as' a ih =>
          intro bs hu hv he
          cases bs using List.reverseRecOn with
          | nil => rw [mkAppSpine_app_last] at he; exact (hv _ _ he.symm).elim
          | append_singleton bs' b =>
              rw [mkAppSpine_app_last, mkAppSpine_app_last] at he
              exact ih hu hv (LF.Term.app.inj he).1
    exact go hnapp' (fun _ _ h => by cases h) heq
  rw [hhc] at hh htag
  cases h with
  | con c' =>
      have : c' = c := by
        have hnorm : ∀ w', Reduces θ (.con c') w' → w' = .con c' := by
          intro w' hr; induction hr with
          | refl => rfl
          | tail hmid st ih => rw [ih] at st hmid; exact (hsh _ hmid _ st.con_inv).elim
        exact LF.Term.con.inj (hnorm _ hh).symm
      exact hneq (by rw [this])
  | _ => simp [lfTag] at htag

private theorem spineStuck_con_of_rules_miss {env : DeduktiEnv} {sym : SymEntry}
    (hsym : sym ∈ env.syms) (hdef : sym.defRaw = none) (_hhead : env.toTheory.Headed)
    {eargs : List LF.Term}
    (hmiss : ∀ rr ∈ sym.rules, ∀ k ≤ eargs.length, ∀ σ : Nat → LF.Term,
      ¬ List.Forall₂ (fun ex ep => Conv env.toTheory ex (inst σ ep)) (eargs.take k) rr.eps) :
    SpineStuck env.toTheory (mkAppSpine (.con sym.constName) eargs) := by
  have hbodyNone : env.toTheory.body sym.constName = none := by
    change lookupBody env.toSig sym.constName = none
    rw [env.lookupBody_of_mem hsym]
    have hm := sym.defMatch; rw [hdef] at hm
    cases hd : sym.defLF <;> [rfl; (rw [hd] at hm; exact hm.elim)]
  have hconStuck : Stuck env.toTheory (.con sym.constName) := by
    have hnoRoot : ∀ v, ¬ RootStep env.toTheory (.con sym.constName) v := by
      intro v hv
      rcases rootStep_con_cases hv with hd | ⟨r, σ, hrm, heq, _⟩
      · rw [hbodyNone] at hd; cases hd
      · obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hrm
        have hlen := mkAppSpine_con_inj_all (xs := []) (ys := rr.eps.map (instantiate σ 0))
          (by simpa [RuleRecord.lfRule, RuleRecord.lhsLF, inst, instantiate_mkAppSpine] using heq.symm)
        obtain ⟨hm, hc⟩ := encConst_inj hlen.1.symm
        obtain ⟨e', he', hm', hc', hmem'⟩ := env.allRulesHead rr hrr
        have : e' = sym := env.sym_unique he' hsym (hm'.trans hm) (hc'.trans hc)
        subst this
        exact hmiss rr hmem' 0 (Nat.zero_le _) σ (by simp [List.map_eq_nil_iff.mp hlen.2.symm])
    intro u hu v hv
    have hu_eq : u = .con sym.constName := by
      clear hv
      induction hu with
      | refl => rfl
      | tail _ st ih => rw [ih] at st; exact (hnoRoot _ st.con_inv).elim
    subst hu_eq; exact hnoRoot v hv
  have hgo : ∀ k ≤ eargs.length, SpineStuck env.toTheory (mkAppSpine (.con sym.constName) (eargs.take k)) := by
    intro k
    induction k with
    | zero => intro _; simpa [SpineStuck] using hconStuck
    | succ m ih =>
        intro hml
        have hprev := ih (by omega)
        have hst : Stuck env.toTheory (mkAppSpine (.con sym.constName) (eargs.take (m + 1))) := by
          have htk : eargs.take (m + 1) = eargs.take m ++ [eargs[m]] := List.take_succ_eq_append_getElem (by omega)
          rw [htk, mkAppSpine_app_last]
          have hred_shape : ∀ {u}, Reduces env.toTheory (.app (mkAppSpine (.con sym.constName) (eargs.take m)) eargs[m]) u →
              ∃ xs', u = mkAppSpine (.con sym.constName) xs' ∧
                List.Forall₂ (Reduces env.toTheory) (eargs.take (m + 1)) xs' := by
            intro u hu
            induction hu with
            | refl =>
                exact ⟨eargs.take (m + 1), by rw [htk, mkAppSpine_app_last],
                  List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl⟩⟩
            | tail _ st ihu =>
                obtain ⟨xs', rfl, hfa⟩ := ihu
                obtain ⟨xs0, xs1, rfl, hf0, hf1⟩ := forall2_split_append (htk ▸ hfa)
                cases hf1 with
                | cons hlast hnil =>
                  cases hnil
                  rw [mkAppSpine_app_last] at st
                  rcases st.app_inv with root | ⟨f', sf, rfl⟩ | ⟨a', sa, rfl⟩
                  · rcases rootStep_app_cases root with ⟨_, _, heq, _⟩ | ⟨r, σ, hrm, heq, _⟩
                    · have hhc := headConst_mkAppSpine (.con sym.constName) xs0
                      rw [heq] at hhc; simp [headConst] at hhc
                    · obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hrm
                      rw [← mkAppSpine_app_last] at heq
                      have hinj := mkAppSpine_con_inj_all
                        (by simpa [RuleRecord.lfRule, RuleRecord.lhsLF, inst, instantiate_mkAppSpine] using heq.symm)
                      obtain ⟨hm, hc⟩ := encConst_inj hinj.1.symm
                      obtain ⟨e', he', hm', hc', hmem'⟩ := env.allRulesHead rr hrr
                      have : e' = sym := env.sym_unique he' hsym (hm'.trans hm) (hc'.trans hc)
                      subst this
                      have hcvAll : List.Forall₂ (fun ex ep => Conv env.toTheory ex (inst σ ep))
                          (eargs.take (m + 1)) rr.eps := by
                        rw [htk]
                        have htot := forall2_append_conv hf0 (.cons hlast .nil)
                        rw [hinj.2] at htot
                        exact List.forall₂_iff_get.mpr
                          ⟨by simpa using htot.length_eq, fun i hi1 hi2 => by
                            have := (List.forall₂_iff_get.mp htot).2 i hi1 (by simpa using hi2)
                            simpa [inst] using Reduces.conv this⟩
                      exact (hmiss rr hmem' (m + 1) hml σ hcvAll).elim
                  · have hr0 : Reduces env.toTheory (mkAppSpine (.con sym.constName) (eargs.take m)) f' :=
                      (reduces_mkAppSpine .refl hf0).tail sf
                    obtain ⟨h', ys', rfl, hh', hys'⟩ := reduces_mkAppSpine_of_spineStuck hprev hr0
                    have hh_eq : h' = .con sym.constName := by
                      clear sf st hr0 hys'
                      induction hh' with
                      | refl => rfl
                      | tail hmid st' ih' => rw [ih'] at st' hmid; exact (hconStuck _ hmid _ st'.con_inv).elim
                    subst hh_eq
                    exact ⟨ys' ++ [_], (mkAppSpine_app_last _ _ _).symm,
                      htk.symm ▸ forall2_append_conv hys' (.cons hlast .nil)⟩
                  · exact ⟨xs0 ++ [a'], (mkAppSpine_app_last _ _ _).symm,
                      htk.symm ▸ forall2_append_conv hf0 (.cons (hlast.tail sa) .nil)⟩
          intro u hu v hv
          obtain ⟨xs', rfl, hfa⟩ := hred_shape hu
          have hlen : xs'.length = m + 1 := by rw [← hfa.length_eq, List.length_take]; omega
          cases xs' using List.reverseRecOn with
          | nil => simp at hlen
          | append_singleton ys y =>
              rw [mkAppSpine_app_last] at hv
              rcases rootStep_app_cases hv with ⟨_, _, heq, _⟩ | ⟨r, σ, hrm, heq, _⟩
              · have hhc := headConst_mkAppSpine (.con sym.constName) ys
                rw [heq] at hhc; simp [headConst] at hhc
              · obtain ⟨rr, hrr, rfl⟩ := List.mem_map.mp hrm
                rw [← mkAppSpine_app_last] at heq
                have hinj := mkAppSpine_con_inj_all
                  (by simpa [RuleRecord.lfRule, RuleRecord.lhsLF, inst, instantiate_mkAppSpine] using heq.symm)
                obtain ⟨hm, hc⟩ := encConst_inj hinj.1.symm
                obtain ⟨e', he', hm', hc', hmem'⟩ := env.allRulesHead rr hrr
                have : e' = sym := env.sym_unique he' hsym (hm'.trans hm) (hc'.trans hc)
                subst this
                rw [hinj.2] at hfa
                have hcvAll : List.Forall₂ (fun ex ep => Conv env.toTheory ex (inst σ ep))
                    (eargs.take (m + 1)) rr.eps :=
                  List.forall₂_iff_get.mpr ⟨by simpa using hfa.length_eq, fun i hi1 hi2 => by
                    have := (List.forall₂_iff_get.mp hfa).2 i hi1 (by simpa using hi2)
                    simpa [inst] using Reduces.conv this⟩
                exact (hmiss rr hmem' (m + 1) hml σ hcvAll).elim
        have htk : eargs.take (m + 1) = eargs.take m ++ [eargs[m]] := List.take_succ_eq_append_getElem (by omega)
        rw [htk, mkAppSpine_app_last]
        exact ⟨by rwa [htk, mkAppSpine_app_last] at hst, hprev⟩
  simpa using hgo eargs.length (Nat.le_refl _)

private theorem neg_part6a_mp {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal) (hnu : env.allTransparentNoULam)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ (dkRulesPart6a.drop 15).take 17)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ NegCore env j') Γ p) :
    NegCore env concl := by
  have hcr : Confluent (Step env.toTheory) := confluent_of_orthogonal horth
  have hhead : env.toTheory.Headed := horth.leftAlgebraic.headed
  have hll : env.allLeftLinear := fun rr hrr =>
    decide_eq_true (horth.leftLinear rr.lfRule (List.mem_map.mpr ⟨rr, hrr, rfl⟩))
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [NegCore]
  -- 1..2. mp/pv-new, mp/pv-eq
  · trivial
  · trivial
  -- 3. mp/pv-neq (UNREACHABLE under left-linearity!)
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hlk := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hlk
    intro bs _ ep _ hbs _ hep _ _ hdisj _ _ _ _
    rcases hlk bs hbs with ⟨hbad, _⟩ | ⟨_, _, hsome⟩
    · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
    · obtain ⟨hkc, rfl⟩ := (elab_of_toLFTerm? hep).inv_pvar
      have hnone := hdisj _ (by simp [patternVars]) _ hkc rfl
      rw [hnone] at hsome; cases hsome
  -- 4. mp/const-hit
  · trivial
  -- 5. mp/const-ar
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have iw := (hprems _ List.mem_cons_self).2
    have hsp := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at iw hsp
    intro bs gs ep et _ _ hep _ _ _ hin het σ hcv
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hep).inv_const
    obtain ⟨etw, hetw, _, hred, hss⟩ := iw gs et het
    obtain ⟨hh, hall, hspeq, _, htw⟩ := hsp [] rfl
    have ha := (TCalcSpec.Term.app.inj hspeq).2
    have hcons : mkTList hall = .app "cons" [hoSW τ 0 (.loc 4), hoSW τ 0 (.loc 5)] :=
      (List.cons.inj (List.cons.inj ha).2).1.symm
    cases hall with
    | nil => exact absurd (TCalcSpec.Term.app.inj hcons).1 (by decide)
    | cons u us =>
        dsimp only [mkTAppSpine] at htw; rw [htw] at hetw
        obtain ⟨eh, eargs, heh, _, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hetw
        obtain ⟨ef, eu, _, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_app
        have hcv' : Conv env.toTheory (mkAppSpine (.app ef eu) eargs) (.con _) :=
          .trans _ _ _ (.symm _ _ (Reduces.conv hred)) hcv
        have hic : Stuck env.toTheory (.con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)))) := by
          intro w hw v hv
          obtain ⟨σ', rfl, _⟩ := reduces_inert_inst hhead (b := true) (σ := LF.Term.var) rfl (by simp [patternVars]) hin hw
          have hi0 := hin _ (Or.inl rfl) rfl
          rcases rootStep_con_cases hv with hd | ⟨r, ρ, hrm, heq, _⟩
          · rw [hi0.undefined _ rfl] at hd; cases hd
          · exact (hi0.unmatched r σ' ρ hrm heq.symm).elim
        cases eargs using List.reverseRecOn with
        | nil =>
            exact not_conv_of_stuck_tag hcr hhead hss.stuck hic (by simp [lfTag]) hcv'
        | append_singleton ys y =>
            rw [mkAppSpine_app_last] at hss hcv'
            exact not_conv_of_stuck_tag hcr hhead hss.stuck hic (by simp [lfTag]) hcv'
  -- 6. mp/const-hd
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨hned, _⟩ := inv_prem_neq hpi2
    have hne := dk_neq_loc_app2 hsol (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hned
    have iw := (hprems _ List.mem_cons_self).2
    have hsp := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at iw hsp hne
    intro bs gs ep et _ _ hep _ _ _ hin het σ hcv
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hep).inv_const
    obtain ⟨etw, hetw, _, hred, hss⟩ := iw gs et het
    obtain ⟨hh, hall, hspeq, hnonapp, htw⟩ := hsp [] rfl
    have hheq : hoSW τ 0 (.loc 2) = hh := (List.cons.inj (TCalcSpec.Term.app.inj hspeq).2).1
    dsimp only [mkTAppSpine] at htw; rw [htw] at hetw
    obtain ⟨eh, eargs, heh, _, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hetw
    have hnapp_lf : ∀ f a, eh ≠ .app f a := by
      intro f a hf; subst hf; cases (elab_of_toLFTerm? heh); exact hnonapp
    have hneh : eh ≠ .con (encConst (hoSW τ 0 (.loc 4)) (hoSW τ 0 (.loc 5))) := by
      have go : ∀ ec, Elab 0 gs hh ec →
          ec = .con (encConst (hoSW τ 0 (.loc 4)) (hoSW τ 0 (.loc 5))) → False := by
        intro ec hel heq
        cases hel with
        | const m' c' =>
            obtain ⟨hm, hc'⟩ := encConst_inj (LF.Term.con.inj heq)
            exact hne (by rw [hheq, hm, hc'])
        | _ => cases heq
      exact go eh (elab_of_toLFTerm? heh)
    exact not_conv_spine_of_head_ne hcr hhead hnapp_lf hss (ps := []) hin rfl
      (by simp [patternVars]) hneh σ (.trans _ _ _ (.symm _ _ (Reduces.conv hred)) hcv)
  -- 7. mp/app-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsp1 := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsp2 := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have imps := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at hsp1 iw hsp2 imps
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hres; rw [hres] at imps; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at imps
      intro bs gs ep et hbs hok hep halg hnd hdisj hin het σ hcv
      obtain ⟨h1, lps, hsp1eq, _, hp_eq⟩ := hsp1 [] rfl
      have h1a := (TCalcSpec.Term.app.inj hsp1eq).2
      have hh1 : h1 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h1a).1.symm
      have hlps : hoSW τ 0 (.loc 4) = mkTList lps := (List.cons.inj (List.cons.inj h1a).2).1
      subst hh1; dsimp only [mkTAppSpine] at hp_eq; rw [hp_eq] at hep
      obtain ⟨ehp, eps, hehp, hpsEl, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hep
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hehp).inv_const
      obtain ⟨etw, hetw, _, hred, hss⟩ := iw gs et het
      obtain ⟨h2, largs, hsp2eq, _, htw_eq⟩ := hsp2 [] rfl
      have h2a := (TCalcSpec.Term.app.inj hsp2eq).2
      have hh2 : h2 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] := (List.cons.inj h2a).1.symm
      have hlargs : hoSW τ 0 (.loc 7) = mkTList largs := (List.cons.inj (List.cons.inj h2a).2).1
      subst hh2; dsimp only [mkTAppSpine] at htw_eq; rw [htw_eq] at hetw
      obtain ⟨ehtw, eargs, hehtw, heargs, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hetw
      obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hehtw).inv_const
      have hnd' : (eps.map patternVars).flatten.Nodup := by
        simpa [patternVars_mkAppSpine, patternVars] using hnd
      have hdisj' : DisjBind bs (eps.map patternVars).flatten := by
        simpa [patternVars_mkAppSpine, patternVars] using hdisj
      have hin_args : ∀ u ∈ eps, InertAll env.toTheory u := by
        have go : ∀ {hd : LF.Term} {us : List LF.Term}, InertAll env.toTheory (mkAppSpine hd us) →
            ∀ u ∈ us, InertAll env.toTheory u := by
          intro hd us; induction us using List.reverseRecOn with
          | nil => intro _ _ hm; cases hm
          | append_singleton xs x ih =>
              intro hia u hu; rw [mkAppSpine_app_last] at hia
              rcases List.mem_append.mp hu with h1 | h2
              · exact ih (inertAll_app_left hia) u h1
              · simp at h2; subst h2; exact inertAll_app_right hia
        exact go hin
      have hno := imps bs gs lps largs eps eargs hbs hok (hlps ▸ toTList?_mkTList lps)
        (hlargs ▸ toTList?_mkTList largs) hpsEl (algebraic_mkAppSpine_con_inv halg) hnd' hdisj'
        hin_args heargs σ
      apply hno
      have hcv' : Conv env.toTheory (mkAppSpine (.con _) eargs) (inst σ (mkAppSpine (.con _) eps)) :=
        .trans _ _ _ (.symm _ _ (Reduces.conv hred)) hcv
      obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcv'
      obtain ⟨h', ys, hw1, hh', hys⟩ := reduces_mkAppSpine_of_spineStuck hss h1
      have hsh : Stuck env.toTheory (.con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)))) :=
        hss.head
      have hh'_eq : h' = .con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3))) := by
        clear hw1
        induction hh' with
        | refl => rfl
        | tail hmid st ih => rw [ih] at st hmid; exact (hsh _ hmid _ st.con_inv).elim
      subst hh'_eq
      obtain ⟨σ', hw2, hσ'⟩ := reduces_inert_inst hhead halg hnd hin h2
      rw [inst, instantiate_mkAppSpine] at hw2; dsimp only [instantiate] at hw2
      have hyeq := (mkAppSpine_con_inj_all (hw1.symm.trans hw2)).2
      rw [hyeq] at hys
      refine List.forall₂_iff_get.mpr ⟨by simpa using hys.length_eq, fun i hi1 hi2 => ?_⟩
      have hri : Reduces env.toTheory eargs[i] (inst σ' eps[i]) := by
        have := (List.forall₂_iff_get.mp hys).2 i hi1 (by simpa using hi2)
        simpa [inst] using this
      have hσi : Conv env.toTheory (inst σ eps[i]) (inst σ' eps[i]) := by
        have hgo : ∀ {u : LF.Term} {b : Bool}, algebraic b u = true →
            (∀ j ∈ patternVars u, Conv env.toTheory (σ j) (σ' j)) →
            Conv env.toTheory (inst σ u) (inst σ' u) := by
          intro u; induction u with
          | var v => intro _ _ hag; simpa [inst_var] using hag v (by simp [patternVars])
          | srt _ | con _ => intros; exact .refl _
          | pi _ _ _ _ | lam _ _ _ _ => intro _ h; simp [algebraic] at h
          | app f a ihf iha =>
              intro _ ha hag; simp only [algebraic, Bool.and_eq_true] at ha
              rw [inst_app, inst_app]
              exact Conv.app (ihf ha.1 (fun j hj => hag j (List.mem_append_left _ hj)))
                (iha ha.2 (fun j hj => hag j (List.mem_append_right _ hj)))
        refine hgo (algebraic_mkAppSpine_con_inv halg eps[i] (List.getElem_mem hi2)) (fun j hj => ?_)
        apply Reduces.conv; apply hσ'
        simp only [patternVars_mkAppSpine, patternVars, List.nil_append, List.mem_flatten]
        exact ⟨patternVars eps[i], List.mem_map.mpr ⟨eps[i], List.getElem_mem hi2, rfl⟩, hj⟩
      exact .trans _ _ _ (Reduces.conv hri) (.symm _ _ hσi)
    · trivial
  -- 8. mp/app-hd
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨hned, _⟩ := inv_prem_neq hpi3
    have hne := dk_neq_loc_app2 hsol (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hned
    have hsp1 := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsp2 := struct_sound hS hctx (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at hsp1 iw hsp2 hne
    intro bs gs ep et _ _ hep halg hnd _ hin het σ hcv
    obtain ⟨h1, lps, hsp1eq, _, hp_eq⟩ := hsp1 [] rfl
    have hh1 : h1 = .app "Const" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)] :=
      (List.cons.inj (TCalcSpec.Term.app.inj hsp1eq).2).1.symm
    subst hh1; dsimp only [mkTAppSpine] at hp_eq; rw [hp_eq] at hep
    obtain ⟨ehp, eps, hehp, _, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hep
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? hehp).inv_const
    obtain ⟨etw, hetw, _, hred, hss⟩ := iw gs et het
    obtain ⟨h2, largs, hsp2eq, hnonapp, htw_eq⟩ := hsp2 [] rfl
    have hh2 : hoSW τ 0 (.loc 7) = h2 := (List.cons.inj (TCalcSpec.Term.app.inj hsp2eq).2).1
    dsimp only [mkTAppSpine] at htw_eq; rw [htw_eq] at hetw
    obtain ⟨eh, eargs, heh, _, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp hetw
    have hnapp_lf : ∀ f a, eh ≠ .app f a := by
      intro f a hf; subst hf; cases (elab_of_toLFTerm? heh); exact hnonapp
    have hneh : eh ≠ .con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3))) := by
      have go : ∀ ec, Elab 0 gs h2 ec →
          ec = .con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3))) → False := by
        intro ec hel heq
        cases hel with
        | const m' c' =>
            obtain ⟨hm, hc'⟩ := encConst_inj (LF.Term.con.inj heq)
            exact hne (by rw [hh2, hm, hc'])
        | _ => cases heq
      exact go eh (elab_of_toLFTerm? heh)
    have halgt : algebraic true (mkAppSpine (.con (encConst (hoSW τ 0 (.loc 2)) (hoSW τ 0 (.loc 3)))) eps) = true := by
      cases eps using List.reverseRecOn with
      | nil => rfl
      | append_singleton ys y => rw [mkAppSpine_app_last] at halg ⊢; exact halg
    exact not_conv_spine_of_head_ne hcr hhead hnapp_lf hss hin halgt hnd hneh σ
      (.trans _ _ _ (.symm _ _ (Reduces.conv hred)) hcv)
  -- 9. mps/nil
  · trivial
  -- 10..11. mps/len1, mps/len2
  · intro _ _ _ _ _ _ _ _ hps hxs hpe _ _ _ _ hxe _ hcv
    simp only [toTList?, Option.map_eq_some_iff] at hps; obtain ⟨_, _, rfl⟩ := hps
    cases hxs; cases hpe; cases hxe; cases hcv
  · intro _ _ _ _ _ _ _ _ hps hxs hpe _ _ _ _ hxe _ hcv
    cases hps; simp only [toTList?, Option.map_eq_some_iff] at hxs; obtain ⟨_, _, rfl⟩ := hxs
    cases hpe; cases hxe; cases hcv
  -- 12. mps/step-ok
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hd1 := (hprems _ List.mem_cons_self).1
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hd1 ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hres; rw [hres] at ih2; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro bs gs lps lxs eps exs hbs hok hps hxs hpe halg hnd hdisj hin hxe σ hcv
      simp only [toTList?, Option.map_eq_some_iff] at hps hxs
      obtain ⟨rps, hrps, rfl⟩ := hps; obtain ⟨rxs, hrxs, rfl⟩ := hxs
      cases hpe with | cons hp hpe' =>
      cases hxe with | cons hx hxe' =>
      cases hcv with | cons _ hcv' =>
      simp only [List.map_cons, List.flatten_cons] at hnd hdisj
      rw [List.nodup_append] at hnd
      have hmp1 : WhnfRedCore env (.app "match-pat"
          [hoSW τ 0 (.loc 0), hoSW τ 0 (.loc 1), hoSW τ 0 (.loc 2), .app "m-ok" [hoSW τ 0 (.loc 3)]]) := by
        refine dk_strong_ind (fun _ j => WhnfRedCore env j)
          (fun _ _ _ hc hm => by
            rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
              exact whnfRedCore_of_non_whnf (by decide))
          (fun _ _ _ hsa => by
            obtain ⟨_, _, _, rfl, hmem⟩ := hS.only_tables hsa
            apply whnfRedCore_of_non_whnf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
          (fun Γ r inst hc hr hi hpr => by
            cases inst with
            | mk prems concl =>
              by_cases hnw : ruleHasNonWhnfHead r = true
              · exact whnfRedCore_of_non_whnf_rule hnw hi
              · have hnwf : ruleHasNonWhnfHead r = false := by cases hb : ruleHasNonWhnfHead r <;> simp_all
                simp only [dkRules, List.mem_append] at hr
                rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
                · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h2]))).elim
                · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h3]))).elim
                · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h4]))).elim
                · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h5]))).elim
                · have hd15 := part6a_mem_drop15_whnf h6a hnwf
                  rcases List.mem_append.mp ((List.take_append_drop 17 (dkRulesPart6a.drop 15)).symm ▸ hd15) with
                    hmp | hw
                  · exact whnf_red_part6a_mp hS hll hnu hc hmp hi hpr
                  · rw [List.drop_drop] at hw; exact whnf_red_part6a_wsp hS hnu hc hw hi hpr
                · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h6b]))).elim)
          hctx hd1
      dsimp only [WhnfRedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at hmp1
      obtain ⟨bs1, hbs1, _, hok1, hbw1, _, _⟩ := hmp1 bs gs _ _ hbs hok hp
        (halg _ List.mem_cons_self) hnd.1 (fun i hi => hdisj i (List.mem_append_left _ hi)) hx
      have hdisj2 := disjBind_step hdisj hbw1 (fun i hi1 hi2 => hnd.2.2 i hi1 i hi2 rfl)
      exact ih2 bs1 gs rps rxs _ _ hbs1 hok1 hrps hrxs hpe'
        (fun u hu => halg u (List.mem_cons_of_mem _ hu)) hnd.2.1 hdisj2
        (fun u hu => hin u (List.mem_cons_of_mem _ hu)) hxe' σ hcv'
    · trivial
  -- 13. mps/step-no
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih1 := (hprems _ List.mem_cons_self).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, NegCore] at ih1
    intro bs gs lps lxs eps exs hbs hok hps hxs hpe halg hnd hdisj hin hxe σ hcv
    simp only [toTList?, Option.map_eq_some_iff] at hps hxs
    obtain ⟨_, _, rfl⟩ := hps; obtain ⟨_, _, rfl⟩ := hxs
    cases hpe with | cons hp _ =>
    cases hxe with | cons hx _ =>
    cases hcv with | cons hcx _ =>
    simp only [List.map_cons, List.flatten_cons] at hnd hdisj
    rw [List.nodup_append] at hnd
    exact ih1 bs gs _ _ hbs hok hp (halg _ List.mem_cons_self) hnd.1
      (fun i hi => hdisj i (List.mem_append_left _ hi))
      (hin _ List.mem_cons_self) hx σ hcx
  -- 14. tr/nil
  · intro rrs _ _ _ _ _ hrs _ _ _ rr hrr
    cases rrs with
    | nil => cases hrr
    | cons _ _ => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
  -- 15. tr/short
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hpfx := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore] at hpfx ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hout; rw [hout] at ih2; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro rrs largs gs eargs m c hrs hall hargs heargs rr hrr k hk σ hcv
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons r0 rrs' =>
          simp only [List.map_cons, mkTList] at hrs
          have ha := (TCalcSpec.Term.app.inj hrs).2
          have hhd := (List.cons.inj ha).1
          have htl : hoSW τ 0 (.loc 2) = mkTList (rrs'.map RuleRecord.raw) :=
            (List.cons.inj (List.cons.inj ha).2).1
          rcases List.mem_cons.mp hrr with rfl | hrr'
          · rw [rr.rawEq] at hhd
            have hsp_eq := (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hhd).2).2).1
            have hps_eq : hoSW τ 0 (.loc 0) = mkTList rr.ps :=
              (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hsp_eq).2).2).1
            rcases hpfx rr.ps largs (hps_eq ▸ toTList?_mkTList rr.ps) hargs with ⟨_, hlt⟩ | ⟨_, _, hbad, _, _⟩
            · have hl1 := hcv.length_eq
              have hl2 := rr.psElab.length_eq
              have hl3 := heargs.length_eq
              rw [List.length_take] at hl1; omega
            · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
          · exact ih2 rrs' largs gs eargs m c htl
              (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) hargs heargs rr hrr' k hk σ hcv
    · trivial
  -- 16. tr/hit
  · trivial
  -- 17. tr/miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hpfx := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have imps := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have ih3 := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at hpfx imps ih3
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hout; rw [hout] at ih3; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih3
      intro rrs largs gs eargs m c hrs hall hargs heargs rr hrr k hk σ hcv
      cases rrs with
      | nil => exact absurd (TCalcSpec.Term.app.inj hrs).1 (by decide)
      | cons r0 rrs' =>
          simp only [List.map_cons, mkTList] at hrs
          have ha := (TCalcSpec.Term.app.inj hrs).2
          have hhd := (List.cons.inj ha).1
          have htl : hoSW τ 0 (.loc 4) = mkTList (rrs'.map RuleRecord.raw) :=
            (List.cons.inj (List.cons.inj ha).2).1
          rcases List.mem_cons.mp hrr with rfl | hrr'
          · rw [rr.rawEq] at hhd
            have hsp_eq := (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hhd).2).2).1
            have hps_eq : hoSW τ 0 (.loc 0) = mkTList rr.ps :=
              (List.cons.inj (List.cons.inj (TCalcSpec.Term.app.inj hsp_eq).2).2).1
            obtain ⟨hrr_mem, _, _⟩ := hall rr List.mem_cons_self
            rcases hpfx rr.ps largs (hps_eq ▸ toTList?_mkTList rr.ps) hargs with
              ⟨hbad, _⟩ | ⟨lpre, ltail, hok_eq, hplen, hlargs_eq⟩
            · exact absurd (TCalcSpec.Term.app.inj hbad).1 (by decide)
            · have hpre_eq : hoSW τ 0 (.loc 2) = mkTList lpre :=
                (List.cons.inj (TCalcSpec.Term.app.inj hok_eq).2).1
              have hkeq : k = lpre.length := by
                have := hcv.length_eq; rw [List.length_take] at this
                have := rr.psElab.length_eq; omega
              rw [hlargs_eq] at heargs
              obtain ⟨epre, etail, rfl, hpreEl, _⟩ := forall2_split_append heargs
              have htk_eq : (epre ++ etail).take k = epre := by
                rw [hkeq, hpreEl.length_eq]; exact List.take_left
              rw [htk_eq] at hcv
              have hnd : (rr.eps.map patternVars).flatten.Nodup := by
                have := horth.leftLinear rr.lfRule (List.mem_map.mpr ⟨rr, hrr_mem, rfl⟩)
                simpa [RuleRecord.lfRule, RuleRecord.lhsLF, patternVars_mkAppSpine, patternVars] using this
              have hin : ∀ ep ∈ rr.eps, InertAll env.toTheory ep := fun ep hep =>
                inertAll_of_orth_arg horth (List.mem_map.mpr ⟨rr, hrr_mem, rfl⟩) rfl hep
              exact imps [] gs rr.ps lpre rr.eps epre rfl (fun _ _ h => by cases h)
                (hps_eq ▸ toTList?_mkTList rr.ps) (hpre_eq ▸ toTList?_mkTList lpre)
                rr.psElab (algebraic_mkAppSpine_con_inv rr.isAlgebraic) hnd
                (fun _ _ _ _ _ => rfl) hin hpreEl σ hcv
          · exact ih3 rrs' largs gs eargs m c htl
              (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr')) hargs heargs rr hrr' k hk σ hcv
    · trivial

private theorem neg_part6a_wsp {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal) (hnu : env.allTransparentNoULam)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ dkRulesPart6a.drop 32)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ NegCore env j') Γ p) :
    NegCore env concl := by
  have hhead : env.toTheory.Headed := horth.leftAlgebraic.headed
  have hll : env.allLeftLinear := fun rr hrr =>
    decide_eq_true (horth.leftLinear rr.lfRule (List.mem_map.mpr ⟨rr, hrr, rfl⟩))
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6a, List.drop_succ_cons, List.drop_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [NegCore]
  -- 1. whnf/root
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at hsp iw
    intro gs et het
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp [] rfl
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 1) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 2) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    dsimp only [mkTAppSpine] at hteq; rw [hteq] at het
    obtain ⟨eh, eargs, heh, heargs, rfl⟩ := toLFTerm?_mkTAppSpine_iff.mp het
    exact iw gs lall eh eargs (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh) heargs
  -- 2. wsp/app
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsp := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at hsp iw
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨hh, lall, hspeq, _, hteq⟩ := hsp largs hargs
    have hsa := (TCalcSpec.Term.app.inj hspeq).2
    have hh' : hoSW τ 0 (.loc 3) = hh := (List.cons.inj hsa).1
    have ha' : hoSW τ 0 (.loc 4) = mkTList lall := (List.cons.inj (List.cons.inj hsa).2).1
    have hcomb : toLFTerm? 0 gs (mkTAppSpine hh lall) = some (mkAppSpine eh eargs) :=
      hteq ▸ toLFTerm?_mkTAppSpine_iff.mpr ⟨eh, eargs, heh, heargs, rfl⟩
    obtain ⟨eh', eall, heh', heall, heq⟩ := toLFTerm?_mkTAppSpine_iff.mp hcomb
    rw [heq]; exact iw gs lall eh' eall (ha' ▸ toTList?_mkTList lall) (hh' ▸ heh') heall
  -- 3. wsp/beta-l
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have iw := (hprems _ List.mem_cons_self).2; dsimp only [List.map, NegCore] at iw
    intro gs largs eh eargs hargs heh heargs
    simp only [toTList?, Option.map_eq_some_iff] at hargs
    obtain ⟨rest, hrest, rfl⟩ := hargs
    cases heargs with | cons hu hrestE =>
    have hnul := toLFTerm?_noULam heh
    obtain ⟨bb, eA, eb, hbeq, _, hb, rfl⟩ := (elab_of_toLFTerm? heh).inv_lam
    rw [hbeq] at hnul; simp only [noULam, Bool.and_eq_true] at hnul
    have hτb := hoSW_lam_eta_inv hbeq (fun args h => elab_ne_apply (h ▸ hb))
    rw [hoSW_beta1 hτb] at iw
    have hsub := toLFTerm?_subst0 (toLFTerm?_of_elab_noULam hb hnul.2) hu
    obtain ⟨eout, heout, hwo, hred, hss⟩ := iw gs rest _ _ hrest hsub hrestE
    refine ⟨eout, heout, hwo, .trans ?_ hred, hss⟩
    rw [mkAppSpine_cons]
    exact reduces_mkAppSpine (.single (Step.root (.beta eA eb _)))
      (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl⟩)
  -- 4. wsp/beta-u
  · intro _ _ _ _ _ heh _; simp [toLFTerm?] at heh
  -- 5. wsp/lam-v
  · intro _ _ eh _ hargs heh heargs; cases hargs; cases heargs
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_lam
    exact ⟨_, heh, trivial, .refl, stuck_of_lam hhead _ _⟩
  -- 6. wsp/ulam-v
  · intro _ _ _ _ _ heh _; simp [toLFTerm?] at heh
  -- 7. wsp/srt
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    rcases (elab_of_toLFTerm? heh).inv_srt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨_, toLFTerm?_mkTAppSpine_iff.mpr ⟨_, eargs, heh, heargs, rfl⟩,
        isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
          (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
        .refl, spineStuck_mkAppSpine_srt hhead _ eargs⟩
  -- 8. wsp/pi
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    obtain ⟨_, _, _, _, _, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_pi
    exact ⟨_, toLFTerm?_mkTAppSpine_iff.mpr ⟨_, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      .refl, spineStuck_mkAppSpine_pi hhead _ _ eargs⟩
  -- 9. wsp/fv
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    obtain ⟨i, rfl⟩ : ∃ i, eh = .var i := by
      have go : ∀ t, Elab 0 gs t eh → t = .app "fv" [hoSW τ 0 (.loc 0)] → ∃ i, eh = .var i := by
        intro t hel ht
        cases hel with
        | fv _ => exact ⟨_, rfl⟩
        | bvar _ => cases ht
        | _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
      exact go _ (elab_of_toLFTerm? heh) rfl
    exact ⟨_, toLFTerm?_mkTAppSpine_iff.mpr ⟨_, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      .refl, spineStuck_mkAppSpine_var hhead i eargs⟩
  -- 10. wsp/pvar
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have hrb := struct_sound hS hctx (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, StructCore] at hrb
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    obtain ⟨_, rfl⟩ := (elab_of_toLFTerm? heh).inv_pvar
    exact ⟨_, toLFTerm?_mkTAppSpine_iff.mpr ⟨_, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs,
      .refl, spineStuck_mkAppSpine_var hhead _ eargs⟩
  -- 11. wsp/plam
  · intro _ _ _ _ _ heh _; simp [toLFTerm?] at heh
  -- 12. wsp/delta
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have hsd := derivable_store_head hctx (by decide) (hprems _ List.mem_cons_self).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at hsd
    obtain ⟨sym, hsym, hceq', hdeq⟩ := hS.symDef_iff.mp hsd
    have iw := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map, NegCore] at iw
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
    have hca := (TCalcSpec.Term.app.inj hceq').2
    have hm : hoSW τ 0 (.loc 0) = sym.modTok := (List.cons.inj hca).1
    have hc : hoSW τ 0 (.loc 1) = sym.nameTok := (List.cons.inj (List.cons.inj hca).2).1
    cases hdr : sym.defRaw with
    | none => rw [hdr] at hdeq; exact absurd (TCalcSpec.Term.app.inj hdeq).1 (by decide)
    | some body =>
        rw [hdr] at hdeq
        have hbody : hoSW τ 0 (.loc 2) = body := (List.cons.inj (TCalcSpec.Term.app.inj hdeq).2).1
        have hdm := sym.defMatch; rw [hdr] at hdm
        cases hdl : sym.defLF with
        | none => rw [hdl] at hdm; exact hdm.elim
        | some bLF =>
            rw [hdl] at hdm
            have hblf := toLFTerm?_of_elab_noULam hdm.1 ((hnu.1 sym hsym).2 body hdr)
            have hbw : toLFTerm? 0 gs body = some bLF := by
              have hw := toLFTerm?_weaken_nil hblf gs
              rwa [lift_of_wellScoped hdm.2.2 (Nat.zero_le _)] at hw
            obtain ⟨eout, heout, hwo, hred, hss⟩ := iw gs largs bLF eargs hargs (hbody ▸ hbw) heargs
            have hlb : env.toTheory.body (encConst (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1))) = some bLF := by
              rw [hm, hc]; change lookupBody env.toSig sym.constName = some bLF
              rw [env.lookupBody_of_mem hsym, hdl]
            refine ⟨eout, heout, hwo, .trans ?_ hred, hss⟩
            exact reduces_mkAppSpine (.single (Step.root (.delta hlb)))
              (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => .refl⟩)
  -- 13. wsp/rw-nil
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have hsd := derivable_store_head hctx (by decide) (hprems _ List.mem_cons_self).1
    have hsr := derivable_store_head hctx (by decide) (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hrb := struct_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore] at hsd hsr hrb
    obtain ⟨sym1, hsym1, hc1, hd1⟩ := hS.symDef_iff.mp hsd
    obtain ⟨sym2, hsym2, hc2, hr2⟩ := hS.symRules_iff.mp hsr
    have ha1 := (TCalcSpec.Term.app.inj hc1).2
    have ha2 := (TCalcSpec.Term.app.inj hc2).2
    have hm1 : hoSW τ 0 (.loc 0) = sym1.modTok := (List.cons.inj ha1).1
    have hcn1 : hoSW τ 0 (.loc 1) = sym1.nameTok := (List.cons.inj (List.cons.inj ha1).2).1
    have heqS : sym2 = sym1 := env.sym_unique hsym2 hsym1
      ((List.cons.inj ha2).1.symm.trans hm1) ((List.cons.inj (List.cons.inj ha2).2).1.symm.trans hcn1)
    subst heqS
    have hdefNone : sym2.defRaw = none := by
      cases hdr : sym2.defRaw with
      | none => rfl
      | some _ => rw [hdr] at hd1; exact absurd (TCalcSpec.Term.app.inj hd1).1 (by decide)
    have hrulesNil : sym2.rules = [] := by
      cases hrl : sym2.rules with
      | nil => rfl
      | cons _ _ => rw [hrl] at hr2; exact absurd (TCalcSpec.Term.app.inj hr2).1 (by decide)
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
    refine ⟨_, toLFTerm?_mkTAppSpine_iff.mpr ⟨_, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl, ?_⟩
    rw [hm1, hcn1]
    exact spineStuck_con_of_rules_miss hsym2 hdefNone hhead (fun _ hr => by rw [hrulesNil] at hr; cases hr)
  -- 14. wsp/rw-hit
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsr := derivable_store_head hctx (by decide) (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hdtr := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
    have iw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, NegCore] at hsr hdtr iw
    obtain ⟨sym, hsym, hceq', hrs_eq⟩ := hS.symRules_iff.mp hsr
    have hca := (TCalcSpec.Term.app.inj hceq').2
    have hm : hoSW τ 0 (.loc 0) = sym.modTok := (List.cons.inj hca).1
    have hc : hoSW τ 0 (.loc 1) = sym.nameTok := (List.cons.inj (List.cons.inj hca).2).1
    have htr_red : WhnfRedCore env (.app "try-rules"
        [.app "cons" [hoSW τ 0 (.loc 2), hoSW τ 0 (.loc 3)], hoSW τ 0 (.loc 4),
         .app "rw-hit" [hoSW τ 0 (.loc 5), hoSW τ 0 (.loc 6)]]) := by
      refine dk_strong_ind (fun _ j => WhnfRedCore env j)
        (fun _ _ _ hc' hm' => by
          rcases hc' _ hm' with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
            exact whnfRedCore_of_non_whnf (by decide))
        (fun _ _ _ hsa => by
          obtain ⟨_, _, _, rfl, hmem⟩ := hS.only_tables hsa
          apply whnfRedCore_of_non_whnf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (fun Γ r inst hc' hr hi hpr => by
          cases inst with
          | mk prems concl =>
            by_cases hnw : ruleHasNonWhnfHead r = true
            · exact whnfRedCore_of_non_whnf_rule hnw hi
            · have hnwf : ruleHasNonWhnfHead r = false := by cases hb : ruleHasNonWhnfHead r <;> simp_all
              simp only [dkRules, List.mem_append] at hr
              rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
              · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h2]))).elim
              · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h3]))).elim
              · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h4]))).elim
              · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h5]))).elim
              · have hd15 := part6a_mem_drop15_whnf h6a hnwf
                rcases List.mem_append.mp ((List.take_append_drop 17 (dkRulesPart6a.drop 15)).symm ▸ hd15) with
                  hmp | hw
                · exact whnf_red_part6a_mp hS hll hnu hc' hmp hi hpr
                · rw [List.drop_drop] at hw; exact whnf_red_part6a_wsp hS hnu hc' hw hi hpr
              · exact (hnw (List.all_eq_true.mp parts23456b_non_whnf _ (by simp [h6b]))).elim)
        hctx hdtr
    dsimp only [WhnfRedCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at htr_red
    intro gs largs eh eargs hargs heh heargs
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
    obtain ⟨erhs2, ltail, etail, herhs2, htail_eq, hetail, hred1⟩ :=
      htr_red sym.rules largs gs eargs (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1)) hrs_eq
        (fun rr hrr => ⟨env.rulesSynced sym hsym rr hrr,
          (sym.rulesHead rr hrr).1.trans hm.symm, (sym.rulesHead rr hrr).2.trans hc.symm⟩)
        hargs heargs
    obtain ⟨eout, heout, hwo, hred2, hss⟩ :=
      iw gs ltail erhs2 etail (htail_eq ▸ toTList?_mkTList ltail) herhs2 hetail
    exact ⟨eout, heout, hwo, hred1.trans hred2, hss⟩
  -- 15. wsp/rw-miss
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi3
    have hsd := derivable_store_head hctx (by decide) (hprems _ List.mem_cons_self).1
    have hsr := derivable_store_head hctx (by decide) (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have itr := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    have hrb := struct_sound hS hctx
      (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).1
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
      StructCore, NegCore] at hsd hsr itr hrb
    obtain ⟨sym1, hsym1, hc1, hd1⟩ := hS.symDef_iff.mp hsd
    obtain ⟨sym2, hsym2, hc2, hrs_eq⟩ := hS.symRules_iff.mp hsr
    have ha1 := (TCalcSpec.Term.app.inj hc1).2
    have ha2 := (TCalcSpec.Term.app.inj hc2).2
    have hm : hoSW τ 0 (.loc 0) = sym1.modTok := (List.cons.inj ha1).1
    have hc : hoSW τ 0 (.loc 1) = sym1.nameTok := (List.cons.inj (List.cons.inj ha1).2).1
    have heqS : sym2 = sym1 := env.sym_unique hsym2 hsym1
      ((List.cons.inj ha2).1.symm.trans hm) ((List.cons.inj (List.cons.inj ha2).2).1.symm.trans hc)
    subst heqS
    have hdefNone : sym2.defRaw = none := by
      cases hdr : sym2.defRaw with
      | none => rfl
      | some _ => rw [hdr] at hd1; exact absurd (TCalcSpec.Term.app.inj hd1).1 (by decide)
    intro gs largs eh eargs hargs heh heargs; rw [hrb largs hargs]
    obtain ⟨_, _, rfl⟩ := (elab_of_toLFTerm? heh).inv_const
    have hmiss := itr sym2.rules largs gs eargs (hoSW τ 0 (.loc 0)) (hoSW τ 0 (.loc 1)) hrs_eq
      (fun rr hrr => ⟨env.rulesSynced sym2 hsym2 rr hrr,
        (sym2.rulesHead rr hrr).1.trans hm.symm, (sym2.rulesHead rr hrr).2.trans hc.symm⟩)
      hargs heargs
    refine ⟨_, toLFTerm?_mkTAppSpine_iff.mpr ⟨_, eargs, heh, heargs, rfl⟩,
      isWhnfTTerm_mkTAppSpine (by trivial) (fun _ _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide))
        (fun _ h => absurd (TCalcSpec.Term.app.inj h).1 (by decide)) largs, .refl, ?_⟩
    rw [hm, hc]
    exact spineStuck_con_of_rules_miss hsym2 hdefNone hhead hmiss

private theorem neg_part6b_top {env : DeduktiEnv} {store : TTerm → Prop}
    {Γ r prems concl}
    (hr : r ∈ dkRulesPart6b.take 14)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ NegCore env j') Γ p) :
    NegCore env concl := by
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [NegCore]
  -- 1. tcb/go
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map] at ih1 ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih2; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro gs eT1 eT2 et eu hT1 hT2 ht hu
      rcases ih2 with hff | htu
      · rw [hff] at ih1; exact Or.inl (ih1 gs eT1 eT2 hT1 hT2)
      · exact Or.inr (htu gs et eu ht hu)
    · trivial
  -- 2. tcba/ff
  · exact Or.inl trivial
  -- 3. tcba/tt
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    have ih := (hprems _ List.mem_cons_self).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih; exact Or.inr ih
    · trivial
  -- 4. cb/refl
  · trivial
  -- 5. cb/app
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, hpi3⟩ := inv_prem_atom hpi2
    obtain ⟨ps3, rfl, hpi4⟩ := inv_prem_atom hpi3
    obtain ⟨ps4, rfl, _⟩ := inv_prem_atom hpi4
    have ih := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih; exact ih
    · trivial
  -- 6. cbh/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih; exact ih
    · trivial
  -- 7. cbh/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, NegCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at icw; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb hcv
      obtain ⟨ew1, hew1, _, hr1, hs1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hr2, hs2⟩ := iw2 gs eb hb
      exact icw gs ew1 ew2 hew1 hew2 hs1 hs2
        (.trans _ _ _ (.symm _ _ (Reduces.conv hr1)) (.trans _ _ _ hcv (Reduces.conv hr2)))
    · trivial
  -- 8. cbl/tt
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi1
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih; exact ih
    · trivial
  -- 9. cbl/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, NegCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at icw; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb hcv
      obtain ⟨ew1, hew1, _, hr1, hs1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hr2, hs2⟩ := iw2 gs eb hb
      exact icw gs ew1 ew2 hew1 hew2 hs1 hs2
        (.trans _ _ _ (.symm _ _ (Reduces.conv hr1)) (.trans _ _ _ hcv (Reduces.conv hr2)))
    · trivial
  -- 10. cbc/tt
  · trivial
  -- 11. cbc/ff
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, NegCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at icw; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb hcv
      obtain ⟨ew1, hew1, _, hr1, hs1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hr2, hs2⟩ := iw2 gs eb hb
      exact icw gs ew1 ew2 hew1 hew2 hs1 hs2
        (.trans _ _ _ (.symm _ _ (Reduces.conv hr1)) (.trans _ _ _ hcv (Reduces.conv hr2)))
    · trivial
  -- 12. cb/non-app-l
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only [List.map] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih; exact ih
    · trivial
  -- 13. cb/non-app-r
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true] at ih
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih; exact ih
    · trivial
  -- 14. cbfn/go
  · obtain ⟨ps1, rfl, hpi1⟩ := inv_prem_atom hpi
    obtain ⟨ps2, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps3, rfl, _⟩ := inv_prem_atom hpi2
    have iw1 := (hprems _ List.mem_cons_self).2
    have iw2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have icw := (hprems _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
    dsimp only [List.map, NegCore] at iw1 iw2 icw
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at icw; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at icw
      intro gs ea eb ha hb hcv
      obtain ⟨ew1, hew1, _, hr1, hs1⟩ := iw1 gs ea ha
      obtain ⟨ew2, hew2, _, hr2, hs2⟩ := iw2 gs eb hb
      exact icw gs ew1 ew2 hew1 hew2 hs1 hs2
        (.trans _ _ _ (.symm _ _ (Reduces.conv hr1)) (.trans _ _ _ hcv (Reduces.conv hr2)))
    · trivial

private theorem neg_part6b_cw {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal)
    {Γ r prems concl} (hctx : CtxOnlyFamHeads Γ)
    (hr : r ∈ (dkRulesPart6b.drop 32).take 10)
    (hi : InferInst store dkFamHead r ⟨prems, concl⟩)
    (hprems : ∀ p ∈ prems,
      PremHoldsCtx (fun Γ' j' => SDerivable (DeduktiTheory store) Γ' j' ∧ NegCore env j') Γ p) :
    NegCore env concl := by
  have hcr : Confluent (Step env.toTheory) := confluent_of_orthogonal horth
  have hhead : env.toTheory.Headed := horth.leftAlgebraic.headed
  obtain ⟨c, τ, bound, _, hconcls, hsol, hpi, hceq⟩ := hi
  simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hconcls; dsimp only [List.length] at hsol hpi hceq; rw [hceq]
    simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
    simp only [NegCore]
  -- 1. cw/refl
  · trivial
  -- 2. cw/app-tt
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨ps2, rfl, _⟩ := inv_prem_atom hpi2
    have ih2 := (hprems _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    dsimp only [List.map] at ih2
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff; rw [hrff] at ih2; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at ih2
      intro gs ew1 ew2 h1 h2 hs1 hs2
      have hnu1 := toLFTerm?_noULam h1; simp only [noULam, Bool.and_eq_true] at hnu1
      have hnu2 := toLFTerm?_noULam h2; simp only [noULam, Bool.and_eq_true] at hnu2
      obtain ⟨_, _, _, hu1e, rfl⟩ := (elab_of_toLFTerm? h1).inv_app
      obtain ⟨_, _, _, hu2e, rfl⟩ := (elab_of_toLFTerm? h2).inv_app
      exact not_conv_of_stuck_app_right hcr hs1.1 hs2.1
        (ih2 gs _ _ (toLFTerm?_of_elab_noULam hu1e hnu1.2) (toLFTerm?_of_elab_noULam hu2e hnu2.2))
    · trivial
  -- 3. cw/app-ff
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, NegCore] at ih1
    intro gs ew1 ew2 h1 h2 hs1 hs2
    have hnu1 := toLFTerm?_noULam h1; simp only [noULam, Bool.and_eq_true] at hnu1
    have hnu2 := toLFTerm?_noULam h2; simp only [noULam, Bool.and_eq_true] at hnu2
    obtain ⟨_, _, hf1e, _, rfl⟩ := (elab_of_toLFTerm? h1).inv_app
    obtain ⟨_, _, hf2e, _, rfl⟩ := (elab_of_toLFTerm? h2).inv_app
    exact not_conv_of_stuck_app_left hcr hs1.1 hs2.1
      (ih1 gs _ _ (toLFTerm?_of_elab_noULam hf1e hnu1.1) (toLFTerm?_of_elab_noULam hf2e hnu2.1)
        hs1.2 hs2.2)
  -- 4. cw/pi-tt
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, hpi2⟩ := inv_prem_atom hpi1
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi2 (fun q hq => hprems q (List.mem_cons_of_mem _ hq))
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff
      intro gs ew1 ew2 h1 h2 _ _ hcv
      have hnu1 := toLFTerm?_noULam h1; have hnu2 := toLFTerm?_noULam h2
      obtain ⟨b1, _, eB1, hbe1, _, hB1e, rfl⟩ := (elab_of_toLFTerm? h1).inv_pi
      obtain ⟨b2, _, eB2, hbe2, _, hB2e, rfl⟩ := (elab_of_toLFTerm? h2).inv_pi
      rw [hbe1] at hnu1; rw [hbe2] at hnu2
      simp only [noULam, Bool.and_eq_true] at hnu1 hnu2
      have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hB1e))
      have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hB2e))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have ho1 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1 hbk)).mpr
        (toLFTerm?_of_elab_noULam hB1e hnu1.2)
      have ho2 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2 hbk)).mpr
        (toLFTerm?_of_elab_noULam hB2e hnu2.2)
      rw [← hoSW_beta1_updLoc (x := 4) ht1 (by decide)] at ho1
      rw [← hoSW_beta1_updLoc (x := 4) ht2 (by decide)] at ho2
      have hkb := (hL k hbk hkL).2; dsimp only [List.map] at hkb
      rw [hoSW_updLoc_ne (by decide), hrff] at hkb; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at hkb
      exact hkb (k :: gs) eB1 eB2 ho1 ho2 (Conv.pi_injective hcr hhead hcv).2
    · trivial
  -- 5. cw/pi-ff
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi1
    have ih1 := (hprems _ List.mem_cons_self).2
    simp only [List.map, hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, NegCore] at ih1
    intro gs ew1 ew2 h1 h2 _ _ hcv
    have hnu1 := toLFTerm?_noULam h1; have hnu2 := toLFTerm?_noULam h2
    obtain ⟨_, _, _, hbe1, hA1e, _, rfl⟩ := (elab_of_toLFTerm? h1).inv_pi
    obtain ⟨_, _, _, hbe2, hA2e, _, rfl⟩ := (elab_of_toLFTerm? h2).inv_pi
    rw [hbe1] at hnu1; rw [hbe2] at hnu2
    simp only [noULam, Bool.and_eq_true] at hnu1 hnu2
    exact ih1 gs _ _ (toLFTerm?_of_elab_noULam hA1e hnu1.1) (toLFTerm?_of_elab_noULam hA2e hnu2.1)
      (Conv.pi_injective hcr hhead hcv).1
  -- 6. cw/lam-ll
  · obtain ⟨_, hpi1⟩ := inv_prem_neq hpi
    obtain ⟨⟨L, hL⟩, _⟩ := inv_prem_fresh_atom hpi1 hprems
    dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · rename_i hrff
      intro gs ew1 ew2 h1 h2 _ _ hcv
      have hnu1 := toLFTerm?_noULam h1; have hnu2 := toLFTerm?_noULam h2
      obtain ⟨b1, _, eb1, hbe1, _, hb1e, rfl⟩ := (elab_of_toLFTerm? h1).inv_lam
      obtain ⟨b2, _, eb2, hbe2, _, hb2e, rfl⟩ := (elab_of_toLFTerm? h2).inv_lam
      rw [hbe1] at hnu1; rw [hbe2] at hnu2
      simp only [noULam, Bool.and_eq_true] at hnu1 hnu2
      have ht1 := hoSW_lam_eta_inv hbe1 (fun args h => elab_ne_apply (h ▸ hb1e))
      have ht2 := hoSW_lam_eta_inv hbe2 (fun args h => elab_ne_apply (h ▸ hb2e))
      let k := freshAbove bound (gs ++ L)
      have hbk : bound ≤ k := le_freshAbove _ _
      have hk : k ∉ gs ++ L := not_mem_freshAbove _ _
      have hkg : k ∉ gs := fun h => hk (List.mem_append_left _ h)
      have hkL : k ∉ L := fun h => hk (List.mem_append_right _ h)
      have ho1 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht1 hbk)).mpr
        (toLFTerm?_of_elab_noULam hb1e hnu1.2)
      have ho2 := (toLFTerm?_open_zero_iff hkg (solWf_namesOf_lam hsol (by decide) ht2 hbk)).mpr
        (toLFTerm?_of_elab_noULam hb2e hnu2.2)
      rw [← hoSW_beta1_updLoc (x := 4) ht1 (by decide)] at ho1
      rw [← hoSW_beta1_updLoc (x := 4) ht2 (by decide)] at ho2
      have hkb := (hL k hbk hkL).2; dsimp only [List.map] at hkb
      rw [hoSW_updLoc_ne (by decide), hrff] at hkb; dsimp only [NegCore, whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit] at hkb
      exact hkb (k :: gs) eb1 eb2 ho1 ho2 (Conv.lam_injective hcr hhead hcv).2
    · trivial
  -- 7..9. cw/lam-lu, cw/lam-ul, cw/lam-uu (unreachable)
  · dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · intro _ _ _ _ h2; simp [toLFTerm?] at h2
    · trivial
  · dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · intro _ _ _ h1; simp [toLFTerm?] at h1
    · trivial
  · dsimp only [whenTT, whenFF, whenMNo, whenRwMiss, whenMOk, whenRwHit]
    split
    · intro _ _ _ h1; simp [toLFTerm?] at h1
    · trivial
  -- 10. cw/clash
  · obtain ⟨ps1, rfl, _⟩ := inv_prem_atom hpi
    intro gs ew1 ew2 h1 h2 hs1 hs2
    have hcl : ∀ {gs' ea eb}, Elab 0 gs' (hoSW τ 0 (.loc 0)) ea → Elab 0 gs' (hoSW τ 0 (.loc 1)) eb →
        (lfTag ea ≠ lfTag eb) ∨
        (∃ s₁ s₂, ea = .srt s₁ ∧ eb = .srt s₂ ∧ s₁ ≠ s₂) ∨
        (∃ c₁ c₂, ea = .con c₁ ∧ eb = .con c₂ ∧ c₁ ≠ c₂) ∨
        (∃ i j, ea = .var i ∧ eb = .var j ∧ i ≠ j) :=
      struct_sound hS hctx (hprems _ List.mem_cons_self).1
    rcases hcl (elab_of_toLFTerm? h1) (elab_of_toLFTerm? h2) with
      htag | ⟨s1, s2, rfl, rfl, hne⟩ | ⟨c1, c2, rfl, rfl, hne⟩ | ⟨i, j, rfl, rfl, hne⟩
    · exact not_conv_of_stuck_tag hcr hhead hs1.stuck hs2.stuck htag
    · exact fun hcv => hne (Conv.srt_injective hcr hhead hcv)
    · exact not_conv_of_stuck_con_ne hcr hs1.stuck hs2.stuck hne
    · exact not_conv_of_stuck_var_ne hcr hhead hne

private theorem neg_core_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal) (hnu : env.allTransparentNoULam)
    {Γ : List (String × TTerm)} (hΓ : CtxOnlyFamHeads Γ) {j : TTerm}
    (hd : SDerivable (DeduktiTheory store) Γ j) : NegCore env j := by
  refine dk_strong_ind (fun _ j => NegCore env j)
    (fun _ _ _ hc hm => by
      rcases hc _ hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        exact negCore_of_non_conv (by decide))
    (fun _ _ _ hsa => by
      obtain ⟨_, _, _, rfl, hmem⟩ := hS.only_tables hsa
      apply negCore_of_non_conv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun Γ r inst hc hr hi hprems => ?_) hΓ hd
  cases inst with
  | mk prems concl =>
    by_cases hnc : ruleHasNonConvHead r = true
    · exact negCore_of_non_conv_rule hnc hi
    · have hncf : ruleHasNonConvHead r = false := by cases hb : ruleHasNonConvHead r <;> simp_all
      simp only [dkRules, List.mem_append] at hr
      rcases hr with ((((h2 | h3) | h4) | h5) | h6a) | h6b
      · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h2]))).elim
      · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h3]))).elim
      · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h4]))).elim
      · exact (hnc (List.all_eq_true.mp parts2345_non_conv _ (by simp [h5]))).elim
      · have hd15 := part6a_mem_drop15 h6a hncf
        rcases List.mem_append.mp ((List.take_append_drop 17 (dkRulesPart6a.drop 15)).symm ▸ hd15) with
          hmp | hw
        · exact neg_part6a_mp hS horth hnu hc hmp hi hprems
        · rw [List.drop_drop] at hw; exact neg_part6a_wsp hS horth hnu hc hw hi hprems
      · rcases part6b_mem_conv h6b hncf with htop | hcw | hec
        · exact neg_part6b_top htop hi hprems
        · exact neg_part6b_cw hS horth hc hcw hi hprems
        · -- `cl/*` and `ec/*` are `True` under `NegCore`
          obtain ⟨c, τ, _, _, hconcls, _, _, hceq⟩ := hi
          simp only [dkRulesPart6b, List.drop_succ_cons, List.drop_zero, List.mem_cons,
            List.not_mem_nil, or_false] at hec
          rcases hec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (cases hconcls; dsimp only at hceq; rw [hceq]
             simp only [hoSW_app_of_ne, ne_eq, String.reduceEq, not_false_eq_true, List.map]
             trivial)

/-- Weak-head stuckness soundness of `whnf` for every orthogonal (including rule-free) document. -/
theorem whnf_stuck_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal) (hnu : env.allTransparentNoULam)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {t out gs et}
    (hd : SDerivable (DeduktiTheory store) Γ (.app "whnf" [t, out]))
    (het : toLFTerm? 0 gs t = some et) :
    ∃ eout, toLFTerm? 0 gs out = some eout ∧ isWhnfTTerm out ∧
      Reduces env.toTheory et eout ∧ SpineStuck env.toTheory eout :=
  neg_core_sound hS horth hnu hΓ hd gs et het

/-- Soundness of negative convertibility (`conv-b a b ff`) for every orthogonal (incl. rule-free)
    document (refutes `Conv env.toTheory ea eb`!). -/
theorem conv_b_ff_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal) (hnu : env.allTransparentNoULam)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {a b gs ea eb}
    (hd : SDerivable (DeduktiTheory store) Γ (.app "conv-b" [a, b, .app "ff" []]))
    (ha : toLFTerm? 0 gs a = some ea) (hb : toLFTerm? 0 gs b = some eb) :
    ¬ Conv env.toTheory ea eb :=
  neg_core_sound hS horth hnu hΓ hd gs ea eb ha hb

/-- Soundness of negative typed convertibility (`typed-conv-b T1 T2 t u ff`) for every orthogonal
    (incl. rule-free) document (used by `dk/assert-neq`!). -/
theorem typed_conv_b_ff_sound {env : DeduktiEnv} {store : TTerm → Prop}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal) (hnu : env.allTransparentNoULam)
    {Γ} (hΓ : CtxOnlyFamHeads Γ) {T1 T2 t u gs eT1 eT2 et eu}
    (hd : SDerivable (DeduktiTheory store) Γ (.app "typed-conv-b" [T1, T2, t, u, .app "ff" []]))
    (hT1 : toLFTerm? 0 gs T1 = some eT1) (hT2 : toLFTerm? 0 gs T2 = some eT2)
    (ht : toLFTerm? 0 gs t = some et) (hu : toLFTerm? 0 gs u = some eu) :
    ¬ Conv env.toTheory eT1 eT2 ∨ ¬ Conv env.toTheory et eu :=
  neg_core_sound hS horth hnu hΓ hd gs eT1 eT2 et eu hT1 hT2 ht hu

/-- Under `SubjectReduction`, `typed-conv-b T1 T2 t u ff` on well-typed `t : T1, u : T2`
    directly implies `¬ Conv env.toTheory et eu` (even when `T1` and `T2` are the ones that clash!). -/
theorem typed_conv_b_ff_not_conv {env : DeduktiEnv} {store : TTerm → Prop} {p : Profile}
    (hS : StoreOk env store) (horth : env.toTheory.Orthogonal) (hnu : env.allTransparentNoULam)
    (hfun : Functional p)
    (hsr : SubjectReductionSub p env.toTheory (fun _ => True))
    {Γctx} (hΓ : CtxOnlyFamHeads Γctx) {T1 T2 t u gs Γ eT1 eT2 et eu}
    (hwf : WellFormedCtx p env.toTheory Γ)
    (hd : SDerivable (DeduktiTheory store) Γctx (.app "typed-conv-b" [T1, T2, t, u, .app "ff" []]))
    (hT1 : toLFTerm? 0 gs T1 = some eT1) (hT2 : toLFTerm? 0 gs T2 = some eT2)
    (ht : toLFTerm? 0 gs t = some et) (hu : toLFTerm? 0 gs u = some eu)
    (htt : HasType p env.toTheory Γ et eT1) (htu : HasType p env.toTheory Γ eu eT2) :
    ¬ Conv env.toTheory et eu := by
  have hcr := confluent_of_orthogonal horth
  have hhead := horth.leftAlgebraic.headed
  rcases typed_conv_b_ff_sound hS horth hnu hΓ hd hT1 hT2 ht hu with hnt | hne
  · intro hcv
    obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcv
    have toSub : ∀ {x y}, Reduces env.toTheory x y → ReducesSub env.toTheory (fun _ => True) x y := by
      intro x y hr; induction hr with
      | refl => exact .refl
      | tail _ st ih => exact ih.tail (StepSub.of_step st)
    have hw1 := hsr.reduces hwf htt (toSub h1)
    have hw2 := hsr.reduces hwf htu (toSub h2)
    exact hnt (HasType.unique hfun hcr hhead horth.closedBodies _ hw1 hw2)
  · exact hne

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelConversion
