module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPure

/-!
# Lean 4 Kernel — Grounded 12-`admit` Transaction & Policy-Sealing State Machine

Specification-independent operational semantics and full inductive invariant proofs
for all `12` `admit` rules directly inside the parsed rule list `lpRules`
(`lpRulesPart5[61..67]` and `lpRulesPart6[169..173]`, zero transcription gap):

1. **Direct rule execution (`LeanAdmitStep`):** executes any `r ∈ lpRules` with
   `r.kind = .admit` under a well-formed solution `solWf r.nlocals bound τ`, checking
   `read cmd`, linear `take fact`, Law 6 `hoDiffers` `.neq`/`.absent`, plain `SDerivable`
   `.atom` premises, and scoped `.withAssump` premises, then updating the store by removing
   taken facts and inserting `r.concls.map (hoSW τ 0)`.
2. **Exact rule enumeration (`admit_rules_exact`):** kernel-checked proof that `lpRules`
   contains **no** `admit` rules outside the `12` canonical commands:
   `lp/init-policy`, `lp/allow-axiom`, `lp/axiom`, `lp/def`, `lp/thm`, `lp/opaque`,
   `lp/quot`, `lp/begin-ind`, `lp/step-ind-type`, `lp/step-ind-ctor`, `lp/step-ind-rec`,
   `lp/end-ind`.
3. **Whole-store inductive invariant (`StoreTxInv`) preserved across `LeanReachable`:**
   - `StoreHeadsOnly` (`lpStoreHeads`) and `StoreGroundNormal` (every stored fact is
     ground, normal, and text-free, discharging Law 6 `absent` universally without extra
     hypotheses).
   - **Init-first:** no fact exists before `lp/init-policy` installs `cfg-policy`.
   - **Policy immutability:** `cfg-policy` has key `pol-key`, is unique, and never changes
     after initialization (`leanReachable_policy_immutable`).
   - **Axiom whitelist sealing:** every declaration command emits `cfg-policy-sealed`;
     once sealed, `lp/allow-axiom` can never fire again and `cfg-allowed-axiom` is
     permanently frozen (`leanReachable_whitelist_frozen`).
   - **Atomic mutual-inductive transaction lock:** at most one `pending-ind` package can
     ever exist; any `pending-ind` requires `ind-lock`; while `ind-lock` is held, no
     top-level declaration/config command can fire; outside `ind-lock`, no
     `step-ind-{type,ctor,rec}` or `end-ind` can fire; `lp/end-ind` unlocks only when all
     inductive types, constructors, and recursors have been drained in order
     `ind → ctor → rec`.
   - **Write-once namespace discipline & permanent monotonicity:** all `11` persistent
     store maps (`cfg-policy`, `cfg-policy-sealed`, `cfg-allowed-axiom`, `env-tag`,
     `env-sig`, `env-def`, `env-quot`, `env-ind`, `env-ctor`, `env-rec`, `ind-committed`)
     are never removed by any `take`; every `env-tag` and `env-sig` key is unique; every
     `env-*` payload has a witnessing `env-tag`.
4. **Per-command obligation extraction** (`admit_thm_obligations`,
   `admit_quot_obligations`, `admit_axiom_obligations`) connecting `LeanAdmitStep`
   straight to the sealed Part 3/4/5/9 theorems (including `Level.SemEq ku .zero` = `Prop`
   under `s-safe` for `lp/thm`, canonical `Eq` + `Quot` schema for `lp/quot`, and
   whitelist / `std-ax-schema-ok` + safety gate for `lp/axiom`).
5. **Positive and negative controls** covering initial `lp/init-policy`, pre-init and
   post-seal `lp/allow-axiom` refusal, policy re-init refusal, declaration during
   `ind-lock` refusal, duplicate `env-tag` refusal, and unlocked `lp/end-ind` refusal.

All proofs are sorry-free and use only standard Lean axioms.
-/


@[expose] public section

set_option maxRecDepth 4096

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTx

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory TCalcSpec.Naturals
open TCalcSpec.LeanKernel
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelRules
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelHelpers
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelStruct
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLevels
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelLists
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelFold
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelExpr
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelNested
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelPure

/-! ## 1. First-Order Pattern `GroundNormal` Preservation -/

mutual
/-- Decidable check that a conclusion pattern uses only `.loc i` (`i < n`), literals,
    and ordinary constructor applications (no `@apply`, `@text`, `.lam`, `.bvar`, `.var`, `.fresh`). -/
def isFoPat (n : Nat) : TTerm → Bool
  | .loc i => decide (i < n)
  | .str _ => true
  | .code _ => true
  | .app h args => h != "@apply" && h != "@text" && isFoPatList n args
  | _ => false

def isFoPatList (n : Nat) : List TTerm → Bool
  | [] => true
  | t :: ts => isFoPat n t && isFoPatList n ts
end

mutual
theorem groundNormal_hoSW_of_isFoPat {n bound : Nat} {τ : HOSolution}
    (hwf : solWf n bound τ) :
    ∀ t : TTerm, isFoPat n t = true → GroundNormal (hoSW τ 0 t)
  | .loc i, h => by
      simp only [isFoPat, decide_eq_true_eq] at h
      exact solWf_hoSW_loc_groundNormal hwf h
  | .str s, _ => ⟨rfl, rfl, rfl⟩
  | .code z, _ => ⟨rfl, rfl, rfl⟩
  | .app h args, hp => by
      simp only [isFoPat, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
      rcases hp with ⟨⟨hApp, hTxt⟩, hArgs⟩
      have h1 : (h == "@apply") = false := by
        cases hc : (h == "@apply")
        · rfl
        · exact (hApp (beq_iff_eq.mp hc)).elim
      have h2 : (h == "@text") = false := by
        cases hc : (h == "@text")
        · rfl
        · exact (hTxt (beq_iff_eq.mp hc)).elim
      have hl := groundNormalList_hoSW_of_isFoPatList hwf args hArgs
      simp only [GroundNormal, hoSW, hoSWAppFrom, hApp, ↓reduceIte,
        noMeta, hoIsNormal, hoHasText, h1, h2, Bool.false_eq_true, Bool.and_true, Bool.false_or]
      exact hl
  | .bvar _, h | .var _, h | .fresh _, h | .name _, h | .lam _, h => by simp [isFoPat] at h

theorem groundNormalList_hoSW_of_isFoPatList {n bound : Nat} {τ : HOSolution}
    (hwf : solWf n bound τ) :
    ∀ ts : List TTerm, isFoPatList n ts = true →
      noMetaList (hoSWList τ 0 ts) = true ∧
      hoIsNormalList (hoSWList τ 0 ts) = true ∧
      hoHasTextList (hoSWList τ 0 ts) = false
  | [], _ => ⟨rfl, rfl, rfl⟩
  | t :: ts, h => by
      simp only [isFoPatList, Bool.and_eq_true] at h
      have ht := groundNormal_hoSW_of_isFoPat hwf t h.1
      have hts := groundNormalList_hoSW_of_isFoPatList hwf ts h.2
      simp [hoSWList, noMetaList, hoIsNormalList, hoHasTextList,
        ht.1, ht.2.1, ht.2.2, hts.1, hts.2.1, hts.2.2]
end

theorem groundNormal_bin_snd {h : String} {a b : TTerm}
    (hg : GroundNormal (.app h [a, b])) : GroundNormal b := by
  rcases hg with ⟨hm, hn, ht⟩
  simp only [noMeta, noMetaList, Bool.and_eq_true] at hm
  simp only [hoIsNormal, hoIsNormalList, Bool.and_eq_true] at hn
  simp only [hoHasText, hoHasTextList, Bool.or_eq_false_iff] at ht
  exact ⟨hm.2.1, hn.1.2.1, ht.2.2.1⟩

/-! ## 2. Exact Kernel-Checked Enumeration of All `12` `admit` Rules -/

def noAdmitIn (rs : List PaperRule) : Bool :=
  rs.all fun r => decide (r.kind ≠ .admit)

theorem not_admit_of_noAdmitIn {rs : List PaperRule} (h : noAdmitIn rs = true)
    {r : PaperRule} (hm : r ∈ rs) (hk : r.kind = .admit) : False := by
  have := (List.all_eq_true.mp h) r hm
  simp [hk] at this

def checkAdmitIdxsGo (idx : Nat) : List PaperRule → List Nat → Bool
  | [], ks => ks.isEmpty
  | r :: rs, ks =>
      if r.kind == .admit then
        match ks with
        | k :: ks' => idx == k && checkAdmitIdxsGo (idx + 1) rs ks'
        | [] => false
      else checkAdmitIdxsGo (idx + 1) rs ks

private theorem ruleAt_of_getElem? : ∀ (rs : List PaperRule) (k : Nat) {r : PaperRule},
    rs[k]? = some r → r = ruleAt rs k
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; exact h.symm
  | _ :: xs, n + 1, _, h => by simp at h; exact ruleAt_of_getElem? xs n h

private theorem mem_of_checkAdmitIdxsGo :
    ∀ (base : List PaperRule) (idx : Nat) (rs : List PaperRule) (ks : List Nat),
      (∀ j, (hb : j < rs.length) → base[idx + j]? = some rs[j]) →
      checkAdmitIdxsGo idx rs ks = true →
      ∀ r ∈ rs, r.kind = .admit → r ∈ ks.map (ruleAt base)
  | _, _, [], _, _, _, _, hm, _ => nomatch hm
  | base, idx, r0 :: rs, ks, halign, hchk, r, hm, hk => by
      simp only [checkAdmitIdxsGo] at hchk
      have halign' : ∀ j, (hb : j < rs.length) → base[(idx + 1) + j]? = some rs[j] := by
        intro j hb
        have := halign (j + 1) (Nat.succ_lt_succ hb)
        rw [show idx + (j + 1) = (idx + 1) + j by omega] at this
        exact this
      rcases List.mem_cons.mp hm with rfl | ht
      · have hb : (r.kind == .admit) = true := by rw [hk]; rfl
        rw [hb] at hchk; simp only [↓reduceIte] at hchk
        cases ks with
        | nil => cases hchk
        | cons k ks' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hchk
            rcases hchk with ⟨rfl, _⟩
            have h0 := halign 0 (Nat.zero_lt_succ _)
            simp only [Nat.add_zero, List.getElem_cons_zero] at h0
            refine List.mem_cons.mpr (.inl ?_)
            exact ruleAt_of_getElem? base idx h0
      · cases hb : (r0.kind == .admit) with
        | false =>
            rw [hb] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
            exact mem_of_checkAdmitIdxsGo base (idx + 1) rs ks halign' hchk r ht hk
        | true =>
            rw [hb] at hchk; simp only [↓reduceIte] at hchk
            cases ks with
            | nil => cases hchk
            | cons k ks' =>
                simp only [Bool.and_eq_true] at hchk
                exact List.mem_cons.mpr (.inr
                  (mem_of_checkAdmitIdxsGo base (idx + 1) rs ks' halign' hchk.2 r ht hk))

private theorem admit_mem_map_ruleAt {rs : List PaperRule} {ks : List Nat}
    (hchk : checkAdmitIdxsGo 0 rs ks = true) {r : PaperRule} (hm : r ∈ rs) (hk : r.kind = .admit) :
    r ∈ ks.map (ruleAt rs) :=
  mem_of_checkAdmitIdxsGo rs 0 rs ks
    (fun j hb => by simp [List.getElem?_eq_getElem hb]) hchk r hm hk

/-- **Exact 12-`admit` enumeration:** every `r ∈ lpRules` with `r.kind = .admit` is one of
    `lpRulesPart5[61..67]` or `lpRulesPart6[169..173]`. -/
theorem admit_rules_exact {r : PaperRule} (hr : r ∈ lpRules) (hk : r.kind = .admit) :
    r = ruleAt lpRulesPart5 61 ∨ r = ruleAt lpRulesPart5 62 ∨
    r = ruleAt lpRulesPart5 63 ∨ r = ruleAt lpRulesPart5 64 ∨
    r = ruleAt lpRulesPart5 65 ∨ r = ruleAt lpRulesPart5 66 ∨
    r = ruleAt lpRulesPart5 67 ∨
    r = ruleAt lpRulesPart6 169 ∨ r = ruleAt lpRulesPart6 170 ∨
    r = ruleAt lpRulesPart6 171 ∨ r = ruleAt lpRulesPart6 172 ∨
    r = ruleAt lpRulesPart6 173 := by
  have h2 : noAdmitIn lpRulesPart2 = true := by decide
  have h3 : noAdmitIn lpRulesPart3 = true := by decide
  have h4 : noAdmitIn lpRulesPart4 = true := by decide
  have h7 : noAdmitIn lpRulesPart7 = true := by decide
  have h8a : noAdmitIn lpRulesPart8a = true := by decide
  have h8c : noAdmitIn lpRulesPart8c = true := by decide
  have h9 : noAdmitIn lpRulesPart9 = true := by decide
  have h5 : checkAdmitIdxsGo 0 lpRulesPart5 [61, 62, 63, 64, 65, 66, 67] = true := by decide
  have h6 : checkAdmitIdxsGo 0 lpRulesPart6 [169, 170, 171, 172, 173] = true := by decide
  rcases mem_lpRules_elim hr with hm | hm | hm | hm | hm | hm | hm | hm | hm
  · exact (not_admit_of_noAdmitIn h2 hm hk).elim
  · exact (not_admit_of_noAdmitIn h3 hm hk).elim
  · exact (not_admit_of_noAdmitIn h4 hm hk).elim
  · have := admit_mem_map_ruleAt h5 hm hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · have := admit_mem_map_ruleAt h6 hm hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
  · exact (not_admit_of_noAdmitIn h7 hm hk).elim
  · exact (not_admit_of_noAdmitIn h8a hm hk).elim
  · exact (not_admit_of_noAdmitIn h8c hm hk).elim
  · exact (not_admit_of_noAdmitIn h9 hm hk).elim

/-! ## 3. Direct `PaperRule`-Grounded `LeanAdmitStep` Semantics -/

/-- Exact evaluation of a single premise inside an `admit` rule, directly grounded in
    `PaperPrem`, `SDerivable (LeanTheory maxNat store)`, linear `take`, and Law 6 `hoDiffers`. -/
inductive LeanAdmitPrem (maxNat : Nat) (store : TTerm → Prop)
    (wild : Nat → Bool) (bound : Nat) (τ : HOSolution) :
    PaperPrem → Option TTerm → Option TTerm → Prop where
  | read {cmdPat : TTerm} :
      LeanAdmitPrem maxNat store wild bound τ
        (.atom "read" [cmdPat]) (some (hoSW τ 0 cmdPat)) none
  | take {factPat : TTerm} (hin : store (hoSW τ 0 factPat)) :
      LeanAdmitPrem maxNat store wild bound τ
        (.atom "take" [factPat]) none (some (hoSW τ 0 factPat))
  | atom {h : String} {args : List TTerm} (hnotR : h ≠ "read") (hnotT : h ≠ "take")
      (hder : SDerivable (LeanTheory maxNat store) [] (.app h (args.map (hoSW τ 0)))) :
      LeanAdmitPrem maxNat store wild bound τ (.atom h args) none none
  | neq {a b : TTerm}
      (hne : hoDiffers 0 plainHOState []
        (hoSW (hoMaskWilds wild τ) 0 a) (hoSW (hoMaskWilds wild τ) 0 b) = true) :
      LeanAdmitPrem maxNat store wild bound τ (.neq a b) none none
  | absent {g : TTerm}
      (habs : ∀ a, withNatHostRels maxNat store a →
        hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 g) a = true) :
      LeanAdmitPrem maxNat store wild bound τ (.absent g) none none
  | withAssump {fam : String} {args : List TTerm} {body : List PaperPrem}
      {ib : List (ScopedPrem String TTerm)}
      (hb : PremListInst (withNatHostRels maxNat store) lpFamHead wild bound τ body ib)
      (hder : ∀ p ∈ ib, SPremDerivable (LeanTheory maxNat store)
        [(fam, .app (lpFamHead fam) (args.map (hoSW τ 0)))] p) :
      LeanAdmitPrem maxNat store wild bound τ (.withAssump fam args body) none none

/-- Sequential evaluation of an `admit` rule's premise list, collecting read commands and
    linearly consumed (`take`) store facts. -/
inductive LeanAdmitPremList (maxNat : Nat) (store : TTerm → Prop)
    (wild : Nat → Bool) (bound : Nat) (τ : HOSolution) :
    List PaperPrem → List TTerm → List TTerm → Prop where
  | nil : LeanAdmitPremList maxNat store wild bound τ [] [] []
  | cons {p ps rc tk rcs tks}
      (hp : LeanAdmitPrem maxNat store wild bound τ p rc tk)
      (hps : LeanAdmitPremList maxNat store wild bound τ ps rcs tks) :
      LeanAdmitPremList maxNat store wild bound τ (p :: ps)
        (match rc with | some c => c :: rcs | none => rcs)
        (match tk with | some f => f :: tks | none => tks)

/-- Exact store update: remove linearly consumed `taken` facts, then insert emitted `added` facts. -/
def updateStore (store : TTerm → Prop) (taken added : List TTerm) : TTerm → Prop :=
  fun a => a ∈ added ∨ (store a ∧ a ∉ taken)

/-- The empty initial store. -/
def emptyStore : TTerm → Prop := fun _ => False

/-- One exact `admit`-rule transition directly executing a parsed `r ∈ lpRules`
    with `r.kind = .admit` on command `cmd`. -/
inductive LeanAdmitStep (maxNat : Nat) (store : TTerm → Prop) (cmd : TTerm)
    (store' : TTerm → Prop) : Prop where
  | mk (rule : PaperRule) (mem : rule ∈ lpRules) (isAdmit : rule.kind = .admit)
      (bound : Nat) (τ : HOSolution) (wf : solWf rule.nlocals bound τ)
      (taken : List TTerm)
      (prems : LeanAdmitPremList maxNat store rule.isWild bound τ rule.prems [cmd] taken)
      (storeEq : ∀ a, store' a ↔ updateStore store taken (rule.concls.map (hoSW τ 0)) a) :
      LeanAdmitStep maxNat store cmd store'

/-- Multi-step reflexive-transitive reachability under `LeanAdmitStep`. -/
inductive LeanReachable (maxNat : Nat) : (TTerm → Prop) → (TTerm → Prop) → Prop where
  | refl (store : TTerm → Prop) : LeanReachable maxNat store store
  | step {s₁ s₂ s₃ : TTerm → Prop} {cmd : TTerm} :
      LeanAdmitStep maxNat s₁ cmd s₂ →
      LeanReachable maxNat s₂ s₃ →
      LeanReachable maxNat s₁ s₃

theorem LeanReachable.trans {maxNat s₁ s₂ s₃}
    (h1 : LeanReachable maxNat s₁ s₂) (h2 : LeanReachable maxNat s₂ s₃) :
    LeanReachable maxNat s₁ s₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-! ### Premise-list inversion helpers for `LeanAdmitPremList` -/

private theorem inv_ap_nil {m st w b τ rcs tks}
    (h : LeanAdmitPremList m st w b τ [] rcs tks) : rcs = [] ∧ tks = [] := by
  cases h; exact ⟨rfl, rfl⟩

private theorem inv_ap_read {m st w b τ pat rest rcs tks}
    (h : LeanAdmitPremList m st w b τ (.atom "read" [pat] :: rest) rcs tks) :
    ∃ rcs', rcs = hoSW τ 0 pat :: rcs' ∧ LeanAdmitPremList m st w b τ rest rcs' tks := by
  generalize hp0 : PaperPrem.atom "read" [pat] = p0 at h
  cases h with
  | cons hp hps =>
      cases hp with
      | read =>
          have he := (List.cons.inj (PaperPrem.atom.inj hp0).2).1
          exact ⟨_, by rw [he], hps⟩
      | take _ => exact absurd (PaperPrem.atom.inj hp0).1 (by decide)
      | atom hnr _ _ => exact (hnr (PaperPrem.atom.inj hp0).1.symm).elim
      | neq _ | absent _ | withAssump _ _ => cases hp0

private theorem inv_ap_take {m st w b τ pat rest rcs tks}
    (h : LeanAdmitPremList m st w b τ (.atom "take" [pat] :: rest) rcs tks) :
    ∃ tks', tks = hoSW τ 0 pat :: tks' ∧ st (hoSW τ 0 pat) ∧
      LeanAdmitPremList m st w b τ rest rcs tks' := by
  generalize hp0 : PaperPrem.atom "take" [pat] = p0 at h
  cases h with
  | cons hp hps =>
      cases hp with
      | read => exact absurd (PaperPrem.atom.inj hp0).1 (by decide)
      | take hin =>
          have he := (List.cons.inj (PaperPrem.atom.inj hp0).2).1
          exact ⟨_, by rw [he], he ▸ hin, hps⟩
      | atom _ hnt _ => exact (hnt (PaperPrem.atom.inj hp0).1.symm).elim
      | neq _ | absent _ | withAssump _ _ => cases hp0

private theorem inv_ap_atom {m st w b τ hd args rest rcs tks}
    (hnr : hd ≠ "read") (hnt : hd ≠ "take")
    (h : LeanAdmitPremList m st w b τ (.atom hd args :: rest) rcs tks) :
    SDerivable (LeanTheory m st) [] (.app hd (args.map (hoSW τ 0))) ∧
      LeanAdmitPremList m st w b τ rest rcs tks := by
  cases h with
  | cons hp hps =>
      cases hp with
      | read => exact (hnr rfl).elim
      | take _ => exact (hnt rfl).elim
      | atom _ _ hder => exact ⟨hder, hps⟩

private theorem inv_ap_neq {m st w b τ x y rest rcs tks}
    (h : LeanAdmitPremList m st w b τ (.neq x y :: rest) rcs tks) :
    hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds w τ) 0 x) (hoSW (hoMaskWilds w τ) 0 y) = true ∧
      LeanAdmitPremList m st w b τ rest rcs tks := by
  cases h with
  | cons hp hps =>
      cases hp with
      | neq hne => exact ⟨hne, hps⟩

private theorem inv_ap_absent {m st w b τ g rest rcs tks}
    (h : LeanAdmitPremList m st w b τ (.absent g :: rest) rcs tks) :
    (∀ a, withNatHostRels m st a → hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds w τ) 0 g) a = true) ∧
      LeanAdmitPremList m st w b τ rest rcs tks := by
  cases h with
  | cons hp hps =>
      cases hp with
      | absent habs => exact ⟨habs, hps⟩

private theorem inv_ap_with {m st w b τ fam args body rest rcs tks}
    (h : LeanAdmitPremList m st w b τ (.withAssump fam args body :: rest) rcs tks) :
    ∃ ib, PremListInst (withNatHostRels m st) lpFamHead w b τ body ib ∧
      (∀ p ∈ ib, SPremDerivable (LeanTheory m st)
        [(fam, .app (lpFamHead fam) (args.map (hoSW τ 0)))] p) ∧
      LeanAdmitPremList m st w b τ rest rcs tks := by
  cases h with
  | cons hp hps =>
      cases hp with
      | withAssump hb hder => exact ⟨_, hb, hder, hps⟩

private theorem sprem_req {R : ScopedInst String TTerm → Prop} {Γ : TCtx} {j : TTerm}
    (h : SPremDerivable R Γ (.req j)) : SDerivable R Γ j := by
  cases h with | req hj => exact hj

private theorem ctx_empty_ok : CtxOnlyFamHeads [] := fun _ hm => nomatch hm

private theorem absent_const_wild {maxNat store wild τ head kName i}
    (hApp : head ≠ "@apply") (hTxt : head ≠ "@text")
    (hkApp : kName ≠ "@apply") (hkTxt : kName ≠ "@text")
    (hwi : wild i = true)
    (hno : ∀ a, withNatHostRels maxNat store a →
      hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 (.app head [.app kName [], .loc i])) a = true) :
    ∀ v, GroundNormal v → ¬ store (.app head [.app kName [], v]) := by
  have hk1 : (kName == "@apply") = false := by
    cases h : (kName == "@apply")
    · rfl
    · exact (hkApp (beq_iff_eq.mp h)).elim
  have hk2 : (kName == "@text") = false := by
    cases h : (kName == "@text")
    · rfl
    · exact (hkTxt (beq_iff_eq.mp h)).elim
  have hgn : GroundNormal (.app kName []) := by
    simp [GroundNormal, noMeta, noMetaList, hoIsNormal, hoIsNormalList, hoHasText, hoHasTextList, hk1, hk2]
  have hpat : hoSW (hoMaskWilds wild τ) 0 (.app head [.app kName [], .loc i]) =
      .app head [.app kName [], .loc i] := by
    simp [hoSW, hoSWAppFrom, hoSWList, hApp, hkApp, hoSWKey, hoMaskWilds, hoTermOfKey, hwi]
  exact absent_bin_wild_sound hApp hTxt hgn hpat hno

private theorem absent_loc_wild {maxNat store n bound wild τ head i j}
    (hwf : solWf n bound τ) (hi : i < n)
    (hApp : head ≠ "@apply") (hTxt : head ≠ "@text")
    (hwi : wild i = false) (hwj : wild j = true)
    (hno : ∀ a, withNatHostRels maxNat store a →
      hoDiffers 0 plainHOState [] (hoSW (hoMaskWilds wild τ) 0 (.app head [.loc i, .loc j])) a = true) :
    ∀ v, GroundNormal v → ¬ store (.app head [hoSW τ 0 (.loc i), v]) := by
  have hgn := solWf_hoSW_loc_groundNormal hwf hi
  have hmi := hoSW_mask_eq_of_noWild (wild := wild) (τ := τ) 0 (.loc i) (by simp [noWild, hwi])
  have hpat : hoSW (hoMaskWilds wild τ) 0 (.app head [.loc i, .loc j]) =
      .app head [hoSW τ 0 (.loc i), .loc j] := by
    simp only [hoSW, hoSWAppFrom, hoSWList, hApp, ↓reduceIte,
      Term.app.injEq, List.cons.injEq, true_and, and_true] at hmi ⊢
    exact ⟨hmi, by simp [hoSWKey, hoMaskWilds, hoTermOfKey, hwj]⟩
  exact absent_bin_wild_sound hApp hTxt hgn hpat hno

/-! ## 4. Whole-Store Transaction & Policy-Sealing Invariant (`StoreTxInv`) -/

/-- Every fact stored in `store` is ground, normal, and text-free. -/
def StoreGroundNormal (store : TTerm → Prop) : Prop :=
  ∀ a, store a → GroundNormal a

/-- The `11` persistent (never linearly consumed) `store-map` heads. -/
def lpPersistentHeads : List String :=
  ["cfg-policy", "cfg-policy-sealed", "cfg-allowed-axiom",
   "env-tag", "env-sig", "env-def", "env-quot",
   "env-ind", "env-ctor", "env-rec", "ind-committed"]

/-- The `6` environment payload heads that always have a companion `env-tag` entry. -/
def lpEnvPayloadHeads : List String :=
  ["env-sig", "env-def", "env-quot", "env-ind", "env-ctor", "env-rec"]

/-- Full transaction-lock, policy-sealing, init-first, and write-once invariant over `store`. -/
structure StoreTxInv (store : TTerm → Prop) : Prop where
  headsOnly : StoreHeadsOnly store
  groundNormal : StoreGroundNormal store
  policyKey : ∀ k v, store (.app "cfg-policy" [k, v]) → k = .app "pol-key" []
  policyUnique : ∀ v₁ v₂,
    store (.app "cfg-policy" [.app "pol-key" [], v₁]) →
    store (.app "cfg-policy" [.app "pol-key" [], v₂]) → v₁ = v₂
  sealedKey : ∀ k v, store (.app "cfg-policy-sealed" [k, v]) →
    k = .app "pol-key" [] ∧ v = .app "unit" []
  lockKey : ∀ k v, store (.app "ind-lock" [k, v]) →
    k = .app "lock-key" [] ∧ v = .app "unit" []
  initFirst : (∃ a, store a) → ∃ p, store (.app "cfg-policy" [.app "pol-key" [], p])
  pendingImpliesLock : ∀ tok pkg,
    store (.app "pending-ind" [tok, pkg]) →
    store (.app "ind-lock" [.app "lock-key" [], .app "unit" []])
  pendingUnique : ∀ t₁ p₁ t₂ p₂,
    store (.app "pending-ind" [t₁, p₁]) →
    store (.app "pending-ind" [t₂, p₂]) → t₁ = t₂ ∧ p₁ = p₂
  tagUnique : ∀ nm t₁ t₂,
    store (.app "env-tag" [nm, t₁]) → store (.app "env-tag" [nm, t₂]) → t₁ = t₂
  sigUnique : ∀ nm s₁ s₂,
    store (.app "env-sig" [nm, s₁]) → store (.app "env-sig" [nm, s₂]) → s₁ = s₂
  envHasTag : ∀ h nm v, h ∈ lpEnvPayloadHeads →
    store (.app h [nm, v]) → ∃ tg, store (.app "env-tag" [nm, tg])

theorem storeTxInv_empty : StoreTxInv emptyStore where
  headsOnly := fun _ h => h.elim
  groundNormal := fun _ h => h.elim
  policyKey := fun _ _ h => h.elim
  policyUnique := fun _ _ h => h.elim
  sealedKey := fun _ _ h => h.elim
  lockKey := fun _ _ h => h.elim
  initFirst := fun ⟨_, h⟩ => h.elim
  pendingImpliesLock := fun _ _ h => h.elim
  pendingUnique := fun _ _ _ _ h => h.elim
  tagUnique := fun _ _ _ h => h.elim
  sigUnique := fun _ _ _ h => h.elim
  envHasTag := fun _ _ _ _ h => h.elim

private theorem no_taken_persistent {taken : List TTerm}
    (htk : ∀ f ∈ taken, ∃ args, f = .app "ind-lock" args ∨ f = .app "pending-ind" args)
    {h : String} (hh : h ∈ lpPersistentHeads) {args : List TTerm} :
    Term.app h args ∉ taken := by
  intro hm
  obtain ⟨_, h1 | h2⟩ := htk _ hm
  · have he := (Term.app.inj h1).1; subst he; simp [lpPersistentHeads] at hh
  · have he := (Term.app.inj h2).1; subst he; simp [lpPersistentHeads] at hh

/-- Every `LeanAdmitStep` only ever consumes (`take`s) `ind-lock` or `pending-ind` facts. -/
private theorem admit_prems_taken_only_tx {maxNat store rl bound τ cmd taken}
    (hmem : rl ∈ lpRules) (hkind : rl.kind = .admit)
    (hprems : LeanAdmitPremList maxNat store rl.isWild bound τ rl.prems [cmd] taken) :
    ∀ f ∈ taken, ∃ args, f = .app "ind-lock" args ∨ f = .app "pending-ind" args := by
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [ruleAt, lpRulesPart5] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, qn⟩ := inv_ap_absent q3
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart5] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_atom (by decide) (by decide) q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, qn⟩ := inv_ap_absent q3
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart5] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, q5⟩ := inv_ap_atom (by decide) (by decide) q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, q8⟩ := inv_ap_atom (by decide) (by decide) q7
    obtain ⟨_, q9⟩ := inv_ap_atom (by decide) (by decide) q8; obtain ⟨_, _, _, qn⟩ := inv_ap_with q9
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart5] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, q5⟩ := inv_ap_atom (by decide) (by decide) q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, _, _, qn⟩ := inv_ap_with q7
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart5] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_atom (by decide) (by decide) q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, q4⟩ := inv_ap_atom (by decide) (by decide) q3
    obtain ⟨_, q5⟩ := inv_ap_absent q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, _, _, q7⟩ := inv_ap_with q6; obtain ⟨_, qn⟩ := inv_ap_atom (by decide) (by decide) q7
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart5] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, q5⟩ := inv_ap_atom (by decide) (by decide) q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, q8⟩ := inv_ap_atom (by decide) (by decide) q7
    obtain ⟨_, _, _, qn⟩ := inv_ap_with q8
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart5] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_atom (by decide) (by decide) q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, q4⟩ := inv_ap_atom (by decide) (by decide) q3
    obtain ⟨_, q5⟩ := inv_ap_absent q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, qn⟩ := inv_ap_atom (by decide) (by decide) q7
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart6] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, q4⟩ := inv_ap_atom (by decide) (by decide) q3
    obtain ⟨_, qn⟩ := inv_ap_atom (by decide) (by decide) q4
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht; intro _ hm; cases hm
  · dsimp only [ruleAt, lpRulesPart6] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_neq q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, rfl, _, q5⟩ := inv_ap_take q4; obtain ⟨_, qn⟩ := inv_ap_absent q5
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact ⟨_, .inr (by simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte]; rfl)⟩
    · cases hm
  · dsimp only [ruleAt, lpRulesPart6] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_neq q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, rfl, _, q5⟩ := inv_ap_take q4; obtain ⟨_, qn⟩ := inv_ap_absent q5
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact ⟨_, .inr (by simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte]; rfl)⟩
    · cases hm
  · dsimp only [ruleAt, lpRulesPart6] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_neq q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, rfl, _, q5⟩ := inv_ap_take q4; obtain ⟨_, qn⟩ := inv_ap_absent q5
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact ⟨_, .inr (by simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte]; rfl)⟩
    · cases hm
  · dsimp only [ruleAt, lpRulesPart6] at hprems
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems
    obtain ⟨_, rfl, _, q2⟩ := inv_ap_take q1
    obtain ⟨_, rfl, _, qn⟩ := inv_ap_take q2
    have ⟨_, ht⟩ := inv_ap_nil qn; subst ht
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact ⟨_, .inl (by simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte]; rfl)⟩
    · rcases List.mem_cons.mp hm with rfl | hm2
      · exact ⟨_, .inr (by simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte]; rfl)⟩
      · cases hm2

/-- **Permanent monotonicity:** all `11` persistent store predicates are monotonic across every
    `LeanAdmitStep`. -/
theorem leanAdmitStep_mono_persistent {maxNat store cmd store'}
    (hs : LeanAdmitStep maxNat store cmd store')
    {h : String} (hh : h ∈ lpPersistentHeads) {args : List TTerm}
    (hin : store (.app h args)) : store' (.app h args) := by
  rcases hs with ⟨rl, hmem, hkind, bound, τ, _, taken, hprems, hEq⟩
  exact (hEq _).mpr (.inr ⟨hin, no_taken_persistent (admit_prems_taken_only_tx hmem hkind hprems) hh⟩)

theorem leanReachable_mono_persistent {maxNat s₁ s₂}
    (hr : LeanReachable maxNat s₁ s₂)
    {h : String} (hh : h ∈ lpPersistentHeads) {args : List TTerm}
    (hin : s₁ (.app h args)) : s₂ (.app h args) := by
  induction hr with
  | refl _ => exact hin
  | step hs _ ih => exact ih (leanAdmitStep_mono_persistent hs hh hin)

/-- All `12` `admit` rules emit purely first-order ground-normal conclusion patterns. -/
private theorem admit_concls_isFoPat {r : PaperRule} (hr : r ∈ lpRules) (hk : r.kind = .admit) :
    r.concls.all (isFoPat r.nlocals) = true := by
  rcases admit_rules_exact hr hk with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Helper: every `admit` conclusion lies in `lpStoreHeads`. -/
private theorem admit_concls_heads {r : PaperRule} (hr : r ∈ lpRules) (hk : r.kind = .admit) :
    r.concls.all (fun c => match c with | .app h _ => decide (h ∈ lpStoreHeads) | _ => false) = true := by
  rcases admit_rules_exact hr hk with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Main single-step preservation theorem:** every `LeanAdmitStep` preserves `StoreTxInv`. -/
theorem leanAdmitStep_preserves_inv {maxNat store cmd store'}
    (hinv : StoreTxInv store) (hs : LeanAdmitStep maxNat store cmd store') :
    StoreTxInv store' := by
  have hMono : ∀ {h : String}, h ∈ lpPersistentHeads → ∀ {args : List TTerm}, store (.app h args) → store' (.app h args) := fun {_} hh {_} hin => leanAdmitStep_mono_persistent hs hh hin
  rcases hs with ⟨rl, hmem, hkind, bound, τ, hwf, taken, hprems, hEq⟩
  have hHeads : StoreHeadsOnly store' := by
    intro a ha
    rcases (hEq a).mp ha with hadd | ⟨hold, _⟩
    · obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp hadd
      have hc := (List.all_eq_true.mp (admit_concls_heads hmem hkind)) c hcMem
      cases c with
      | app h args =>
          simp only [decide_eq_true_eq] at hc
          have hna : h ≠ "@apply" := fun he => by subst he; simp [lpStoreHeads] at hc
          exact ⟨h, hoSWList τ 0 args, by simp [hoSW, hoSWAppFrom, hna], hc⟩
      | _ => cases hc
    · exact hinv.headsOnly a hold
  have hGN : StoreGroundNormal store' := by
    intro a ha
    rcases (hEq a).mp ha with hadd | ⟨hold, _⟩
    · obtain ⟨c, hcMem, rfl⟩ := List.mem_map.mp hadd
      have hfo := (List.all_eq_true.mp (admit_concls_isFoPat hmem hkind)) c hcMem
      exact groundNormal_hoSW_of_isFoPat hwf c hfo
    · exact hinv.groundNormal a hold
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 1. lp/init-policy (5[61])
    have hw3 : (ruleAt lpRulesPart5 61).isWild 3 = true := by decide
    dsimp only [ruleAt, lpRulesPart5] at hprems hEq hw3
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems
    obtain ⟨hnoPol, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2
    obtain ⟨_, qn⟩ := inv_ap_absent q3
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    have hnonePol : ∀ v, ¬ store (.app "cfg-policy" [.app "pol-key" [], v]) := fun v hv =>
      absent_const_wild (by decide) (by decide) (by decide) (by decide) hw3 hnoPol v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hEmpty : ∀ a, ¬ store a := fun a ha => by
      obtain ⟨p, hp⟩ := hinv.initFirst ⟨a, ha⟩; exact hnonePol p hp
    have hMem : ∀ a, store' a ↔ a = .app "cfg-policy" [.app "pol-key" [], .app "triple" [hoSWKey τ 0 (.vLocal 0), hoSWKey τ 0 (.vLocal 1), hoSWKey τ 0 (.vLocal 2)]] := by
      intro a; rw [hEq]
      simp only [updateStore, List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
        List.mem_singleton, List.not_mem_nil, not_false_eq_true, and_true]
      exact ⟨fun h => h.elim id (fun ha => (hEmpty a ha).elim), .inl⟩
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; rw [hMem] at h; exact (List.cons.inj (Term.app.inj h).2).1
    · intro v1 v2 h1 h2; rw [hMem] at h1 h2
      have e1 := (List.cons.inj (List.cons.inj (Term.app.inj h1).2).2).1
      have e2 := (List.cons.inj (List.cons.inj (Term.app.inj h2).2).2).1
      exact e1.trans e2.symm
    · intro _ _ h; rw [hMem] at h; exact absurd (Term.app.inj h).1 (by decide)
    · intro _ _ h; rw [hMem] at h; exact absurd (Term.app.inj h).1 (by decide)
    · intro _; exact ⟨_, (hMem _).mpr rfl⟩
    · intro _ _ h; rw [hMem] at h; exact absurd (Term.app.inj h).1 (by decide)
    · intro _ _ _ _ h; rw [hMem] at h; exact absurd (Term.app.inj h).1 (by decide)
    · intro _ _ _ h; rw [hMem] at h; exact absurd (Term.app.inj h).1 (by decide)
    · intro _ _ _ h; rw [hMem] at h; exact absurd (Term.app.inj h).1 (by decide)
    · intro hd _ _ hhd h; rw [hMem] at h; have := (Term.app.inj h).1; subst this; simp [lpEnvPayloadHeads] at hhd
  · -- 2. lp/allow-axiom (5[62])
    dsimp only [ruleAt, lpRulesPart5] at hprems hEq
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems
    obtain ⟨hpolD, q2⟩ := inv_ap_atom (by decide) (by decide) q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2
    obtain ⟨_, qn⟩ := inv_ap_absent q3
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hpolD
    have hpol := cfg_policy_sound ctx_empty_ok hpolD
    have hOld : ∀ {hd args}, hd ≠ "cfg-allowed-axiom" → store' (.app hd args) → store (.app hd args) := by
      intro hd args hne ha
      rcases (hEq _).mp ha with hm | ⟨hold, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_singleton] at hm
        exact (hne (Term.app.inj hm).1).elim
      · exact hold
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (hOld (by decide) h)
    · intro v1 v2 h1 h2; exact hinv.policyUnique v1 v2 (hOld (by decide) h1) (hOld (by decide) h2)
    · intro k v h; exact hinv.sealedKey k v (hOld (by decide) h)
    · intro k v h; exact hinv.lockKey k v (hOld (by decide) h)
    · intro _; exact ⟨_, hMono (by decide) hpol⟩
    · intro tok pkg h; exact (hEq _).mpr (.inr ⟨hinv.pendingImpliesLock tok pkg (hOld (by decide) h), by simp⟩)
    · intro t1 p1 t2 p2 h1 h2; exact hinv.pendingUnique t1 p1 t2 p2 (hOld (by decide) h1) (hOld (by decide) h2)
    · intro nm t1 t2 h1 h2; exact hinv.tagUnique nm t1 t2 (hOld (by decide) h1) (hOld (by decide) h2)
    · intro nm s1 s2 h1 h2; exact hinv.sigUnique nm s1 s2 (hOld (by decide) h1) (hOld (by decide) h2)
    · intro hd nm v hhd h
      have hne : hd ≠ "cfg-allowed-axiom" := fun he => by subst he; simp [lpEnvPayloadHeads] at hhd
      obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd (hOld hne h)
      exact ⟨tg, hMono (by decide) htg⟩
  · -- 3. lp/axiom (5[63])
    have hw5 : (ruleAt lpRulesPart5 63).isWild 5 = true := by decide
    have hwf0 : (ruleAt lpRulesPart5 63).isWild 0 = false := by decide
    dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw5 hwf0
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨hnoTag, q4⟩ := inv_ap_absent q3
    obtain ⟨hpolD, q5⟩ := inv_ap_atom (by decide) (by decide) q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, q8⟩ := inv_ap_atom (by decide) (by decide) q7
    obtain ⟨_, q9⟩ := inv_ap_atom (by decide) (by decide) q8; obtain ⟨_, _, _, qn⟩ := inv_ap_with q9
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hpolD
    have hpol := cfg_policy_sound ctx_empty_ok hpolD
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv =>
      absent_loc_wild hwf (i := 0) (j := 5) (by decide) (by decide) (by decide) hwf0 hw5 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm
      · exact hinv.policyKey k v ho
    · intro v1 v2 h1 h2
      have o1 : store _ := ((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      have o2 : store _ := ((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      exact hinv.policyUnique v1 v2 o1 o2
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false, Term.app.injEq, List.cons.injEq,
          true_and, and_true, false_and, or_false] at hm
        exact hm
      · exact hinv.sealedKey k v ho
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm
      · exact hinv.lockKey k v ho
    · intro _; exact ⟨_, hMono (by decide) hpol⟩
    · intro tok pkg h
      have ho : store _ := ((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      exact (hEq _).mpr (.inr ⟨hinv.pendingImpliesLock tok pkg ho, by simp⟩)
    · intro t1 p1 t2 p2 h1 h2
      have o1 : store _ := ((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      have o2 : store _ := ((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      exact hinv.pendingUnique t1 p1 t2 p2 o1 o2
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have := (Term.app.inj h2).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-axiom" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 4. lp/def (5[64])
    have hw7 : (ruleAt lpRulesPart5 64).isWild 7 = true := by decide
    have hwf0 : (ruleAt lpRulesPart5 64).isWild 0 = false := by decide
    dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw7 hwf0
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨hnoTag, q4⟩ := inv_ap_absent q3
    obtain ⟨hpolD, q5⟩ := inv_ap_atom (by decide) (by decide) q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, _, _, qn⟩ := inv_ap_with q7
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hpolD
    have hpol := cfg_policy_sound ctx_empty_ok hpolD
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv =>
      absent_loc_wild hwf (i := 0) (j := 7) (by decide) (by decide) (by decide) hwf0 hw7 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm; exact hm
      · exact hinv.sealedKey k v ho
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨_, hMono (by decide) hpol⟩
    · intro tok pkg h
      have ho := ((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      exact (hEq _).mpr (.inr ⟨hinv.pendingImpliesLock tok pkg ho, by simp⟩)
    · intro t1 p1 t2 p2 h1 h2
      exact hinv.pendingUnique t1 p1 t2 p2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3 | h4
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have := (Term.app.inj h2).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-def" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have hnm := (List.cons.inj (Term.app.inj h4).2).1
          exact ⟨.app "tag-def" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 5. lp/thm (5[65])
    have hw6 : (ruleAt lpRulesPart5 65).isWild 6 = true := by decide
    have hwf0 : (ruleAt lpRulesPart5 65).isWild 0 = false := by decide
    dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw6 hwf0
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨hpolD, q2⟩ := inv_ap_atom (by decide) (by decide) q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, q4⟩ := inv_ap_atom (by decide) (by decide) q3
    obtain ⟨hnoTag, q5⟩ := inv_ap_absent q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, _, _, q7⟩ := inv_ap_with q6; obtain ⟨_, qn⟩ := inv_ap_atom (by decide) (by decide) q7
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hpolD
    have hpol := cfg_policy_sound ctx_empty_ok hpolD
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv =>
      absent_loc_wild hwf (i := 0) (j := 6) (by decide) (by decide) (by decide) hwf0 hw6 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm; exact hm
      · exact hinv.sealedKey k v ho
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨_, hMono (by decide) hpol⟩
    · intro tok pkg h
      have ho := ((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      exact (hEq _).mpr (.inr ⟨hinv.pendingImpliesLock tok pkg ho, by simp⟩)
    · intro t1 p1 t2 p2 h1 h2
      exact hinv.pendingUnique t1 p1 t2 p2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3 | h4
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have := (Term.app.inj h2).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-def" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have hnm := (List.cons.inj (Term.app.inj h4).2).1
          exact ⟨.app "tag-def" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 6. lp/opaque (5[66])
    have hw6 : (ruleAt lpRulesPart5 66).isWild 6 = true := by decide
    have hwf0 : (ruleAt lpRulesPart5 66).isWild 0 = false := by decide
    dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw6 hwf0
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨hnoTag, q4⟩ := inv_ap_absent q3
    obtain ⟨hpolD, q5⟩ := inv_ap_atom (by decide) (by decide) q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, q8⟩ := inv_ap_atom (by decide) (by decide) q7
    obtain ⟨_, _, _, qn⟩ := inv_ap_with q8
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hpolD
    have hpol := cfg_policy_sound ctx_empty_ok hpolD
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv =>
      absent_loc_wild hwf (i := 0) (j := 6) (by decide) (by decide) (by decide) hwf0 hw6 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm; exact hm
      · exact hinv.sealedKey k v ho
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨_, hMono (by decide) hpol⟩
    · intro tok pkg h
      have ho := ((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      exact (hEq _).mpr (.inr ⟨hinv.pendingImpliesLock tok pkg ho, by simp⟩)
    · intro t1 p1 t2 p2 h1 h2
      exact hinv.pendingUnique t1 p1 t2 p2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have := (Term.app.inj h2).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-opaque" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 7. lp/quot (5[67])
    have hw6 : (ruleAt lpRulesPart5 67).isWild 6 = true := by decide
    have hwf0 : (ruleAt lpRulesPart5 67).isWild 0 = false := by decide
    dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw6 hwf0
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨hpolD, q2⟩ := inv_ap_atom (by decide) (by decide) q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, q4⟩ := inv_ap_atom (by decide) (by decide) q3
    obtain ⟨hnoTag, q5⟩ := inv_ap_absent q4; obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
    obtain ⟨_, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨_, qn⟩ := inv_ap_atom (by decide) (by decide) q7
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hpolD
    have hpol := cfg_policy_sound ctx_empty_ok hpolD
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv =>
      absent_loc_wild hwf (i := 0) (j := 6) (by decide) (by decide) (by decide) hwf0 hw6 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 0), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm; exact hm
      · exact hinv.sealedKey k v ho
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨_, hMono (by decide) hpol⟩
    · intro tok pkg h
      have ho := ((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left
      exact (hEq _).mpr (.inr ⟨hinv.pendingImpliesLock tok pkg ho, by simp⟩)
    · intro t1 p1 t2 p2 h1 h2
      exact hinv.pendingUnique t1 p1 t2 p2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3 | h4
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have := (Term.app.inj h2).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-quot" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have hnm := (List.cons.inj (Term.app.inj h4).2).1
          exact ⟨.app "tag-quot" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 8. lp/begin-ind (6[169])
    have hw4 : (ruleAt lpRulesPart6 169).isWild 4 = true := by decide
    dsimp only [ruleAt, lpRulesPart6] at hprems hEq hw4
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨hnoLock, q2⟩ := inv_ap_absent q1
    obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨hpolD, q4⟩ := inv_ap_atom (by decide) (by decide) q3
    obtain ⟨_, qn⟩ := inv_ap_atom (by decide) (by decide) q4
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hpolD
    have hpol := cfg_policy_sound ctx_empty_ok hpolD
    have hnl : ¬ store (.app "ind-lock" [.app "lock-key" [], .app "unit" []]) := fun h =>
      absent_const_wild (by decide) (by decide) (by decide) (by decide) hw4 hnoLock _ (groundNormal_bin_snd (hinv.groundNormal _ h)) h
    have hnoPend : ∀ t p, ¬ store (.app "pending-ind" [t, p]) := fun t p hp =>
      hnl (hinv.pendingImpliesLock t p hp)
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm; exact hm
      · exact hinv.sealedKey k v ho
    · intro k v h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm; exact hm
      · exact hinv.lockKey k v ho
    · intro _; exact ⟨_, hMono (by decide) hpol⟩
    · intro _ _ _; exact (hEq _).mpr (.inl (by simp [hoSW, hoSWAppFrom, hoSWList]))
    · intro t1 p1 t2 p2 h1 h2
      have m1 := ((hEq _).mp h1).elim id (fun ⟨ho, _⟩ => (hnoPend t1 p1 ho).elim)
      have m2 := ((hEq _).mp h2).elim id (fun ⟨ho, _⟩ => (hnoPend t2 p2 ho).elim)
      simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2
      exact ⟨m1.1.trans m2.1.symm, m1.2.trans m2.2.symm⟩
    · intro nm t1 t2 h1 h2
      exact hinv.tagUnique nm t1 t2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro nm s1 s2 h1 h2
      exact hinv.sigUnique nm s1 s2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro hd nm v hhd h
      have ho : store (.app hd [nm, v]) := ((hEq _).mp h).elim (fun hm => by
        simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3 <;> (have := (Term.app.inj ‹_›).1; subst this; simp [lpEnvPayloadHeads] at hhd)) And.left
      obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 9. lp/step-ind-type (6[170])
    have hw12 : (ruleAt lpRulesPart6 170).isWild 12 = true := by decide
    have hwf4 : (ruleAt lpRulesPart6 170).isWild 4 = false := by decide
    dsimp only [ruleAt, lpRulesPart6] at hprems hEq hwf hw12 hwf4
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_neq q1
    obtain ⟨hlockD, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, rfl, htkIn, q5⟩ := inv_ap_take q4; obtain ⟨hnoTag, qn⟩ := inv_ap_absent q5
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hlockD htkIn
    have hlock := ind_lock_sound ctx_empty_ok hlockD
    have ⟨p0, hpol⟩ := hinv.initFirst ⟨_, hlock⟩
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 4), v]) := fun v hv =>
      absent_loc_wild hwf (i := 4) (j := 12) (by decide) (by decide) (by decide) hwf4 hw12 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 4), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.sealedKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨p0, hMono (by decide) hpol⟩
    · intro _ _ _; exact (hEq _).mpr (.inr ⟨hlock, by simp [hoSW, hoSWAppFrom, hoSWList]⟩)
    · intro t1 p1 t2 p2 h1 h2
      have m1 := ((hEq _).mp h1).elim id (fun ⟨hp, hnt⟩ => by
        have ⟨ht, hpe⟩ := hinv.pendingUnique t1 p1 _ _ hp htkIn
        exact (hnt (List.mem_singleton.mpr (by simp [hoSW, hoSWAppFrom, hoSWList, ht, hpe]))).elim)
      have m2 := ((hEq _).mp h2).elim id (fun ⟨hp, hpe⟩ => by
        have ⟨ht, hpe'⟩ := hinv.pendingUnique t2 p2 _ _ hp htkIn
        exact (hpe (List.mem_singleton.mpr (by simp [hoSW, hoSWAppFrom, hoSWList, ht, hpe']))).elim)
      simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2
      exact ⟨m1.1.trans m2.1.symm, m1.2.trans m2.2.symm⟩
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3 | h4
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h2).2).1
          exact ⟨.app "tag-ind" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-ind" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have := (Term.app.inj h4).1; subst this; simp [lpEnvPayloadHeads] at hhd
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 10. lp/step-ind-ctor (6[171])
    have hw11 : (ruleAt lpRulesPart6 171).isWild 11 = true := by decide
    have hwf4 : (ruleAt lpRulesPart6 171).isWild 4 = false := by decide
    dsimp only [ruleAt, lpRulesPart6] at hprems hEq hwf hw11 hwf4
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_neq q1
    obtain ⟨hlockD, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, rfl, htkIn, q5⟩ := inv_ap_take q4; obtain ⟨hnoTag, qn⟩ := inv_ap_absent q5
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hlockD htkIn
    have hlock := ind_lock_sound ctx_empty_ok hlockD
    have ⟨p0, hpol⟩ := hinv.initFirst ⟨_, hlock⟩
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 4), v]) := fun v hv =>
      absent_loc_wild hwf (i := 4) (j := 11) (by decide) (by decide) (by decide) hwf4 hw11 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 4), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.sealedKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨p0, hMono (by decide) hpol⟩
    · intro _ _ _; exact (hEq _).mpr (.inr ⟨hlock, by simp [hoSW, hoSWAppFrom, hoSWList]⟩)
    · intro t1 p1 t2 p2 h1 h2
      have m1 := ((hEq _).mp h1).elim id (fun ⟨hp, hnt⟩ => by
        have ⟨ht, hpe⟩ := hinv.pendingUnique t1 p1 _ _ hp htkIn
        exact (hnt (List.mem_singleton.mpr (by simp [hoSW, hoSWAppFrom, hoSWList, ht, hpe]))).elim)
      have m2 := ((hEq _).mp h2).elim id (fun ⟨hp, hpe⟩ => by
        have ⟨ht, hpe'⟩ := hinv.pendingUnique t2 p2 _ _ hp htkIn
        exact (hpe (List.mem_singleton.mpr (by simp [hoSW, hoSWAppFrom, hoSWList, ht, hpe']))).elim)
      simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2
      exact ⟨m1.1.trans m2.1.symm, m1.2.trans m2.2.symm⟩
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3 | h4
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h2).2).1
          exact ⟨.app "tag-ctor" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-ctor" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have := (Term.app.inj h4).1; subst this; simp [lpEnvPayloadHeads] at hhd
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 11. lp/step-ind-rec (6[172])
    have hw10 : (ruleAt lpRulesPart6 172).isWild 10 = true := by decide
    have hwf4 : (ruleAt lpRulesPart6 172).isWild 4 = false := by decide
    dsimp only [ruleAt, lpRulesPart6] at hprems hEq hwf hw10 hwf4
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_neq q1
    obtain ⟨hlockD, q3⟩ := inv_ap_atom (by decide) (by decide) q2; obtain ⟨_, q4⟩ := inv_ap_absent q3
    obtain ⟨_, rfl, htkIn, q5⟩ := inv_ap_take q4; obtain ⟨hnoTag, qn⟩ := inv_ap_absent q5
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hlockD htkIn
    have hlock := ind_lock_sound ctx_empty_ok hlockD
    have ⟨p0, hpol⟩ := hinv.initFirst ⟨_, hlock⟩
    have hfresh : ∀ v, ¬ store (.app "env-tag" [hoSWKey τ 0 (.vLocal 4), v]) := fun v hv =>
      absent_loc_wild hwf (i := 4) (j := 10) (by decide) (by decide) (by decide) hwf4 hw10 hnoTag v (groundNormal_bin_snd (hinv.groundNormal _ hv)) hv
    have hnoSig : ∀ v, ¬ store (.app "env-sig" [hoSWKey τ 0 (.vLocal 4), v]) := fun v hv => by
      obtain ⟨tg, htg⟩ := hinv.envHasTag "env-sig" _ v (by decide) hv; exact hfresh tg htg
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.sealedKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨p0, hMono (by decide) hpol⟩
    · intro _ _ _; exact (hEq _).mpr (.inr ⟨hlock, by simp [hoSW, hoSWAppFrom, hoSWList]⟩)
    · intro t1 p1 t2 p2 h1 h2
      have m1 := ((hEq _).mp h1).elim id (fun ⟨hp, hnt⟩ => by
        have ⟨ht, hpe⟩ := hinv.pendingUnique t1 p1 _ _ hp htkIn
        exact (hnt (List.mem_singleton.mpr (by simp [hoSW, hoSWAppFrom, hoSWList, ht, hpe]))).elim)
      have m2 := ((hEq _).mp h2).elim id (fun ⟨hp, hpe⟩ => by
        have ⟨ht, hpe'⟩ := hinv.pendingUnique t2 p2 _ _ hp htkIn
        exact (hpe (List.mem_singleton.mpr (by simp [hoSW, hoSWAppFrom, hoSWList, ht, hpe']))).elim)
      simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2
      exact ⟨m1.1.trans m2.1.symm, m1.2.trans m2.2.symm⟩
    · intro nm t1 t2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hfresh t2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hfresh t1 (m2.1 ▸ o1)).elim
      · exact hinv.tagUnique nm t1 t2 o1 o2
    · intro nm s1 s2 h1 h2
      rcases (hEq _).mp h1 with m1 | ⟨o1, _⟩ <;> rcases (hEq _).mp h2 with m2 | ⟨o2, _⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1 m2; exact m1.2.trans m2.2.symm
      · simp [hoSW, hoSWAppFrom, hoSWList] at m1; exact (hnoSig s2 (m1.1 ▸ o2)).elim
      · simp [hoSW, hoSWAppFrom, hoSWList] at m2; exact (hnoSig s1 (m2.1 ▸ o1)).elim
      · exact hinv.sigUnique nm s1 s2 o1 o2
    · intro hd nm v hhd h; rcases (hEq _).mp h with hm | ⟨ho, _⟩
      · simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h1 | h2 | h3 | h4
        · have := (Term.app.inj h1).1; subst this; simp [lpEnvPayloadHeads] at hhd
        · have hnm := (List.cons.inj (Term.app.inj h2).2).1
          exact ⟨.app "tag-rec" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have hnm := (List.cons.inj (Term.app.inj h3).2).1
          exact ⟨.app "tag-rec" [], (hEq _).mpr (.inl (by rw [hnm]; simp [hoSW, hoSWAppFrom, hoSWList]))⟩
        · have := (Term.app.inj h4).1; subst this; simp [lpEnvPayloadHeads] at hhd
      · obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩
  · -- 12. lp/end-ind (6[173])
    dsimp only [ruleAt, lpRulesPart6] at hprems hEq
    obtain ⟨_, _, q1⟩ := inv_ap_read hprems
    obtain ⟨_, rfl, hlkIn, q2⟩ := inv_ap_take q1
    obtain ⟨_, rfl, hpdIn, qn⟩ := inv_ap_take q2
    have htkNil_ := (inv_ap_nil qn).2; rw [htkNil_] at hEq
    simp only [hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte] at hlkIn hpdIn
    have ⟨p0, hpol⟩ := hinv.initFirst ⟨_, hlkIn⟩
    have hnoPend' : ∀ t p, ¬ store' (.app "pending-ind" [t, p]) := fun t p hp => by
      rcases (hEq _).mp hp with hm | ⟨ho, hnt⟩
      · simp [hoSW, hoSWAppFrom, hoSWList] at hm
      · have ⟨ht, hpe⟩ := hinv.pendingUnique t p _ _ ho hpdIn
        exact hnt (List.mem_cons_of_mem _ (List.mem_singleton.mpr (by simp [hoSW, hoSWAppFrom, hoSWList, ht, hpe])))
    refine ⟨hHeads, hGN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k v h; exact hinv.policyKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro v1 v2 h1 h2
      exact hinv.policyUnique v1 v2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.sealedKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro k v h; exact hinv.lockKey k v (((hEq _).mp h).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro _; exact ⟨p0, hMono (by decide) hpol⟩
    · intro t p h; exact (hnoPend' t p h).elim
    · intro t1 p1 _ _ h; exact (hnoPend' t1 p1 h).elim
    · intro nm t1 t2 h1 h2
      exact hinv.tagUnique nm t1 t2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro nm s1 s2 h1 h2
      exact hinv.sigUnique nm s1 s2
        (((hEq _).mp h1).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
        (((hEq _).mp h2).elim (by simp [hoSW, hoSWAppFrom, hoSWList]) And.left)
    · intro hd nm v hhd h
      have ho : store (.app hd [nm, v]) := ((hEq _).mp h).elim (fun hm => by
        simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
          List.mem_singleton] at hm
        have := (Term.app.inj hm).1; subst this; simp [lpEnvPayloadHeads] at hhd) And.left
      obtain ⟨tg, htg⟩ := hinv.envHasTag hd nm v hhd ho; exact ⟨tg, hMono (by decide) htg⟩

theorem leanReachable_preserves_inv {maxNat s₁ s₂}
    (hinv : StoreTxInv s₁) (hr : LeanReachable maxNat s₁ s₂) : StoreTxInv s₂ := by
  induction hr with
  | refl _ => exact hinv
  | step hs _ ih => exact ih (leanAdmitStep_preserves_inv hinv hs)

theorem leanReachable_from_empty_inv {maxNat store}
    (hr : LeanReachable maxNat emptyStore store) : StoreTxInv store :=
  leanReachable_preserves_inv storeTxInv_empty hr

/-! ## 5. High-Level Security Properties: Policy Immutability & Whitelist Sealing -/

/-- **Policy immutability:** once `cfg-policy pol-key p` is installed, every reachable state
    retains the exact same unique policy triple `p`. -/
theorem leanReachable_policy_immutable {maxNat s₁ s₂ p p'}
    (hinv : StoreTxInv s₁) (hp : s₁ (.app "cfg-policy" [.app "pol-key" [], p]))
    (hr : LeanReachable maxNat s₁ s₂) :
    s₂ (.app "cfg-policy" [.app "pol-key" [], p']) ↔ p' = p := by
  have hp2 := leanReachable_mono_persistent hr (h := "cfg-policy") (by decide) hp
  have hinv2 := leanReachable_preserves_inv hinv hr
  exact ⟨fun h => hinv2.policyUnique p' p h hp2, fun h => h ▸ hp2⟩

/-- Once `cfg-policy-sealed` is set, no `LeanAdmitStep` can insert a new `cfg-allowed-axiom`. -/
theorem leanAdmitStep_whitelist_frozen {maxNat store cmd store' nm u}
    (hinv : StoreTxInv store)
    (hseal : store (.app "cfg-policy-sealed" [.app "pol-key" [], .app "unit" []]))
    (hs : LeanAdmitStep maxNat store cmd store') :
    store' (.app "cfg-allowed-axiom" [nm, u]) ↔ store (.app "cfg-allowed-axiom" [nm, u]) := by
  refine ⟨fun h' => ?_, leanAdmitStep_mono_persistent hs (by decide)⟩
  rcases hs with ⟨rl, hmem, hkind, bound, τ, hwf, taken, hprems, hEq⟩
  rcases (hEq _).mp h' with hadd | ⟨hold, _⟩
  · rcases admit_rules_exact hmem hkind with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [ruleAt, lpRulesPart5, hoSW, hoSWAppFrom, hoSWList] at hadd
    · have hw3 : (ruleAt lpRulesPart5 62).isWild 3 = true := by decide
      dsimp only [ruleAt, lpRulesPart5] at hprems hw3
      obtain ⟨_, _, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_atom (by decide) (by decide) q1
      obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨hnoSeal, _⟩ := inv_ap_absent q3
      exact (absent_const_wild (by decide) (by decide) (by decide) (by decide) hw3 hnoSeal _
        (groundNormal_bin_snd (hinv.groundNormal _ hseal)) hseal).elim
    all_goals simp [ruleAt, lpRulesPart5, lpRulesPart6, hoSW, hoSWAppFrom, hoSWList] at hadd
  · exact hold

/-- **Permanent axiom-whitelist sealing:** once `cfg-policy-sealed` is installed (after the
    very first declaration), `cfg-allowed-axiom` is permanently frozen across all future steps. -/
theorem leanReachable_whitelist_frozen {maxNat s₁ s₂ nm u}
    (hinv : StoreTxInv s₁)
    (hseal : s₁ (.app "cfg-policy-sealed" [.app "pol-key" [], .app "unit" []]))
    (hr : LeanReachable maxNat s₁ s₂) :
    s₂ (.app "cfg-allowed-axiom" [nm, u]) ↔ s₁ (.app "cfg-allowed-axiom" [nm, u]) := by
  induction hr with
  | refl _ => exact Iff.rfl
  | step hs _ ih =>
      have h1 := leanAdmitStep_whitelist_frozen (nm := nm) (u := u) hinv hseal hs
      have hseal2 := leanAdmitStep_mono_persistent hs (h := "cfg-policy-sealed") (by decide) hseal
      exact (ih (leanAdmitStep_preserves_inv hinv hs) hseal2).trans h1

/-- Any `lp/thm` transition checks `ty` and `val` under `s-safe`, enforces `lps` distinctness,
    non-reserved `Quot.*`, fresh `env-tag`, unlocked `ind-lock`, and **`Level.SemEq ku .zero`**
    (`Prop`), and permanently seals `cfg-policy-sealed`. -/
theorem admit_thm_obligations {maxNat store nm lps ty val store'} {lpsL : List TTerm}
    (hinv : StoreTxInv store) (hlps : toTList? lps = some lpsL)
    (hs : LeanAdmitStep maxNat store (.app "cmd-thm" [nm, lps, ty, val]) store') :
    (∃ p, store (.app "cfg-policy" [.app "pol-key" [], p])) ∧
    (¬ store (.app "ind-lock" [.app "lock-key" [], .app "unit" []])) ∧
    (∀ tg, ¬ store (.app "env-tag" [nm, tg])) ∧
    lpsL.Nodup ∧
    store' (.app "cfg-policy-sealed" [.app "pol-key" [], .app "unit" []]) ∧
    ∃ u : TTerm,
      SDerivable (LeanTheory maxNat store)
        (pushLParams lpsL [("CtxSafety", .app "cur-safety" [.app "unit" [], .app "s-safe" []])])
        (.app "ensure-sort" [ty, u]) ∧
      SDerivable (LeanTheory maxNat store)
        (pushLParams lpsL [("CtxSafety", .app "cur-safety" [.app "unit" [], .app "s-safe" []])])
        (.app "check-ty" [val, ty]) ∧
      (∀ ku, toKLevel? u = some ku → Level.SemEq ku .zero) := by
  rcases hs with ⟨rl, hmem, hkind, bound, τ, hwf, taken, hprems, hEq⟩
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (dsimp only [ruleAt, lpRulesPart5, lpRulesPart6] at hprems
       obtain ⟨_, hcmd, _⟩ := inv_ap_read hprems
       have hc0 := (List.cons.inj hcmd).1
       simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hc0
       exact absurd (Term.app.inj hc0).1 (by decide))
    | skip
  -- Only lp/thm (5[65]) matches cmd-thm!
  have hw5 : (ruleAt lpRulesPart5 65).isWild 5 = true := by decide
  have hw6 : (ruleAt lpRulesPart5 65).isWild 6 = true := by decide
  have hwf0 : (ruleAt lpRulesPart5 65).isWild 0 = false := by decide
  dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw5 hw6 hwf0
  obtain ⟨_, hcmd, q1⟩ := inv_ap_read hprems
  obtain ⟨hpolD, q2⟩ := inv_ap_atom (by decide) (by decide) q1
  obtain ⟨hnoLock, q3⟩ := inv_ap_absent q2
  obtain ⟨_, q4⟩ := inv_ap_atom (by decide) (by decide) q3
  obtain ⟨hnoTag, q5⟩ := inv_ap_absent q4
  obtain ⟨hdist, q6⟩ := inv_ap_atom (by decide) (by decide) q5
  obtain ⟨ib, hib, hcd, q7⟩ := inv_ap_with q6
  obtain ⟨hleq, qn⟩ := inv_ap_atom (by decide) (by decide) q7
  rw [(inv_ap_nil qn).2] at hEq
  have hce := (List.cons.inj hcmd).1
  obtain ⟨ps1, hps1, hnil1⟩ := inv_prem_atom hib
  rw [inv_prem_nil hnil1] at hps1
  have hdefD := sprem_req (hcd _ (hps1 ▸ List.mem_cons_self))
  simp only [List.map, lpFamHead, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpolD hdist hdefD hleq
  rcases hce with ⟨rfl, rfl, rfl, rfl⟩
  have hnd : lpsL.Nodup := by
    rcases nm_distinct_sound hinv.headsOnly ctx_empty_ok hlps hdist with ⟨_, h⟩ | ⟨hbad, _⟩
    · exact h
    · exact absurd (Term.app.inj hbad).1 (by decide)
  have hCtx : CtxOnlyFamHeads [("CtxSafety", .app "cur-safety" [.app "unit" [], .app "s-safe" []])] :=
    fun e he => by
      rcases List.mem_singleton.mp he with rfl
      exact ⟨_, rfl, by decide⟩
  have ⟨hes, hct⟩ := check_def_in_sound hinv.headsOnly hCtx hlps hdefD
  refine ⟨⟨_, cfg_policy_sound ctx_empty_ok hpolD⟩,
    fun h => absent_const_wild (by decide) (by decide) (by decide) (by decide) hw5 hnoLock _ (groundNormal_bin_snd (hinv.groundNormal _ h)) h,
    fun tg h => absent_loc_wild hwf (i := 0) (j := 6) (by decide) (by decide) (by decide) hwf0 hw6 hnoTag tg (groundNormal_bin_snd (hinv.groundNormal _ h)) h,
    hnd,
    (hEq _).mpr (.inl (by simp [hoSW, hoSWAppFrom, hoSWList])),
    hoSWKey τ 0 (.vLocal 7), hes, hct,
    fun ku hku => lvl_eq_sound hinv.headsOnly ctx_empty_ok hku (by rfl : toKLevel? (.app "l-zero" []) = some .zero) hleq⟩

/-- Any `lp/quot` transition certifies canonical `Eq`/`Eq.refl` prerequisites (`HasCanonicalEq`),
    exact syntactic `Quot.{,mk,lift,ind}` schema (`quot_schema_ok_sound`), non-nested name,
    distinct level parameters, and fresh `env-tag`. -/
theorem admit_quot_obligations {maxNat store nm lps ty qk store'} {lpsL : List TTerm}
    (hinv : StoreTxInv store) (hlps : toTList? lps = some lpsL)
    (hs : LeanAdmitStep maxNat store (.app "cmd-quot" [nm, lps, ty, qk]) store') :
    HasCanonicalEq store ∧ lpsL.Nodup ∧
    (∀ tg, ¬ store (.app "env-tag" [nm, tg])) ∧
    SDerivable (LeanTheory maxNat store) [] (.app "quot-schema-ok" [nm, lps, ty, qk]) ∧
    store' (.app "cfg-policy-sealed" [.app "pol-key" [], .app "unit" []]) := by
  rcases hs with ⟨rl, hmem, hkind, bound, τ, hwf, taken, hprems, hEq⟩
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (dsimp only [ruleAt, lpRulesPart5, lpRulesPart6] at hprems
       obtain ⟨_, hcmd, _⟩ := inv_ap_read hprems
       have hc0 := (List.cons.inj hcmd).1
       simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hc0
       exact absurd (Term.app.inj hc0).1 (by decide))
    | skip
  have hw6 : (ruleAt lpRulesPart5 67).isWild 6 = true := by decide
  have hwf0 : (ruleAt lpRulesPart5 67).isWild 0 = false := by decide
  dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw6 hwf0
  obtain ⟨_, hcmd, q1⟩ := inv_ap_read hprems; obtain ⟨_, q2⟩ := inv_ap_atom (by decide) (by decide) q1
  obtain ⟨_, q3⟩ := inv_ap_absent q2; obtain ⟨_, q4⟩ := inv_ap_atom (by decide) (by decide) q3
  obtain ⟨hnoTag, q5⟩ := inv_ap_absent q4; obtain ⟨hdist, q6⟩ := inv_ap_atom (by decide) (by decide) q5
  obtain ⟨hpre, q7⟩ := inv_ap_atom (by decide) (by decide) q6; obtain ⟨hsch, qn⟩ := inv_ap_atom (by decide) (by decide) q7
  rw [(inv_ap_nil qn).2] at hEq
  have hce := (List.cons.inj hcmd).1
  simp only [List.map, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hdist hpre hsch
  rcases hce with ⟨rfl, rfl, rfl, rfl⟩
  have hnd : lpsL.Nodup := by
    rcases nm_distinct_sound hinv.headsOnly ctx_empty_ok hlps hdist with ⟨_, h⟩ | ⟨hbad, _⟩
    · exact h
    · exact absurd (Term.app.inj hbad).1 (by decide)
  exact ⟨quot_prereq_ok_sound hinv.headsOnly ctx_empty_ok hpre, hnd,
    fun tg h => absent_loc_wild hwf (i := 0) (j := 6) (by decide) (by decide) (by decide) hwf0 hw6 hnoTag tg (groundNormal_bin_snd (hinv.groundNormal _ h)) h,
    hsch, (hEq _).mpr (.inl (by simp [hoSW, hoSWAppFrom, hoSWList]))⟩

/-- Any `lp/axiom` transition checks policy unsafe-gate, axiom whitelist (including canonical
    `std-ax-schema-ok` when `checkWl = tt`), non-reserved `Quot.*`, fresh `env-tag`, distinct `lps`,
    and well-sortedness under the derived `CtxSafety`, and permanently seals `cfg-policy-sealed`. -/
theorem admit_axiom_obligations {maxNat store nm lps ty isU store'} {lpsL : List TTerm}
    (hinv : StoreTxInv store) (hlps : toTList? lps = some lpsL)
    (hs : LeanAdmitStep maxNat store (.app "cmd-axiom" [nm, lps, ty, isU]) store') :
    (¬ store (.app "ind-lock" [.app "lock-key" [], .app "unit" []])) ∧
    (∀ tg, ¬ store (.app "env-tag" [nm, tg])) ∧
    lpsL.Nodup ∧
    store' (.app "cfg-policy-sealed" [.app "pol-key" [], .app "unit" []]) ∧
    ∃ allowU allowP checkWl saf u : TTerm,
      store (.app "cfg-policy" [.app "pol-key" [], .app "triple" [allowU, allowP, checkWl]]) ∧
      (checkWl = .app "ff" [] ∨
        (checkWl = .app "tt" [] ∧ store (.app "cfg-allowed-axiom" [nm, .app "unit" []]) ∧
          SDerivable (LeanTheory maxNat store) [] (.app "std-ax-schema-ok" [nm, lps, ty]))) ∧
      SDerivable (LeanTheory maxNat store)
        (pushLParams lpsL [("CtxSafety", .app "cur-safety" [.app "unit" [], saf])])
        (.app "ensure-sort" [ty, u]) := by
  rcases hs with ⟨rl, hmem, hkind, bound, τ, hwf, taken, hprems, hEq⟩
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (dsimp only [ruleAt, lpRulesPart5, lpRulesPart6] at hprems
       obtain ⟨_, hcmd, _⟩ := inv_ap_read hprems
       have hc0 := (List.cons.inj hcmd).1
       simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hc0
       exact absurd (Term.app.inj hc0).1 (by decide))
    | skip
  have hw4 : (ruleAt lpRulesPart5 63).isWild 4 = true := by decide
  have hw5 : (ruleAt lpRulesPart5 63).isWild 5 = true := by decide
  have hwf0 : (ruleAt lpRulesPart5 63).isWild 0 = false := by decide
  dsimp only [ruleAt, lpRulesPart5] at hprems hEq hwf hw4 hw5 hwf0
  obtain ⟨_, hcmd, q1⟩ := inv_ap_read hprems
  obtain ⟨hnoLock, q2⟩ := inv_ap_absent q1
  obtain ⟨_, q3⟩ := inv_ap_atom (by decide) (by decide) q2
  obtain ⟨hnoTag, q4⟩ := inv_ap_absent q3
  obtain ⟨hpolD, q5⟩ := inv_ap_atom (by decide) (by decide) q4
  obtain ⟨_, q6⟩ := inv_ap_atom (by decide) (by decide) q5
  obtain ⟨hwlD, q7⟩ := inv_ap_atom (by decide) (by decide) q6
  obtain ⟨hdist, q8⟩ := inv_ap_atom (by decide) (by decide) q7
  obtain ⟨_, q9⟩ := inv_ap_atom (by decide) (by decide) q8
  obtain ⟨ib, hib, hct, qn⟩ := inv_ap_with q9
  rw [(inv_ap_nil qn).2] at hEq
  have hce := (List.cons.inj hcmd).1
  obtain ⟨ps1, hps1, hnil1⟩ := inv_prem_atom hib
  rw [inv_prem_nil hnil1] at hps1
  have htyD := sprem_req (hct _ (hps1 ▸ List.mem_cons_self))
  simp only [List.map, lpFamHead, hoSW, hoSWAppFrom, hoSWList, String.reduceEq, ↓reduceIte,
    Term.app.injEq, List.cons.injEq, true_and, and_true] at hce hpolD hwlD hdist htyD
  rcases hce with ⟨rfl, rfl, rfl, rfl⟩
  have hnd : lpsL.Nodup := by
    rcases nm_distinct_sound hinv.headsOnly ctx_empty_ok hlps hdist with ⟨_, h⟩ | ⟨hbad, _⟩
    · exact h
    · exact absurd (Term.app.inj hbad).1 (by decide)
  have hCtx : CtxOnlyFamHeads [("CtxSafety", .app "cur-safety" [.app "unit" [], hoSWKey τ 0 (.vLocal 9)])] :=
    fun e he => by
      rcases List.mem_singleton.mp he with rfl
      exact ⟨_, rfl, by dsimp only; decide⟩
  exact ⟨fun h => absent_const_wild (by decide) (by decide) (by decide) (by decide) hw4 hnoLock _
      (groundNormal_bin_snd (hinv.groundNormal _ h)) h,
    fun tg h => absent_loc_wild hwf (i := 0) (j := 5) (by decide) (by decide) (by decide) hwf0 hw5 hnoTag tg
      (groundNormal_bin_snd (hinv.groundNormal _ h)) h,
    hnd,
    (hEq _).mpr (.inl (by simp [hoSW, hoSWAppFrom, hoSWList])),
    _, _, _, _, _,
    cfg_policy_sound ctx_empty_ok hpolD,
    policy_ax_wl_sound hinv.headsOnly ctx_empty_ok hwlD,
    check_type_in_sound hinv.headsOnly hCtx hlps htyD⟩

/-! ## 6. Positive & Negative Controls -/

/-- Positive control: `lp/init-policy` fires cleanly from `emptyStore` installing `(ff, ff, tt)`. -/
theorem positive_control_init_policy_step {maxNat} :
    ∃ store',
      LeanAdmitStep maxNat emptyStore
        (.app "cmd-init-policy" [.app "ff" [], .app "ff" [], .app "tt" []]) store' ∧
      store' (.app "cfg-policy" [.app "pol-key" [], .app "triple" [.app "ff" [], .app "ff" [], .app "tt" []]]) := by
  let τ : HOSolution := fun k => match k with
    | .vLocal 0 => some (.app "ff" [])
    | .vLocal 1 => some (.app "ff" [])
    | .vLocal 2 => some (.app "tt" [])
    | .vLocal 3 => some (.app "unit" [])
    | .vLocal 4 => some (.app "unit" [])
    | .vLocal 5 => some (.app "unit" [])
    | _ => none
  have hmem : ruleAt lpRulesPart5 61 ∈ lpRules := by
    simp only [lpRules, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (by simp [ruleAt, lpRulesPart5]))))))
  have hwf : solWf (ruleAt lpRulesPart5 61).nlocals 0 τ := by
    intro i hi
    have hi6 : i < 6 := by simpa [ruleAt, lpRulesPart5, PaperRule.nlocals] using hi
    match i with
    | 0 => exact ⟨.app "ff" [], rfl, rfl, rfl, (fun _ hm => nomatch hm), rfl, rfl⟩
    | 1 => exact ⟨.app "ff" [], rfl, rfl, rfl, (fun _ hm => nomatch hm), rfl, rfl⟩
    | 2 => exact ⟨.app "tt" [], rfl, rfl, rfl, (fun _ hm => nomatch hm), rfl, rfl⟩
    | 3 => exact ⟨.app "unit" [], rfl, rfl, rfl, (fun _ hm => nomatch hm), rfl, rfl⟩
    | 4 => exact ⟨.app "unit" [], rfl, rfl, rfl, (fun _ hm => nomatch hm), rfl, rfl⟩
    | 5 => exact ⟨.app "unit" [], rfl, rfl, rfl, (fun _ hm => nomatch hm), rfl, rfl⟩
    | _ + 6 => omega
  have habsDiff : ∀ (h k fn : String) (j : Nat) (bs : List TTerm),
      h ≠ fn → h ≠ "@apply" → h ≠ "@text" → fn ≠ "@apply" → fn ≠ "@text" →
      hoDiffers 0 plainHOState [] (.app h [.app k [], .loc j]) (.app fn bs) = true := by
    intro h k fn j bs hne hna hnt hfna hfnt
    have hneqB : ∀ x y : String, x ≠ y → (x == y) = false := fun x y hxy => by
      cases hc : (x == y)
      · rfl
      · exact (hxy (beq_iff_eq.mp hc)).elim
    have hu1 : hoUnread h [.app k [], .loc j] = false := by
      simp [hoUnread, hneqB h "@text" hnt, hneqB h "@apply" hna]
    have hu2 : hoUnread fn bs = false := by
      simp [hoUnread, hneqB fn "@text" hfnt, hneqB fn "@apply" hfna]
    have hteq : (Term.app h [Term.app k [], Term.loc j] == Term.app fn bs) = false := by
      cases hc : (Term.app h [Term.app k [], Term.loc j] == Term.app fn bs)
      · rfl
      · exact (hne (Term.app.inj ((TCalcSpec.HigherOrder.termBeq_iff _ _).mp hc)).1).elim
    have hsym : (HOSym.app h == HOSym.app fn) = false := by
      cases hc : (HOSym.app h == HOSym.app fn)
      · rfl
      · exact (hne (HOSym.app.inj (beq_iff_eq.mp hc))).elim
    have hfoNe : ∀ as cs : List (FOTerm HOSym),
        (FOTerm.app (HOSym.app h) as == FOTerm.app (HOSym.app fn) cs) = false := fun as cs => by
      change ((HOSym.app h == HOSym.app fn) && _) = false
      rw [hsym]; rfl
    have href : hoNoSolution hoNoSolutionFuel (.app h [.app k [], .loc j]) (.app fn bs) [] = true := by
      unfold hoNoSolution hoNoSolutionFuel
      simp only [hoAbs, hu1, hu2, Bool.false_eq_true, ↓reduceIte, refutedFOAux, hfoNe, hsym, Bool.true_or]
    unfold hoDiffers plainHOState hoEqv hoNoCommonInstance
    simp only [hteq, href, Bool.not_false, Bool.true_and, Bool.true_or, Bool.or_true,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have habsHead : ∀ (h k : String) (j : Nat),
      NatOp.ofName? h = none → h ≠ "Nat.succ" → h ≠ "@apply" → h ≠ "@text" →
      ∀ a, withNatHostRels maxNat emptyStore a →
        hoDiffers 0 plainHOState [] (.app h [.app k [], .loc j]) a = true := by
    intro h k j hnn hns hna hnt a ha
    rcases ha with hf | hn
    · exact hf.elim
    · unfold natHostRel at hn
      split at hn
      · next _ x y => exact habsDiff h k "Nat.succ" j [x, y] hns hna hnt (by decide) (by decide)
      · next _ fn x y z =>
          have hneFn : h ≠ fn := fun he => by subst he; rw [hnn] at hn; exact hn
          have hfnApp : fn ≠ "@apply" := fun he => by subst he; simp [NatOp.ofName?, NatOp.all, NatOp.name] at hn
          have hfnTxt : fn ≠ "@text" := fun he => by subst he; simp [NatOp.ofName?, NatOp.all, NatOp.name] at hn
          exact habsDiff h k fn j [x, y, z] hneFn hna hnt hfnApp hfnTxt
      · exact hn.elim
  refine ⟨updateStore emptyStore [] ((ruleAt lpRulesPart5 61).concls.map (hoSW τ 0)), ?_, ?_⟩
  · refine ⟨ruleAt lpRulesPart5 61, hmem, rfl, 0, τ, hwf, [], ?_, fun _ => Iff.rfl⟩
    refine .cons .read (.cons (.absent ?_) (.cons (.absent ?_) (.cons (.absent ?_) .nil)))
    · intro a ha
      have hw : (ruleAt lpRulesPart5 61).isWild 3 = true := by decide
      have hp : hoSW (hoMaskWilds (ruleAt lpRulesPart5 61).isWild τ) 0
          (.app "cfg-policy" [.app "pol-key" [], .loc 3]) =
          .app "cfg-policy" [.app "pol-key" [], .loc 3] := by
        simp [hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw]
      rw [hp]; exact habsHead "cfg-policy" "pol-key" 3 (by decide) (by decide) (by decide) (by decide) a ha
    · intro a ha
      have hw : (ruleAt lpRulesPart5 61).isWild 4 = true := by decide
      have hp : hoSW (hoMaskWilds (ruleAt lpRulesPart5 61).isWild τ) 0
          (.app "ind-lock" [.app "lock-key" [], .loc 4]) =
          .app "ind-lock" [.app "lock-key" [], .loc 4] := by
        simp [hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw]
      rw [hp]; exact habsHead "ind-lock" "lock-key" 4 (by decide) (by decide) (by decide) (by decide) a ha
    · intro a ha
      have hw : (ruleAt lpRulesPart5 61).isWild 5 = true := by decide
      have hp : hoSW (hoMaskWilds (ruleAt lpRulesPart5 61).isWild τ) 0
          (.app "cfg-policy-sealed" [.app "pol-key" [], .loc 5]) =
          .app "cfg-policy-sealed" [.app "pol-key" [], .loc 5] := by
        simp [hoSW, hoSWAppFrom, hoSWList, hoSWKey, hoMaskWilds, hoTermOfKey, hw]
      rw [hp]; exact habsHead "cfg-policy-sealed" "pol-key" 5 (by decide) (by decide) (by decide) (by decide) a ha
  · exact .inl (by simp [ruleAt, lpRulesPart5, hoSW, hoSWAppFrom, hoSWList, hoSWKey, τ, hoLift])

/-- Negative control: `lp/allow-axiom` is refused before `lp/init-policy`. -/
theorem negative_control_allow_axiom_before_init {maxNat nm store'} :
    ¬ LeanAdmitStep maxNat emptyStore (.app "cmd-allow-axiom" [nm]) store' := by
  intro hs
  rcases hs with ⟨rl, hmem, hkind, _, τ, _, _, hprems, _⟩
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (dsimp only [ruleAt, lpRulesPart5, lpRulesPart6] at hprems
       obtain ⟨_, hcmd, _⟩ := inv_ap_read hprems
       have hc0 := (List.cons.inj hcmd).1
       simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hc0
       exact absurd (Term.app.inj hc0).1 (by decide))
    | skip
  dsimp only [ruleAt, lpRulesPart5] at hprems
  obtain ⟨_, _, q1⟩ := inv_ap_read hprems
  obtain ⟨hpolD, _⟩ := inv_ap_atom (by decide) (by decide) q1
  exact cfg_policy_sound ctx_empty_ok hpolD

/-- Negative control: `lp/allow-axiom` is refused once `cfg-policy-sealed` is set. -/
theorem negative_control_allow_axiom_after_seal {maxNat store nm store'}
    (hinv : StoreTxInv store)
    (hseal : store (.app "cfg-policy-sealed" [.app "pol-key" [], .app "unit" []])) :
    ¬ LeanAdmitStep maxNat store (.app "cmd-allow-axiom" [nm]) store' := by
  intro hs
  rcases hs with ⟨rl, hmem, hkind, _, τ, _, _, hprems, _⟩
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (dsimp only [ruleAt, lpRulesPart5, lpRulesPart6] at hprems
       obtain ⟨_, hcmd, _⟩ := inv_ap_read hprems
       have hc0 := (List.cons.inj hcmd).1
       simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hc0
       exact absurd (Term.app.inj hc0).1 (by decide))
    | skip
  have hw3 : (ruleAt lpRulesPart5 62).isWild 3 = true := by decide
  dsimp only [ruleAt, lpRulesPart5] at hprems hw3
  obtain ⟨_, _, q1⟩ := inv_ap_read hprems
  obtain ⟨_, q2⟩ := inv_ap_atom (by decide) (by decide) q1
  obtain ⟨_, q3⟩ := inv_ap_absent q2
  obtain ⟨hnoSeal, _⟩ := inv_ap_absent q3
  exact absent_const_wild (by decide) (by decide) (by decide) (by decide) hw3 hnoSeal _
    (groundNormal_bin_snd (hinv.groundNormal _ hseal)) hseal

/-- Negative control: `lp/init-policy` cannot overwrite an existing `cfg-policy`. -/
theorem negative_control_reinit_policy_refused {maxNat store p a b c store'}
    (hinv : StoreTxInv store)
    (hp : store (.app "cfg-policy" [.app "pol-key" [], p])) :
    ¬ LeanAdmitStep maxNat store (.app "cmd-init-policy" [a, b, c]) store' := by
  intro hs
  rcases hs with ⟨rl, hmem, hkind, _, τ, _, _, hprems, _⟩
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (dsimp only [ruleAt, lpRulesPart5, lpRulesPart6] at hprems
       obtain ⟨_, hcmd, _⟩ := inv_ap_read hprems
       have hc0 := (List.cons.inj hcmd).1
       simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hc0
       exact absurd (Term.app.inj hc0).1 (by decide))
    | skip
  have hw3 : (ruleAt lpRulesPart5 61).isWild 3 = true := by decide
  dsimp only [ruleAt, lpRulesPart5] at hprems hw3
  obtain ⟨_, _, q1⟩ := inv_ap_read hprems
  obtain ⟨hnoPol, _⟩ := inv_ap_absent q1
  exact absent_const_wild (by decide) (by decide) (by decide) (by decide) hw3 hnoPol p
    (groundNormal_bin_snd (hinv.groundNormal _ hp)) hp

/-- Negative control: `lp/thm` is refused while `ind-lock` is held. -/
theorem negative_control_thm_during_ind_lock_refused {maxNat store nm lps ty val store'}
    {lpsL : List TTerm} (hinv : StoreTxInv store) (hlps : toTList? lps = some lpsL)
    (hlock : store (.app "ind-lock" [.app "lock-key" [], .app "unit" []])) :
    ¬ LeanAdmitStep maxNat store (.app "cmd-thm" [nm, lps, ty, val]) store' := by
  intro hs
  exact (admit_thm_obligations hinv hlps hs).2.1 hlock

/-- Negative control: `lp/thm` refuses re-declaring an already tagged `env-tag` name. -/
theorem negative_control_redeclare_env_tag_refused {maxNat store nm tg lps ty val store'}
    {lpsL : List TTerm} (hinv : StoreTxInv store) (hlps : toTList? lps = some lpsL)
    (htag : store (.app "env-tag" [nm, tg])) :
    ¬ LeanAdmitStep maxNat store (.app "cmd-thm" [nm, lps, ty, val]) store' := by
  intro hs
  exact (admit_thm_obligations hinv hlps hs).2.2.1 tg htag

/-- Negative control: `lp/end-ind` is refused when `ind-lock` is not held. -/
theorem negative_control_end_ind_without_lock_refused {maxNat store tok store'}
    (hnl : ¬ store (.app "ind-lock" [.app "lock-key" [], .app "unit" []])) :
    ¬ LeanAdmitStep maxNat store (.app "cmd-end-ind" [tok]) store' := by
  intro hs
  rcases hs with ⟨rl, hmem, hkind, _, τ, _, _, hprems, _⟩
  rcases admit_rules_exact hmem hkind with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (dsimp only [ruleAt, lpRulesPart5, lpRulesPart6] at hprems
       obtain ⟨_, hcmd, _⟩ := inv_ap_read hprems
       have hc0 := (List.cons.inj hcmd).1
       simp only [hoSW, hoSWAppFrom, String.reduceEq, ↓reduceIte] at hc0
       exact absurd (Term.app.inj hc0).1 (by decide))
    | skip
  dsimp only [ruleAt, lpRulesPart6] at hprems
  obtain ⟨_, _, q1⟩ := inv_ap_read hprems
  obtain ⟨_, _, hlkIn, _⟩ := inv_ap_take q1
  exact hnl hlkIn

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.LeanKernelTx
