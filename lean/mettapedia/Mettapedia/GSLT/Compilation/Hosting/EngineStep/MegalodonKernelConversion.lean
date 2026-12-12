module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers
public import Mettapedia.Languages.Megalodon.JoinConversion

/-!
# Head steps, reduction and conversion of translated kernel terms

The computation judgments of the Megalodon kernel text are read through the translation `toTm`
into the terms of the kernel model:

* `HeadStepOk`: every bind-closed translation of the left side takes one head step (`HeadStep`) to
  a bind-closed translation of the right side;
* `WhnfOk`: when the right side is an implication or a universal, it is the weak head (`WhnfHead`)
  of every bind-closed translation of the left side;
* `ReductOk`: every bind-closed translation of the left side converts (`BetaEtaDeltaConv`) to a
  bind-closed translation of the right side with no more free term variables;
* `ConvOk`: bind-closed translations of the two sides convert.

Each lemma below is the semantic content of one rule of the text's computation part: head steps
(`headStepOk_beta`, `headStepOk_tbeta`, `headStepOk_unfold`, `headStepOk_app`, `headStepOk_tapp`),
weak heads (`whnfOk_imp`, `whnfOk_all`, `whnfOk_tall`, `whnfOk_step`), steps
(`reductOk_of_headStepOk`, `reductOk_eta`, `reductOk_teta` and one lemma per term field), reduction
(`reductOk_refl`, `reductOk_trans`) and conversion (`convOk_join`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelConversion

open TCalcSpec TCalcSpec.HigherOrder
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.PlainConversion
open Mettapedia.Languages.Megalodon.JoinConversion (headStep_reduct)

variable {bp : BasePolicy} {bs : List BKind} {ds gs : List Nat}

/-! ## Reading the translation of each constructor -/

theorem toTm_app_iff {F U : TTerm} {m : Tm} :
    toTm bp bs ds gs (.app "App" [F, U]) = some m ↔
      ∃ f u, toTm bp bs ds gs F = some f ∧ toTm bp bs ds gs U = some u ∧ m = .app f u := by
  constructor
  · intro h
    simp only [toTm] at h
    cases hf : toTm bp bs ds gs F with
    | none => simp [hf] at h
    | some f =>
        cases hu : toTm bp bs ds gs U with
        | none => simp [hf, hu] at h
        | some u =>
            simp only [hf, hu, Option.some.injEq] at h
            exact ⟨f, u, rfl, rfl, h.symm⟩
  · rintro ⟨f, u, hf, hu, rfl⟩
    simp [toTm, hf, hu]

theorem toTm_imp_iff {P Q : TTerm} {m : Tm} :
    toTm bp bs ds gs (.app "Imp" [P, Q]) = some m ↔
      ∃ p q, toTm bp bs ds gs P = some p ∧ toTm bp bs ds gs Q = some q ∧ m = .imp p q := by
  constructor
  · intro h
    simp only [toTm] at h
    cases hp : toTm bp bs ds gs P with
    | none => simp [hp] at h
    | some p =>
        cases hq : toTm bp bs ds gs Q with
        | none => simp [hp, hq] at h
        | some q =>
            simp only [hp, hq, Option.some.injEq] at h
            exact ⟨p, q, rfl, rfl, h.symm⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    simp [toTm, hp, hq]

theorem toTm_lam_iff {A B : TTerm} {m : Tm} :
    toTm bp bs ds gs (.app "Lam" [A, .lam B]) = some m ↔
      ∃ a b, toTp bp bs ds A = some a ∧ toTm bp (.tm :: bs) ds gs B = some b ∧ m = .lam a b := by
  constructor
  · intro h
    simp only [toTm] at h
    cases ha : toTp bp bs ds A with
    | none => simp [ha] at h
    | some a =>
        cases hb : toTm bp (.tm :: bs) ds gs B with
        | none => simp [ha, hb] at h
        | some b =>
            simp only [ha, hb, Option.some.injEq] at h
            exact ⟨a, b, rfl, rfl, h.symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp [toTm, ha, hb]

theorem toTm_all_iff {A B : TTerm} {m : Tm} :
    toTm bp bs ds gs (.app "All" [A, .lam B]) = some m ↔
      ∃ a b, toTp bp bs ds A = some a ∧ toTm bp (.tm :: bs) ds gs B = some b ∧ m = .all a b := by
  constructor
  · intro h
    simp only [toTm] at h
    cases ha : toTp bp bs ds A with
    | none => simp [ha] at h
    | some a =>
        cases hb : toTm bp (.tm :: bs) ds gs B with
        | none => simp [ha, hb] at h
        | some b =>
            simp only [ha, hb, Option.some.injEq] at h
            exact ⟨a, b, rfl, rfl, h.symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    simp [toTm, ha, hb]

theorem toTm_typeApp_iff {F A : TTerm} {m : Tm} :
    toTm bp bs ds gs (.app "TypeApp" [F, A]) = some m ↔
      ∃ f a, toTm bp bs ds gs F = some f ∧ toTp bp bs ds A = some a ∧ m = .typeApp f a := by
  constructor
  · intro h
    simp only [toTm] at h
    cases hf : toTm bp bs ds gs F with
    | none => simp [hf] at h
    | some f =>
        cases ha : toTp bp bs ds A with
        | none => simp [hf, ha] at h
        | some a =>
            simp only [hf, ha, Option.some.injEq] at h
            exact ⟨f, a, rfl, rfl, h.symm⟩
  · rintro ⟨f, a, hf, ha, rfl⟩
    simp [toTm, hf, ha]

theorem toTm_typeLam_iff {B : TTerm} {m : Tm} :
    toTm bp bs ds gs (.app "TypeLam" [.lam B]) = some m ↔
      ∃ b, toTm bp (.tp :: bs) ds gs B = some b ∧ m = .typeLam b := by
  constructor
  · intro h
    simp only [toTm, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    simp [toTm, hb]

theorem toTm_typeAll_iff {B : TTerm} {m : Tm} :
    toTm bp bs ds gs (.app "TypeAll" [.lam B]) = some m ↔
      ∃ b, toTm bp (.tp :: bs) ds gs B = some b ∧ m = .typeAll b := by
  constructor
  · intro h
    simp only [toTm, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    simp [toTm, hb]

/-- A term that translates with no context variables translates the same way in every context. -/
theorem toTm_context_weaken {t : TTerm} {m : Tm} (h : toTm bp bs [] [] t = some m) :
    toTm bp bs ds gs t = some m := by
  have hd := toTm_weaken_append_d bp t bs [] ds [] m h
  have hg := toTm_weaken_append_g bp t bs ([] ++ ds) [] gs m hd
  simpa using hg

/-! ## Lifting a translation under binders -/

/-- A locally closed term that translates under more binders translates under fewer. -/
theorem toTp_some_of_append :
    ∀ (t : TTerm) (pre suf : List BKind) (ds : List Nat) (a : Tp),
      locallyClosed pre.length t = true →
      toTp bp (pre ++ suf) ds t = some a → ∃ a0, toTp bp pre ds t = some a0
  | .bvar i, pre, suf, ds, a, hlc, h => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [toTp, lookupBVar_append_lt .tp pre suf hlc] at h ⊢
      exact ⟨_, h⟩
  | .app f args, pre, suf, ds, a, hlc, h => by
      unfold toTp at h ⊢
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, -⟩ := h
          simp [hp]
      · exact ⟨_, rfl⟩
      · split at h
        · next hok => simp [hok]
        · cases h
      · next x y =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hx : toTp bp (pre ++ suf) ds x <;> cases hy : toTp bp (pre ++ suf) ds y <;> simp_all
          obtain ⟨x0, hx0⟩ := toTp_some_of_append x pre suf ds _ hlc.1 hx
          obtain ⟨y0, hy0⟩ := toTp_some_of_append y pre suf ds _ hlc.2 hy
          simp [hx0, hy0]
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', -⟩ := h
          obtain ⟨b0, hb0⟩ := toTp_some_of_append b (.tp :: pre) suf ds b' hlc hb'
          simp [hb0]
      · cases h
  | .code _, _, _, _, _, _, h | .str _, _, _, _, _, _, h | .name _, _, _, _, _, _, h
  | .var _, _, _, _, _, _, h | .loc _, _, _, _, _, _, h | .fresh _, _, _, _, _, _, h
  | .lam _, _, _, _, _, _, h => by simp [toTp] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-- A locally closed term that translates under more binders translates under fewer. -/
theorem toTm_some_of_append :
    ∀ (t : TTerm) (pre suf : List BKind) (ds gs : List Nat) (m : Tm),
      locallyClosed pre.length t = true →
      toTm bp (pre ++ suf) ds gs t = some m → ∃ m0, toTm bp pre ds gs t = some m0
  | .bvar i, pre, suf, ds, gs, m, hlc, h => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [toTm, lookupBVar_append_lt .tm pre suf hlc] at h ⊢
      exact ⟨_, h⟩
  | .app f args, pre, suf, ds, gs, m, hlc, h => by
      unfold toTm at h ⊢
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, -⟩ := h
          simp [hp]
      · split at h
        · next hok => simp [hok]
        · cases h
      · split at h
        · next hok => simp [hok]
        · cases h
      · next fn u =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ suf) ds gs fn <;> cases hu : toTm bp (pre ++ suf) ds gs u <;>
            simp_all
          obtain ⟨f0, hf0⟩ := toTm_some_of_append fn pre suf ds gs _ hlc.1 hf
          obtain ⟨u0, hu0⟩ := toTm_some_of_append u pre suf ds gs _ hlc.2 hu
          simp [hf0, hu0]
      · next a b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases ha : toTp bp (pre ++ suf) ds a <;> cases hb : toTm bp (.tm :: (pre ++ suf)) ds gs b <;>
            simp_all
          obtain ⟨a0, ha0⟩ := toTp_some_of_append a pre suf ds _ hlc.1 ha
          obtain ⟨b0, hb0⟩ := toTm_some_of_append b (.tm :: pre) suf ds gs _ hlc.2 hb
          simp [ha0, hb0]
      · next p q =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hp : toTm bp (pre ++ suf) ds gs p <;> cases hq : toTm bp (pre ++ suf) ds gs q <;>
            simp_all
          obtain ⟨p0, hp0⟩ := toTm_some_of_append p pre suf ds gs _ hlc.1 hp
          obtain ⟨q0, hq0⟩ := toTm_some_of_append q pre suf ds gs _ hlc.2 hq
          simp [hp0, hq0]
      · next a b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases ha : toTp bp (pre ++ suf) ds a <;> cases hb : toTm bp (.tm :: (pre ++ suf)) ds gs b <;>
            simp_all
          obtain ⟨a0, ha0⟩ := toTp_some_of_append a pre suf ds _ hlc.1 ha
          obtain ⟨b0, hb0⟩ := toTm_some_of_append b (.tm :: pre) suf ds gs _ hlc.2 hb
          simp [ha0, hb0]
      · next fn a =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ suf) ds gs fn <;> cases ha : toTp bp (pre ++ suf) ds a <;>
            simp_all
          obtain ⟨f0, hf0⟩ := toTm_some_of_append fn pre suf ds gs _ hlc.1 hf
          obtain ⟨a0, ha0⟩ := toTp_some_of_append a pre suf ds _ hlc.2 ha
          simp [hf0, ha0]
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', -⟩ := h
          obtain ⟨b0, hb0⟩ := toTm_some_of_append b (.tp :: pre) suf ds gs b' hlc hb'
          simp [hb0]
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', -⟩ := h
          obtain ⟨b0, hb0⟩ := toTm_some_of_append b (.tp :: pre) suf ds gs b' hlc hb'
          simp [hb0]
      · cases h
  | .code _, _, _, _, _, _, _, h | .str _, _, _, _, _, _, _, h
  | .name _, _, _, _, _, _, _, h | .var _, _, _, _, _, _, _, h
  | .loc _, _, _, _, _, _, _, h | .fresh _, _, _, _, _, _, _, h
  | .lam _, _, _, _, _, _, _, h => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-- Under type binders only, the translation of a locally closed term shifts its type variables. -/
theorem toTm_lift_bstack_tpOnly :
    ∀ (t : TTerm) (pre suf : List BKind) (ds gs : List Nat) (m : Tm),
      countKind .tm suf = 0 →
      locallyClosed pre.length t = true →
      toTm bp pre ds gs t = some m →
      toTm bp (pre ++ suf) ds gs t = some (tmTShift (countKind .tp pre) (countKind .tp suf) m)
  | .bvar i, pre, suf, ds, gs, m, _, hlc, h => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [toTm, lookupBVar_append_lt .tm pre suf hlc]
      simp only [toTm, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      simp [hc, tmTShift]
  | .app f args, pre, suf, ds, gs, m, htm0, hlc, h => by
      unfold toTm at h ⊢
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          simp only [hp, Option.map_some, tmTShift, countKind_append, htm0, Nat.add_zero]
      · split at h
        · next hok => cases h; simp [hok, tmTShift]
        · cases h
      · split at h
        · next hok => cases h; simp [hok, tmTShift]
        · cases h
      · next fn u =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp pre ds gs fn <;> cases hu : toTm bp pre ds gs u <;> simp_all
          subst m
          rw [toTm_lift_bstack_tpOnly fn pre suf ds gs _ htm0 hlc.1 hf,
              toTm_lift_bstack_tpOnly u pre suf ds gs _ htm0 hlc.2 hu]
          rfl
      · next a b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases ha : toTp bp pre ds a <;> cases hb : toTm bp (.tm :: pre) ds gs b <;> simp_all
          subst m
          have hta := toTp_lift_bstack bp a pre suf ds _ hlc.1 ha
          have htb := toTm_lift_bstack_tpOnly b (.tm :: pre) suf ds gs _ htm0 hlc.2 hb
          have hc : countKind .tp (.tm :: pre) = countKind .tp pre := by simp [countKind]
          simp only [List.cons_append, hc] at htb
          rw [hta, htb]; rfl
      · next p q =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hp : toTm bp pre ds gs p <;> cases hq : toTm bp pre ds gs q <;> simp_all
          subst m
          rw [toTm_lift_bstack_tpOnly p pre suf ds gs _ htm0 hlc.1 hp,
              toTm_lift_bstack_tpOnly q pre suf ds gs _ htm0 hlc.2 hq]
          rfl
      · next a b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases ha : toTp bp pre ds a <;> cases hb : toTm bp (.tm :: pre) ds gs b <;> simp_all
          subst m
          have hta := toTp_lift_bstack bp a pre suf ds _ hlc.1 ha
          have htb := toTm_lift_bstack_tpOnly b (.tm :: pre) suf ds gs _ htm0 hlc.2 hb
          have hc : countKind .tp (.tm :: pre) = countKind .tp pre := by simp [countKind]
          simp only [List.cons_append, hc] at htb
          rw [hta, htb]; rfl
      · next fn a =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp pre ds gs fn <;> cases ha : toTp bp pre ds a <;> simp_all
          subst m
          have hta := toTp_lift_bstack bp a pre suf ds _ hlc.2 ha
          rw [toTm_lift_bstack_tpOnly fn pre suf ds gs _ htm0 hlc.1 hf, hta]; rfl
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have htb := toTm_lift_bstack_tpOnly b (.tp :: pre) suf ds gs b' htm0 hlc hb'
          have hc : countKind .tp (.tp :: pre) = countKind .tp pre + 1 := by
            simp [countKind]; omega
          simp only [List.cons_append, hc] at htb
          rw [htb]; rfl
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have htb := toTm_lift_bstack_tpOnly b (.tp :: pre) suf ds gs b' htm0 hlc hb'
          have hc : countKind .tp (.tp :: pre) = countKind .tp pre + 1 := by
            simp [countKind]; omega
          simp only [List.cons_append, hc] at htb
          rw [htb]; rfl
      · cases h
  | .code _, _, _, _, _, _, _, _, h | .str _, _, _, _, _, _, _, _, h
  | .name _, _, _, _, _, _, _, _, h | .var _, _, _, _, _, _, _, _, h
  | .loc _, _, _, _, _, _, _, _, h | .fresh _, _, _, _, _, _, _, _, h
  | .lam _, _, _, _, _, _, _, _, h => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-! ## Meanings of the computation judgments -/

variable (bp) in
/-- **One head step between translations.** -/
def HeadStepOk (tt : TermTrie) (M N : TTerm) : Prop :=
  ∀ ds gs m', toTm bp [] ds gs M = some m' → tmBindClosed m' = true →
    ∃ n', toTm bp [] ds gs N = some n' ∧ tmBindClosed n' = true ∧ HeadStep tt m' n'

variable (bp) in
/-- **The weak head of a proposition between translations.** -/
def WhnfOk (tt : TermTrie) (T V : TTerm) : Prop :=
  ∀ ds gs t', toTm bp [] ds gs T = some t' → tmBindClosed t' = true →
    (∀ P Q, V = .app "Imp" [P, Q] →
      ∃ p' q', toTm bp [] ds gs P = some p' ∧ toTm bp [] ds gs Q = some q' ∧
        WhnfHead tt t' (.imp p' q')) ∧
    (∀ A P, V = .app "All" [A, .lam P] →
      ∃ a' p', toTp bp [] ds A = some a' ∧ toTm bp [.tm] ds gs P = some p' ∧
        WhnfHead tt t' (.all a' p')) ∧
    (∀ P, V = .app "TypeAll" [.lam P] →
      ∃ p', toTm bp [.tp] ds gs P = some p' ∧ WhnfHead tt t' (.tall p'))

variable (bp) in
/-- **A step or a reduction between translations**: it converts, keeps the term bind-closed, and frees
no term variable. -/
def ReductOk (tt : TermTrie) (M N : TTerm) : Prop :=
  ∀ ds gs m', toTm bp [] ds gs M = some m' → tmBindClosed m' = true →
    ∃ n', toTm bp [] ds gs N = some n' ∧ tmBindClosed n' = true ∧ tmFv n' ≤ tmFv m' ∧
      BetaEtaDeltaConv (defsOfTermTrie tt) (erase m') (erase n')

variable (bp) in
/-- **Conversion between translations.** -/
def ConvOk (tt : TermTrie) (P Q : TTerm) : Prop :=
  ∀ ds gs p' q', toTm bp [] ds gs P = some p' → toTm bp [] ds gs Q = some q' →
    tmBindClosed p' = true → tmBindClosed q' = true →
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase p') (erase q')

variable (bp) in
/-- A reduction inside the body of a binder of kind `k`, read with the bound variable innermost. -/
def BodyReductOk (tt : TermTrie) (k : BKind) (B C : TTerm) : Prop :=
  ∀ ds gs b', toTm bp [k] ds gs B = some b' → tmBindClosed b' = true →
    ∃ c', toTm bp [k] ds gs C = some c' ∧ tmBindClosed c' = true ∧ tmFv c' ≤ tmFv b' ∧
      BetaEtaDeltaConv (defsOfTermTrie tt) (erase b') (erase c')

variable {tt : TermTrie}

/-! ## Head steps -/

theorem headStepOk_beta (tt : TermTrie) {A B U : TTerm}
    (lcB : locallyClosed 1 B = true) (lcU : locallyClosed 0 U = true) :
    HeadStepOk bp tt (.app "App" [.app "Lam" [A, .lam B], U]) (hoSubst (hoInstMap 0 U) B) := by
  intro ds gs m' hm bc
  obtain ⟨l, u, hl, hu, rfl⟩ := toTm_app_iff.mp hm
  obtain ⟨a, b, -, hb, rfl⟩ := toTm_lam_iff.mp hl
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  have hsub := toTm_subst_tm bp B [] ds gs U u b rfl bc.1 lcB lcU hu hb
  exact ⟨_, hsub, tmBindClosed_inst bc.2 bc.1, .beta (tmInst_iff.mpr rfl)⟩

theorem headStepOk_tbeta (tt : TermTrie) {A B : TTerm}
    (lcB : locallyClosed 1 B = true) (lcA : locallyClosed 0 A = true) :
    HeadStepOk bp tt (.app "TypeApp" [.app "TypeLam" [.lam B], A]) (hoSubst (hoInstMap 0 A) B) := by
  intro ds gs m' hm bc
  obtain ⟨l, a, hl, ha, rfl⟩ := toTm_typeApp_iff.mp hm
  obtain ⟨b, hb, rfl⟩ := toTm_typeLam_iff.mp hl
  have hsub := toTm_subst_tp bp B [] ds gs A a b lcB lcA ha hb
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  exact ⟨_, hsub, by simpa using bc.2, .tbeta (tmTInst_iff.mpr rfl)⟩

theorem headStepOk_unfold (closed : ClosedProtDefs tt) {c B : TTerm} {a : Tp} {b : Tm}
    (ground : isGroundIdx c = true) (body : toTm bp [] [] [] B = some b)
    (get : ttGetFn tt (encName c) = .defn a b) :
    HeadStepOk bp tt (.app "Named" [c]) B := by
  intro ds gs m' hm _
  simp only [toTm, ground, ↓reduceIte, Option.some.injEq] at hm
  subst hm
  exact ⟨b, toTm_context_weaken body, tmBindClosed_of_prot (closed _ _ _ get).2.2, headStep_named get⟩

theorem headStepOk_app {F G : TTerm} (U : TTerm) (step : HeadStepOk bp tt F G) :
    HeadStepOk bp tt (.app "App" [F, U]) (.app "App" [G, U]) := by
  intro ds gs m' hm bc
  obtain ⟨f, u, hf, hu, rfl⟩ := toTm_app_iff.mp hm
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  obtain ⟨g, hg, bcg, st⟩ := step ds gs f hf bc.1
  exact ⟨.app g u, toTm_app_iff.mpr ⟨g, u, hg, hu, rfl⟩, by simp [tmBindClosed, bcg, bc.2], .app st⟩

theorem headStepOk_tapp {F G : TTerm} (A : TTerm) (step : HeadStepOk bp tt F G) :
    HeadStepOk bp tt (.app "TypeApp" [F, A]) (.app "TypeApp" [G, A]) := by
  intro ds gs m' hm bc
  obtain ⟨f, a, hf, ha, rfl⟩ := toTm_typeApp_iff.mp hm
  obtain ⟨g, hg, bcg, st⟩ := step ds gs f hf bc
  exact ⟨.typeApp g a, toTm_typeApp_iff.mpr ⟨g, a, hg, ha, rfl⟩, bcg, .typeApp st⟩

/-! ## Weak heads -/

theorem whnfOk_imp (tt : TermTrie) (P Q : TTerm) :
    WhnfOk bp tt (.app "Imp" [P, Q]) (.app "Imp" [P, Q]) := by
  intro ds gs t' ht _
  obtain ⟨p, q, hp, hq, rfl⟩ := toTm_imp_iff.mp ht
  refine ⟨fun P' Q' same => ?_, fun _ _ same => by simp at same, fun _ same => by simp at same⟩
  simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨p, q, hp, hq, whnfHead_imp_self tt p q⟩

theorem whnfOk_all (tt : TermTrie) (A X : TTerm) :
    WhnfOk bp tt (.app "All" [A, X]) (.app "All" [A, X]) := by
  intro ds gs t' ht _
  refine ⟨fun _ _ same => by simp at same, fun A' B' same => ?_, fun _ same => by simp at same⟩
  simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨a, b, ha, hb, rfl⟩ := toTm_all_iff.mp ht
  exact ⟨a, b, ha, hb, whnfHead_all_self tt a b⟩

theorem whnfOk_tall (tt : TermTrie) (X : TTerm) :
    WhnfOk bp tt (.app "TypeAll" [X]) (.app "TypeAll" [X]) := by
  intro ds gs t' ht _
  refine ⟨fun _ _ same => by simp at same, fun _ _ same => by simp at same, fun B' same => ?_⟩
  simp only [TCalcSpec.Term.app.injEq, List.cons.injEq, and_true, true_and] at same
  subst same
  obtain ⟨b, hb, rfl⟩ := toTm_typeAll_iff.mp ht
  exact ⟨b, hb, whnfHead_typeAll_self tt b⟩

theorem whnfOk_step {M N V : TTerm} (step : HeadStepOk bp tt M N) (whnf : WhnfOk bp tt N V) :
    WhnfOk bp tt M V := by
  intro ds gs m' hm bc
  obtain ⟨n', hn, bcn, st⟩ := step ds gs m' hm bc
  obtain ⟨h1, h2, h3⟩ := whnf ds gs n' hn bcn
  refine ⟨fun P Q same => ?_, fun A P same => ?_, fun P same => ?_⟩
  · obtain ⟨p, q, hp, hq, head⟩ := h1 P Q same
    exact ⟨p, q, hp, hq, whnfHead_expand st head⟩
  · obtain ⟨a, p, ha, hp, head⟩ := h2 A P same
    exact ⟨a, p, ha, hp, whnfHead_expand st head⟩
  · obtain ⟨p, hp, head⟩ := h3 P same
    exact ⟨p, hp, whnfHead_expand st head⟩

/-! ## Steps, reduction and conversion -/

theorem reductOk_of_headStepOk (closed : ClosedProtDefs tt) {M N : TTerm}
    (step : HeadStepOk bp tt M N) : ReductOk bp tt M N := by
  intro ds gs m' hm bc
  obtain ⟨n', hn, _, st⟩ := step ds gs m' hm bc
  obtain ⟨bcn, fv, conv⟩ := headStep_reduct closed st bc
  exact ⟨n', hn, bcn, fv, conv⟩

theorem reductOk_refl (tt : TermTrie) (M : TTerm) : ReductOk bp tt M M :=
  fun _ _ m' hm bc => ⟨m', hm, bc, le_refl _, .refl⟩

theorem reductOk_trans {M N V : TTerm} (one : ReductOk bp tt M N) (two : ReductOk bp tt N V) :
    ReductOk bp tt M V := by
  intro ds gs m' hm bc
  obtain ⟨n', hn, bcn, fvn, c1⟩ := one ds gs m' hm bc
  obtain ⟨v', hv, bcv, fvv, c2⟩ := two ds gs n' hn bcn
  exact ⟨v', hv, bcv, le_trans fvv fvn, .trans c1 c2⟩

/-- **Two terms that reduce to one term are convertible.** -/
theorem convOk_join {A B C : TTerm} (left : ReductOk bp tt A C) (right : ReductOk bp tt B C) :
    ConvOk bp tt A B := by
  intro ds gs a' b' ha hb bca bcb
  obtain ⟨c1, hc1, -, -, conv1⟩ := left ds gs a' ha bca
  obtain ⟨c2, hc2, -, -, conv2⟩ := right ds gs b' hb bcb
  rw [hc1] at hc2
  cases hc2
  exact .trans conv1 (.symm conv2)

theorem reductOk_eta (tt : TermTrie) (A : TTerm) {F : TTerm} (lcF : locallyClosed 0 F = true) :
    ReductOk bp tt (.app "Lam" [A, .lam (.app "App" [F, .bvar 0])]) F := by
  intro ds gs m' hm bc
  obtain ⟨a, body, -, hbody, rfl⟩ := toTm_lam_iff.mp hm
  obtain ⟨f', x, hf', hx, rfl⟩ := toTm_app_iff.mp hbody
  simp only [toTm, lookupBVar, beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hx
  subst hx
  obtain ⟨f, hf⟩ := toTm_some_of_append F [] [.tm] ds gs f' lcF hf'
  have hlift := toTm_lift_bstack_tmOnly bp F [] [.tm] ds gs f rfl lcF hf
  simp only [List.nil_append] at hlift
  rw [hf', show countKind .tm ([] : List BKind) = 0 from rfl,
    show countKind .tm [BKind.tm] = 1 from rfl] at hlift
  cases hlift
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  have bcf : tmBindClosed f = true := tmBindClosed_of_shift bc.1
  refine ⟨f, hf, bcf, ?_, ?_⟩
  · have shift := tmFv_shift_eq 0 1 f
    simp only [tmFv, UNat.toNat_ofNat]
    split at shift <;> omega
  · simp only [erase, erase_shift, UNat.toNat_ofNat]
    exact BetaEtaDeltaConv.eta _

theorem reductOk_teta (tt : TermTrie) {F : TTerm} (lcF : locallyClosed 0 F = true) :
    ReductOk bp tt (.app "TypeLam" [.lam (.app "TypeApp" [F, .bvar 0])]) F := by
  intro ds gs m' hm bc
  obtain ⟨body, hbody, rfl⟩ := toTm_typeLam_iff.mp hm
  obtain ⟨f', x, hf', hx, rfl⟩ := toTm_typeApp_iff.mp hbody
  simp only [toTp, lookupBVar, beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hx
  subst hx
  obtain ⟨f, hf⟩ := toTm_some_of_append F [] [.tp] ds gs f' lcF hf'
  have hlift := toTm_lift_bstack_tpOnly F [] [.tp] ds gs f rfl lcF hf
  simp only [List.nil_append] at hlift
  rw [hf'] at hlift
  cases hlift
  simp only [tmBindClosed, Bool.and_eq_true, tmBindClosed_tshift] at bc
  refine ⟨f, hf, bc.2, by simp [tmFv, tmFv_tshift], ?_⟩
  simp only [erase, countKind, erase_tshift]
  exact BetaEtaDeltaConv.teta _

/-! ## Steps inside term fields -/

theorem reductOk_appFn {F G : TTerm} (U : TTerm) (step : ReductOk bp tt F G) :
    ReductOk bp tt (.app "App" [F, U]) (.app "App" [G, U]) := by
  intro ds gs m' hm bc
  obtain ⟨f, u, hf, hu, rfl⟩ := toTm_app_iff.mp hm
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  obtain ⟨g, hg, bcg, fv, conv⟩ := step ds gs f hf bc.1
  refine ⟨.app g u, toTm_app_iff.mpr ⟨g, u, hg, hu, rfl⟩, by simp [tmBindClosed, bcg, bc.2], ?_, ?_⟩
  · simp only [tmFv]
    exact max_le_max fv le_rfl
  · simp only [erase]
    exact BetaEtaDeltaConv.appL conv

theorem reductOk_appArg (F : TTerm) {U V : TTerm} (step : ReductOk bp tt U V) :
    ReductOk bp tt (.app "App" [F, U]) (.app "App" [F, V]) := by
  intro ds gs m' hm bc
  obtain ⟨f, u, hf, hu, rfl⟩ := toTm_app_iff.mp hm
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  obtain ⟨v, hv, bcv, fv, conv⟩ := step ds gs u hu bc.2
  refine ⟨.app f v, toTm_app_iff.mpr ⟨f, v, hf, hv, rfl⟩, by simp [tmBindClosed, bc.1, bcv], ?_, ?_⟩
  · simp only [tmFv]
    exact max_le_max le_rfl fv
  · simp only [erase]
    exact BetaEtaDeltaConv.appR conv

theorem reductOk_impL {P R : TTerm} (Q : TTerm) (step : ReductOk bp tt P R) :
    ReductOk bp tt (.app "Imp" [P, Q]) (.app "Imp" [R, Q]) := by
  intro ds gs m' hm bc
  obtain ⟨p, q, hp, hq, rfl⟩ := toTm_imp_iff.mp hm
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  obtain ⟨r, hr, bcr, fv, conv⟩ := step ds gs p hp bc.1
  refine ⟨.imp r q, toTm_imp_iff.mpr ⟨r, q, hr, hq, rfl⟩, by simp [tmBindClosed, bcr, bc.2], ?_, ?_⟩
  · simp only [tmFv]
    exact max_le_max fv le_rfl
  · simp only [erase]
    exact BetaEtaDeltaConv.impL conv

theorem reductOk_impR (P : TTerm) {Q R : TTerm} (step : ReductOk bp tt Q R) :
    ReductOk bp tt (.app "Imp" [P, Q]) (.app "Imp" [P, R]) := by
  intro ds gs m' hm bc
  obtain ⟨p, q, hp, hq, rfl⟩ := toTm_imp_iff.mp hm
  simp only [tmBindClosed, Bool.and_eq_true] at bc
  obtain ⟨r, hr, bcr, fv, conv⟩ := step ds gs q hq bc.2
  refine ⟨.imp p r, toTm_imp_iff.mpr ⟨p, r, hp, hr, rfl⟩, by simp [tmBindClosed, bc.1, bcr], ?_, ?_⟩
  · simp only [tmFv]
    exact max_le_max le_rfl fv
  · simp only [erase]
    exact BetaEtaDeltaConv.impR conv

theorem reductOk_tapp {F G : TTerm} (A : TTerm) (step : ReductOk bp tt F G) :
    ReductOk bp tt (.app "TypeApp" [F, A]) (.app "TypeApp" [G, A]) := by
  intro ds gs m' hm bc
  obtain ⟨f, a, hf, ha, rfl⟩ := toTm_typeApp_iff.mp hm
  obtain ⟨g, hg, bcg, fv, conv⟩ := step ds gs f hf bc
  refine ⟨.typeApp g a, toTm_typeApp_iff.mpr ⟨g, a, hg, ha, rfl⟩, bcg, fv, ?_⟩
  simp only [erase]
  exact BetaEtaDeltaConv.typeApp conv

theorem reductOk_lam (A : TTerm) {B C : TTerm} (body : BodyReductOk bp tt .tm B C) :
    ReductOk bp tt (.app "Lam" [A, .lam B]) (.app "Lam" [A, .lam C]) := by
  intro ds gs m' hm bc
  obtain ⟨a, b, ha, hb, rfl⟩ := toTm_lam_iff.mp hm
  obtain ⟨c, hc, bcc, fv, conv⟩ := body ds gs b hb bc
  refine ⟨.lam a c, toTm_lam_iff.mpr ⟨a, c, ha, hc, rfl⟩, bcc, ?_, ?_⟩
  · simp only [tmFv]
    omega
  · simp only [erase]
    exact BetaEtaDeltaConv.lam conv

theorem reductOk_all (A : TTerm) {B C : TTerm} (body : BodyReductOk bp tt .tm B C) :
    ReductOk bp tt (.app "All" [A, .lam B]) (.app "All" [A, .lam C]) := by
  intro ds gs m' hm bc
  obtain ⟨a, b, ha, hb, rfl⟩ := toTm_all_iff.mp hm
  obtain ⟨c, hc, bcc, fv, conv⟩ := body ds gs b hb bc
  refine ⟨.all a c, toTm_all_iff.mpr ⟨a, c, ha, hc, rfl⟩, bcc, ?_, ?_⟩
  · simp only [tmFv]
    omega
  · simp only [erase]
    exact BetaEtaDeltaConv.all conv

theorem reductOk_typeLam {B C : TTerm} (body : BodyReductOk bp tt .tp B C) :
    ReductOk bp tt (.app "TypeLam" [.lam B]) (.app "TypeLam" [.lam C]) := by
  intro ds gs m' hm bc
  obtain ⟨b, hb, rfl⟩ := toTm_typeLam_iff.mp hm
  simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at bc
  obtain ⟨c, hc, bcc, fv, conv⟩ := body ds gs b hb bc.2
  refine ⟨.typeLam c, toTm_typeLam_iff.mpr ⟨c, hc, rfl⟩, ?_, by simpa [tmFv] using fv, ?_⟩
  · simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by omega, bcc⟩
  · simp only [erase]
    exact BetaEtaDeltaConv.typeLam conv

theorem reductOk_typeAll {B C : TTerm} (body : BodyReductOk bp tt .tp B C) :
    ReductOk bp tt (.app "TypeAll" [.lam B]) (.app "TypeAll" [.lam C]) := by
  intro ds gs m' hm bc
  obtain ⟨b, hb, rfl⟩ := toTm_typeAll_iff.mp hm
  simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at bc
  obtain ⟨c, hc, bcc, fv, conv⟩ := body ds gs b hb bc.2
  refine ⟨.typeAll c, toTm_typeAll_iff.mpr ⟨c, hc, rfl⟩, ?_, by simpa [tmFv] using fv, ?_⟩
  · simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq]
    exact ⟨by omega, bcc⟩
  · simp only [erase]
    exact BetaEtaDeltaConv.typeAll conv

/-- **A reduction of opened bodies is a reduction inside the binder**: a body opened at fresh names
reduces wherever the binder is read. -/
theorem bodyReductOk_of_opened (k0 : BKind) {B C : TTerm}
    (lcB : locallyClosed 1 B = true) (lcC : locallyClosed 1 C = true)
    (opened : ∀ avoid : List Nat, ∃ k, k ∉ avoid ∧ k ∉ namesOf B ∧ k ∉ namesOf C ∧
      ReductOk bp tt (hoSubst (hoInstMap 0 (freshAtom k)) B) (hoSubst (hoInstMap 0 (freshAtom k)) C)) :
    BodyReductOk bp tt k0 B C := by
  intro ds gs b' hb bc
  obtain ⟨k, hk, hkB, hkC, red⟩ := opened (ds ++ gs)
  have hkd : k ∉ ds := fun h => hk (List.mem_append_left _ h)
  have hkg : k ∉ gs := fun h => hk (List.mem_append_right _ h)
  have oB := toTm_open bp B k0 [] ds gs k lcB hkB hkd hkg
  have oC := toTm_open bp C k0 [] ds gs k lcC hkC hkd hkg
  obtain ⟨c', hc, bcc, fvc, conv⟩ := red _ _ b' (oB.trans hb) bc
  exact ⟨c', oC.symm.trans hc, bcc, fvc, conv⟩

/-! ## Slots of rule instances -/

theorem not_mem_of_namesBelow {bound k : Nat} {t : TTerm} (hb : namesBelow bound t) (hk : bound ≤ k) :
    k ∉ namesOf t :=
  fun hm => absurd (hb k hm) (by omega)

mutual
theorem hoClosedAt_eq_locallyClosed : ∀ (d : Nat) (t : TTerm), hoClosedAt d t = locallyClosed d t
  | _, .bvar _ => rfl
  | d, .lam b => by
      simp only [hoClosedAt, locallyClosed]
      exact hoClosedAt_eq_locallyClosed (d + 1) b
  | d, .app _ args => by
      simp only [hoClosedAt, locallyClosed]
      exact hoClosedAtList_eq_locallyClosedList d args
  | _, .code _ | _, .str _ | _, .name _ | _, .var _ | _, .loc _ | _, .fresh _ => rfl
theorem hoClosedAtList_eq_locallyClosedList :
    ∀ (d : Nat) (ts : List TTerm), hoClosedAtList d ts = locallyClosedList d ts
  | _, [] => rfl
  | d, t :: ts => by
      simp only [hoClosedAtList, locallyClosedList]
      rw [hoClosedAt_eq_locallyClosed d t, hoClosedAtList_eq_locallyClosedList d ts]
end

/-- Below one binder, an ordinary constructor applied to a closed slot value and the bound variable. -/
theorem hoSW_lam_slot_bvar {τ : HOSolution} {i : Nat} {v : TTerm} (f : String)
    (hv : τ (.vLocal i) = some v) (lc : locallyClosed 0 v = true) (other : f ≠ "@apply") :
    hoSW τ 0 (.lam (.app f [.loc i, .bvar 0])) = .lam (.app f [v, .bvar 0]) := by
  have closed : hoClosedAt 0 v = true := by rw [hoClosedAt_eq_locallyClosed]; exact lc
  simp [hoSW, hoSWList, hoSWAppFrom, other, hoSWKey, hv, TCalcSpec.Theory.hoLift_closed 1 closed]

/-- The slot of an abstraction read through a solution: an abstraction value, or a written
application that no translation reads. -/
theorem hoSW_lam_slot (τ : HOSolution) {i : Nat} {v : TTerm} (hv : τ (.vLocal i) = some v) :
    (∃ B, v = .lam B ∧ hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0])) = .lam B) ∨
    (∃ w, hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0])) = .lam (.app "@apply" [w, .bvar 0])) := by
  cases v with
  | lam B => exact .inl ⟨B, rfl, hoSW_eta_lam hv⟩
  | app f args =>
      exact .inr ⟨hoLift 1 (.app f args), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩
  | code n =>
      exact .inr ⟨hoLift 1 (.code n), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩
  | str n =>
      exact .inr ⟨hoLift 1 (.str n), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩
  | name n =>
      exact .inr ⟨hoLift 1 (.name n), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩
  | var n =>
      exact .inr ⟨hoLift 1 (.var n), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩
  | loc n =>
      exact .inr ⟨hoLift 1 (.loc n), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩
  | fresh n =>
      exact .inr ⟨hoLift 1 (.fresh n), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩
  | bvar n =>
      exact .inr ⟨hoLift 1 (.bvar n), by simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, hv, hoPeel]⟩

/-- A slot applied to a fresh atom, read through the solution extended by the atom. -/
theorem hoSW_open_slot {τ : HOSolution} {i k : Nat} {B : TTerm} (hi : i ≠ 0)
    (hv : τ (.vLocal i) = some (.lam B)) :
    hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc i, .loc 0]) =
      hoSubst (hoInstMap 0 (freshAtom k)) B := by
  have hv' : updLoc τ 0 (freshAtom k) (.vLocal i) = some (.lam B) := by
    rw [hoSW_loc_upd_ne hi]; exact hv
  rw [hoSW_beta1 hv', hoSW_loc_upd_eq]
  exact hoSubst_congr (fun j => (hoInstMap_zero _ j).symm) B

/-- **A congruence rule under a binder**, read through the solution of its two body slots: the
premise at fresh atoms gives the reduction inside the binder. -/
theorem reductOk_binder {τ : HOSolution} {bound : Nat} {L : List Nat} {i j : Nat} {vb vc : TTerm}
    (k0 : BKind) (wrap : TTerm → TTerm)
    (wrapRead : ∀ {X : TTerm} {ds gs : List Nat} {m : Tm}, toTm bp [] ds gs (wrap X) = some m →
      tmBindClosed m = true →
      ∃ B b, X = .lam B ∧ toTm bp [k0] ds gs B = some b ∧ tmBindClosed b = true)
    (frame : ∀ {B C : TTerm}, BodyReductOk bp tt k0 B C → ReductOk bp tt (wrap (.lam B)) (wrap (.lam C)))
    (hi : τ (.vLocal i) = some vb) (hj : τ (.vLocal j) = some vc) (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (lci : locallyClosed 0 vb = true) (lcj : locallyClosed 0 vc = true)
    (nbi : namesBelow bound vb) (nbj : namesBelow bound vc)
    (prem : ∀ k, bound ≤ k → k ∉ L → ReductOk bp tt
      (hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc i, .loc 0]))
      (hoSW (updLoc τ 0 (freshAtom k)) 0 (.app "@apply" [.loc j, .loc 0]))) :
    ReductOk bp tt (wrap (hoSW τ 0 (.lam (.app "@apply" [.loc i, .bvar 0]))))
      (wrap (hoSW τ 0 (.lam (.app "@apply" [.loc j, .bvar 0])))) := by
  intro ds gs m' hm bc
  obtain ⟨B0, b, same, hb, bcb⟩ := wrapRead hm bc
  -- the input slot holds an abstraction
  obtain ⟨B, rfl, slotB⟩ | ⟨w, slotB⟩ := hoSW_lam_slot τ hi
  swap
  · rw [slotB] at same
    cases same
    rw [toTm_apply_none] at hb
    cases hb
  rw [slotB] at same hm
  simp only [TCalcSpec.Term.lam.injEq] at same
  subst same
  -- the output slot holds an abstraction: the premise reads it at a fresh atom
  let k := freshAbove bound (L ++ ds ++ gs)
  have hbk : bound ≤ k := le_freshAbove _ _
  have hna := not_mem_freshAbove bound (L ++ ds ++ gs)
  have hkL : k ∉ L := fun h => hna (List.mem_append_left _ (List.mem_append_left _ h))
  have hkd : k ∉ ds := fun h => hna (List.mem_append_left _ (List.mem_append_right _ h))
  have hkg : k ∉ gs := fun h => hna (List.mem_append_right _ h)
  have hkB : k ∉ namesOf B := not_mem_of_namesBelow nbi hbk
  have oB := toTm_open bp B k0 [] ds gs k lci hkB hkd hkg
  obtain ⟨c'', hc'', -, -, -⟩ := prem k hbk hkL _ _ b
    ((by rw [hoSW_open_slot hi0 hi]; exact oB.trans hb)) bcb
  obtain ⟨C, rfl, -⟩ := hoSW_apply1_lam_of_toTm
    (by rw [hoSW_loc_upd_ne hj0]; exact hj) hc''
  rw [hoSW_eta_lam hj]
  refine frame (bodyReductOk_of_opened k0 lci lcj fun avoid => ?_) ds gs m' hm bc
  let k' := freshAbove bound (L ++ avoid)
  have hbk' : bound ≤ k' := le_freshAbove _ _
  have hna' := not_mem_freshAbove bound (L ++ avoid)
  refine ⟨k', fun h => hna' (List.mem_append_right _ h), not_mem_of_namesBelow nbi hbk',
    not_mem_of_namesBelow nbj hbk', ?_⟩
  have := prem k' hbk' (fun h => hna' (List.mem_append_left _ h))
  rwa [hoSW_open_slot hi0 hi, hoSW_open_slot hj0 hj] at this

theorem lam_read {A X : TTerm} {m : Tm} (h : toTm bp [] ds gs (.app "Lam" [A, X]) = some m)
    (bc : tmBindClosed m = true) :
    ∃ B b, X = .lam B ∧ toTm bp [.tm] ds gs B = some b ∧ tmBindClosed b = true := by
  cases X with
  | lam B =>
      obtain ⟨a, b, -, hb, rfl⟩ := toTm_lam_iff.mp h
      exact ⟨B, b, rfl, hb, bc⟩
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ => simp [toTm] at h

theorem all_read {A X : TTerm} {m : Tm} (h : toTm bp [] ds gs (.app "All" [A, X]) = some m)
    (bc : tmBindClosed m = true) :
    ∃ B b, X = .lam B ∧ toTm bp [.tm] ds gs B = some b ∧ tmBindClosed b = true := by
  cases X with
  | lam B =>
      obtain ⟨a, b, -, hb, rfl⟩ := toTm_all_iff.mp h
      exact ⟨B, b, rfl, hb, bc⟩
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ => simp [toTm] at h

theorem typeLam_read {X : TTerm} {m : Tm} (h : toTm bp [] ds gs (.app "TypeLam" [X]) = some m)
    (bc : tmBindClosed m = true) :
    ∃ B b, X = .lam B ∧ toTm bp [.tp] ds gs B = some b ∧ tmBindClosed b = true := by
  cases X with
  | lam B =>
      obtain ⟨b, hb, rfl⟩ := toTm_typeLam_iff.mp h
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      exact ⟨B, b, rfl, hb, bc.2⟩
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ => simp [toTm] at h

theorem typeAll_read {X : TTerm} {m : Tm} (h : toTm bp [] ds gs (.app "TypeAll" [X]) = some m)
    (bc : tmBindClosed m = true) :
    ∃ B b, X = .lam B ∧ toTm bp [.tp] ds gs B = some b ∧ tmBindClosed b = true := by
  cases X with
  | lam B =>
      obtain ⟨b, hb, rfl⟩ := toTm_typeAll_iff.mp h
      simp only [tmBindClosed, Bool.and_eq_true] at bc
      exact ⟨B, b, rfl, hb, bc.2⟩
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ => simp [toTm] at h

/-! ## Axiom audit -/

#print axioms headStepOk_beta
#print axioms headStepOk_tbeta
#print axioms headStepOk_unfold
#print axioms whnfOk_step
#print axioms reductOk_eta
#print axioms reductOk_teta
#print axioms convOk_join
#print axioms bodyReductOk_of_opened
#print axioms reductOk_binder

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelConversion
