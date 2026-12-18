module

public import Mettapedia.Languages.Lean.ConLecheModel.EqKernel

/-!
# Safe lean4lean environments are consistent in `ConLeche.SetModel`

`SafeVEnv` builds environments from the empty one by definitions, opaques, examples, the
quotient, the standard axioms `propext`, `Quot.sound` and `Classical.choice`, and inductive blocks
whose model obligation is met. The quotient and `propext` are admitted over `Eq` installed as
Lean's kernel asks (`EqKernelInstalled`), which makes `Eq` equality in every model of the
environment (`EqKernelInstalled.eqStandard`), so no invariant carries `Eq`'s reading. The
quotient's reading is keyed on its computation rule (`QuotInstalledV`), which only the quotient's
declaration registers: no rule of a block is it (`quotDefEq_not_mem_rules`), and no unfolding of a
definition is (`quotDefEq_ne_toDefEq`).

Every safe environment is ordered and has a model, reading the quotient as the standard quotient
once its computation rule is registered (`SafeVEnv.ordered_and_model`); so no safe environment
proves `∀ (p : Prop), p` (`SafeVEnv.consistent`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche
open ConLeche.SetTheory
open ConLeche.SetModel

universe u

namespace VModel

variable {V : Type u} [SetTheory V]

/-- **The quotient installed by its declaration**: `Eq` installed as the kernel asks, the
quotient's four constants at their types, and its computation rule registered. -/
def QuotInstalledV (env : VEnv) : Prop :=
  EqKernelInstalled env ∧ env.constants ``Quot = some quotConst ∧
    env.constants ``Quot.mk = some quotMkConst ∧ env.constants ``Quot.lift = some quotLiftConst ∧
    env.constants ``Quot.ind = some quotIndConst ∧ env.defeqs quotDefEq

theorem QuotInstalledV.mono {env env' : VEnv} (hle : env ≤ env') (h : QuotInstalledV env) :
    QuotInstalledV env' :=
  ⟨h.1.mono hle, hle.constants h.2.1, hle.constants h.2.2.1, hle.constants h.2.2.2.1,
    hle.constants h.2.2.2.2.1, hle.defeqs h.2.2.2.2.2⟩

/-- The quotient's type and constructor read as the standard quotient. -/
def QuotStandard (M : VModel V) : Prop :=
  (∀ u, M.const ``Quot [u] = quotVal [u]) ∧ (∀ u, M.const ``Quot.mk [u] = quotMkVal [u])

/-- A term's body under its outer abstractions. -/
def lamBody : VExpr → VExpr
  | .lam _ b => lamBody b
  | e => e

/-- The head of an application spine. -/
def appHead : VExpr → VExpr
  | .app f _ => appHead f
  | e => e

theorem lamBody_lamTel : ∀ (bs : List VExpr) (b : VExpr),
    lamBody (VExpr.lamTel bs b) = lamBody b
  | [], _ => rfl
  | _ :: bs, b => lamBody_lamTel bs b

theorem appHead_appN : ∀ (f : VExpr) (as : List VExpr), appHead (VExpr.appN f as) = appHead f
  | _, [] => rfl
  | f, a :: as => (appHead_appN (.app f a) as).trans rfl

theorem quotDefEq_head : appHead (lamBody quotDefEq.lhs) = .const ``Quot.lift [.param 0, .param 1] :=
  rfl

theorem string_rec_ne_lift (s : String) : "rec_" ++ s ≠ "lift" := by
  intro h
  have := congrArg String.toList h
  simp at this

/-- **Only the quotient's declaration registers its computation rule**: no computation or η rule
of a block is it. -/
theorem quotDefEq_not_mem_rules (decl : VInductDecl) :
    quotDefEq ∉ decl.iotaRules ++ decl.etaRules := by
  intro hmem
  rcases List.mem_append.1 hmem with h | h
  · unfold VInductDecl.iotaRules at h
    obtain ⟨m, _, hm⟩ := List.mem_mapIdx.1 h
    have hh := congrArg (fun df : VDefEq => appHead (lamBody df.lhs)) hm
    simp only [VInductDecl.iotaRule, lamBody_lamTel, quotDefEq_head] at hh
    simp only [lamBody, appHead, appHead_appN, VInductDecl.recHead, VInductDecl.recConst] at hh
    unfold VInductDecl.recNameOf at hh
    split at hh
    · simp only [recName, VExpr.const.injEq] at hh
      exact absurd (Lean.Name.str.inj hh.1).2 (by decide)
    · simp only [VExpr.const.injEq] at hh
      exact string_rec_ne_lift _ (Lean.Name.str.inj hh.1).2
  · unfold VInductDecl.etaRules at h
    split at h
    · obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 h
      cases hc : decl.structCtor d with
      | none => rw [hc] at hd; cases hd
      | some c =>
        rw [hc, Option.map_some, Option.some.injEq] at hd
        have hh := congrArg (fun df : VDefEq => lamBody df.lhs) hd
        simp only [VInductDecl.etaRule, lamBody_lamTel, lamBody] at hh
        exact absurd hh (by decide)
    · cases h

/-- No unfolding of a definition is the quotient's computation rule. -/
theorem quotDefEq_ne_toDefEq (ci : VDefVal) : quotDefEq ≠ ci.toDefEq := by
  intro h
  have hh := congrArg (fun df : VDefEq => lamBody df.lhs) h
  obtain ⟨f, a, hfa⟩ : ∃ f a, lamBody quotDefEq.lhs = .app f a := ⟨_, _, rfl⟩
  simp only [VDefVal.toDefEq, lamBody, hfa] at hh
  cases hh

/-- Reserved names owned by `Eq`'s and the quotient's admission (so user definitions/axioms
cannot spoof `Eq`, `Quot`, or `Quot.mk` — matching Lean's kernel reservation check). -/
def NotReserved (n : Lean.Name) : Prop :=
  n ≠ ``Eq ∧ n ≠ ``Quot ∧ n ≠ ``Quot.mk

/-- Safe environment formation (empty, `def`, `opaque`, `example`, the quotient, `propext`,
`Quot.sound`, `Classical.choice`, and model-extending inductive blocks). The quotient and
`propext` ask for `Eq` installed as Lean's kernel asks (`EqKernelInstalled`), and `Quot.sound`
asks for the quotient installed by its declaration (`QuotInstalledV`). A block's obligation keeps
the quotient's reading only once its computation rule is registered. -/
inductive SafeVEnv (V : Type u) [SetTheory V] : VEnv → Prop where
  | empty : SafeVEnv V VEnv.empty
  | def_ {env env' : VEnv} {ci : VDefVal} :
      SafeVEnv V env → NotReserved ci.name → ci.WF env →
      env.addConst ci.name ci.toVConstant = some env' →
      SafeVEnv V (env'.addDefEq ci.toDefEq)
  | opaque_ {env env' : VEnv} {ci : VDefVal} :
      SafeVEnv V env → NotReserved ci.name → ci.WF env →
      env.addConst ci.name ci.toVConstant = some env' →
      SafeVEnv V env'
  | example_ {env : VEnv} {ci : VDefVal} :
      SafeVEnv V env → ci.WF env → SafeVEnv V env
  | quot_ {env env' : VEnv} :
      SafeVEnv V env → EqKernelInstalled env → env.addQuot = some env' → SafeVEnv V env'
  | propext_ {env env' : VEnv} {name : Lean.Name} :
      SafeVEnv V env → NotReserved name → EqKernelInstalled env → propextConst.WF env →
      env.addConst name propextConst = some env' → SafeVEnv V env'
  | quotSound_ {env env' : VEnv} :
      SafeVEnv V env → QuotInstalledV env → quotSoundConst.WF env →
      env.addConst ``Quot.sound quotSoundConst = some env' → SafeVEnv V env'
  | choice_ {env env' : VEnv} {name : Lean.Name} :
      SafeVEnv V env → NotReserved name → classicalChoiceConst.WF env →
      env.addConst name classicalChoiceConst = some env' → SafeVEnv V env'
  | induct_ {env env' : VEnv} {decl : VInductDecl} :
      SafeVEnv V env → decl.WF env → env.addInduct decl = some env' →
      (∀ M : VModel V, M.Models env → (QuotInstalledV env → QuotStandard M) →
        ∃ M' : VModel V, M'.Models env' ∧ (QuotInstalledV env' → QuotStandard M')) →
      SafeVEnv V env'

/-- The quotient's law and its reading survive an extension that registers no new copy of the
law, under a model agreeing with the old one on the old constants. -/
private theorem preserve_quot {M M' : VModel V} {env env' : VEnv} (hle : env ≤ env')
    (hq : env'.defeqs quotDefEq → env.defeqs quotDefEq)
    (hpres : ∀ c ls, env.contains c → M'.const c ls = M.const c ls)
    (hI : env.defeqs quotDefEq → QuotInstalledV env ∧ QuotStandard M) :
    env'.defeqs quotDefEq → QuotInstalledV env' ∧ QuotStandard M' := by
  intro h'
  obtain ⟨hqi, hqv, hmkv⟩ := hI (hq h')
  exact ⟨hqi.mono hle, fun u => (hpres _ _ ⟨_, hqi.2.1⟩).trans (hqv u),
    fun u => (hpres _ _ ⟨_, hqi.2.2.1⟩).trans (hmkv u)⟩

private theorem addConst_defeqs {env env' : VEnv} {n : Lean.Name} {ci : VConstant}
    (h : env.addConst n ci = some env') : env'.defeqs = env.defeqs := by
  unfold VEnv.addConst at h
  split at h <;> cases h
  rfl

private theorem addInduct_le {env env' : VEnv} {decl : VInductDecl}
    (h : env.addInduct decl = some env') : env ≤ env' := by
  unfold VEnv.addInduct at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := h
  exact ((VEnv.addConstList_le hT).trans ((VEnv.addConstList_le hC).trans
    (VEnv.addConstList_le hR))).trans VEnv.foldl_addDefEq_le

private theorem foldl_addDefEq_cases : ∀ {env : VEnv} {dfs : List VDefEq} {d : VDefEq},
    (dfs.foldl VEnv.addDefEq env).defeqs d → env.defeqs d ∨ d ∈ dfs
  | _, [], _, h => Or.inl h
  | env, df :: dfs, d, h => by
    rcases foldl_addDefEq_cases (env := env.addDefEq df) h with h | h
    · rcases h with rfl | h
      · exact Or.inr List.mem_cons_self
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem addConstList_defeqs : ∀ {env env' : VEnv} {cs : List (Lean.Name × VConstant)},
    env.addConstList cs = some env' → env'.defeqs = env.defeqs
  | _, _, [], h => by cases h; rfl
  | env, env', c :: cs, h => by
    simp only [VEnv.addConstList, List.foldlM_cons] at h
    cases h1 : env.addConst c.1 c.2 with
    | none => rw [h1] at h; cases h
    | some env1 =>
      rw [h1] at h
      exact (addConstList_defeqs h).trans (addConst_defeqs h1)

/-- A block registers no copy of the quotient's law. -/
private theorem addInduct_quotDefEq {env env' : VEnv} {decl : VInductDecl}
    (h : env.addInduct decl = some env') (hq : env'.defeqs quotDefEq) : env.defeqs quotDefEq := by
  unfold VEnv.addInduct at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := h
  rcases foldl_addDefEq_cases hq with h | h
  · rwa [addConstList_defeqs hR, addConstList_defeqs hC, addConstList_defeqs hT] at h
  · exact absurd h (quotDefEq_not_mem_rules decl)

/-- The quotient's declaration installs it. -/
private theorem addQuot_installed {env env' : VEnv} (hed : EqKernelInstalled env)
    (hadd : env.addQuot = some env') : QuotInstalledV env' ∧ env ≤ env' := by
  unfold VEnv.addQuot at hadd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hadd
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, rfl⟩ := hadd
  have l1 := VEnv.addConst_le h1
  have l2 := VEnv.addConst_le h2
  have l3 := VEnv.addConst_le h3
  have l4 := VEnv.addConst_le h4
  have l5 : e4 ≤ e4.addDefEq quotDefEq := ⟨id, Or.inr⟩
  have hle : env ≤ e4.addDefEq quotDefEq := l1.trans (l2.trans (l3.trans (l4.trans l5)))
  refine ⟨⟨hed.mono hle,
    (l2.trans (l3.trans (l4.trans l5))).constants (VEnv.addConst_self h1),
    (l3.trans (l4.trans l5)).constants (VEnv.addConst_self h2),
    (l4.trans l5).constants (VEnv.addConst_self h3),
    l5.constants (VEnv.addConst_self h4), Or.inl rfl⟩, hle⟩

private theorem SafeVEnv.ordered_and_model_aux {env : VEnv} (hs : SafeVEnv V env) :
    env.Ordered ∧ ∃ M : VModel V, M.Models env ∧
      (env.defeqs quotDefEq → QuotInstalledV env ∧ QuotStandard M) := by
  induction hs with
  | empty => exact ⟨.empty, VModel.empty, Models.empty, fun h => h.elim⟩
  | @def_ env env' ci _ hnr hwf hadd ih =>
    obtain ⟨ho, M, hm, hI⟩ := ih
    obtain ⟨M', hm', hpres⟩ := hm.extend_def ho hwf hadd
    have hty : ci.toVConstant.WF env := hwf.isType ho (show OnCtx [] _ from trivial)
    have ho1 : env'.Ordered := .const ho hty hadd
    have hle : env ≤ env' := VEnv.addConst_le hadd
    have ho2 : (env'.addDefEq ci.toDefEq).Ordered := by
      have hds := VEnv.addDefEqs_ordered (cis := [ci]) ho1
        (fun c hc => by cases hc with | head => exact VEnv.addConst_self hadd | tail _ h => cases h)
        (fun c hc => by cases hc with | head => exact hwf.mono hle | tail _ h => cases h)
      exact hds
    refine ⟨ho2, M', hm', preserve_quot (hle.trans ⟨id, Or.inr⟩) (fun h => ?_) hpres hI⟩
    rcases h with h | h
    · exact absurd h (quotDefEq_ne_toDefEq ci)
    · rwa [addConst_defeqs hadd] at h
  | opaque_ _ hnr hwf hadd ih =>
    obtain ⟨ho, M, hm, hI⟩ := ih
    obtain ⟨M', hm', hpres⟩ := hm.extend_opaque ho hwf hadd
    exact ⟨.const ho (hwf.isType ho (show OnCtx [] _ from trivial)) hadd, M', hm',
      preserve_quot (VEnv.addConst_le hadd) (by rw [addConst_defeqs hadd]; exact id) hpres hI⟩
  | example_ _ _ ih => exact ih
  | quot_ _ hed hadd ih =>
    obtain ⟨ho, M, hm, _⟩ := ih
    obtain ⟨M', hm', _, hq', hmk', _⟩ := hm.extend_quot ho (hed.eqStandard hm) hadd
    exact ⟨VEnv.addQuot_WF ho hed.eq_const hadd, M', hm',
      fun _ => ⟨(addQuot_installed hed hadd).1, hq', hmk'⟩⟩
  | propext_ _ hnr hed hwf hadd ih =>
    obtain ⟨ho, M, hm, hI⟩ := ih
    obtain ⟨M', hm', _, hpres⟩ := hm.extend_propext ho (hed.eqStandard hm) _ hadd
    exact ⟨.const ho hwf hadd, M', hm',
      preserve_quot (VEnv.addConst_le hadd) (by rw [addConst_defeqs hadd]; exact id) hpres hI⟩
  | quotSound_ _ hqi hwf hadd ih =>
    obtain ⟨ho, M, hm, hI⟩ := ih
    obtain ⟨-, hqv, hmkv⟩ := hI hqi.2.2.2.2.2
    obtain ⟨M', hm', _, hpres⟩ := hm.extend_quot_sound ho (hqi.1.eqStandard hm) hqi.2.1
      hqi.2.2.1 hqv hmkv hadd
    exact ⟨.const ho hwf hadd, M', hm',
      preserve_quot (VEnv.addConst_le hadd) (by rw [addConst_defeqs hadd]; exact id) hpres hI⟩
  | choice_ _ hnr hwf hadd ih =>
    obtain ⟨ho, M, hm, hI⟩ := ih
    obtain ⟨M', hm', hpres⟩ := hm.extend_classical_choice ho _ hadd
    exact ⟨.const ho hwf hadd, M', hm',
      preserve_quot (VEnv.addConst_le hadd) (by rw [addConst_defeqs hadd]; exact id) hpres hI⟩
  | induct_ _ hwf hadd hmod ih =>
    obtain ⟨ho, M, hm, hI⟩ := ih
    obtain ⟨M', hm', hI'⟩ := hmod M hm fun hqi => (hI hqi.2.2.2.2.2).2
    refine ⟨VEnv.addInduct_WF ho hwf hadd, M', hm', fun h => ?_⟩
    have hqi := ((hI (addInduct_quotDefEq hadd h)).1).mono (addInduct_le hadd)
    exact ⟨hqi, hI' hqi⟩

/-- **A safe environment is ordered and has a model**, which reads the quotient as the standard
quotient once the quotient's computation rule is registered, and then the quotient is installed. -/
theorem SafeVEnv.ordered_and_model {env : VEnv} (hs : SafeVEnv V env) :
    env.Ordered ∧ ∃ M : VModel V, M.Models env ∧
      (env.defeqs quotDefEq → QuotInstalledV env) ∧ (env.defeqs quotDefEq → QuotStandard M) :=
  let ⟨ho, M, hm, hI⟩ := hs.ordered_and_model_aux
  ⟨ho, M, hm, fun h => (hI h).1, fun h => (hI h).2⟩

/-- **Consistency of safe Lean 4 environments in `ConLeche.SetModel`:**
no `SafeVEnv` proves `∀ (p : Prop), p` at any universe arity `U`. -/
theorem SafeVEnv.consistent {env : VEnv} (hs : SafeVEnv V env) (U : Nat) :
    ¬ ∃ e, env.HasType U [] e vFalse := by
  obtain ⟨ho, M, hm, _⟩ := hs.ordered_and_model
  exact no_false_of_model ho hm U

end VModel

end Mettapedia.Languages.Lean.ConLecheModel
