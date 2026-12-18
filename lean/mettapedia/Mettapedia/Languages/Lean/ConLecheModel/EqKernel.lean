module

public import Mettapedia.Languages.Lean.ConLecheModel.InductiveRange
meta import Lean4Lean.Theory.Meta

/-!
# `Eq` installed as the kernel asks is equality in every set model

Before it declares the quotient, Lean's kernel asks that `Eq` be an inductive type former with
one universe parameter and `Eq`'s type, with exactly one constructor, whose type is `Eq.refl`'s.
It does not ask how `Eq`'s binders split into parameters and indices, nor the constructor's name,
nor anything of the recursor, which is the one the block generates.

`EqKernelInstalled` is that condition on a lean4lean environment: `Eq` is a type former, as the
kernel asks, of a block admitted below it. It makes `Eq` equality in every model of the
environment (`EqKernelInstalled.eqStandard`):

* `Eq.refl α a` is a member of `Eq α a a`, by its type;
* a member of `Eq α a b` is a constructed value (`constructed_of_mem`), so `Eq.refl` applied to
  fields, and the indices of its result are, by `Eq.refl`'s type, the values `α, a, a` with the
  parameters removed; so `b = a`, whatever the split.

The block's own binders of `Eq`'s telescope are only definitionally `Eq`'s, so their fits are read
off the model: a function in a function space has the space's domain (`dom_eq_of_lamV_mem`), and
`Eq`'s type holds a function whose domains are `Eq`'s (`fitsS_eqBinders`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open VModel

universe u

variable {V : Type u} [SetTheory V]

/-! ## The condition -/

/-- `Eq.refl`'s type, read off Lean's declaration. -/
def eqReflConst : VConstant := vconst(type_of% @Eq.refl)

/-- **`Eq` installed as Lean's kernel asks before the quotient**: the type former `Eq` of a block
admitted into an ordered environment below this one, with one universe parameter and `Eq`'s
type, with exactly one constructor, whose type is `Eq.refl`'s. The split of `Eq`'s binders into
parameters and indices, the constructor's name and the block's other type formers are any; the
recursor is the one the block generates. -/
def EqKernelInstalled (env : VEnv) : Prop :=
  ∃ (env₀ : VEnv) (decl : VInductDecl) (env₁ : VEnv),
    env₀.Ordered ∧ decl.WF env₀ ∧ env₀.addInduct decl = some env₁ ∧ env₁ ≤ env ∧
    ∃ (d : Nat) (t : VInductiveType) (c : VConstructor),
      d < decl.norig ∧ decl.types[d]? = some t ∧ t.name = ``Eq ∧ decl.uvars = 1 ∧
      t.type = eqConst.type ∧ t.ctors = [c] ∧ decl.ctorType d c = eqReflConst.type

theorem EqKernelInstalled.mono {env env' : VEnv} (hle : env ≤ env')
    (h : EqKernelInstalled env) : EqKernelInstalled env' :=
  let ⟨env₀, decl, env₁, ho, hwf, hadd, hle₁, rest⟩ := h
  ⟨env₀, decl, env₁, ho, hwf, hadd, hle₁.trans hle, rest⟩

/-! ## Reading `Eq.refl`'s type -/

/-- The arguments of an application spine. -/
def appArgs : VExpr → List VExpr
  | .app f a => appArgs f ++ [a]
  | _ => []

theorem appArgs_appN : ∀ (f : VExpr) (as : List VExpr),
    appArgs (VExpr.appN f as) = appArgs f ++ as
  | _, [] => by simp [VExpr.appN]
  | f, a :: as => by
    rw [VExpr.appN, appArgs_appN (.app f a) as]
    simp [appArgs]

theorem appN_const_ne_forallE (n : Lean.Name) (ls : List VLevel) :
    ∀ (as : List VExpr) (A C : VExpr), VExpr.appN (.const n ls) as ≠ .forallE A C := by
  suffices h : ∀ (f : VExpr), (∀ A C, f ≠ .forallE A C) →
      ∀ (as : List VExpr) (A C : VExpr), VExpr.appN f as ≠ .forallE A C from
    h _ (fun _ _ h => by cases h)
  intro f hf as
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih => exact ih (.app f a) (fun _ _ h => by cases h)

/-- A product over a telescope, ending in no product, determines the telescope and its end. -/
theorem forallTel_inj : ∀ {Δ Δ' : List VExpr} {B B' : VExpr},
    (∀ A C, B ≠ .forallE A C) → (∀ A C, B' ≠ .forallE A C) →
    VExpr.forallTel Δ B = VExpr.forallTel Δ' B' → Δ = Δ' ∧ B = B'
  | [], [], _, _, _, _, h => ⟨rfl, h⟩
  | [], A' :: Δ', _, B', hB, _, h => (hB A' (VExpr.forallTel Δ' B') h).elim
  | A :: Δ, [], B, _, _, hB', h => (hB' A (VExpr.forallTel Δ B) h.symm).elim
  | A :: Δ, A' :: Δ', _, _, hB, hB', h => by
    simp only [VExpr.forallTel_cons, VExpr.forallE.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := forallTel_inj hB hB' h
    exact ⟨rfl, rfl⟩

theorem eqReflConst_type : eqReflConst.type =
    VExpr.forallTel [.sort (.param 0), .bvar 0]
      (VExpr.appN (.const ``Eq [.param 0]) [.bvar 1, .bvar 0, .bvar 0]) := rfl

/-- **`Eq.refl`'s type, as a constructor's type**: two binders of parameters and fields, and the
result `Eq` at the variables `1, 0, 0`. -/
theorem ctorType_eq_eqRefl {decl : VInductDecl} {d : Nat} {c : VConstructor}
    (h : decl.ctorType d c = eqReflConst.type) :
    c.params.length + c.fields.length = 2 ∧
      VExpr.bvarsFrom c.fields.length decl.nparams ++ c.ret = [.bvar 1, .bvar 0, .bvar 0] := by
  rw [eqReflConst_type, VInductDecl.ctorType] at h
  obtain ⟨h1, h2⟩ := forallTel_inj (appN_const_ne_forallE _ _ _) (appN_const_ne_forallE _ _ _) h
  refine ⟨by simpa using congrArg List.length h1, ?_⟩
  have := congrArg appArgs h2
  simpa [appArgs_appN, appArgs] using this

/-! ## Domains of function spaces -/

/-- **A function in a function space has the space's domain**: an abstraction over `D` taking
some member of `D` to a value other than the point, in `piV D' B`, has `D = D'`. -/
theorem dom_eq_of_lamV_mem {D D' x : V} {F B : V → V} (hx : x ∈ˢ D) (hne : F x ≠ pt)
    (h : lamV D F ∈ˢ piV D' B) : D = D' := by
  have hn : lamV D F ≠ pt := lamV_ne_pt_of hx hne
  have hs := mem_piSet_of_mem_piV h hn
  rw [lamV_eq_graph hn] at hs
  obtain ⟨hsub, htot⟩ := mem_piSet.mp hs
  refine SetTheory.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨z', hz', y, -, he⟩ := mem_sigmaPairs.mp (hsub _ (mem_graph.mpr ⟨z, hz, rfl⟩))
    rw [(kpair_inj he).1]
    exact hz'
  · obtain ⟨y, hy, -⟩ := htot z hz
    obtain ⟨z', hz', he⟩ := mem_graph.mp hy
    rw [(kpair_inj he).1]
    exact hz'

/-- **A telescope whose product into a sort is `Eq`'s type takes `Eq`'s arguments**: a type `A`
of the universe `u` and two members of it fit the telescope. The constant function to the empty
proposition is in `Eq`'s type, so in the telescope's product, whose domains are then `Eq`'s. -/
theorem fitsS_eqBinders {M : VModel V} {u : Nat} {Δ : List VExpr} {l : VLevel}
    (hΔ : Δ.length = 3)
    (h : M.eval [u] [] eqConst.type = M.eval [u] [] (VExpr.forallTel Δ (.sort l)))
    {A a b : V} (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    FitsS (tele M [u] Δ []) [A, a, b] := by
  match Δ, hΔ with
  | [B₁, B₂, B₃], _ =>
  have hG : (lamV (univ u) fun A => lamV A fun _ => lamV A fun _ => SetTheory.empty : V) ∈ˢ
      M.eval [u] [] eqConst.type := by
    change _ ∈ˢ piV (univ u) (fun α => piV α (fun _ => piV α (fun _ => univ 0)))
    exact lamV_mem (fun α _ => lamV_mem (fun _ _ => lamV_mem (fun _ _ => empty_mem_univ 0)
      (fun _ _ => IsTy_univ 0)) (fun _ _ => IsTy_piV)) (fun _ _ => IsTy_piV)
  rw [h] at hG
  simp only [VExpr.forallTel, VModel.eval] at hG
  have hne : (SetTheory.empty : V) ≠ pt := fun h => pt_ne_empty h.symm
  have hne' : (lamV A fun _ => (SetTheory.empty : V)) ≠ pt := lamV_ne_pt_of ha hne
  have h1 : univ u = M.eval [u] [] B₁ := dom_eq_of_lamV_mem hA (lamV_ne_pt_of ha hne') hG
  have hG2 := app_mem_piV hG (h1 ▸ hA)
  rw [app_lamV hA] at hG2
  have h2 : A = M.eval [u] [A] B₂ := dom_eq_of_lamV_mem ha hne' hG2
  have hG3 := app_mem_piV hG2 (h2 ▸ ha)
  rw [app_lamV ha] at hG3
  have h3 : A = M.eval [u] [a, A] B₃ := dom_eq_of_lamV_mem ha hne hG3
  exact ⟨h1 ▸ hA, h2 ▸ ha, h3 ▸ hb, trivial⟩

/-! ## The theorem -/

/-- **`Eq` installed as the kernel asks is equality in every model of the environment.** -/
theorem EqKernelInstalled.eqStandard {M : VModel V} {env : VEnv} (h : EqKernelInstalled env)
    (hm : M.Models env) : M.EqStandard env := by
  obtain ⟨env₀, decl, env₁, ho, hwf, hadd, hle, d, t, c, hdn, ht, htn, hu, hty, htc, hct⟩ := h
  have hadd' := hadd
  unfold VEnv.addInduct at hadd'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at hadd'
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := hadd'
  have hleI : iotaEnv decl envR ≤ env := by
    refine VEnv.LE.trans ?_ hle
    rw [List.foldl_append]
    exact VEnv.foldl_addDefEq_le
  have hmI : M.Models (iotaEnv decl envR) := hm.mono hleI
  obtain ⟨-, -, -, henvI⟩ := stages_ordered ho hwf hT hC hR
  obtain ⟨hle0T, hleTI, hleCI, -⟩ := iotaEnv_le_of_stages hT hC hR
  have hdt : d < decl.ntypes := by
    have : decl.norig ≤ decl.ntypes := by
      unfold VInductDecl.norig VInductDecl.ntypes
      exact (List.takeWhile_sublist _).length_le
    omega
  have htm : t ∈ decl.types.take decl.norig := by
    have h' : (decl.types.take decl.norig)[d]? = some t := by
      rw [List.getElem?_take_of_lt hdn]
      exact ht
    exact List.mem_of_getElem? h'
  have hcont : t.container = none := VInductDecl.container_of_take htm
  have hcontd : decl.containerOf d = none := by
    simp [VInductDecl.containerOf, ht, hcont]
  -- `Eq` and its constructor in the environment
  have hEqC : env.constants ``Eq = some eqConst := by
    have := VEnv.addConstList_mem hT (t.name, ⟨decl.uvars, t.type⟩)
      (List.mem_map.2 ⟨t, htm, rfl⟩)
    rw [htn, hu, hty] at this
    exact hleI.constants (hleTI.constants this)
  have hdc : (d, c) ∈ decl.ctors := by
    simp only [VInductDecl.ctors, List.mem_flatMap, List.mem_map]
    exact ⟨(t, d), List.mk_mem_zipIdx_iff_getElem?.2 ht, c, by simp [htc], rfl⟩
  have hReflC : env.constants c.name = some ⟨1, eqReflConst.type⟩ := by
    have := VEnv.addConstList_mem hC (c.name, ⟨decl.uvars, decl.ctorType d c⟩)
      (List.mem_map.2 ⟨(d, c), List.mem_filter.2 ⟨hdc, by simpa using hdn⟩, rfl⟩)
    rw [hu, hct] at this
    exact hleI.constants (hleCI.constants this)
  -- the shapes: `Eq.refl`'s type, the constructor's parameters and result, `Eq`'s binders
  obtain ⟨hlen2, hargs⟩ := ctorType_eq_eqRefl hct
  obtain ⟨-, hret, -, hk⟩ := hwf.2.2.2.2 envT hT (d, c) hdc
  dsimp only at hret hk
  rw [hcontd] at hk
  have hcp : c.params.length = decl.nparams := (hk.1.length_eq).trans rfl
  have hrl : c.ret.length = (decl.indicesOf d).length := by simpa using hret.length_eq
  have hidx : decl.indicesOf d = t.indices := by simp [VInductDecl.indicesOf, ht]
  have hlen3 : decl.nparams + (decl.indicesOf d).length = 3 := by
    have := congrArg List.length hargs
    simp only [List.length_append, VExpr.length_bvarsFrom, List.length_cons,
      List.length_nil] at this
    omega
  obtain ⟨-, -, -, hk'⟩ := hwf.2.2.2.1 t (List.mem_of_mem_take htm)
  rw [hcont] at hk'
  obtain ⟨v, hdefT⟩ := hk'
  refine ⟨hEqC, fun u => ?_⟩
  have hf : M.const ``Eq [u] ∈ˢ piV (univ u) fun A => piV A fun _ => piV A fun _ => univ 0 :=
    hm.const_mem hEqC [u] rfl
  rw [← lamV_eta hf (fun _ _ => IsTy_piV)]
  show _ = lamV (univ u) fun α => lamV α fun a => lamV α fun b => eqv a b
  apply lamV_congr
  intro A hA
  have h1 := app_mem_piV hf hA
  rw [← lamV_eta h1 (fun _ _ => IsTy_piV)]
  apply lamV_congr
  intro a ha
  have h2 := app_mem_piV h1 ha
  rw [← lamV_eta h2 (fun _ _ => IsTy_univ 0)]
  apply lamV_congr
  intro b hb
  have hP : app (app (app (M.const ``Eq [u]) A) a) b ∈ˢ (univZero : V) := by
    have := app_mem_piV h2 hb
    rwa [univ_zero] at this
  rw [eq_truthVal_of_mem_univZero hP, eqv]
  congr 1
  apply propext
  constructor
  · -- a member of `Eq A a b` is `Eq.refl` applied, so `a = b`
    intro hpt
    -- `A, a, b` fit the block's parameters and `Eq`'s indices
    have hsound := (VModel.IsDefEq.sound_of_ordered henvI hmI (U := decl.uvars) (Γ := [])
      trivial (hdefT.mono (hle0T.trans hleTI))
      (VModel.CtxSat.nil (M := M) (ns := [u]))).1
    rw [hty] at hsound
    have hfit := fitsS_eqBinders (M := M) (Δ := decl.params ++ t.indices)
      (by rw [List.length_append, ← hidx]; exact hlen3) hsound hA ha hb
    obtain ⟨ps, hps_def⟩ : ∃ ps : List V, ps = [A, a, b].take decl.nparams := ⟨_, rfl⟩
    obtain ⟨is, his_def⟩ : ∃ is : List V, is = [A, a, b].drop decl.nparams := ⟨_, rfl⟩
    have hpl : ps.length = decl.params.length := by
      rw [hps_def]
      simp only [List.length_take, List.length_cons, List.length_nil]
      unfold VInductDecl.nparams at hlen3 ⊢
      omega
    have hsplit : [A, a, b] = ps ++ is := by rw [hps_def, his_def, List.take_append_drop]
    rw [hsplit] at hfit
    obtain ⟨hps, his⟩ := fitsS_append_left M [u] t.indices hpl hfit
    rw [List.append_nil, ← hidx] at his
    have hpsl : ps.length = decl.nparams := hpl
    -- the value of `Eq A a b` is the type former applied to `ps` and `is`
    have hval : M.eval [u] (is.reverse ++ ps.reverse)
        (decl.typeApp d is.length (VExpr.bvarsFrom 0 is.length)) =
        app (app (app (M.const ``Eq [u]) A) a) b := by
      unfold VInductDecl.typeApp
      rw [hcontd]
      dsimp only
      rw [eval_appN, List.map_append]
      have e1 : (VExpr.bvarsFrom is.length decl.nparams).map
          (M.eval [u] (is.reverse ++ ps.reverse)) = ps := by
        rw [show is.length = is.reverse.length by simp,
          eval_bvarsFrom_shift M [u] is.reverse ps.reverse, ← hpsl]
        have := eval_bvarsFrom_self M [u] ps []
        simpa using this
      have e2 : (VExpr.bvarsFrom 0 is.length).map (M.eval [u] (is.reverse ++ ps.reverse)) = is :=
        eval_bvarsFrom_self M [u] is ps.reverse
      rw [e1, e2, ← hsplit]
      simp [VModel.eval, VInductDecl.typeName, ht, htn, hu, appList, VLevel.params, VLevel.eval]
    obtain ⟨x, hx⟩ : ∃ x, x ∈ˢ app (app (app (M.const ``Eq [u]) A) a) b := ⟨_, hpt⟩
    rw [← hval] at hx
    obtain ⟨c', fs, hdc', hfs, hisv, -⟩ :=
      constructed_of_mem ho hwf hT hC hR hmI (by rw [hu]; rfl) hdt hps his hx
    have hc' : c' = c := by
      have := VInductDecl.mem_ctors_type hdc' ht
      rw [htc] at this
      simpa using this
    subst hc'
    -- the indices of `Eq.refl`'s result
    have hfl : fs.length = c'.fields.length := by
      simpa using fitsS_tele_length M [u] hfs
    have e3 : (VExpr.bvarsFrom c'.fields.length decl.nparams).map
        (M.eval [u] (fs.reverse ++ ps.reverse)) = ps := by
      rw [← hfl, show fs.length = fs.reverse.length by simp,
        eval_bvarsFrom_shift M [u] fs.reverse ps.reverse, ← hpsl]
      have := eval_bvarsFrom_self M [u] ps []
      simpa using this
    have key := congrArg (List.map (M.eval [u] (fs.reverse ++ ps.reverse))) hargs
    rw [List.map_append, e3, ← hisv, ← hsplit] at key
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at key
    exact key.2.1.trans key.2.2.1.symm
  · -- `Eq.refl A a` is a member of `Eq A a a`
    rintro rfl
    have hr : M.const c.name [u] ∈ˢ
        piV (univ u) fun A => piV A fun a => app (app (app (M.const ``Eq [u]) A) a) a :=
      hm.const_mem hReflC [u] rfl
    have hr1 : app (M.const c.name [u]) A ∈ˢ
        piV A fun a => app (app (app (M.const ``Eq [u]) A) a) a := app_mem_piV hr hA
    have hr2 := app_mem_piV hr1 ha
    exact pt_mem_of_mem_univZero hP hr2

/-- **What the kernel's condition puts in the environment**: `Eq` at `Eq`'s type, a constructor
of `Eq.refl`'s type, and a computation rule. -/
theorem EqKernelInstalled.consts {env : VEnv} (h : EqKernelInstalled env) :
    env.constants ``Eq = some eqConst ∧ (∃ n, env.constants n = some ⟨1, eqReflConst.type⟩) ∧
      ∃ df, env.defeqs df := by
  obtain ⟨env₀, decl, env₁, -, -, hadd, hle, d, t, c, hdn, ht, htn, hu, hty, htc, hct⟩ := h
  unfold VEnv.addInduct at hadd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at hadd
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := hadd
  have hleR : envR ≤ env := VEnv.LE.trans VEnv.foldl_addDefEq_le hle
  have hleC : envC ≤ env := (VEnv.addConstList_le hR).trans hleR
  have hleT : envT ≤ env := (VEnv.addConstList_le hC).trans hleC
  have htm : t ∈ decl.types.take decl.norig := by
    have h' : (decl.types.take decl.norig)[d]? = some t := by
      rw [List.getElem?_take_of_lt hdn]
      exact ht
    exact List.mem_of_getElem? h'
  have hdc : (d, c) ∈ decl.ctors := by
    simp only [VInductDecl.ctors, List.mem_flatMap, List.mem_map]
    exact ⟨(t, d), List.mk_mem_zipIdx_iff_getElem?.2 ht, c, by simp [htc], rfl⟩
  refine ⟨?_, ⟨c.name, ?_⟩, ?_⟩
  · have := VEnv.addConstList_mem hT (t.name, ⟨decl.uvars, t.type⟩) (List.mem_map.2 ⟨t, htm, rfl⟩)
    rw [htn, hu, hty] at this
    exact hleT.constants this
  · have := VEnv.addConstList_mem hC (c.name, ⟨decl.uvars, decl.ctorType d c⟩)
      (List.mem_map.2 ⟨(d, c), List.mem_filter.2 ⟨hdc, by simpa using hdn⟩, rfl⟩)
    rw [hu, hct] at this
    exact hleC.constants this
  · obtain ⟨m, hm, hmc⟩ := List.getElem_of_mem hdc
    refine ⟨decl.iotaRule m d c, hle.defeqs (VEnv.foldl_addDefEq_mem (List.mem_append_left _ ?_))⟩
    unfold VInductDecl.iotaRules
    exact List.mem_mapIdx.2 ⟨m, hm, by rw [hmc]⟩

/-- `Eq` installed as the kernel asks is declared at `Eq`'s type. -/
theorem EqKernelInstalled.eq_const {env : VEnv} (h : EqKernelInstalled env) :
    env.constants ``Eq = some eqConst :=
  h.consts.1

end Mettapedia.Languages.Lean.ConLecheModel
