module

public import Mettapedia.Languages.Lean.ConLecheModel.InductiveRange

/-!
# Structure η holds in every set model of a block's recursors

lean4lean declares, with a block whose type formers are structure-like, the η rule of each:
a value is its constructor applied to the parameters and its projections (`etaRule`). A set
model need not be told so. Every value of the type former is its constructor applied
(`built_of_mem`); the computation rule, read through the projections lean4lean types
(`structLikeProjections`), says that the projections of a constructed value are its fields.
So the η rule holds in every model of the block's constants and computation rules
(`etaRule_holds`), and such a model is a model of the environment with the block
(`models_addInduct`).

A lean4lean model of an environment stays a model of the environment extended by a constant
whose value is a member of its type (`Models.addConst_mem`) or by an equation whose sides denote
one set (`Models.addDefEq_eq`): nothing else is asked, since the interpretation does not change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [SetTheory V]

/-! ## Extending a lean4lean model without changing it -/

theorem Models.addConst_mem {M : VModel V} {env env' : VEnv} {n : Lean.Name} {ci : VConstant}
    (hm : M.Models env) (hadd : env.addConst n ci = some env')
    (hmem : ∀ ns : List Nat, ns.length = ci.uvars → M.const n ns ∈ˢ M.eval ns [] ci.type) :
    M.Models env' := by
  unfold VEnv.addConst at hadd
  split at hadd
  · cases hadd
  · cases hadd
    refine ⟨fun {c ci'} hc ns hlen => ?_, fun {df} hdf ns hlen => hm.defeq_eq hdf ns hlen⟩
    by_cases h : n = c
    · subst h
      simp only [ite_true, Option.some.injEq] at hc
      subst hc
      exact hmem ns hlen
    · simp only [h, ite_false] at hc
      exact hm.const_mem hc ns hlen

theorem Models.addDefEq_eq {M : VModel V} {env : VEnv} {df : VDefEq} (hm : M.Models env)
    (heq : ∀ ns : List Nat, ns.length = df.uvars → M.eval ns [] df.lhs = M.eval ns [] df.rhs) :
    M.Models (env.addDefEq df) := by
  refine ⟨fun {c ci} hc ns hlen => hm.const_mem hc ns hlen, fun {df'} hdf ns hlen => ?_⟩
  rcases hdf with rfl | hdf
  · exact heq ns hlen
  · exact hm.defeq_eq hdf ns hlen

/-! ## The projections of a constructed value, and η -/

section Eta

open VEnv VInductDecl

variable {M : VModel V} {ns : List Nat} {env envT envC envR : VEnv} {decl : VInductDecl}

/-- **The projections of a constructed value are its fields**, in a model of the block up to
its computation rules: lean4lean types them so (`structLikeProjections`), and the model reads
the typing. -/
theorem projections_ctor (henv : env.Ordered) (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    (hm : M.Models (iotaEnv decl envR)) {d : Nat} {c : VConstructor}
    (hsc : decl.structCtor d = some c) (hlarge : decl.largeElim = true)
    {ps : List V} (hps : FitsS (tele M ns decl.params []) ps)
    {fs : List V} (hfs : FitsS (tele M ns (c.fields.map (·.type)) ps.reverse) fs) :
    (decl.projections d c).map (M.eval ns (M.eval ns (fs.reverse ++ ps.reverse)
        (decl.ctorApp d c c.fields.length (VExpr.bvarsFrom 0 c.fields.length)) :: ps.reverse)) =
      fs := by
  obtain ⟨hsl, -⟩ := structCtor_spec hsc
  obtain ⟨hdn, t, ht, hti, htc⟩ := structLike_spec hsl
  obtain ⟨henvT, henvC, henvR, henvI⟩ := stages_ordered henv hdecl hT hC hR
  obtain ⟨hleT, hleTI, -, hleRI⟩ := iotaEnv_le_of_stages hT hC hR
  have hdc : (d, c) ∈ decl.ctors := by
    simp only [ctors, List.mem_flatMap, List.mem_map]
    exact ⟨(t, d), List.mk_mem_zipIdx_iff_getElem?.2 ht, c, by simp [htc], rfl⟩
  obtain ⟨m, hmdc⟩ := List.mem_iff_getElem?.1 hdc
  have hI : (iotaEnv decl envR).defeqs (decl.iotaRule m d c) := by
    apply foldl_addDefEq_mem
    unfold iotaRules
    obtain ⟨hm1, hm2⟩ := List.getElem?_eq_some_iff.1 hmdc
    exact List.mem_mapIdx.2 ⟨m, hm1, by rw [hm2]⟩
  obtain ⟨-, hdefeq, -⟩ := structLikeProjections hT henvT hC henvC hR henvR hdecl hsl hlarge
    hleRI henvI hmdc hI c.fields.length (Nat.le_refl _)
  have hI0 : decl.indicesOf d = [] := by simp [indicesOf, ht, hti]
  have hcr : c.ret = [] := by
    obtain ⟨-, hret, -, -⟩ := hdecl.2.2.2.2 envT hT (d, c) hdc
    dsimp only at hret
    rw [hI0] at hret
    simpa using hret.length_eq
  have hfl : fs.reverse.length = c.fields.length := by simpa using fitsS_tele_length M ns hfs
  -- the constructed value is a value of the type former
  obtain ⟨-, hctor⟩ := ctor_fits henv hdecl hT hC hR hm hdc hps hfs
  rw [hcr] at hctor
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = M.eval ns (fs.reverse ++ ps.reverse)
      (decl.ctorApp d c c.fields.length (VExpr.bvarsFrom 0 c.fields.length)) := ⟨_, rfl⟩
  rw [← hx₀] at hctor ⊢
  have hxT : x₀ ∈ˢ M.eval ns ([] ++ ps.reverse) (decl.typeApp d ([] : List V).length []) := by
    rw [← eval_typeApp M ns decl d fs.reverse [] ps.reverse [] [] rfl, hfl]
    exact hctor
  -- the context of the fields past a value and the parameters
  obtain ⟨hΓP, hsP⟩ := params_sat hdecl hT hC hR hps
  have hS : (iotaEnv decl envR).HasType decl.uvars decl.params.reverse (decl.typeApp d 0 [])
      (.sort t.level) := by
    have := typeApp_hasType hT henvT hdecl (j := d) (t := t) ht
    rw [hti] at this
    simpa using this.mono hleTI
  have hΓT : OnCtx (decl.typeApp d 0 [] :: decl.params.reverse)
      ((iotaEnv decl envR).IsType decl.uvars) := ⟨hΓP, ⟨_, hS⟩⟩
  obtain ⟨hfwf, -, -, -⟩ := hdecl.2.2.2.2 envT hT (d, c) hdc
  have hF := (TelWF.ofFields hfwf).mono hleTI
  have hF1 := TelWF.weakN henvI (Ctx.LiftN.zero [decl.typeApp d 0 []] : Ctx.LiftN 1 0
    decl.params.reverse ([decl.typeApp d 0 []] ++ decl.params.reverse)) hF
  have hΓ := TelWF.onCtx hF1 hΓT
  have hsT : M.CtxSat ns (decl.typeApp d 0 [] :: decl.params.reverse) (x₀ :: ps.reverse) :=
    hsP.cons (by simpa using hxT)
  have hfit1 : FitsS (tele M ns (VExpr.liftTel 1 0 (c.fields.map (·.type)))
      (x₀ :: ps.reverse)) fs :=
    (fitsS_liftTel M ns [x₀] (c.fields.map (·.type)) 0 [] ps.reverse fs rfl).mpr hfs
  have hs := ctxSat_of_fitsS M ns hsT hfit1
  have heq := ArgsDefEq.eval_eq henvI hm hΓ hs hdefeq
  rw [Nat.sub_self] at heq
  -- the right side: the fields
  have hR' : (VExpr.bvarsFrom 0 c.fields.length).map
      (M.eval ns (fs.reverse ++ x₀ :: ps.reverse)) = fs := by
    rw [← hfl, List.length_reverse]
    exact eval_bvarsFrom_self M ns fs (x₀ :: ps.reverse)
  rw [hR'] at heq
  rw [← heq, projections, List.map_map]
  apply List.map_congr_left
  intro π _
  simp only [Function.comp_def]
  rw [VModel.eval_inst_zero]
  -- the constructor at the fields' variables, past the value, is the constructed value
  have ha : M.eval ns (fs.reverse ++ x₀ :: ps.reverse)
      (decl.ctorApp d c (c.fields.length + 1) (VExpr.bvarsFrom 0 c.fields.length)) = x₀ := by
    have hl : (fs.reverse ++ [x₀]).length = c.fields.length + 1 := by simp [hfl]
    have key := eval_ctorApp M ns decl d c (fs.reverse ++ [x₀]) fs.reverse ps.reverse
      (VExpr.bvarsFrom 0 c.fields.length) (VExpr.bvarsFrom 0 c.fields.length) (by
        have e1 := eval_bvarsFrom_self M ns fs ([x₀] ++ ps.reverse)
        have e2 := eval_bvarsFrom_self M ns fs ps.reverse
        rw [← hfl, List.length_reverse, List.append_assoc, e1, e2])
    rw [hl, hfl, List.append_assoc, List.singleton_append] at key
    exact key.trans hx₀.symm
  rw [ha]
  have hl2 : (fs.reverse ++ [x₀]).length = c.fields.length + 1 := by simp [hfl]
  have := VModel.eval_liftN M ns (fs.reverse ++ [x₀]) ps.reverse π [x₀]
  rw [hl2] at this
  simpa using this.symm

/-- **The η rule of a structure-like type former holds** in every model of its block up to the
computation rules. -/
theorem etaRule_holds (henv : env.Ordered) (hdecl : decl.WF env)
    (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    (hm : M.Models (iotaEnv decl envR)) {d : Nat} {c : VConstructor}
    (hsc : decl.structCtor d = some c) (hlarge : decl.largeElim = true)
    (hns : ns.length = decl.uvars) :
    M.eval ns [] (decl.etaRule d c).lhs = M.eval ns [] (decl.etaRule d c).rhs := by
  simp only [etaRule]
  rw [eval_lamTel, eval_lamTel]
  apply lamTele_congr
  intro ps hps
  simp only [VModel.eval, List.append_nil]
  apply lamV_congr
  intro x hx
  obtain ⟨fs, hfs, rfl⟩ := built_of_mem henv hdecl hT hC hR hm hsc hns hps hx
  have hproj := projections_ctor henv hdecl hT hC hR hm hsc hlarge hps hfs
  have hfl : fs.reverse.length = c.fields.length := by simpa using fitsS_tele_length M ns hfs
  have key := eval_ctorApp M ns decl d c
    [M.eval ns (fs.reverse ++ ps.reverse)
      (decl.ctorApp d c c.fields.length (VExpr.bvarsFrom 0 c.fields.length))]
    fs.reverse ps.reverse (decl.projections d c) (VExpr.bvarsFrom 0 c.fields.length) (by
      rw [List.singleton_append, hproj, ← hfl, List.length_reverse,
        eval_bvarsFrom_self M ns fs ps.reverse])
  rw [hfl] at key
  exact key.symm

end Eta

/-! ## A model of a block's constants and computation rules is a model of the block -/

section Block

open VEnv VInductDecl

variable {M : VModel V}

theorem Models.addConstList : ∀ {env env' : VEnv} {cs : List (Lean.Name × VConstant)},
    M.Models env → env.addConstList cs = some env' →
    (∀ c ∈ cs, ∀ ns : List Nat, ns.length = c.2.uvars → M.const c.1 ns ∈ˢ M.eval ns [] c.2.type) →
    M.Models env'
  | _, _, [], hm, h, _ => by cases h; exact hm
  | env, env', c :: cs, hm, h, hc => by
    simp only [VEnv.addConstList, List.foldlM_cons] at h
    cases h1 : env.addConst c.1 c.2 with
    | none => rw [h1] at h; cases h
    | some env1 =>
      rw [h1] at h
      exact Models.addConstList (Models.addConst_mem hm h1 (hc c List.mem_cons_self)) h
        fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')

theorem Models.foldl_addDefEq : ∀ {env : VEnv} {dfs : List VDefEq}, M.Models env →
    (∀ df ∈ dfs, ∀ ns : List Nat, ns.length = df.uvars → M.eval ns [] df.lhs = M.eval ns [] df.rhs) →
    M.Models (dfs.foldl VEnv.addDefEq env)
  | _, [], hm, _ => hm
  | env, df :: dfs, hm, h =>
    Models.foldl_addDefEq (env := env.addDefEq df) (dfs := dfs)
      (Models.addDefEq_eq hm (h df List.mem_cons_self))
      fun df' hdf' => h df' (List.mem_cons_of_mem _ hdf')

/-- **A model of an environment, of a block's constants and of its computation rules is a model
of the environment with the block**: its η rules hold by `etaRule_holds`. -/
theorem models_addInduct {env env' : VEnv} {decl : VInductDecl}
    (henv : env.Ordered) (hdecl : decl.WF env) (hm : M.Models env)
    (hadd : env.addInduct decl = some env')
    (hconst : ∀ c ∈ decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants,
      ∀ ns : List Nat, ns.length = c.2.uvars → M.const c.1 ns ∈ˢ M.eval ns [] c.2.type)
    (hiota : ∀ df ∈ decl.iotaRules, ∀ ns : List Nat, ns.length = df.uvars →
      M.eval ns [] df.lhs = M.eval ns [] df.rhs) :
    M.Models env' := by
  unfold VEnv.addInduct at hadd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at hadd
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := hadd
  have hmT := Models.addConstList hm hT fun c hc => hconst c (by simp [hc])
  have hmC := Models.addConstList hmT hC fun c hc => hconst c (by simp [hc])
  have hmR := Models.addConstList hmC hR fun c hc => hconst c (by simp [hc])
  have hmI : M.Models (iotaEnv decl envR) := Models.foldl_addDefEq hmR hiota
  rw [List.foldl_append]
  refine Models.foldl_addDefEq hmI fun df hdf ns hns => ?_
  unfold etaRules at hdf
  split at hdf
  · rename_i hlarge
    obtain ⟨d, -, hdf⟩ := List.mem_filterMap.1 hdf
    cases hsc : decl.structCtor d with
    | none => rw [hsc] at hdf; cases hdf
    | some c =>
      rw [hsc, Option.map_some, Option.some.injEq] at hdf
      subst hdf
      exact etaRule_holds henv hdecl hT hC hR hmI hsc hlarge hns
  · cases hdf

end Block

end Mettapedia.Languages.Lean.ConLecheModel
