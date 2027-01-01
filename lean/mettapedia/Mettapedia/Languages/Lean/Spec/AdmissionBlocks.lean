module

public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# Inductive blocks admitted: exact installation, `Bool`, refusals

* **Installation, exactly** (`addInduct_exact`, `addInduct_isSome`): the constants and equations
  of a lean4lean environment after a block are those before and those of the block; a block whose
  constants have fresh, distinct names is installed.
* **Embedding blocks over `VExpr`** (`allConsts_ofV`, `blockInfos_consts_ofV`,
  `blockInfos_cover_ofV`, `blockEqns_ofV`): the records and equations of the image of a block
  over `VExpr` are the images of its constants and equations.
* **The erasure is kept** (`envSim_addInductive`, `envReadBack_addInductive`,
  `erasure_addInductive`): when the extension installs a well-formed block in an ordered environment
  that is exactly the erasure of an environment, the environment it grows into is ordered and
  exactly the erasure of the environment with the block's records and equations.
* **`Bool`** (`boolDecl`, `twoCtorDecl_typedWF`, `admit_bool`): a type with two constructors and no
  fields passes the block check over the specification's judgment in every environment, and Lean's
  `Bool` is admitted from the empty environment; its erasure passes
  the extension's check (`twoCtorDecl_wf`) and is installed (`twoCtor_installed`).
* **Refusals**: no environment admitted from the empty one has an open equation
  (`open_equation_refused`), or the forged record of `Bool` that lists only `Bool.false`, under
  which structure eta proves `Bool.true ≡ Bool.false : Bool` (`forged_derives_true_eq_false`,
  `forged_bool_refused`); no admission after `Bool` drops its computation rules
  (`bool_rules_kept`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean
open Block

/-! ## 1. Installation, exactly -/

theorem addConstList_constants_of_not_mem : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    env.addConstList cs = some env' → ∀ m, m ∉ cs.map Prod.fst → env'.constants m = env.constants m
  | _, _, [], h, _, _ => by cases h; rfl
  | env, env', c :: cs, h, m, hm => by
    simp only [VEnv.addConstList, List.foldlM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨env1, h1, h2⟩ := h
    simp only [List.map_cons, List.mem_cons, not_or] at hm
    rw [addConstList_constants_of_not_mem (cs := cs) h2 m hm.2]
    unfold VEnv.addConst at h1
    split at h1
    · cases h1
    · cases h1; exact ite_eq_right (Ne.symm hm.1)

theorem addConstList_constants : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    env.addConstList cs = some env' → ∀ {m vc}, env'.constants m = some vc →
      env.constants m = some vc ∨ (m, vc) ∈ cs
  | _, _, [], h, _, _, hm => by cases h; exact Or.inl hm
  | env, env', c :: cs, h, m, vc, hm => by
    simp only [VEnv.addConstList, List.foldlM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨env1, h1, h2⟩ := h
    rcases addConstList_constants (cs := cs) h2 hm with h | h
    · unfold VEnv.addConst at h1
      split at h1
      · cases h1
      · cases h1
        simp only at h
        split at h
        · next he => subst he; cases h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem addConstList_defeqs : ∀ {env env' : VEnv} {cs : List (Name × VConstant)},
    env.addConstList cs = some env' → env'.defeqs = env.defeqs
  | _, _, [], h => by cases h; rfl
  | env, env', c :: cs, h => by
    simp only [VEnv.addConstList, List.foldlM_cons, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨env1, h1, h2⟩ := h
    rw [addConstList_defeqs (cs := cs) h2]
    unfold VEnv.addConst at h1
    split at h1
    · cases h1
    · cases h1; rfl

theorem addConstList_isSome : ∀ {env : VEnv} {cs : List (Name × VConstant)},
    (cs.map Prod.fst).Nodup → (∀ c ∈ cs, env.constants c.1 = none) →
      ∃ env', env.addConstList cs = some env'
  | env, [], _, _ => ⟨env, rfl⟩
  | env, c :: cs, hd, hf => by
    rw [List.map_cons, List.nodup_cons] at hd
    have h0 : env.addConst c.1 c.2 =
        some { env with constants := fun n => if c.1 = n then some c.2 else env.constants n } := by
      unfold VEnv.addConst; rw [hf c (List.mem_cons_self ..)]
    obtain ⟨env', h'⟩ := addConstList_isSome (env := { env with
        constants := fun n => if c.1 = n then some c.2 else env.constants n }) hd.2 (fun c' hc' => by
      have hne : c.1 ≠ c'.1 := fun e => hd.1 (e ▸ List.mem_map_of_mem hc')
      simp only [hne, ↓reduceIte]
      exact hf c' (List.mem_cons_of_mem _ hc'))
    refine ⟨env', ?_⟩
    simp only [VEnv.addConstList, List.foldlM_cons] at h' ⊢
    rw [h0]
    exact h'

theorem foldl_addDefEq_exact : ∀ {env : VEnv} {dfs : List VDefEq} {d : VDefEq},
    (dfs.foldl VEnv.addDefEq env).defeqs d → env.defeqs d ∨ d ∈ dfs
  | _, [], _, h => Or.inl h
  | env, df :: dfs, d, h => by
    rcases foldl_addDefEq_exact (env := env.addDefEq df) h with h | h
    · rcases h with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem foldl_addDefEq_constants : ∀ {env : VEnv} {dfs : List VDefEq},
    (dfs.foldl VEnv.addDefEq env).constants = env.constants
  | _, [] => rfl
  | env, df :: dfs => foldl_addDefEq_constants (env := env.addDefEq df) (dfs := dfs)

/-- All constants of a block. -/
abbrev allConsts (decl : VInductDecl) : List (Name × VConstant) :=
  decl.typeConstants ++ decl.ctorConstants ++ decl.recConstants

/-- **A block adds exactly its constants and its equations.** -/
theorem addInduct_exact {venv venv' : VEnv} {decl : VInductDecl}
    (h : venv.addInduct decl = some venv') :
    (∀ {m vc}, venv'.constants m = some vc → venv.constants m = some vc ∨ (m, vc) ∈ allConsts decl) ∧
    (∀ {d}, venv'.defeqs d → venv.defeqs d ∨ d ∈ decl.iotaRules ++ decl.etaRules) := by
  unfold VEnv.addInduct at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at h
  obtain ⟨envT, hT, envC, hC, envR, hR, rfl⟩ := h
  refine ⟨fun {m vc} hm => ?_, fun {d} hd => ?_⟩
  · rw [foldl_addDefEq_constants] at hm
    rcases addConstList_constants hR hm with h | h
    · rcases addConstList_constants hC h with h | h
      · rcases addConstList_constants hT h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [allConsts, h])
      · exact Or.inr (by simp [allConsts, h])
    · exact Or.inr (by simp [allConsts, h])
  · rcases foldl_addDefEq_exact hd with h | h
    · rw [addConstList_defeqs hR, addConstList_defeqs hC, addConstList_defeqs hT] at h
      exact Or.inl h
    · exact Or.inr h

/-- **A block whose constants have fresh, distinct names is installed.** -/
theorem addInduct_isSome {venv : VEnv} {decl : VInductDecl}
    (hd : ((allConsts decl).map Prod.fst).Nodup) (hf : ∀ c ∈ allConsts decl, venv.constants c.1 = none) :
    ∃ venv', venv.addInduct decl = some venv' := by
  simp only [allConsts, List.map_append, List.nodup_append] at hd
  obtain ⟨⟨ndT, ndC, dTC⟩, ndR, dTCR⟩ := hd
  obtain ⟨envT, hT⟩ := addConstList_isSome (env := venv) ndT
    (fun c hc => hf c (by simp [allConsts, hc]))
  have notT : ∀ c ∈ decl.ctorConstants ++ decl.recConstants, c.1 ∉ decl.typeConstants.map Prod.fst :=
    fun c hc hm => by
      rcases List.mem_append.mp hc with hc | hc
      · exact dTC _ hm _ (List.mem_map_of_mem hc) rfl
      · exact dTCR _ (List.mem_append_left _ hm) _ (List.mem_map_of_mem hc) rfl
  obtain ⟨envC, hC⟩ := addConstList_isSome (env := envT) ndC (fun c hc => by
    rw [addConstList_constants_of_not_mem hT _ (notT c (List.mem_append_left _ hc))]
    exact hf c (by simp [allConsts, hc]))
  obtain ⟨envR, hR⟩ := addConstList_isSome (env := envC) ndR (fun c hc => by
    have hnC : c.1 ∉ decl.ctorConstants.map Prod.fst := fun hm =>
      dTCR _ (List.mem_append_right _ hm) _ (List.mem_map_of_mem hc) rfl
    rw [addConstList_constants_of_not_mem hC _ hnC,
      addConstList_constants_of_not_mem hT _ (notT c (List.mem_append_right _ hc))]
    exact hf c (by simp [allConsts, hc]))
  exact ⟨(decl.iotaRules ++ decl.etaRules).foldl VEnv.addDefEq envR, by
    simp [VEnv.addInduct, hT, hC, hR]⟩

/-! ## 2. Embedding blocks over `VExpr` -/

section Image

variable (vdecl : VInductDecl) (isUnsafe : Bool)

theorem allConsts_ofV :
    (InductDecl.ofV vdecl).typeConstants ++ (InductDecl.ofV vdecl).ctorConstants ++
        (InductDecl.ofV vdecl).recConstants =
      (allConsts vdecl).map fun c => (c.1, c.2.uvars, ofV c.2.type) := by
  simp only [InductDecl.typeConstants_ofV, InductDecl.ctorConstants_ofV,
    InductDecl.recConstants_ofV, allConsts, List.map_append]

theorem blockInfos_names_ofV :
    (blockInfos (InductDecl.ofV vdecl) isUnsafe).map ConstInfo.name =
      (allConsts vdecl).map Prod.fst := by
  rw [blockInfos_names, allConsts_ofV, List.map_map]
  rfl

theorem typeInfos_names_ofV :
    (typeInfos (InductDecl.ofV vdecl) isUnsafe).map ConstInfo.name =
      vdecl.typeConstants.map Prod.fst := by
  rw [typeInfos_names, InductDecl.typeConstants_ofV, List.map_map]
  rfl

/-- Every record of the image of a block over `VExpr` is the image of one of the block's
constants. -/
theorem blockInfos_consts_ofV : ∀ ci ∈ blockInfos (InductDecl.ofV vdecl) isUnsafe,
    ∃ vty, ci.type = ofV vty ∧ (ci.name, ⟨ci.uvars, vty⟩) ∈ allConsts vdecl := by
  intro ci hci
  have h := blockInfos_consts _ isUnsafe ci hci
  rw [allConsts_ofV] at h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨c.2.type, h3.symm, ?_⟩
  rw [← h1, ← h2]
  exact hc

theorem typeInfos_consts_ofV : ∀ ci ∈ typeInfos (InductDecl.ofV vdecl) isUnsafe,
    ∃ vty, ci.type = ofV vty ∧ (ci.name, ⟨ci.uvars, vty⟩) ∈ vdecl.typeConstants := by
  intro ci hci
  have h := typeInfos_consts _ isUnsafe ci hci
  rw [InductDecl.typeConstants_ofV] at h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨c.2.type, h3.symm, ?_⟩
  rw [← h1, ← h2]
  exact hc

/-- Every constant of a block over `VExpr` is the image of one of the records of its image. -/
theorem blockInfos_cover_ofV : ∀ c ∈ allConsts vdecl,
    ∃ ci ∈ blockInfos (InductDecl.ofV vdecl) isUnsafe, ci.name = c.1 ∧ ci.uvars = c.2.uvars ∧
      ci.type = ofV c.2.type := fun c hc =>
  blockInfos_cover _ isUnsafe _ (by rw [allConsts_ofV]; exact List.mem_map_of_mem hc)

theorem typeInfos_cover_ofV : ∀ c ∈ vdecl.typeConstants,
    ∃ ci ∈ typeInfos (InductDecl.ofV vdecl) isUnsafe, ci.name = c.1 ∧ ci.uvars = c.2.uvars ∧
      ci.type = ofV c.2.type := fun c hc =>
  typeInfos_cover _ isUnsafe _ (by rw [InductDecl.typeConstants_ofV]; exact List.mem_map_of_mem hc)

/-- The equations of the image of a block over `VExpr` are the images of its equations. -/
theorem blockEqns_ofV :
    blockEqns (InductDecl.ofV vdecl) isUnsafe =
      (vdecl.iotaRules ++ vdecl.etaRules).map fun v => { Equation.ofV v with isUnsafe } := by
  simp only [blockEqns, InductDecl.iotaRules_ofV, InductDecl.etaRules_ofV, ← List.map_append,
    List.map_map]
  rfl

end Image

/-- The equations of a block are equations of the lean4lean environment it is declared into. -/
theorem blockEqns_defeqs {venv venv' : VEnv} {vdecl : VInductDecl} {isUnsafe : Bool}
    (hadd : venv.addInduct vdecl = some venv') {df : Equation}
    (h : df ∈ blockEqns (InductDecl.ofV vdecl) isUnsafe) :
    ∃ vl vr vt, toV df.lhs = some vl ∧ toV df.rhs = some vr ∧ toV df.type = some vt ∧
      venv'.defeqs ⟨df.uvars, vl, vr, vt⟩ := by
  rw [blockEqns_ofV] at h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  exact ⟨d.lhs, d.rhs, d.type, toV_ofV _, toV_ofV _, toV_ofV _, (addInduct_spec hadd).2.2.2 d hd⟩

/-- The records of a block installed by `VEnv.addInduct` have distinct names. -/
theorem blockInfos_nodup {venv venv' : VEnv} {vdecl : VInductDecl} (isUnsafe : Bool)
    (hadd : venv.addInduct vdecl = some venv') :
    ((blockInfos (InductDecl.ofV vdecl) isUnsafe).map ConstInfo.name).Nodup := by
  rw [blockInfos_names_ofV]; exact (addInduct_spec hadd).1

/-! ## 3. The erasure is kept -/

section Erasure

variable {E : Env} {eqs : Equation → Prop} {isUnsafe : Bool} {vdecl : VInductDecl} {venv venv' : VEnv}

/-- The lean4lean environment a block grows into contains the erasure of the environment with the
block's records and equations. -/
theorem envSim_addInductive
    (hsim : EnvSim E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hadd : venv.addInduct vdecl = some venv') :
    EnvSim ((blockInfos (InductDecl.ofV vdecl) isUnsafe).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns (InductDecl.ofV vdecl) isUnsafe)
      (if isUnsafe then .unsafe else .safe) venv' where
  const_sim {c ci} hc ha := by
    rcases Env.lookup_foldl_extend hc with ⟨hm, rfl⟩ | hc
    · obtain ⟨vty, hty, hmem⟩ := blockInfos_consts_ofV vdecl isUnsafe ci hm
      exact ⟨vty, by rw [hty, toV_ofV], (addInduct_spec hadd).2.1 _ hmem⟩
    · obtain ⟨vty, h1, h2⟩ := hsim.const_sim hc ha
      exact ⟨vty, h1, (addInduct_spec hadd).2.2.1.constants h2⟩
  delta_sim {c ci val} hc ha hv := by
    rcases Env.lookup_foldl_extend hc with ⟨hm, -⟩ | hc
    · rw [blockInfos_noDelta (InductDecl.ofV vdecl) isUnsafe ci hm] at hv; cases hv
    · obtain ⟨vty, vval, h1, h2, h3⟩ := hsim.delta_sim hc ha hv
      exact ⟨vty, vval, h1, h2, (addInduct_spec hadd).2.2.1.defeqs h3⟩
  extra_sim {df} hdf hal := by
    rcases hdf with h | h
    · obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hsim.extra_sim h hal
      exact ⟨a, b, c, h1, h2, h3, (addInduct_spec hadd).2.2.1.defeqs h4⟩
    · exact blockEqns_defeqs hadd h

/-- Everything of the lean4lean environment a block grows into comes from the environment with the
block's records and equations. -/
theorem envReadBack_addInductive
    (hfresh : ∀ ci ∈ blockInfos (InductDecl.ofV vdecl) isUnsafe, E.lookup ci.name = none)
    (hback : EnvReadBack E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hadd : venv.addInduct vdecl = some venv') :
    EnvReadBack ((blockInfos (InductDecl.ofV vdecl) isUnsafe).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns (InductDecl.ofV vdecl) isUnsafe)
      (if isUnsafe then .unsafe else .safe) venv' where
  const_back {n vci} hn := by
    have hle := Env.LE.foldl_extend hfresh (blockInfos_nodup isUnsafe hadd)
    rcases (addInduct_exact hadd).1 hn with h | h
    · obtain ⟨ci, h1, h2, h3, h4⟩ := hback.const_back h
      exact ⟨ci, hle.lookup h1, h2, h3, h4⟩
    · obtain ⟨ci, hci, hname, huv, hty⟩ := blockInfos_cover_ofV vdecl isUnsafe _ h
      refine ⟨ci, ?_, blockInfos_allowed (InductDecl.ofV vdecl) isUnsafe ci hci, huv.symm, by rw [hty, toV_ofV]⟩
      have hn' : ci.name = n := hname
      rw [← hn']
      exact Env.lookup_foldl_extend_of_mem (blockInfos_nodup isUnsafe hadd) hci
  defeq_back {vdf} hd := by
    have hle := Env.LE.foldl_extend hfresh (blockInfos_nodup isUnsafe hadd)
    rcases (addInduct_exact hadd).2 hd with h | h
    · rcases hback.defeq_back h with ⟨c, ci, val, h1, h2, h3, h4⟩ | ⟨df, h1, h2⟩
      · exact Or.inl ⟨c, ci, val, hle.lookup h1, h2, h3, h4⟩
      · exact Or.inr ⟨df, Or.inl h1, h2⟩
    · refine Or.inr ⟨{ Equation.ofV vdf with isUnsafe }, Or.inr ?_, fun h' => ?_, rfl, toV_ofV _,
        toV_ofV _, toV_ofV _⟩
      · rw [blockEqns_ofV]
        exact List.mem_map_of_mem (f := fun v => { Equation.ofV v with isUnsafe }) h
      · rw [show isUnsafe = true from h']
        rfl

/-- **The erasure is kept across blocks**: when the extension installs a well-formed block in an
ordered environment that is exactly the erasure of an environment, the environment it grows into is
ordered and exactly the erasure of the environment with the block's records and equations. -/
theorem erasure_addInductive
    (hfresh : ∀ ci ∈ blockInfos (InductDecl.ofV vdecl) isUnsafe, E.lookup ci.name = none)
    (hsim : EnvSim E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hback : EnvReadBack E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hord : venv.Ordered) (hwf : vdecl.WF venv) (hadd : venv.addInduct vdecl = some venv') :
    venv'.Ordered ∧
    EnvSim ((blockInfos (InductDecl.ofV vdecl) isUnsafe).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns (InductDecl.ofV vdecl) isUnsafe)
      (if isUnsafe then .unsafe else .safe) venv' ∧
    EnvReadBack ((blockInfos (InductDecl.ofV vdecl) isUnsafe).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns (InductDecl.ofV vdecl) isUnsafe)
      (if isUnsafe then .unsafe else .safe) venv' :=
  ⟨VEnv.addInduct_WF hord hwf hadd, envSim_addInductive hsim hadd,
    envReadBack_addInductive hfresh hback hadd⟩

end Erasure

/-! ## 4. `Bool` -/

/-- A type with two constructors and no fields: `inductive I | f | t`. -/
def twoCtorDecl (I f t : Name) : InductDecl where
  uvars := 0
  params := []
  types := [{ name := I, type := .sort (.succ .zero), indices := [], level := .succ .zero,
              ctors := [⟨f, [], [], []⟩, ⟨t, [], [], []⟩] }]

/-- Lean's `Bool`. -/
abbrev boolDecl : InductDecl := twoCtorDecl `Bool `Bool.false `Bool.true

theorem succ_zero_wf : VLevel.WF 0 (.succ .zero) := by decide
theorem succ_zero_equiv : VLevel.succ VLevel.zero ≈ VLevel.succ VLevel.zero := by decide

/-- A type with two nullary constructors passes the extension's check in every environment. -/
theorem twoCtorDecl_wf (I f t : Name) (venv : VEnv) : (twoCtorDecl I f t).eraseV.WF venv := by
  show VInductDecl.WF venv ⟨0, [], [⟨I, .sort (.succ .zero), [], .succ .zero,
    [⟨f, [], [], []⟩, ⟨t, [], [], []⟩], none⟩]⟩
  refine ⟨by simp [VInductDecl.norig],
    fun t ht => by simp [VInductDecl.norig] at ht, trivial, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨succ_zero_wf, succ_zero_equiv, trivial,
      ⟨_, .sortDF succ_zero_wf succ_zero_wf succ_zero_equiv⟩⟩
  · intro envT hT dc hdc
    have hB : envT.constants I = some ⟨0, .sort (.succ .zero)⟩ :=
      VEnv.addConstList_mem hT (I, ⟨0, .sort (.succ .zero)⟩) (by simp [
        VInductDecl.typeConstants, VInductDecl.norig])
    simp only [VInductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    rcases hdc with rfl | rfl <;>
    · unfold VConstructor.WF
      refine ⟨trivial, trivial, fun _ h => by simp at h, ?_⟩
      exact ⟨trivial, ⟨_, .constDF (ls := []) (ls' := []) hB (fun _ h => nomatch h)
        (fun _ h => nomatch h) rfl .nil⟩⟩

theorem twoCtor_names (I f t : Name) (isUnsafe : Bool) :
    (blockInfos (twoCtorDecl I f t) isUnsafe).map ConstInfo.name = [I, f, t, recName I] := rfl

theorem twoCtor_allConsts_names (I f t : Name) :
    (allConsts (twoCtorDecl I f t).eraseV).map Prod.fst = [I, f, t, recName I] := rfl

/-- The erasure of `Bool` is installed in every lean4lean environment without its
names. -/
theorem twoCtor_installed {I f t : Name} {venv : VEnv} (hd : [I, f, t, recName I].Nodup)
    (hf : ∀ n ∈ [I, f, t, recName I], venv.constants n = none) :
    ∃ venv', venv.addInduct (twoCtorDecl I f t).eraseV = some venv' :=
  addInduct_isSome (by rw [twoCtor_allConsts_names]; exact hd) (fun c hc =>
    hf c.1 (by rw [← twoCtor_allConsts_names]; exact List.mem_map_of_mem hc))

theorem bool_names_nodup : [`Bool, `Bool.false, `Bool.true, recName `Bool].Nodup := by
  simp [recName]

theorem bool_names_notQuot : ∀ n ∈ [`Bool, `Bool.false, `Bool.true, recName `Bool],
    isQuotFamily n = false := by
  simp [recName, isQuotFamily, quotName, quotMkName, quotLiftName, quotIndName]

/-- The environment with `Bool`, and its equations. -/
def boolEnv : Env := (blockInfos boolDecl false).foldl Env.extend Env.empty
def boolEqs : Equation → Prop := fun df => (fun _ => False) df ∨ df ∈ blockEqns boolDecl false

theorem twoCtor_typeInfos (I f t : Name) (isUnsafe : Bool) :
    typeInfos (twoCtorDecl I f t) isUnsafe = [typeInfo (twoCtorDecl I f t) isUnsafe
      { name := I, type := .sort (.succ .zero), indices := [], level := .succ .zero,
        ctors := [⟨f, [], [], []⟩, ⟨t, [], [], []⟩] }] := rfl

/-- **A type with two constructors and no fields passes the block check over the specification's
judgment**, in every environment, with or without the extensions. -/
theorem twoCtorDecl_typedWF (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop)
    (I f t : Name) (isUnsafe : Bool) :
    Block.WF (typedJ ext pg E eqs (if isUnsafe then .unsafe else .safe))
      (InEnvOf E eqs (if isUnsafe then .unsafe else .safe))
      (typedJ ext pg ((typeInfos (twoCtorDecl I f t) isUnsafe).foldl Env.extend E) eqs
        (if isUnsafe then .unsafe else .safe)) (twoCtorDecl I f t) := by
  refine ⟨by simp [twoCtorDecl, InductDecl.norig],
    fun ty hty => by simp [twoCtorDecl, InductDecl.norig] at hty, trivial, ?_, ?_⟩
  · intro ty hty
    simp only [twoCtorDecl, List.mem_singleton] at hty
    subst hty
    exact ⟨succ_zero_wf, succ_zero_equiv, trivial,
      ⟨_, TypedDefEq.sortDF succ_zero_wf succ_zero_wf succ_zero_equiv⟩⟩
  · intro dc hdc
    have hmem : typeInfo (twoCtorDecl I f t) isUnsafe
        { name := I, type := .sort (.succ .zero), indices := [], level := .succ .zero,
          ctors := [⟨f, [], [], []⟩, ⟨t, [], [], []⟩] } ∈ typeInfos (twoCtorDecl I f t) isUnsafe := by
      rw [twoCtor_typeInfos]; exact List.mem_singleton_self _
    have hB : ((typeInfos (twoCtorDecl I f t) isUnsafe).foldl Env.extend E).lookup I =
        some (typeInfo (twoCtorDecl I f t) isUnsafe
          { name := I, type := .sort (.succ .zero), indices := [], level := .succ .zero,
            ctors := [⟨f, [], [], []⟩, ⟨t, [], [], []⟩] }) := by
      rw [twoCtor_typeInfos]; exact Env.lookup_extend_self _ _
    have ha := blockInfos_allowed _ isUnsafe _ (typeInfos_sublist _ isUnsafe _ hmem)
    simp only [twoCtorDecl, InductDecl.ctors, List.zipIdx_cons, List.zipIdx_nil,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.mem_nil_iff, or_false] at hdc
    rcases hdc with rfl | rfl <;>
    · refine ⟨trivial, trivial, fun _ h => by simp at h, ?_⟩
      exact ⟨trivial, ⟨_, TypedDefEq.constDF (ls := []) (ls' := []) hB ha succ_zero_wf
        (fun _ h => nomatch h) (fun _ h => nomatch h) rfl .nil⟩⟩

theorem bool_notQuot : ∀ ci ∈ blockInfos boolDecl false, isQuotFamily ci.name = false :=
  fun ci hci => bool_names_notQuot _ (by
    rw [← twoCtor_names _ _ _ false]; exact List.mem_map_of_mem hci)

theorem bool_fresh {E : Env}
    (h : ∀ n ∈ [`Bool, `Bool.false, `Bool.true, recName `Bool], E.lookup n = none) :
    ∀ ci ∈ blockInfos boolDecl false, E.lookup ci.name = none := fun ci hci =>
  h _ (by rw [← twoCtor_names _ _ _ false]; exact List.mem_map_of_mem hci)

/-- **`Bool` is admitted** from the empty environment, checked over the specification's
judgment. -/
theorem admit_bool (ext : Bool) (pg : ProjGuardPolicy) (policy : AxiomPolicy) :
    TypedDeclStep ext pg policy (Env.empty, fun _ => False) (boolEnv, boolEqs) :=
  .addInductive false boolDecl (fun h => nomatch h) bool_notQuot (fun _ _ => rfl)
    (by rw [twoCtor_names]; exact bool_names_nodup)
    (twoCtorDecl_typedWF ext pg Env.empty (fun _ => False) _ _ _ false) (.ordinary rfl rfl (by decide +kernel))

/-! ## 5. Refusals: open equations, forged records, dropped equations -/

section Refused

variable {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}

/-- An open equation. -/
def openEqn : Equation := ⟨0, .bvar 0, .bvar 0, .bvar 0, false⟩

/-- **No admitted environment has an open equation.** -/
theorem open_equation_refused {E : Env} {eqs : Equation → Prop}
    (h : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) : ¬ eqs openEqn :=
  fun hq => by
    have := (h.envClosed_of_empty.eqn_closed hq).1
    simp [openEqn, Expr.ClosedN] at this

/-- A record of `Bool` that lists only `Bool.false` as a constructor. -/
def forgedBoolInfos : List ConstInfo :=
  .inductInfo `Bool 0 (.sort (.succ .zero)) 0 0 0 [`Bool] [`Bool.false] false false false ::
    (blockInfos boolDecl false).tail

def forgedBoolEnv : Env := forgedBoolInfos.foldl Env.extend Env.empty

theorem bool_tail : (blockInfos boolDecl false).tail =
    [Block.ctorInfo boolDecl false 0 ⟨`Bool.false, [], [], []⟩,
      Block.ctorInfo boolDecl false 0 ⟨`Bool.true, [], [], []⟩, Block.recInfo boolDecl false 0] := rfl

theorem bool_ctorInfo_false : Block.ctorInfo boolDecl false 0 ⟨`Bool.false, [], [], []⟩ =
    .ctorInfo `Bool.false 0 (.const `Bool []) `Bool 0 0 0 false := by
  unfold Block.ctorInfo
  congr 1

theorem forged_names : forgedBoolInfos.map ConstInfo.name =
    [`Bool, `Bool.false, `Bool.true, recName `Bool] := rfl

theorem forged_lookup {ci : ConstInfo} (h : ci ∈ forgedBoolInfos) :
    forgedBoolEnv.lookup ci.name = some ci :=
  Env.lookup_foldl_extend_of_mem (by rw [forged_names]; exact bool_names_nodup) h

theorem forged_typed {n : Name} {ci : ConstInfo} (hl : forgedBoolEnv.lookup n = some ci)
    (hty : ci.type = .const `Bool []) (huv : ci.uvars = 0) (hs : ci.isUnsafe = false)
    (hp : ci.isPartial = false) :
    TypedHasType true pg forgedBoolEnv (fun _ => False) 0 .safe [] (.const n []) (.const `Bool []) := by
  have h := TypedDefEq.constDF (ext := true) (pg := pg) (eqs := fun _ => False) (U := 0)
    (safety := .safe) (Γ := []) (ls := []) (ls' := []) hl
    ⟨fun h => (by rw [hs] at h; cases h), fun h => (by rw [hp] at h; cases h)⟩
    (by rw [hty, huv]; simp [Expr.LevelWF]) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (by rw [huv]; rfl) .nil
  rw [hty] at h
  exact h

/-- **Under a forged record of `Bool`, structure eta proves `Bool.true ≡ Bool.false : Bool`.** The
record lists `Bool.false` as the only constructor of `Bool`, while `Bool.true` is a constructor of
`Bool`. -/
theorem forged_derives_true_eq_false :
    TypedDefEq true pg forgedBoolEnv (fun _ => False) 0 .safe []
      (.const `Bool.true []) (.const `Bool.false []) (.const `Bool []) := by

  have hI : forgedBoolEnv.lookup `Bool =
      some (.inductInfo `Bool 0 (.sort (.succ .zero)) 0 0 0 [`Bool] [`Bool.false] false false false) :=
    forged_lookup (List.mem_cons_self ..)
  have hF : forgedBoolEnv.lookup `Bool.false =
      some (.ctorInfo `Bool.false 0 (.const `Bool []) `Bool 0 0 0 false) :=
    forged_lookup (ci := .ctorInfo `Bool.false 0 (.const `Bool []) `Bool 0 0 0 false)
      (by rw [forgedBoolInfos, bool_tail, bool_ctorInfo_false]; simp)
  have hT : ∃ ci, forgedBoolEnv.lookup `Bool.true = some ci ∧ ci.type = .const `Bool [] ∧
      ci.uvars = 0 ∧ ci.isUnsafe = false ∧ ci.isPartial = false := by
    refine ⟨Block.ctorInfo boolDecl false 0 ⟨`Bool.true, [], [], []⟩,
      forged_lookup (ci := Block.ctorInfo boolDecl false 0 ⟨`Bool.true, [], [], []⟩) ?_, rfl, rfl,
      rfl, rfl⟩
    rw [forgedBoolInfos, bool_tail]; simp
  obtain ⟨ci, hl, hty, huv, hs, hp⟩ := hT
  exact TypedDefEq.structEta (ls := []) (params := []) (ΔC := [])
    (BC := .const `Bool []) rfl hI hF rfl rfl rfl
    (forged_typed hl hty huv hs hp) (forged_typed hF rfl rfl rfl rfl)


/-- The forged environment does not list its constructors: `Bool.true` names `Bool`, whose record
lists only `Bool.false`. -/
theorem forgedBoolEnv_not_ctorsListed : ¬ CtorsListed forgedBoolEnv := fun h => by
  have hI : forgedBoolEnv.lookup `Bool =
      some (.inductInfo `Bool 0 (.sort (.succ .zero)) 0 0 0 [`Bool] [`Bool.false] false false
        false) :=
    forged_lookup (List.mem_cons_self ..)
  have hT : forgedBoolEnv.lookup `Bool.true =
      some (Block.ctorInfo boolDecl false 0 ⟨`Bool.true, [], [], []⟩) :=
    forged_lookup (ci := Block.ctorInfo boolDecl false 0 ⟨`Bool.true, [], [], []⟩)
      (by simp [forgedBoolInfos, bool_tail])
  obtain ⟨ti, h1, h2⟩ := h hT (I := `Bool) rfl
  rw [hI] at h1
  cases h1
  simp [ConstInfo.ctorsOf] at h2

/-- **The forged record of `Bool` is refused**: no admission history from the empty environment
reaches it, whatever the equations. -/
theorem forged_bool_refused (eqs : Equation → Prop) :
    ¬ TypedEnvExt ext pg policy (Env.empty, fun _ => False) (forgedBoolEnv, eqs) :=
  fun h => forgedBoolEnv_not_ctorsListed h.ctorsListed_of_empty

/-- In particular, no single admission from the empty environment installs it. -/
theorem forged_bool_step_refused (eqs : Equation → Prop) :
    ¬ TypedDeclStep ext pg policy (Env.empty, fun _ => False) (forgedBoolEnv, eqs) :=
  fun h => forged_bool_refused eqs (.step (.refl _) h)

/-- `Bool` has a computation rule. -/
theorem bool_has_rule : ∃ df, boolEqs df :=
  ⟨_, Or.inr (List.mem_map_of_mem (List.mem_append_left _ (List.mem_cons_self ..)))⟩

/-- **No equation is dropped**: after `Bool`, no admission history reaches an environment without
equations. -/
theorem bool_rules_kept (E' : Env) :
    ¬ TypedEnvExt ext pg policy (boolEnv, boolEqs) (E', fun _ => False) := fun h =>
  let ⟨_, hdf⟩ := bool_has_rule
  h.eqs_mono (st := (boolEnv, boolEqs)) hdf

end Refused

end Mettapedia.Languages.Lean.Spec
