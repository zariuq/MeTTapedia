module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.SpecStages
public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Read
public import Mettapedia.Languages.Lean.ConLecheModel.InductiveEta
public import Mettapedia.Languages.Lean.ConLecheModel.ZFSetInstance
public import Mettapedia.Languages.Lean.Spec.Admission
public import ConLeche.Model.PureChecker
public import Lean4Lean.Theory.Typing.Meta

/-!
# A model of the translated stream is a model of the admitted environment, in the set semantics

Fix a con-leche model whose clause holds at every record con-leche reads off the translated
stream. Read as a model of the specification (`toSModel`), it models every environment the
specification admits along the stream (`SModel.Models`), one declaration at a time
(`step_specHolds`), and the core's judgments hold in it (`SModel.holds_core`):

* an axiom, an opaque, a definition and a theorem: the type is a well denoted type by the core's
  typing of it, the constant a member of it by its clause; a definition is its value by its
  clause, the value not using con-leche's hole; a theorem is its proof, both members of one
  proposition;
* the quotient's records, one at a time, are typed by lean4lean's quotient (read back as the
  core's typing) and members of their types by their clauses; its computation rule holds by
  `Quot.lift`'s clause;
* a block's type formers, constructors and recursors, segment by segment, are typed by lean4lean's
  block (`VInductDecl.WF` and the recursors' typing, read back) and members of their types by their
  clauses; its computation rules hold by the recursors' clauses (`iota_holds`), and its η rules in
  every model of the block up to them (`etaRule_holds`).

So a stream the specification admits and con-leche accepts has a model in the specification's
own set semantics (`specModel_of_upstream`), and with ω inaccessible cardinals no closed term of
the core proves `False` over it (`specConsistent_of_upstream`, through `SModel.no_false_core`).

The typing of the records the specification generates (recursors, computation and η rules, the
quotient's records and rule) is lean4lean's, read back through the exact correspondence of the
core with lean4lean's judgment (`IsErasure`); the soundness argument is the set semantics of the
specification's own judgment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.ConLecheModel
open Block

universe u

variable {V : Type u} [ConLeche.SetTheory V] (model : ConLeche.Name → List Nat → V)

/-- **The admitted environment `(E, eqs)` is modeled by `model`** in the specification's set
semantics, and has an erasure to lean4lean. -/
def SpecHolds (E : Spec.Env) (eqs : Equation → Prop) : Prop :=
  ∃ venv, IsErasure E eqs .safe venv ∧ (toSModel model).Models E eqs .safe

theorem SpecHolds.empty : SpecHolds model Spec.Env.empty (fun _ => False) :=
  ⟨VEnv.empty, IsErasure.empty _,
    { const := fun h => by cases h
      delta := fun h => by cases h
      eqn := fun h => h.elim }⟩

variable {model}

/-! ## The hole -/

/-- **A typed value of an environment with no record named by the hole does not use it.** -/
theorem usesSorry_eq_false {E : Spec.Env} {eqs : Equation → Prop} {venv : VEnv}
    (he : IsErasure E eqs .safe venv) (hhole : ∀ c ci, E.lookup c = some ci → ¬ IsHole (name c))
    {U : Nat} {v : Spec.Expr} {vv vty : VExpr} (hv : toV v = some vv)
    (ht : venv.HasType U [] vv vty) : ConLeche.usesSorry (expr v) = false := by
  apply usesSorry_expr hv
  have hcc := VModel.Ordered.constClosed he.1
  have hall := (VModel.allConsts_of_isDefEq_aux hcc.const_closed hcc.defeq_closed ht
    (fun _ h => nomatch h)).1
  refine VModel.allConsts_mono (fun c hc => ?_) hall
  obtain ⟨vci, hvci⟩ := hc
  obtain ⟨ci, hci, -⟩ := he.2.2.const_back hvci
  exact hhole c ci hci

/-! ## The quotient -/

theorem allowed_quotInfos : ∀ ci ∈ quotInfos, constAllowed .safe ci := by
  intro ci hci
  simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
  rcases hci with rfl | rfl | rfl | rfl <;>
    exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- The quotient's computation rule is the image of lean4lean's. -/
theorem ofV_quotDefEq : Equation.ofV quotDefEq = quotEqn := by
  obtain ⟨h0, h1, h2, h3⟩ := toV_quotEqn
  rw [toV_eq_some] at h1 h2 h3
  simp only [Equation.ofV, ← h0, ← h1, ← h2, ← h3]
  rfl

/-- **The quotient's computation rule holds**, by `Quot.lift`'s clause. -/
theorem quotDefEq_holds
    (hcL : ConLeche.ModelOf model (readCL (.quotInfo quotLiftName 2 canonicalQuotLiftType .lift)))
    (ns : List Nat) (hns : ns.length = quotDefEq.uvars) :
    (toSModel model).toV.eval ns [] quotDefEq.lhs = (toSModel model).toV.eval ns [] quotDefEq.rhs := by
  have hns2 : ns.length = 2 := hns
  obtain ⟨-, hl, hr, -⟩ := toV_quotEqn
  rw [← evalS_ofV, ← evalS_ofV, ← toV_eq_some.mp hl, ← toV_eq_some.mp hr,
    ← eval_expr_evalS_closed model hns2, ← eval_expr_evalS_closed model hns2]
  simp only [readCL, quotKind] at hcL
  rw [quotAt_lift] at hcL
  have hrule := (hcL ns (by
    simp [constVal, paramNames_length, hns2, ConLeche.ConstantInfo.toConstantVal])).2
  simp only at hrule
  have hall := hrule 0 _ rfl _ iotaEqOf_quotLift
  rw [forallBinders_iff] at hall
  have hT : ∀ ρl : List V, ConLeche.Expr.eval model (assign 2 ns) ConLeche.σ₀ (env ρl)
      (expr quotEqn.rhs) = ConLeche.Expr.eval model (assign 2 ns) ConLeche.σ₀ ConLeche.ρ₀
        (expr quotEqn.rhs) := by
    intro ρl
    rw [eval_expr_evalS model hns2 _ _ ρl, eval_expr_evalS_closed model hns2,
      SModel.evalS_closed _ _ _ quotEqn_closed.2.1]
  exact lamTel_eq_of_rule model _ hall hT

/-- **The quotient's declaration keeps the model**: its four records, one at a time, typed by
lean4lean's quotient and members of their types by their clauses, then its computation rule. -/
theorem specHolds_addQuot {E : Spec.Env} {eqs : Equation → Prop}
    (hholds : SpecHolds model E eqs) (hE : EnvClosed E eqs) (hnu : E.NoUnsafe)
    (heq : EqInstalled E) (hfresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none)
    (hcl : ∀ ci ∈ quotInfos, ConLeche.ModelOf model (readCL ci)) :
    SpecHolds model E.addQuot (fun df => eqs df ∨ df = quotEqn) := by
  obtain ⟨venv, he, hM⟩ := hholds
  -- `Eq` in the erasure, as lean4lean's quotient needs it
  have hready : venv.constants ``Eq = some eqConst := by
    obtain ⟨nP, nI, nN, all, c, r, f, u, hEq, -⟩ := heq
    have hallow : constAllowed .safe
        (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] r f u) :=
      ⟨fun h => absurd (hnu _ _ hEq) (by rw [h]; decide), fun h => by cases h⟩
    obtain ⟨vty, hvty, hv⟩ := he.2.1.const_sim hEq hallow
    change toV canonicalEqType = some vty at hvty
    rw [toV_canonicalEqType] at hvty
    cases hvty
    exact hv
  have hmem : ∀ ci ∈ quotInfos, ∀ ns : List Nat, ns.length = ci.uvars →
      (toSModel model).const ci.name ns ∈ˢ (toSModel model).evalS ns [] ci.type :=
    fun ci hci ns hns => memS_of_modelOf (hcl ci hci) (readCL_quot ci hci) ns hns
  have m1 : ConstInfo.quotInfo quotName 1 canonicalQuotType .type ∈ quotInfos := by
    simp [quotInfos]
  have m2 : ConstInfo.quotInfo quotMkName 1 canonicalQuotMkType .ctor ∈ quotInfos := by
    simp [quotInfos]
  have m3 : ConstInfo.quotInfo quotLiftName 2 canonicalQuotLiftType .lift ∈ quotInfos := by
    simp [quotInfos]
  have m4 : ConstInfo.quotInfo quotIndName 1 canonicalQuotIndType .ind ∈ quotInfos := by
    simp [quotInfos]
  obtain ⟨hTq, -, hTm, -, hTl, -, hTi, -⟩ := toV_quotInfos
  have hclosedQ := quotInfos_closed
  have n21 : quotMkName ≠ quotName := by simp [quotMkName, quotName]
  have n31 : quotLiftName ≠ quotName := by simp [quotLiftName, quotName]
  have n32 : quotLiftName ≠ quotMkName := by simp [quotLiftName, quotMkName]
  have n41 : quotIndName ≠ quotName := by simp [quotIndName, quotName]
  have n42 : quotIndName ≠ quotMkName := by simp [quotIndName, quotMkName]
  have n43 : quotIndName ≠ quotLiftName := by simp [quotIndName, quotLiftName]
  -- `Quot`
  obtain ⟨venv1, hadd1, he1, hM1⟩ := stage_records (cis := [.quotInfo quotName 1 canonicalQuotType .type])
    (vcs := [(``Quot, quotConst)]) he hM hE
    (fun ci h => by rw [List.mem_singleton.mp h]; exact hfresh _ m1) (by simp)
    (fun ci h => by rw [List.mem_singleton.mp h]; rfl)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact allowed_quotInfos _ m1)
    (by rw [toV_eq_some.mp hTq]; rfl)
    (fun c h => by rw [List.mem_singleton.mp h]; exact ⟨_, by type_tac⟩)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact hmem _ m1)
  have hQ1 : venv1.constants ``Quot = some quotConst :=
    VEnv.addConstList_mem hadd1 _ (List.mem_singleton_self _)
  have hEq1 : venv1.constants ``Eq = some eqConst := (VEnv.addConstList_le hadd1).constants hready
  have hE1 : EnvClosed (E.extend (.quotInfo quotName 1 canonicalQuotType .type)) eqs :=
    hE.extend (hclosedQ _ m1) (fun _ h => by cases h)
  -- `Quot.mk`
  obtain ⟨venv2, hadd2, he2, hM2⟩ := stage_records
    (cis := [.quotInfo quotMkName 1 canonicalQuotMkType .ctor])
    (vcs := [(``Quot.mk, quotMkConst)]) he1 hM1 hE1
    (fun ci h => by
      rw [List.mem_singleton.mp h]
      exact (Spec.Env.lookup_extend_ne _ _ n21).trans (hfresh _ m2))
    (by simp) (fun ci h => by rw [List.mem_singleton.mp h]; rfl)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact allowed_quotInfos _ m2)
    (by rw [toV_eq_some.mp hTm]; rfl)
    (fun c h => by rw [List.mem_singleton.mp h]; exact ⟨_, by type_tac⟩)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact hmem _ m2)
  have hQ2 : venv2.constants ``Quot = some quotConst := (VEnv.addConstList_le hadd2).constants hQ1
  have hMk2 : venv2.constants ``Quot.mk = some quotMkConst :=
    VEnv.addConstList_mem hadd2 _ (List.mem_singleton_self _)
  have hEq2 : venv2.constants ``Eq = some eqConst := (VEnv.addConstList_le hadd2).constants hEq1
  have hE2 := hE1.extend (ci := .quotInfo quotMkName 1 canonicalQuotMkType .ctor) (hclosedQ _ m2)
    (fun _ h => by cases h)
  -- `Quot.lift`
  obtain ⟨venv3, hadd3, he3, hM3⟩ := stage_records
    (cis := [.quotInfo quotLiftName 2 canonicalQuotLiftType .lift])
    (vcs := [(``Quot.lift, quotLiftConst)]) he2 hM2 hE2
    (fun ci h => by
      rw [List.mem_singleton.mp h]
      exact ((Spec.Env.lookup_extend_ne _ _ n32).trans
        (Spec.Env.lookup_extend_ne _ _ n31)).trans (hfresh _ m3))
    (by simp) (fun ci h => by rw [List.mem_singleton.mp h]; rfl)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact allowed_quotInfos _ m3)
    (by rw [toV_eq_some.mp hTl]; rfl)
    (fun c h => by rw [List.mem_singleton.mp h]; exact ⟨_, by type_tac⟩)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact hmem _ m3)
  have hQ3 : venv3.constants ``Quot = some quotConst := (VEnv.addConstList_le hadd3).constants hQ2
  have hMk3 : venv3.constants ``Quot.mk = some quotMkConst :=
    (VEnv.addConstList_le hadd3).constants hMk2
  have hLift3 : venv3.constants ``Quot.lift = some quotLiftConst :=
    VEnv.addConstList_mem hadd3 _ (List.mem_singleton_self _)
  have hEq3 : venv3.constants ``Eq = some eqConst := (VEnv.addConstList_le hadd3).constants hEq2
  have hE3 := hE2.extend (ci := .quotInfo quotLiftName 2 canonicalQuotLiftType .lift)
    (hclosedQ _ m3) (fun _ h => by cases h)
  -- `Quot.ind`
  obtain ⟨venv4, hadd4, he4, hM4⟩ := stage_records
    (cis := [.quotInfo quotIndName 1 canonicalQuotIndType .ind])
    (vcs := [(``Quot.ind, quotIndConst)]) he3 hM3 hE3
    (fun ci h => by
      rw [List.mem_singleton.mp h]
      exact (((Spec.Env.lookup_extend_ne _ _ n43).trans
        (Spec.Env.lookup_extend_ne _ _ n42)).trans
          (Spec.Env.lookup_extend_ne _ _ n41)).trans (hfresh _ m4))
    (by simp) (fun ci h => by rw [List.mem_singleton.mp h]; rfl)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact allowed_quotInfos _ m4)
    (by rw [toV_eq_some.mp hTi]; rfl)
    (fun c h => by rw [List.mem_singleton.mp h]; exact ⟨_, by type_tac⟩)
    (fun ci h => by rw [List.mem_singleton.mp h]; exact hmem _ m4)
  have hMk4 : venv4.constants ``Quot.mk = some quotMkConst :=
    (VEnv.addConstList_le hadd4).constants hMk3
  have hLift4 : venv4.constants ``Quot.lift = some quotLiftConst :=
    (VEnv.addConstList_le hadd4).constants hLift3
  have hEq4 : venv4.constants ``Eq = some eqConst := (VEnv.addConstList_le hadd4).constants hEq3
  have hE4 := hE3.extend (ci := .quotInfo quotIndName 1 canonicalQuotIndType .ind)
    (hclosedQ _ m4) (fun _ h => by cases h)
  -- the computation rule
  have hwf : quotDefEq.WF venv4 := ⟨by type_tac, by type_tac⟩
  obtain ⟨he5, hM5⟩ := stage_eqns (vdfs := [quotDefEq]) he4 hM4 hE4
    (fun v h => by rw [List.mem_singleton.mp h]; exact hwf)
    (fun v h ns hns => by
      rw [List.mem_singleton.mp h] at hns ⊢
      exact quotDefEq_holds (hcl _ m3) ns hns)
  have hq : (fun df => eqs df ∨ df ∈ [quotDefEq].map Equation.ofV) =
      (fun df => eqs df ∨ df = quotEqn) := by
    funext df
    simp only [List.map_cons, List.map_nil, List.mem_singleton, ofV_quotDefEq]
  rw [hq] at he5 hM5
  have hlk : ((((E.extend (.quotInfo quotName 1 canonicalQuotType .type)).extend
      (.quotInfo quotMkName 1 canonicalQuotMkType .ctor)).extend
        (.quotInfo quotLiftName 2 canonicalQuotLiftType .lift)).extend
          (.quotInfo quotIndName 1 canonicalQuotIndType .ind)).lookup = E.addQuot.lookup := by
    simp only [Spec.Env.addQuot, quotInfos, List.foldl_cons, List.foldl_nil]
  simp only [List.foldl_cons, List.foldl_nil] at he5 hM5
  exact ⟨_, isErasure_congr_lookup hlk he5, SModel.Models.congr_lookup hlk hM5⟩

/-! ## Blocks -/

/-- Records added after others, with distinct names fresh in the environment, are fresh where
they are added. -/
theorem fresh_after {E : Spec.Env} {P Q : List ConstInfo}
    (hfresh : ∀ ci ∈ P ++ Q, E.lookup ci.name = none)
    (hnd : ((P ++ Q).map ConstInfo.name).Nodup) :
    ∀ ci ∈ Q, (P.foldl Spec.Env.extend E).lookup ci.name = none := by
  intro ci hci
  rw [List.map_append] at hnd
  have hn : ci.name ∉ P.map ConstInfo.name := fun hm =>
    (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_map_of_mem hci) rfl
  rw [Spec.Env.lookup_foldl_extend_of_not_mem hn]
  exact hfresh ci (List.mem_append_right _ hci)

/-- **The computation rules of a block hold** in the model, by its recursors' clauses. -/
theorem block_iota {v : VInductDecl} {env envT envR : VEnv} (hvwf : v.WF env)
    (hT : env.addConstList v.typeConstants = some envT) (henvI : (iotaEnv v envR).Ordered)
    (hrec : ∀ d < v.ntypes,
      ConLeche.ModelOf model (blockConst (Block.recInfo (InductDecl.ofV v) false d))) :
    ∀ df ∈ v.iotaRules, ∀ ns : List Nat, ns.length = df.uvars →
      (toSModel model).toV.eval ns [] df.lhs = (toSModel model).toV.eval ns [] df.rhs := by
  intro df hdf ns hns
  have hdf' := hdf
  unfold VInductDecl.iotaRules at hdf
  obtain ⟨m, hm, hdf⟩ := List.mem_mapIdx.1 hdf
  obtain ⟨⟨d, c⟩, hp⟩ : ∃ p, v.ctors[m] = p := ⟨_, rfl⟩
  rw [hp] at hdf
  subst hdf
  have hmdc : v.ctors[m]? = some (d, c) := by rw [List.getElem?_eq_getElem hm, hp]
  have hdc : (d, c) ∈ v.ctors := List.mem_of_getElem? hmdc
  have hd : d < v.ntypes := lt_ntypes_of_mem_ctors hdc
  -- the rule's position among its type former's
  have hmem : ((d, Constructor.ofV c), m) ∈
      ((InductDecl.ofV v).ctors.zipIdx.filter fun p => decide (p.1.1 = d)) := by
    refine List.mem_filter.2 ⟨?_, by simp⟩
    apply List.mk_mem_zipIdx_iff_getElem?.2
    rw [InductDecl.ctors_ofV, List.getElem?_map, hmdc]
    rfl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmem
  -- the result's indices
  have hret : (Constructor.ofV c).ret.length = ((InductDecl.ofV v).indicesOf d).length := by
    obtain ⟨-, hr, -, -⟩ := hvwf.2.2.2.2 envT hT (d, c) hdc
    simpa [Constructor.ofV, InductDecl.indicesOf_ofV] using hr.length_eq
  -- the sides of the rule
  have hl : toV ((InductDecl.ofV v).iotaRule m d (Constructor.ofV c)).lhs =
      some (v.iotaRule m d c).lhs := by
    rw [InductDecl.iotaRule_ofV]; exact toV_ofV _
  have hr : toV ((InductDecl.ofV v).iotaRule m d (Constructor.ofV c)).rhs =
      some (v.iotaRule m d c).rhs := by
    rw [InductDecl.iotaRule_ofV]; exact toV_ofV _
  have hclosed := (henvI.closed.2 (VEnv.foldl_addDefEq_mem hdf')).2.1
  exact iota_holds model (by rw [InductDecl.ntypes_ofV]; exact hd) hi hret (hrec d hd)
    hl hr hclosed ns (by rw [InductDecl.recUvars_ofV]; exact hns)

/-- **The η rules of a block hold** in every model of the block up to its computation rules. -/
theorem block_eta {v : VInductDecl} {env envT envC envR : VEnv} (henv : env.Ordered)
    (hvwf : v.WF env) (hT : env.addConstList v.typeConstants = some envT)
    (hC : envT.addConstList v.ctorConstants = some envC)
    (hR : envC.addConstList v.recConstants = some envR)
    (hm : (toSModel model).toV.Models (iotaEnv v envR)) :
    ∀ df ∈ v.etaRules, ∀ ns : List Nat, ns.length = df.uvars →
      (toSModel model).toV.eval ns [] df.lhs = (toSModel model).toV.eval ns [] df.rhs := by
  intro df hdf ns hns
  unfold VInductDecl.etaRules at hdf
  split at hdf
  · rename_i hlarge
    obtain ⟨d, -, hdf⟩ := List.mem_filterMap.1 hdf
    cases hsc : v.structCtor d with
    | none => rw [hsc] at hdf; cases hdf
    | some c =>
      rw [hsc, Option.map_some, Option.some.injEq] at hdf
      subst hdf
      exact etaRule_holds henv hvwf hT hC hR hm hsc hlarge hns
  · cases hdf

/-- **A block keeps the model**: its type formers, constructors and recursors, segment by segment,
typed by lean4lean's block and members of their types by their clauses; then its computation
rules, by the recursors' clauses; then its η rules, in the model of the block up to them. -/
theorem specHolds_addInductive {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Equation → Prop}
    {decl : InductDecl} (hholds : SpecHolds model E eqs) (hE : EnvClosed E eqs)
    (hfresh : ∀ ci ∈ blockInfos decl false, E.lookup ci.name = none)
    (hnodup : ((blockInfos decl false).map ConstInfo.name).Nodup)
    (hwf : Block.WF (typedJ false pg E eqs .safe) (Block.InEnvOf E eqs .safe)
      (typedJ false pg ((typeInfos decl false).foldl Spec.Env.extend E) eqs .safe) decl)
    (hE' : EnvClosed ((blockInfos decl false).foldl Spec.Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns decl false))
    (hcl : ∀ ci ∈ blockInfos decl false, ¬ IsTypeOrCtor ci → ConLeche.ModelOf model (readCL ci))
    (hmem : ∀ ci ∈ blockInfos decl false, IsTypeOrCtor ci →
      ∀ ns : List Nat, ns.length = ci.uvars →
        (toSModel model).const ci.name ns ∈ˢ (toSModel model).evalS ns [] ci.type) :
    SpecHolds model ((blockInfos decl false).foldl Spec.Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns decl false) := by
  obtain ⟨venv, he, hM⟩ := hholds
  obtain ⟨v, hv, hvwf⟩ := (blockWF_core_iff (isUnsafe := false) he
    (fun ci hci => hfresh ci (typeInfos_sublist _ _ ci hci))
    (Block.typeInfos_nodup hnodup)).mp hwf
  have hB : blockInfos decl false = blockInfos (InductDecl.ofV v) false := by
    rw [← blockInfos_strip decl false, hv]
  have hQ : blockEqns decl false = blockEqns (InductDecl.ofV v) false := by
    rw [← blockEqns_strip decl false, hv]
  rw [hB] at hfresh hnodup hcl hmem hE' ⊢
  rw [hQ] at hE' ⊢
  -- lean4lean's stages
  obtain ⟨venv', hadd⟩ := addInduct_isSome (venv := venv) (decl := v)
    (by rw [← blockInfos_names_ofV _ false]; exact hnodup) (fun c hc => by
      obtain ⟨ci, hci, hn, -, -⟩ := blockInfos_cover_ofV v false c hc
      rw [← hn]; exact he.constants_none (hfresh ci hci))
  unfold VEnv.addInduct at hadd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at hadd
  obtain ⟨envT, hT, envC, hC, envR, hR, -⟩ := hadd
  obtain ⟨henvT, henvC, henvR, henvI⟩ := stages_ordered he.1 hvwf hT hC hR
  -- the block's three segments of records
  let D := InductDecl.ofV v
  let A := (D.types.take D.norig).map (typeInfo D false)
  let B := (D.ctors.filter (·.1 < D.norig)).map (fun p => ctorInfo D false p.1 p.2)
  let C := (List.range D.ntypes).map (recInfo D false)
  have hABC : blockInfos D false = A ++ B ++ C := rfl
  rw [hABC] at hfresh hnodup hcl hmem hE' ⊢
  rw [List.foldl_append, List.foldl_append] at hE' ⊢
  have hlkE : ∀ ci ∈ A ++ B ++ C, (C.foldl Spec.Env.extend (B.foldl Spec.Env.extend
      (A.foldl Spec.Env.extend E))).lookup ci.name = some ci := by
    intro ci hci
    rw [← List.foldl_append, ← List.foldl_append, ← List.append_assoc]
    exact Spec.Env.lookup_foldl_extend_of_mem hnodup hci
  have hnoD : ∀ ci ∈ A ++ B ++ C, ci.deltaValue? = none := fun ci hci =>
    blockInfos_noDelta D false ci (by rw [hABC]; exact hci)
  have hal : ∀ ci ∈ A ++ B ++ C, constAllowed .safe ci := fun ci hci =>
    blockInfos_allowed D false ci (by rw [hABC]; exact hci)
  have hcA : A.map (fun ci => (ci.name, ci.uvars, ci.type)) =
      v.typeConstants.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) := by
    rw [← InductDecl.typeConstants_ofV, List.map_map]
    rfl
  have hcB : B.map (fun ci => (ci.name, ci.uvars, ci.type)) =
      v.ctorConstants.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) := by
    rw [← InductDecl.ctorConstants_ofV, List.map_map]
    exact List.map_congr_left fun ⟨d, c⟩ _ => rfl
  have hcC : C.map (fun ci => (ci.name, ci.uvars, ci.type)) =
      v.recConstants.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) := by
    rw [← InductDecl.recConstants_ofV, List.map_map]
    rfl
  have mA : ∀ ci ∈ A, ci ∈ A ++ B ++ C := fun ci h =>
    List.mem_append_left _ (List.mem_append_left _ h)
  have mB : ∀ ci ∈ B, ci ∈ A ++ B ++ C := fun ci h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  have mC : ∀ ci ∈ C, ci ∈ A ++ B ++ C := fun ci h => List.mem_append_right _ h
  have hndAB : ((A ++ B).map ConstInfo.name).Nodup := by
    rw [List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).1
  -- the type formers
  have hmA : ∀ ci ∈ A, ∀ ns : List Nat, ns.length = ci.uvars →
      (toSModel model).const ci.name ns ∈ˢ (toSModel model).evalS ns [] ci.type := by
    intro ci hci
    refine hmem ci (mA ci hci) ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hci
    exact trivial
  obtain ⟨envT', hT', heT, hMT⟩ := stage_records (cis := A) (vcs := v.typeConstants) he hM hE
    (fun ci hci => hfresh ci (mA ci hci))
    (by rw [List.map_append, List.map_append] at hnodup
        exact (List.nodup_append.mp (List.nodup_append.mp hnodup).1).1)
    (fun ci hci => hnoD ci (mA ci hci)) (fun ci hci => hal ci (mA ci hci)) hcA
    (wf_typeConstants hvwf) hmA
  obtain rfl : envT' = envT := Option.some.inj (hT'.symm.trans hT)
  have hET : EnvClosed (A.foldl Spec.Env.extend E) eqs :=
    EnvClosed.foldl_extend hE (fun ci hci => hE'.type_closed (hlkE ci (mA ci hci)))
      (fun ci hci => hnoD ci (mA ci hci))
  -- the constructors
  have hmB : ∀ ci ∈ B, ∀ ns : List Nat, ns.length = ci.uvars →
      (toSModel model).const ci.name ns ∈ˢ (toSModel model).evalS ns [] ci.type := by
    intro ci hci
    refine hmem ci (mB ci hci) ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hci
    exact trivial
  obtain ⟨envC', hC', heC, hMC⟩ := stage_records (cis := B) (vcs := v.ctorConstants) heT hMT hET
    (fresh_after (fun ci hci => hfresh ci (List.mem_append_left _ hci)) hndAB)
    (by rw [List.map_append] at hndAB; exact (List.nodup_append.mp hndAB).2.1)
    (fun ci hci => hnoD ci (mB ci hci)) (fun ci hci => hal ci (mB ci hci)) hcB
    (wf_ctorConstants hvwf hT) hmB
  obtain rfl : envC' = envC := Option.some.inj (hC'.symm.trans hC)
  have hEC : EnvClosed (B.foldl Spec.Env.extend (A.foldl Spec.Env.extend E)) eqs :=
    EnvClosed.foldl_extend hET (fun ci hci => hE'.type_closed (hlkE ci (mB ci hci)))
      (fun ci hci => hnoD ci (mB ci hci))
  -- the recursors
  have hmodC : ∀ ci ∈ C, ConLeche.ModelOf model (blockConst ci) := by
    intro ci hci
    have h := hcl ci (mC ci hci) (by obtain ⟨d, -, rfl⟩ := List.mem_map.mp hci; exact id)
    rwa [readCL_block (Block.blockInfos_member D false ci (by rw [hABC]; exact mC ci hci))] at h
  have hmC : ∀ ci ∈ C, ∀ ns : List Nat, ns.length = ci.uvars →
      (toSModel model).const ci.name ns ∈ˢ (toSModel model).evalS ns [] ci.type := by
    intro ci hci ns hns
    exact memS_of_modelOf (hmodC ci hci)
      (blockConst_toConstantVal (Block.blockInfos_member D false ci (by rw [hABC]; exact mC ci hci)))
      ns hns
  obtain ⟨envR', hR', heR, hMR⟩ := stage_records (cis := C) (vcs := v.recConstants) heC hMC hEC
    (by
      have h := fresh_after (E := E) (P := A ++ B) (Q := C) hfresh hnodup
      rw [List.foldl_append] at h
      exact h)
    (by rw [List.map_append] at hnodup; exact (List.nodup_append.mp hnodup).2.1)
    (fun ci hci => hnoD ci (mC ci hci)) (fun ci hci => hal ci (mC ci hci)) hcC
    (wf_recConstants hvwf hT henvT hC henvC) hmC
  obtain rfl : envR' = envR := Option.some.inj (hR'.symm.trans hR)
  -- the computation rules
  have hEI : EnvClosed (C.foldl Spec.Env.extend (B.foldl Spec.Env.extend
      (A.foldl Spec.Env.extend E))) (fun df => eqs df ∨ df ∈ v.iotaRules.map Equation.ofV) :=
    envClosed_mono hE' (Spec.Env.LE.refl _) fun {df} h => h.elim Or.inl fun hi => Or.inr (by
      rw [blockEqns_ofV]
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      exact List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩)
  have hER : EnvClosed (C.foldl Spec.Env.extend (B.foldl Spec.Env.extend
      (A.foldl Spec.Env.extend E))) eqs :=
    envClosed_mono hE' (Spec.Env.LE.refl _) fun {df} h => Or.inl h
  have hrec : ∀ d < v.ntypes,
      ConLeche.ModelOf model (blockConst (Block.recInfo (InductDecl.ofV v) false d)) :=
    fun d hd => hmodC _ (List.mem_map.mpr ⟨d, List.mem_range.mpr (by
      rw [InductDecl.ntypes_ofV]; exact hd), rfl⟩)
  obtain ⟨heI, hMI⟩ := stage_eqns (vdfs := v.iotaRules) heR hMR hER
    (wf_iotaRules hvwf hT henvT hC henvC hR henvR) (block_iota hvwf hT henvI hrec)
  -- the η rules
  obtain ⟨heE, hME⟩ := stage_eqns (vdfs := v.etaRules) heI hMI hEI
    (VInductDecl.etaRules_WF hT henvT hC henvC hR henvR hvwf henvI)
    (block_eta he.1 hvwf hT hC hR (Models.toV heI hMI))
  have hfinal : (fun df => eqs df ∨ df ∈ blockEqns D false) =
      (fun df => (eqs df ∨ df ∈ v.iotaRules.map Equation.ofV) ∨
        df ∈ v.etaRules.map Equation.ofV) := by
    funext df
    rw [blockEqns_ofV]
    have hm : (fun x => { Equation.ofV x with isUnsafe := false }) = Equation.ofV := rfl
    rw [hm, List.map_append, List.mem_append, or_assoc]
  rw [hfinal]
  exact ⟨_, heE, hME⟩

/-! ## One admitted declaration -/

/-- **One admitted declaration keeps the model**, given the clauses of its records. -/
theorem step_specHolds {pg : ProjGuardPolicy} {E E' : Spec.Env} {eqs eqs' : Equation → Prop}
    (h : TypedDeclStep false pg .standard (E, eqs) (E', eqs'))
    (hholds : SpecHolds model E eqs) (hE : EnvClosed E eqs) (hnu : E.NoUnsafe)
    (hcl : ∀ {c ci}, E'.lookup c = some ci → E.lookup c = none → ¬ IsTypeOrCtor ci →
      ConLeche.ModelOf model (readCL ci))
    (hmem : ∀ {c ci}, E'.lookup c = some ci → E.lookup c = none → IsTypeOrCtor ci →
      ∀ ns : List Nat, ns.length = ci.uvars →
        (toSModel model).const c ns ∈ˢ (toSModel model).evalS ns [] ci.type)
    (hhole : ∀ c ci, E'.lookup c = some ci → ¬ IsHole (name c)) :
    SpecHolds model E' eqs' := by
  have hE' := TypedDeclStep.envClosed hE h
  have hle := h.le
  have hholeE : ∀ c ci, E.lookup c = some ci → ¬ IsHole (name c) :=
    fun c ci hc => hhole c ci (hle.lookup hc)
  obtain ⟨venv, he, hM⟩ := hholds
  cases h with
  | addAxiom nm U ty isUnsafe u hfresh hpol hstd hscope hty =>
    obtain rfl : isUnsafe = false := by
      cases isUnsafe
      · rfl
      · exact absurd (hpol.2.1 rfl) (by decide)
    obtain ⟨vty, vA, h1, hA, hd⟩ := typed_erase he.2.1 hty
    simp only [toV, Option.some.injEq] at hA
    subst hA
    obtain ⟨venv', -, he'⟩ := he.extend_const (ci := .axiomInfo nm U ty false) hfresh
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ rfl h1 ⟨u, hd⟩
    have hc := hcl (Spec.Env.lookup_extend_self E _) hfresh id
    have hcv : (readCL (.axiomInfo nm U ty false)).toConstantVal = constVal nm U ty := by
      by_cases hq : nm = quotSoundName
      · subst hq
        obtain ⟨rfl, rfl, -⟩ := (hstd rfl).2.2 rfl
        exact readCL_quotSound false
      · rw [readCL_axiom hq]; rfl
    refine ⟨venv', he', SModel.Models.extend hM (fun _ ns hns => ?_)
      (fun _ val hv => by cases hv)⟩
    obtain ⟨hwd, hty'⟩ := facts_of_typedType hM hE hty ns
    exact ⟨hwd, hty', memS_of_modelOf hc hcv ns hns⟩
  | addDef nm U ty val s u hfresh hnotq hs hpol hscopeT hscopeV hty hval =>
    cases s with
    | safe =>
      obtain ⟨vty, vA, h1, hA, hd⟩ := typed_erase he.2.1 hty
      simp only [toV, Option.some.injEq] at hA
      subst hA
      obtain ⟨vval, vty', h2, h3, hd2⟩ := typed_erase he.2.1 hval
      rw [h1] at h3
      cases h3
      obtain ⟨venv1, -, he'⟩ := he.extend_delta (ci := .defnInfo nm U ty val .safe) hfresh
        ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ rfl h1 h2 ⟨u, hd⟩ hd2
      have hc := hcl (Spec.Env.lookup_extend_self E _) hfresh id
      rw [readCL_defn (usesSorry_eq_false he hholeE h2 hd2)] at hc
      refine ⟨_, he', SModel.Models.extend hM (fun _ ns hns => ?_) (fun _ v' hv ns hns => ?_)⟩
      · obtain ⟨hwd, hty'⟩ := facts_of_typedType hM hE hty ns
        exact ⟨hwd, hty', memS_of_modelOf hc rfl ns hns⟩
      · cases hv
        exact ⟨(SModel.holds_core hM hE ns hval [] .nil).1,
          valueS_of_modelOf hc ns hns⟩
    | «partial» => exact absurd (hpol rfl) (by decide)
    | «unsafe» => exact absurd rfl hs
  | addThm nm U ty val u hfresh hnotq hscopeT hscopeV hty hprop hval =>
    obtain ⟨vty, vA, h1, hA, hd⟩ := typed_erase he.2.1 hty
    simp only [toV, Option.some.injEq] at hA
    subst hA
    obtain ⟨vval, vty', h2, h3, hd2⟩ := typed_erase he.2.1 hval
    rw [h1] at h3
    cases h3
    obtain ⟨venv1, -, he'⟩ := he.extend_delta (ci := .thmInfo nm U ty val) hfresh
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ rfl h1 h2 ⟨u, hd⟩ hd2
    have hc := hcl (Spec.Env.lookup_extend_self E _) hfresh id
    have hmc : ∀ ns : List Nat, ns.length = U →
        (toSModel model).const nm ns ∈ˢ (toSModel model).evalS ns [] ty :=
      fun ns hns => memS_of_modelOf hc rfl ns hns
    refine ⟨_, he', SModel.Models.extend hM (fun _ ns hns => ?_) (fun _ v' hv ns hns => ?_)⟩
    · obtain ⟨hwd, hty'⟩ := facts_of_typedType hM hE hty ns
      exact ⟨hwd, hty', hmc ns hns⟩
    · cases hv
      -- the theorem and its proof are members of one proposition
      obtain ⟨hwv, -, -, -, -, hsv⟩ := SModel.holds_core hM hE ns hval [] .nil
      obtain ⟨-, -, -, -, -, hst⟩ := SModel.holds_core hM hE ns hty [] .nil
      have hp0 : (toSModel model).evalS ns [] ty ∈ˢ (univZero : V) := by
        have hu : u.eval ns = 0 := by simpa [VLevel.eval] using VLevel.equiv_def.mp hprop ns
        simpa [SModel.evalS, hu, univ_zero] using hst
      exact ⟨hwv,
        (eq_pt_of_mem_univZero hp0 (hmc ns hns)).trans (eq_pt_of_mem_univZero hp0 hsv).symm⟩
  | addOpaque nm U ty val isUnsafe u hfresh hnotq hpol hscopeT hty hval =>
    obtain rfl : isUnsafe = false := by
      cases isUnsafe
      · rfl
      · exact absurd (hpol rfl) (by decide)
    obtain ⟨vty, vA, h1, hA, hd⟩ := typed_erase he.2.1 hty
    simp only [toV, Option.some.injEq] at hA
    subst hA
    obtain ⟨venv', -, he'⟩ := he.extend_const (ci := .opaqueInfo nm U ty val false) hfresh
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ rfl h1 ⟨u, hd⟩
    have hc := hcl (Spec.Env.lookup_extend_self E _) hfresh id
    refine ⟨venv', he', SModel.Models.extend hM (fun _ ns hns => ?_)
      (fun _ val' hv => by cases hv)⟩
    obtain ⟨hwd, hty'⟩ := facts_of_typedType hM hE hty ns
    exact ⟨hwd, hty', memS_of_modelOf hc rfl ns hns⟩
  | addMutual U s defs _ hs hpol =>
    cases s with
    | safe => exact absurd rfl hs
    | «unsafe» => exact absurd (hpol.1 rfl) (by decide)
    | «partial» => exact absurd (hpol.2 rfl) (by decide)
  | addQuot hinit heq hfresh =>
    exact specHolds_addQuot ⟨venv, he, hM⟩ hE hnu heq hfresh fun ci hci =>
      hcl (Spec.Env.addQuot_lookup_quot E hci) (hfresh ci hci) (by
        simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
        rcases hci with rfl | rfl | rfl | rfl <;> exact id)
  | addInductive isUnsafe decl hpol hnotq hfresh hnodup hwf =>
    obtain rfl : isUnsafe = false := by
      cases isUnsafe
      · rfl
      · exact absurd (hpol rfl) (by decide)
    exact specHolds_addInductive ⟨venv, he, hM⟩ hE hfresh hnodup hwf hE'
      (fun ci hci hnt => hcl (Spec.Env.lookup_foldl_extend_of_mem hnodup hci) (hfresh ci hci) hnt)
      (fun ci hci htc => hmem (Spec.Env.lookup_foldl_extend_of_mem hnodup hci)
        (hfresh ci hci) htc)

/-! ## Histories -/

theorem envOf_lookup_mem {rcis : List ConstInfo} {q : Bool} {c : Lean.Name} {ci : ConstInfo}
    (h : (Check.envOf rcis q).lookup c = some ci) : ci ∈ rcis ∧ ci.name = c := by
  have h' : rcis.find? (fun ci => nameEqB ci.name c) = some ci := h
  have hp := List.find?_some (p := fun ci : ConstInfo => nameEqB ci.name c) h'
  exact ⟨List.mem_of_find?_eq_some h', nameEqB_iff.mp hp⟩

theorem envOf_lookup_new {rcis new : List ConstInfo} {q q' : Bool} {c : Lean.Name}
    {ci : ConstInfo} (h : (Check.envOf (new ++ rcis) q').lookup c = some ci)
    (hn : (Check.envOf rcis q).lookup c = none) : ci ∈ new := by
  have h' : (new ++ rcis).find? (fun ci => nameEqB ci.name c) = some ci := h
  have hn' : rcis.find? (fun ci => nameEqB ci.name c) = none := hn
  rw [List.find?_append] at h'
  cases hf : new.find? (fun ci => nameEqB ci.name c) with
  | none => rw [hf, Option.none_or, hn'] at h'; cases h'
  | some ci' =>
    rw [hf, Option.some_or] at h'
    cases h'
    exact List.mem_of_find?_eq_some hf

/-- **Every admitted history keeps the model**, closed, given a model of a stream containing it
and no record named by the hole. -/
theorem extendS {pg : ProjGuardPolicy} {fuel : Nat} {all : List Check.Decl}
    (hIs : ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (all.flatMap decl)))
    (hhole : ∀ d ∈ all, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name)) :
    ∀ {ds : List Check.Decl} {rcis : List ConstInfo} {q : Bool} {eqs : Equation → Prop}
      {eqL : List Equation}, (∀ d ∈ ds, d ∈ all) → (∀ ci ∈ rcis, ¬ IsHole (name ci.name)) →
      SpecHolds model (Check.envOf rcis q) eqs → EnvClosed (Check.envOf rcis q) eqs →
      (Check.envOf rcis q).NoUnsafe → (∀ df ∈ eqL, eqs df) →
      Check.checkDecls false pg .standard fuel rcis q eqL ds = true →
      SpecHolds model (Check.Decl.envs ds (Check.envOf rcis q, eqs)).1
          (Check.Decl.envs ds (Check.envOf rcis q, eqs)).2 ∧
        EnvClosed (Check.Decl.envs ds (Check.envOf rcis q, eqs)).1
          (Check.Decl.envs ds (Check.envOf rcis q, eqs)).2
  | [], _, _, _, _, _, _, hh, hc, _, _, _ => ⟨hh, hc⟩
  | d :: ds, rcis, q, eqs, eqL, hsub, hrc, hh, hc0, hnu, hL, h => by
    rw [Check.checkDecls, Bool.and_eq_true, Bool.and_eq_true] at h
    have hd : d ∈ all := hsub d List.mem_cons_self
    have hmut : ∀ U s defs, d ≠ .mutualDecl U s defs := by
      rintro U s defs rfl
      have h1 := h.1.1
      cases s <;> simp [Check.checkDecl, Check.safetyAllowedB, AxiomPolicy.standard] at h1
    have step := Check.checkDecl_sound (arithL := []) hL (fun _ _ _ h => nomatch h) h.1.1 h.1.2
    have hcl : ∀ {c ci}, (d.env (Check.envOf rcis q)).lookup c = some ci →
        (Check.envOf rcis q).lookup c = none → ¬ IsTypeOrCtor ci →
          ConLeche.ModelOf model (readCL ci) := by
      intro c ci hc hn hnt
      rw [Check.Decl.env_envOf] at hc
      have hci := List.mem_reverse.mp (envOf_lookup_new hc hn)
      exact hIs _ (readCL_mem hd hmut hci (hhole d hd ci hci) hnt)
    have hmem : ∀ {c ci}, (d.env (Check.envOf rcis q)).lookup c = some ci →
        (Check.envOf rcis q).lookup c = none → IsTypeOrCtor ci →
        ∀ ns : List Nat, ns.length = ci.uvars →
          (toSModel model).const c ns ∈ˢ (toSModel model).evalS ns [] ci.type := by
      intro c ci hc hn htc ns hns
      rw [Check.Decl.env_envOf] at hc
      have hci := List.mem_reverse.mp (envOf_lookup_new hc hn)
      obtain ⟨-, rfl⟩ := envOf_lookup_mem hc
      cases d with
      | inductDecl u D =>
        exact memS_of_modelOf_at (hIs _ (blockConstAt_mem hd hci))
          (blockConstAt_toConstantVal htc) ns hns
      | axiomDecl | defnDecl | thmDecl | opaqueDecl =>
        simp only [Check.Decl.infos, List.mem_singleton] at hci
        subst hci
        exact htc.elim
      | quotDecl =>
        simp only [Check.Decl.infos, quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
        rcases hci with rfl | rfl | rfl | rfl <;> exact htc.elim
      | mutualDecl U s defs => exact absurd rfl (hmut U s defs)
    have hhole' : ∀ c ci, (d.env (Check.envOf rcis q)).lookup c = some ci →
        ¬ IsHole (name c) := by
      intro c ci hc
      rw [Check.Decl.env_envOf] at hc
      obtain ⟨hm, rfl⟩ := envOf_lookup_mem hc
      rcases List.mem_append.mp hm with h' | h'
      · exact hhole d hd ci (List.mem_reverse.mp h')
      · exact hrc ci h'
    have hh' := step_specHolds step hh hc0 hnu hcl hmem hhole'
    have hc0' := TypedDeclStep.envClosed hc0 step
    have hnu' := TypedDeclStep.noUnsafe rfl step hnu
    rw [Check.Decl.env_envOf] at hh' hc0' hnu'
    rw [Check.Decl.envs, Check.Decl.env_envOf]
    refine extendS hIs hhole (fun d' hd' => hsub d' (List.mem_cons_of_mem _ hd'))
      (fun ci hci => ?_) hh' hc0' hnu' (Check.Decl.eqns_sound hL d) h.2
    rcases List.mem_append.mp hci with h' | h'
    · exact hhole d hd ci (List.mem_reverse.mp h')
    · exact hrc ci h'

/-! ## The main theorems -/

/-- The environment and the equations a list of declarations builds from nothing. -/
abbrev admitted (ds : List Check.Decl) : Spec.Env × (Equation → Prop) :=
  Check.Decl.envs ds (Check.envOf [] false, fun _ => False)

/-- **A stream the specification admits and con-leche accepts has a model in the
specification's set semantics.**

The premise is con-leche's verified check of exactly the translated stream (`decls ds`), with
any natural-number pins and any bound on literals; that check reserves the names of its basis
(`ConLeche.basisNamesOk`, `ConLeche.quotPinHit`). The stream may not name a record by con-leche's
hole (`IsHole`). The model is con-leche's (`ConLeche.model_exists`), read through `toSModel`; the
admitted environment is closed. -/
theorem specModel_of_upstream {pg : ProjGuardPolicy} {fuel : Nat} {ds : List Check.Decl}
    (hcheck : Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk) :
    ∃ M : SModel V, M.Models (admitted ds).1 (admitted ds).2 .safe ∧
      EnvClosed (admitted ds).1 (admitted ds).2 := by
  obtain ⟨model, hIs⟩ := ConLeche.model_exists V pins maxNatSize (decls ds) accepted
  have hIs' : ConLeche.IsModel V model (· ∈ ConLeche.constantsOf (ds.flatMap decl)) := by
    simpa [decls] using hIs
  obtain ⟨⟨venv, -, hM⟩, hE⟩ := extendS (pg := pg) (fuel := fuel) (rcis := []) (q := false)
    (eqs := fun _ => False) (eqL := []) hIs' hhole (fun d hd => hd) (fun _ h => nomatch h)
    (show SpecHolds model (Check.envOf [] false) (fun _ => False) from SpecHolds.empty model)
    (show EnvClosed (Check.envOf [] false) (fun _ => False) from envClosed_empty)
    Spec.Env.NoUnsafe.empty (fun _ h => nomatch h) hcheck
  exact ⟨toSModel model, hM, hE⟩

/-- **No stream the specification admits and con-leche accepts proves `False`**, with ω strongly
inaccessible cardinals: the core's judgment holds in the model (`SModel.no_false_core`). -/
theorem specConsistent_of_upstream (hω : OmegaInaccessibles.{u}) {pg : ProjGuardPolicy}
    {fuel : Nat} {ds : List Check.Decl}
    (hcheck : Check.checkDecls false pg .standard fuel [] false [] ds = true)
    (hhole : ∀ d ∈ ds, ∀ ci ∈ d.infos, ¬ IsHole (name ci.name))
    {pins : List ConLeche.NatOpPinSet} {maxNatSize : Nat}
    (accepted : (ConLeche.Cached.checkDecls .verified pins maxNatSize (decls ds)).isOk)
    (U : Nat) :
    ¬ ∃ e, TypedHasType false pg (admitted ds).1 (admitted ds).2 U .safe [] e falseExpr := by
  obtain ⟨κ, mono, inacc⟩ := hω
  let _inst : ConLeche.SetTheory ZFSet.{u} := zfSetTheoryOfInaccessibles κ mono inacc
  obtain ⟨M, hM, hE⟩ := specModel_of_upstream (V := ZFSet.{u}) hcheck hhole accepted
  rintro ⟨e, H⟩
  exact SModel.no_false_core hM hE H

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
