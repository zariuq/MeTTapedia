module

public import Mettapedia.Languages.Lean.Spec.AdmissionBlocks
public import Mettapedia.Languages.Lean.Spec.FieldUniformity
public import Mettapedia.Languages.Lean.Spec.Correspondence
public import Lean4Lean.Theory.Typing.EnvLemmas
public import Lean4Lean.Theory.Typing.Telescope

/-!
# The erasure kept by admission, with the extensions off

`IsErasure E eqs s venv`: the lean4lean environment `venv` is ordered and is exactly the erasure of
the part of `(E, eqs)` allowed at the safety `s` (`EnvSim`, `EnvReadBack`). This is the premise of
the core agreement `typedDefEq_core_iff`.

**The block check under erasure** (`blockWF_core_iff`). In an environment with an exact
ordered erasure, a block passes the strictly positive check exactly when its stripped
form is the image of a block accepted by MeTTapedia's inductive extension of lean4lean.
`TypedDeclStep.addInductive_ofV` also requires the public layout and, for marked blocks,
the occurrence check on field readings. An admitted ordinary core block extends the
erasure by its stripped form.

Each kind of declaration keeps an erasure:
* a constant without unfolding, such as an axiom or an opaque, adds its erased type
  (`IsErasure.extend_const`);
* a definition or a theorem adds its erased type and its unfolding (`IsErasure.extend_delta`);
* a constant outside the allowed part changes nothing (`IsErasure.extend_of_not_allowed`);
* an inductive block grows it by `VEnv.addInduct` (`IsErasure.addInductive`);
* the quotient's declaration grows it as lean4lean's `VEnv.addQuot` does: the four constants and
  the equation `quotDefEq`, the erasure of `quotEqn` (`IsErasure.addQuot`), once `Eq` is safe.

**With the extensions off, under a policy that admits nothing `unsafe`, every environment
admitted from the empty one has an erasure at the safety `safe`**
(`TypedEnvExt.erasure_safe_of_empty`), so the core judgment there is lean4lean's
(`TypedEnvExt.typedDefEq_core_iff_safe`), the quotient included. A definition whose value is a
`let`, a literal or a projection has no erasure (`no_envSim_of_unerasable`); admission does not ask
for one.

**The quotient computes in the core** wherever it is installed: in every such admitted
environment, `Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : β` in the context
`α, r, β, f, h, a` (`TypedEnvExt.quot_beta`, `IsErasure.quot_beta`), derived as lean4lean derives
it from `quotDefEq` and read back through the erasure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean
open Block

/-- `venv` is the erasure of the part of `(E, eqs)` allowed at the safety `s`: ordered, simulating
it, and read back from it. -/
def IsErasure (E : Env) (eqs : Equation → Prop) (s : Lean.DefinitionSafety) (venv : VEnv) : Prop :=
  venv.Ordered ∧ EnvSim E eqs s venv ∧ EnvReadBack E eqs s venv

theorem IsErasure.empty (s : Lean.DefinitionSafety) :
    IsErasure Env.empty (fun _ => False) s VEnv.empty :=
  ⟨.empty, EnvSim.empty s, EnvReadBack.empty _ _ s⟩

theorem Env.LE.lookup_none {E E' : Env} (hle : E.LE E') {n : Name} (h : E'.lookup n = none) :
    E.lookup n = none := by
  cases h2 : E.lookup n with
  | none => rfl
  | some ci =>
    rw [hle.lookup h2] at h
    cases h

theorem IsErasure.constants_none {E : Env} {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} (h : IsErasure E eqs s venv) {n : Name} (hfresh : E.lookup n = none) :
    venv.constants n = none := by
  cases hv : venv.constants n with
  | none => rfl
  | some vc =>
    obtain ⟨ci, hl, -⟩ := h.2.2.const_back hv
    rw [hfresh] at hl
    cases hl

/-- A constant outside the allowed part leaves the erasure unchanged. -/
theorem IsErasure.extend_of_not_allowed {E : Env} {eqs : Equation → Prop}
    {s : Lean.DefinitionSafety} {venv : VEnv} {ci : ConstInfo} (h : IsErasure E eqs s venv)
    (hfresh : E.lookup ci.name = none) (hna : ¬ constAllowed s ci) :
    IsErasure (E.extend ci) eqs s venv := by
  obtain ⟨hord, hsim, hback⟩ := h
  have hle := Env.LE.extend (ci := ci) hfresh
  refine ⟨hord, ⟨?_, ?_, hsim.extra_sim⟩, ⟨?_, ?_⟩⟩
  · intro c ci' hl ha
    rw [Env.lookup_extend] at hl
    split at hl
    · cases hl
      exact absurd ha hna
    · exact hsim.const_sim hl ha
  · intro c ci' val hl ha hv
    rw [Env.lookup_extend] at hl
    split at hl
    · cases hl
      exact absurd ha hna
    · exact hsim.delta_sim hl ha hv
  · intro n vci hv
    obtain ⟨ci', hl, ha, hu, ht⟩ := hback.const_back hv
    exact ⟨ci', hle.lookup hl, ha, hu, ht⟩
  · intro vdf hv
    rcases hback.defeq_back hv with ⟨c, ci', val, hl, rest⟩ | hr
    · exact Or.inl ⟨c, ci', val, hle.lookup hl, rest⟩
    · exact Or.inr hr

/-- Constants outside the allowed part, under fresh, distinct names, leave the erasure unchanged. -/
theorem IsErasure.foldl_extend_of_not_allowed {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} : ∀ {E : Env} {added : List ConstInfo}, IsErasure E eqs s venv →
      (∀ ci ∈ added, E.lookup ci.name = none) → (added.map ConstInfo.name).Nodup →
      (∀ ci ∈ added, ¬ constAllowed s ci) → IsErasure (added.foldl Env.extend E) eqs s venv
  | _, [], h, _, _, _ => h
  | E, a :: as, h, hf, hnd, hna => by
    rw [List.map_cons, List.nodup_cons] at hnd
    refine IsErasure.foldl_extend_of_not_allowed (E := E.extend a) (added := as)
      (h.extend_of_not_allowed (hf a List.mem_cons_self) (hna a List.mem_cons_self))
      (fun ci hci => ?_) hnd.2 (fun ci hci => hna ci (List.mem_cons_of_mem _ hci))
    rw [Env.lookup_extend_ne _ _ (fun e => hnd.1 (e ▸ List.mem_map_of_mem hci))]
    exact hf ci (List.mem_cons_of_mem _ hci)

/-- An allowed constant without unfolding, whose erased type is a type of the erasure, adds that
type to the erasure. -/
theorem IsErasure.extend_const {E : Env} {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} {ci : ConstInfo} {vty : VExpr} (h : IsErasure E eqs s venv)
    (hfresh : E.lookup ci.name = none) (ha : constAllowed s ci) (hnd : ci.deltaValue? = none)
    (hvty : toV ci.type = some vty) (hwf : venv.IsType ci.uvars [] vty) :
    ∃ venv', venv.addConst ci.name ⟨ci.uvars, vty⟩ = some venv' ∧
      IsErasure (E.extend ci) eqs s venv' := by
  obtain ⟨venv', hadd⟩ := VEnv.addConst_eq_none (ci := ⟨ci.uvars, vty⟩) (h.constants_none hfresh)
  obtain ⟨hord, hsim, hback⟩ := h
  have hle := Env.LE.extend (ci := ci) hfresh
  have hle' := VEnv.addConst_le hadd
  have hconsts := VEnv.addConst_constants_eq hadd
  have hdefeqs : venv'.defeqs = venv.defeqs := by
    unfold VEnv.addConst at hadd
    split at hadd <;> cases hadd
    rfl
  refine ⟨venv', hadd, .const hord (show VConstant.WF venv ⟨ci.uvars, vty⟩ from hwf) hadd,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c ci' hl ha'
    rw [Env.lookup_extend] at hl
    split at hl
    · rename_i hc
      cases hl
      subst hc
      exact ⟨vty, hvty, VEnv.addConst_self hadd⟩
    · obtain ⟨vty', h1, h2⟩ := hsim.const_sim hl ha'
      exact ⟨vty', h1, hle'.constants h2⟩
  · intro c ci' val hl ha' hv
    rw [Env.lookup_extend] at hl
    split at hl
    · cases hl
      rw [hnd] at hv
      cases hv
    · obtain ⟨vty', vval, h1, h2, h3⟩ := hsim.delta_sim hl ha' hv
      exact ⟨vty', vval, h1, h2, hle'.defeqs h3⟩
  · intro df hdf hal
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hsim.extra_sim hdf hal
    exact ⟨a, b, c, h1, h2, h3, hle'.defeqs h4⟩
  · intro n vci hv
    simp only [hconsts] at hv
    split at hv
    · rename_i hn
      cases hv
      subst hn
      exact ⟨ci, Env.lookup_extend_self _ _, ha, rfl, hvty⟩
    · obtain ⟨ci', hl, ha', hu, ht⟩ := hback.const_back hv
      exact ⟨ci', hle.lookup hl, ha', hu, ht⟩
  · intro vdf hv
    rw [hdefeqs] at hv
    rcases hback.defeq_back hv with ⟨c, ci', val, hl, rest⟩ | hr
    · exact Or.inl ⟨c, ci', val, hle.lookup hl, rest⟩
    · exact Or.inr hr

/-- An allowed constant with an unfolding, whose erased value has its erased type in the erasure,
adds the type and the unfolding to the erasure. -/
theorem IsErasure.extend_delta {E : Env} {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} {ci : ConstInfo} {val : Expr} {vty vval : VExpr} (h : IsErasure E eqs s venv)
    (hfresh : E.lookup ci.name = none) (ha : constAllowed s ci) (hdv : ci.deltaValue? = some val)
    (hvty : toV ci.type = some vty) (hvval : toV val = some vval)
    (hwf : venv.IsType ci.uvars [] vty) (hval : venv.HasType ci.uvars [] vval vty) :
    ∃ venv1, venv.addConst ci.name ⟨ci.uvars, vty⟩ = some venv1 ∧
      IsErasure (E.extend ci) eqs s
        (venv1.addDefEq ⟨ci.uvars, .const ci.name (VLevel.params ci.uvars), vval, vty⟩) := by
  obtain ⟨venv1, hadd⟩ := VEnv.addConst_eq_none (ci := ⟨ci.uvars, vty⟩) (h.constants_none hfresh)
  obtain ⟨hord, hsim, hback⟩ := h
  have hle := Env.LE.extend (ci := ci) hfresh
  have hle1 := VEnv.addConst_le hadd
  have hconsts := VEnv.addConst_constants_eq hadd
  have hdefeqs1 : venv1.defeqs = venv.defeqs := by
    unfold VEnv.addConst at hadd
    split at hadd <;> cases hadd
    rfl
  let df : VDefEq := ⟨ci.uvars, .const ci.name (VLevel.params ci.uvars), vval, vty⟩
  have hval1 : venv1.HasType ci.uvars [] vval vty := hval.mono hle1
  have hdfwf : df.WF venv1 := by
    refine ⟨?_, hval1⟩
    show venv1.HasType ci.uvars [] (.const ci.name (VLevel.params ci.uvars)) vty
    rw [← (hval1.levelWF ⟨⟩).2.2.instL_id]
    exact .const (VEnv.addConst_self hadd) VLevel.id_WF (by simp)
  have hle' : venv1 ≤ venv1.addDefEq df := VEnv.addDefEq_le
  refine ⟨venv1, hadd,
    .defeq (.const hord (show VConstant.WF venv ⟨ci.uvars, vty⟩ from hwf) hadd) hdfwf,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c ci' hl ha'
    rw [Env.lookup_extend] at hl
    split at hl
    · rename_i hc
      cases hl
      subst hc
      exact ⟨vty, hvty, hle'.constants (VEnv.addConst_self hadd)⟩
    · obtain ⟨vty', h1, h2⟩ := hsim.const_sim hl ha'
      exact ⟨vty', h1, hle'.constants (hle1.constants h2)⟩
  · intro c ci' val' hl ha' hv
    rw [Env.lookup_extend] at hl
    split at hl
    · rename_i hc
      cases hl
      subst hc
      rw [hdv] at hv
      cases hv
      exact ⟨vty, vval, hvty, hvval, Or.inl rfl⟩
    · obtain ⟨vty', vval', h1, h2, h3⟩ := hsim.delta_sim hl ha' hv
      exact ⟨vty', vval', h1, h2, hle'.defeqs (hle1.defeqs h3)⟩
  · intro df' hdf hal
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hsim.extra_sim hdf hal
    exact ⟨a, b, c, h1, h2, h3, hle'.defeqs (hle1.defeqs h4)⟩
  · intro n vci hv
    have hv1 : venv1.constants n = some vci := hv
    simp only [hconsts] at hv1
    split at hv1
    · rename_i hn
      cases hv1
      subst hn
      exact ⟨ci, Env.lookup_extend_self _ _, ha, rfl, hvty⟩
    · obtain ⟨ci', hl, ha', hu, ht⟩ := hback.const_back hv1
      exact ⟨ci', hle.lookup hl, ha', hu, ht⟩
  · intro vdf hv
    rcases hv with rfl | hv
    · exact Or.inl ⟨ci.name, ci, val, Env.lookup_extend_self _ _, ha, hdv, rfl, rfl, hvval, hvty⟩
    · rw [hdefeqs1] at hv
      rcases hback.defeq_back hv with ⟨c, ci', val', hl, rest⟩ | hr
      · exact Or.inl ⟨c, ci', val', hle.lookup hl, rest⟩
      · exact Or.inr hr

/-- A closed core typing erases into a simulating lean4lean environment. -/
theorem typed_erase {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {U : Nat}
    {s : Lean.DefinitionSafety} {venv : VEnv} (hsim : EnvSim E eqs s venv) {e A : Expr}
    (H : TypedDefEq false pg E eqs U s [] e e A) :
    ∃ ve vA, toV e = some ve ∧ toV A = some vA ∧ venv.HasType U [] ve vA := by
  obtain ⟨v1, v2, vA, h1, h2, hA, hd⟩ := TypedDefEq.toLean4Lean hsim H (vΓ := []) rfl
  rw [h1] at h2
  cases h2
  exact ⟨v1, vA, h1, hA, hd⟩

/-- The left side of a computation rule is an abstraction over an application, never a
constant. -/
theorem lamTel_app_ne_const : ∀ (bs : List VExpr) (f a : VExpr) (c : Name) (ls : List VLevel),
    VExpr.lamTel bs (.app f a) ≠ .const c ls
  | [], _, _, _, _ => fun h => by cases h
  | _ :: _, _, _, _, _ => fun h => by cases h

theorem iotaRules_lhs_ne_const {cdecl : VInductDecl} {df : VDefEq} (h : df ∈ cdecl.iotaRules)
    (c : Name) (ls : List VLevel) : df.lhs ≠ .const c ls := by
  obtain ⟨m, hm, rfl⟩ := List.mem_mapIdx.mp h
  exact lamTel_app_ne_const _ _ _ _ _

section Agreement

variable {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop} {isUnsafe : Bool}
  {decl : InductDecl} {vdecl : VInductDecl} {venv : VEnv}

/-- **With the extensions off, the judgment a block is checked over is lean4lean's**, on lean4lean's
contexts, in an environment that an ordered lean4lean environment erases exactly. -/
theorem IsErasure.typedJ_iff {s : Lean.DefinitionSafety} (he : IsErasure E eqs s venv) (U : Nat)
    (vΓ : List VExpr) (e e' A : Expr) :
    typedJ false pg E eqs s U (vΓ.map ofV) e e' A ↔
      Judgment.image venv.IsDefEq U (vΓ.map ofV) e e' A := by
  have hctx : (vΓ.map ofV).map LocalDecl.cdecl = ctxOfV vΓ := by
    simp [ctxOfV, List.map_map, Function.comp_def]
  show TypedDefEq false pg E eqs U s ((vΓ.map ofV).map .cdecl) e e' A ↔ _
  rw [hctx, Judgment.image_map_ofV]
  constructor
  · intro H
    obtain ⟨v₁, v₂, vA, h₁, h₂, hA, hd⟩ := H.toLean4Lean he.2.1 (ctxToV_ctxOfV vΓ)
    exact ⟨v₁, v₂, vA, toV_eq_some.mp h₁, toV_eq_some.mp h₂, toV_eq_some.mp hA, hd⟩
  · rintro ⟨ve, ve', vA, rfl, rfl, rfl, hd⟩
    exact (typedDefEq_core_iff he.1 he.2.1 he.2.2).mpr hd

/-- **A block over `VExpr` is present in an environment exactly when it is present in its
erasure.** -/
theorem inEnvOf_iff_inEnv {s : Lean.DefinitionSafety} (he : IsErasure E eqs s venv)
    (cdecl : VInductDecl) : InEnvOf E eqs s (InductDecl.ofV cdecl) ↔ cdecl.InEnv venv := by
  unfold InEnvOf
  rw [allConsts_ofV, InductDecl.iotaRules_ofV]
  simp only [List.forall_mem_map]
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨fun c hcm => ?_, fun df hdf => ?_⟩
    · obtain ⟨ci, hl, ha, hu, ht⟩ := hc c hcm
      obtain ⟨vty, h1, h2⟩ := he.2.1.const_sim hl ha
      rw [ht, toV_ofV] at h1
      cases h1
      rw [hu] at h2
      exact h2
    · obtain ⟨bf, hb1, hb2⟩ := hd df hdf
      obtain ⟨a, b, c, h1, h2, h3, h4⟩ := he.2.1.extra_sim hb1 hb2
      simp only [Equation.ofV, toV_ofV, Option.some.injEq] at h1 h2 h3
      subst h1 h2 h3
      exact h4
  · rintro ⟨hc, hd⟩
    refine ⟨fun c hcm => ?_, fun df hdf => ?_⟩
    · obtain ⟨ci, hl, ha, hu, ht⟩ := he.2.2.const_back (hc c hcm)
      exact ⟨ci, hl, ha, hu.symm, toV_eq_some.mp ht⟩
    · rcases he.2.2.defeq_back (hd df hdf) with ⟨c, ci, _, _, _, _, _, hlhs, _⟩ |
          ⟨df', h1, hal, h2, h3, h4, h5⟩
      · exact absurd hlhs (iotaRules_lhs_ne_const hdf c _)
      · have e : { Equation.ofV df with isUnsafe := df'.isUnsafe } = df' := by
          rw [toV_eq_some] at h3 h4 h5
          obtain ⟨u, l, r, ty, b⟩ := df'
          simp only at h2 h3 h4 h5
          subst h2 h3 h4 h5
          rfl
        exact ⟨df'.isUnsafe, e ▸ h1, e ▸ hal⟩

/-- **A block present in an environment has its erasure present in the erasure.** -/
theorem IsErasure.inEnv_eraseV {s : Lean.DefinitionSafety} (he : IsErasure E eqs s venv)
    {cdecl : InductDecl} (h : InEnvOf E eqs s cdecl) : cdecl.eraseV.InEnv venv := by
  obtain ⟨hc, hd⟩ := h
  refine ⟨fun c hcm => ?_, fun df hdf => ?_⟩
  · rw [InductDecl.typeConstants_eraseV, InductDecl.ctorConstants_eraseV,
      InductDecl.recConstants_eraseV, ← List.map_append, ← List.map_append] at hcm
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcm
    obtain ⟨ci, hl, ha, hu, ht⟩ := hc c₀ hc₀
    obtain ⟨vty, h1, h2⟩ := he.2.1.const_sim hl ha
    rw [ht] at h1
    rw [Expr.eraseV_of_toV h1, ← hu]
    exact h2
  · rw [InductDecl.iotaRules_eraseV] at hdf
    obtain ⟨df₀, hdf₀, rfl⟩ := List.mem_map.mp hdf
    obtain ⟨bf, hb1, hb2⟩ := hd df₀ hdf₀
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := he.2.1.extra_sim hb1 hb2
    simp only at h1 h2 h3 h4
    simp only [Equation.eraseV, Expr.eraseV_of_toV h1, Expr.eraseV_of_toV h2,
      Expr.eraseV_of_toV h3]
    exact h4

/-- **A container is present in an environment exactly when the block extension reads it as present in the
erasure.** -/
theorem IsErasure.containerIn_iff {s : Lean.DefinitionSafety} (he : IsErasure E eqs s venv)
    (C : Container) (ns : List Name) :
    ContainerIn (InEnvOf E eqs s) C ns ↔ ContainerIn (InEnvImage venv) C ns := by
  constructor
  · rintro ⟨cdecl, k, tk, hc, hk, ht, hn, hl, ha, hns⟩
    refine ⟨InductDecl.ofV cdecl.eraseV, k, InductiveType.ofV tk.eraseV,
      ⟨_, rfl, he.inEnv_eraseV hc⟩, ?_, ?_, hn, ?_, ?_, ?_⟩
    · rwa [InductDecl.norig_ofV, InductDecl.norig_eraseV]
    · simp [InductDecl.types_ofV, InductDecl.types_eraseV, ht]
    · rwa [InductDecl.uvars_ofV, InductDecl.uvars_eraseV]
    · rwa [InductDecl.nparams_ofV, InductDecl.nparams_eraseV]
    · rw [hns]
      simp [InductiveType.ofV, List.map_map, Function.comp_def]
  · rintro ⟨_, k, tk, ⟨vc, rfl, hc⟩, rest⟩
    exact ⟨_, k, tk, (inEnvOf_iff_inEnv he vc).mpr hc, rest⟩

/-- **The erasure grows with the type formers of a block**, when they are images of types well
formed in it. -/
theorem IsErasure.addTypes {vT : List (Name × VConstant)}
    (he : IsErasure E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hfresh : ∀ ci ∈ typeInfos decl isUnsafe, E.lookup ci.name = none)
    (hnd : ((typeInfos decl isUnsafe).map ConstInfo.name).Nodup)
    (hvT : decl.typeConstants = vT.map fun c => (c.1, c.2.uvars, ofV c.2.type))
    (htyp : ∀ c ∈ vT, c.2.WF venv) :
    ∃ envT, venv.addConstList vT = some envT ∧
      IsErasure ((typeInfos decl isUnsafe).foldl Env.extend E) eqs
        (if isUnsafe then .unsafe else .safe) envT := by
  have hcons : ∀ ci ∈ typeInfos decl isUnsafe,
      ∃ vty, ci.type = ofV vty ∧ (ci.name, ⟨ci.uvars, vty⟩) ∈ vT := by
    intro ci hci
    have h := typeInfos_consts decl isUnsafe ci hci
    rw [hvT] at h
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hce
    obtain ⟨h1, h2, h3⟩ := hce
    refine ⟨c.2.type, h3.symm, ?_⟩
    rw [← h1, ← h2]
    exact hc
  have hcov : ∀ c ∈ vT, ∃ ci ∈ typeInfos decl isUnsafe,
      ci.name = c.1 ∧ ci.uvars = c.2.uvars ∧ ci.type = ofV c.2.type := fun c hc =>
    typeInfos_cover decl isUnsafe _ (by rw [hvT]; exact List.mem_map_of_mem hc)
  have hnd' : (vT.map Prod.fst).Nodup := by
    have hn : (typeInfos decl isUnsafe).map ConstInfo.name = vT.map Prod.fst := by
      rw [typeInfos_names, hvT, List.map_map]; rfl
    rw [← hn]; exact hnd
  have hfr : ∀ c ∈ vT, venv.constants c.1 = none := fun c hc => by
    obtain ⟨ci, hci, hn, -, -⟩ := hcov c hc
    rw [← hn]; exact he.constants_none (hfresh ci hci)
  obtain ⟨envT, hT⟩ := addConstList_isSome hnd' hfr
  obtain ⟨hord, hsim, hback⟩ := he
  have hle := VEnv.addConstList_le hT
  have hleE := Env.LE.foldl_extend hfresh hnd
  refine ⟨envT, hT, VEnv.addConstList_ordered hord htyp hT, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c ci hl ha
    rcases Env.lookup_foldl_extend hl with ⟨hm, rfl⟩ | hl
    · obtain ⟨vty, hty, hmem⟩ := hcons ci hm
      exact ⟨vty, by rw [hty, toV_ofV], VEnv.addConstList_mem hT _ hmem⟩
    · obtain ⟨vty, h1, h2⟩ := hsim.const_sim hl ha
      exact ⟨vty, h1, hle.constants h2⟩
  · intro c ci val hl ha hv
    rcases Env.lookup_foldl_extend hl with ⟨hm, -⟩ | hl
    · rw [blockInfos_noDelta decl isUnsafe ci (typeInfos_sublist decl isUnsafe ci hm)] at hv
      cases hv
    · obtain ⟨vty, vval, h1, h2, h3⟩ := hsim.delta_sim hl ha hv
      exact ⟨vty, vval, h1, h2, hle.defeqs h3⟩
  · intro df hdf hal
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hsim.extra_sim hdf hal
    exact ⟨a, b, c, h1, h2, h3, hle.defeqs h4⟩
  · intro n vci hv
    rcases addConstList_constants hT hv with h | h
    · obtain ⟨ci, h1, h2, h3, h4⟩ := hback.const_back h
      exact ⟨ci, hleE.lookup h1, h2, h3, h4⟩
    · obtain ⟨ci, hci, hname, huv, hty⟩ := hcov _ h
      refine ⟨ci, ?_, blockInfos_allowed decl isUnsafe ci (typeInfos_sublist decl isUnsafe ci hci),
        huv.symm, by rw [hty, toV_ofV]⟩
      have hn' : ci.name = n := hname
      rw [← hn']
      exact Env.lookup_foldl_extend_of_mem hnd hci
  · intro vdf hv
    rw [addConstList_defeqs hT] at hv
    rcases hback.defeq_back hv with ⟨c, ci, val, h1, h2⟩ | h
    · exact Or.inl ⟨c, ci, val, hleE.lookup h1, h2⟩
    · exact Or.inr h

/-- The type formers of a block whose type formers pass the extension's check are well formed. -/
theorem typeConstants_wf (ht : ∀ t ∈ vdecl.types, t.WF venv vdecl) :
    ∀ c ∈ vdecl.typeConstants, c.2.WF venv := by
  intro c hc
  obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hc
  obtain ⟨-, -, -, hk⟩ := ht t (List.mem_of_mem_take htm)
  rw [VInductDecl.container_of_take htm] at hk
  obtain ⟨v, hty⟩ := hk
  exact ⟨v, hty.hasType.1⟩

/-- The declared types of the type formers of a block that passes the check over the core
judgment are images of types well formed in the erasure. -/
theorem typeConstants_images {s : Lean.DefinitionSafety} (he : IsErasure E eqs s venv)
    {inEnv : InductDecl → Prop} {JT : Block.Judgment}
    (h : Block.WF (typedJ false pg E eqs s) inEnv JT decl) :
    ∀ c ∈ decl.typeConstants, ∃ vty, c.2.2 = ofV vty ∧ VConstant.WF venv ⟨c.2.1, vty⟩ := by
  intro c hc
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  have h4 := (h.2.2.2.1 t (List.mem_of_mem_take ht)).2.2.2
  rw [InductDecl.container_of_take ht] at h4
  obtain ⟨u, hu⟩ := h4
  obtain ⟨ve, ve', vA, h1, -, h3, hd⟩ :=
    Judgment.image_map_ofV.mp ((he.typedJ_iff (pg := pg) _ [] _ _ _).mp hu)
  obtain rfl := ofV_injective (v := .sort u) h3
  exact ⟨ve, h1, u, hd.hasType.1⟩

/-- **The block check under erasure**: with the extensions off, in an environment that
the ordered lean4lean environment `venv` erases exactly, a block whose type formers have fresh,
distinct names passes the check over the specification's judgment exactly when its stripped form
is the image of a block satisfying the extension's `VInductDecl.WF` in `venv`. -/
theorem blockWF_core_iff
    (he : IsErasure E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hfresh : ∀ ci ∈ typeInfos decl isUnsafe, E.lookup ci.name = none)
    (hnd : ((typeInfos decl isUnsafe).map ConstInfo.name).Nodup) :
    Block.WF (typedJ false pg E eqs (if isUnsafe then .unsafe else .safe))
        (InEnvOf E eqs (if isUnsafe then .unsafe else .safe))
        (typedJ false pg ((typeInfos decl isUnsafe).foldl Env.extend E) eqs
          (if isUnsafe then .unsafe else .safe)) decl ↔
      ∃ vdecl : VInductDecl, decl.strip = InductDecl.ofV vdecl ∧ vdecl.WF venv := by
  have key : ∀ vT : List (Name × VConstant),
      decl.typeConstants = vT.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) →
      (∀ c ∈ vT, c.2.WF venv) → ∃ envT, venv.addConstList vT = some envT ∧
        (Block.WF (typedJ false pg E eqs (if isUnsafe then .unsafe else .safe))
            (InEnvOf E eqs (if isUnsafe then .unsafe else .safe))
            (typedJ false pg ((typeInfos decl isUnsafe).foldl Env.extend E) eqs
              (if isUnsafe then .unsafe else .safe)) decl ↔
          ∃ v, decl.strip = InductDecl.ofV v ∧ Block.WF (Judgment.image venv.IsDefEq)
            (InEnvImage venv) (Judgment.image envT.IsDefEq) (InductDecl.ofV v)) := by
    intro vT hvT htyp
    obtain ⟨envT, hT, heT⟩ := he.addTypes hfresh hnd hvT htyp
    exact ⟨envT, hT, WF.iff_image (he.typedJ_iff (pg := pg)) (heT.typedJ_iff (pg := pg))
      he.containerIn_iff⟩
  have hstrip : ∀ v : VInductDecl, decl.strip = InductDecl.ofV v →
      decl.typeConstants = v.typeConstants.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) :=
    fun v hv => by rw [← InductDecl.typeConstants_strip, hv, InductDecl.typeConstants_ofV]
  constructor
  · intro h
    have himg := typeConstants_images he h
    let vT : List (Name × VConstant) :=
      decl.typeConstants.map fun c => (c.1, ⟨c.2.1, c.2.2.eraseV⟩)
    have hvT : decl.typeConstants = vT.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) := by
      simp only [vT, List.map_map]
      refine (List.map_id decl.typeConstants).symm.trans (List.map_congr_left fun c hc => ?_)
      obtain ⟨vty, hv, -⟩ := himg c hc
      obtain ⟨n, U, ty⟩ := c
      simp only at hv
      subst hv
      simp [Expr.eraseV_ofV]
    have htyp : ∀ c ∈ vT, c.2.WF venv := by
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨vty, hv, hwf⟩ := himg c₀ hc₀
      rw [hv, Expr.eraseV_ofV]
      exact hwf
    obtain ⟨envT, hT, hiff⟩ := key vT hvT htyp
    obtain ⟨v, hv, hw⟩ := hiff.mp h
    have hvv : v.typeConstants = vT := by
      refine (List.map_inj_right ?_).mp ((hstrip v hv).symm.trans hvT)
      rintro ⟨n, U, ty⟩ ⟨n', U', ty'⟩ he'
      simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl, h3⟩ := he'
      rw [ofV_injective h3]
    rw [← hvv] at hT
    exact ⟨v, hv, (wf_ofV_iff venv hT).mp hw⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨envT, hT, hiff⟩ := key v.typeConstants (hstrip v hv) (typeConstants_wf hw.2.2.2.1)
    exact hiff.mpr ⟨v, hv, (wf_ofV_iff venv hT).mpr hw⟩

/-- A block passing the extension's check in the erasure passes the check over the specification's
judgment, with or without the extensions. -/
theorem blockWF_ofV {ext : Bool}
    (he : IsErasure E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hfresh : ∀ ci ∈ typeInfos (InductDecl.ofV vdecl) isUnsafe, E.lookup ci.name = none)
    (hnd : ((typeInfos (InductDecl.ofV vdecl) isUnsafe).map ConstInfo.name).Nodup)
    (h : vdecl.WF venv) :
    Block.WF (typedJ ext pg E eqs (if isUnsafe then .unsafe else .safe))
        (InEnvOf E eqs (if isUnsafe then .unsafe else .safe))
        (typedJ ext pg ((typeInfos (InductDecl.ofV vdecl) isUnsafe).foldl Env.extend E) eqs
          (if isUnsafe then .unsafe else .safe)) (InductDecl.ofV vdecl) := by
  have h0 := (blockWF_core_iff (pg := pg) he hfresh hnd).mpr ⟨vdecl, InductDecl.strip_ofV vdecl, h⟩
  cases ext with
  | false => exact h0
  | true =>
    exact h0.mono (fun _ _ _ _ _ h => TypedDefEq.toExt h) (fun _ h => h)
      (fun _ _ _ _ _ h => TypedDefEq.toExt h)

/-- **The erasure grows with a block** installed by `VEnv.addInduct`. -/
theorem IsErasure.addInductive {venv' : VEnv}
    (he : IsErasure E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hfresh : ∀ ci ∈ blockInfos (InductDecl.ofV vdecl) isUnsafe, E.lookup ci.name = none)
    (hwf : vdecl.WF venv) (hadd : venv.addInduct vdecl = some venv') :
    IsErasure ((blockInfos (InductDecl.ofV vdecl) isUnsafe).foldl Env.extend E)
      (fun df => eqs df ∨ df ∈ blockEqns (InductDecl.ofV vdecl) isUnsafe)
      (if isUnsafe then .unsafe else .safe) venv' :=
  erasure_addInductive hfresh he.2.1 he.2.2 he.1 hwf hadd

/-- **The image of a block installed in the erasure is admitted** when it is laid out as the
kernel's, with or without the extensions. The marked case additionally checks
all occurrences in the supplied field readings, including reduced types. -/
theorem TypedDeclStep.addInductive_ofV {ext : Bool} {policy : AxiomPolicy} {venv' : VEnv}
    (hpol : isUnsafe = true → policy.allowUnsafe = true)
    (hnotq : ∀ ci ∈ blockInfos (InductDecl.ofV vdecl) isUnsafe, isQuotFamily ci.name = false)
    (hfresh : ∀ ci ∈ blockInfos (InductDecl.ofV vdecl) isUnsafe, E.lookup ci.name = none)
    (he : IsErasure E eqs (if isUnsafe then .unsafe else .safe) venv)
    (hwf : vdecl.WF venv) (hadd : venv.addInduct vdecl = some venv')
    (hlaid : LaidOut (InEnvOf E eqs (if isUnsafe then .unsafe else .safe)) (InductDecl.ofV vdecl))
    (occurrences : isUnsafe = true → Block.uniformReading (InductDecl.ofV vdecl) = true) :
    TypedDeclStep ext pg policy (E, eqs)
      ((blockInfos (InductDecl.ofV vdecl) isUnsafe).foldl Env.extend E,
        fun df => eqs df ∨ df ∈ blockEqns (InductDecl.ofV vdecl) isUnsafe) :=
  .addInductive isUnsafe (InductDecl.ofV vdecl) hpol hnotq hfresh (blockInfos_nodup isUnsafe hadd)
    ((blockWF_ofV he (fun ci hci => hfresh ci (typeInfos_sublist _ _ ci hci))
      (Block.typeInfos_nodup (blockInfos_nodup isUnsafe hadd)) hwf).atMark occurrences) hlaid

end Agreement

/-- **A definition whose value has no lean4lean erasure leaves its environment without one**, at a
safety that allows the definition: `EnvSim` asks for the erasure of every allowed unfolding. A
`let`, a literal or a projection in a value has no erasure. -/
theorem no_envSim_of_unerasable {E : Env} {eqs : Equation → Prop} {safety : Lean.DefinitionSafety}
    {venv : VEnv} {c : Name} {ci : ConstInfo} {val : Expr} (hc : E.lookup c = some ci)
    (ha : constAllowed safety ci) (hv : ci.deltaValue? = some val) (hnone : toV val = none) :
    ¬ EnvSim E eqs safety venv := fun h => by
  obtain ⟨_, _, _, h2, _⟩ := h.delta_sim hc ha hv
  rw [hnone] at h2
  cases h2


/-! ## The quotient's declaration -/

/-- No record of the environment is `unsafe`. -/
def Env.NoUnsafe (E : Env) : Prop :=
  ∀ (c : Name) (ci : ConstInfo), E.lookup c = some ci → ci.isUnsafe = false

theorem Env.NoUnsafe.empty : Env.empty.NoUnsafe := fun _ _ h => by cases h

theorem Env.NoUnsafe.extend {E : Env} (h : E.NoUnsafe) {ci : ConstInfo} (hci : ci.isUnsafe = false) :
    (E.extend ci).NoUnsafe := fun c _ hl => by
  rcases Env.lookup_extend_cases hl with rfl | hl
  · exact hci
  · exact h c _ hl

theorem Env.NoUnsafe.foldl_extend {E : Env} {added : List ConstInfo} (h : E.NoUnsafe)
    (ha : ∀ ci ∈ added, ci.isUnsafe = false) : (added.foldl Env.extend E).NoUnsafe :=
  fun c _ hl => by
    rcases Env.lookup_foldl_extend hl with ⟨hm, -⟩ | hl
    · exact ha _ hm
    · exact h c _ hl

theorem quotInfos_safe : ∀ ci ∈ quotInfos, ci.isUnsafe = false := by
  simp [quotInfos, ConstInfo.isUnsafe]

theorem Env.NoUnsafe.addQuot {E : Env} (h : E.NoUnsafe) : E.addQuot.NoUnsafe :=
  Env.NoUnsafe.foldl_extend h quotInfos_safe

/-- lean4lean's environment after its quotient declaration: the four constants and the equation
`quotDefEq`. -/
private def quotVEnv (venv : VEnv) : VEnv where
  constants n :=
    if ``Quot.ind = n then some quotIndConst
    else if ``Quot.lift = n then some quotLiftConst
    else if ``Quot.mk = n then some quotMkConst
    else if ``Quot = n then some quotConst
    else venv.constants n
  defeqs df := df = quotDefEq ∨ venv.defeqs df

private theorem quotVEnv_quot (venv : VEnv) : (quotVEnv venv).constants ``Quot = some quotConst := by
  simp [quotVEnv]
private theorem quotVEnv_mk (venv : VEnv) : (quotVEnv venv).constants ``Quot.mk = some quotMkConst := by
  simp [quotVEnv]
private theorem quotVEnv_lift (venv : VEnv) :
    (quotVEnv venv).constants ``Quot.lift = some quotLiftConst := by
  simp [quotVEnv]
private theorem quotVEnv_ind (venv : VEnv) : (quotVEnv venv).constants ``Quot.ind = some quotIndConst := by
  simp [quotVEnv]

private theorem quotVEnv_fresh {venv : VEnv}
    (hfresh : ∀ ci ∈ quotInfos, venv.constants ci.name = none) :
    venv.constants ``Quot = none ∧ venv.constants ``Quot.mk = none ∧
      venv.constants ``Quot.lift = none ∧ venv.constants ``Quot.ind = none :=
  ⟨hfresh (.quotInfo quotName 1 canonicalQuotType .type) (by simp [quotInfos]),
   hfresh (.quotInfo quotMkName 1 canonicalQuotMkType .ctor) (by simp [quotInfos]),
   hfresh (.quotInfo quotLiftName 2 canonicalQuotLiftType .lift) (by simp [quotInfos]),
   hfresh (.quotInfo quotIndName 1 canonicalQuotIndType .ind) (by simp [quotInfos])⟩

/-- lean4lean's quotient declaration at fresh names. -/
private theorem addQuot_eq_quotVEnv {venv : VEnv}
    (hfresh : ∀ ci ∈ quotInfos, venv.constants ci.name = none) :
    venv.addQuot = some (quotVEnv venv) := by
  obtain ⟨f1, f2, f3, f4⟩ := quotVEnv_fresh hfresh
  simp [VEnv.addQuot, VEnv.addConst, VEnv.addDefEq, quotVEnv, f1, f2, f3, f4]

private theorem le_quotVEnv {venv : VEnv}
    (hfresh : ∀ ci ∈ quotInfos, venv.constants ci.name = none) : venv ≤ quotVEnv venv where
  constants {n a} h := by
    obtain ⟨f1, f2, f3, f4⟩ := quotVEnv_fresh hfresh
    have n1 : ¬ (``Quot.ind = n) := by rintro rfl; rw [f4] at h; cases h
    have n2 : ¬ (``Quot.lift = n) := by rintro rfl; rw [f3] at h; cases h
    have n3 : ¬ (``Quot.mk = n) := by rintro rfl; rw [f2] at h; cases h
    have n4 : ¬ (``Quot = n) := by rintro rfl; rw [f1] at h; cases h
    simp only [quotVEnv, n1, n2, n3, n4, ite_false]
    exact h
  defeqs h := Or.inr h

/-- **The erasure grows with the quotient's declaration** as lean4lean declares the quotient: when
`Eq` is installed as the kernel checks it and no record is `unsafe`, lean4lean's `VEnv.addQuot`
succeeds, and its result is exactly the erasure of the environment with the quotient declared and
its computation rule registered. -/
theorem IsErasure.addQuot {E : Env} {eqs : Equation → Prop} {venv : VEnv}
    (he : IsErasure E eqs .safe venv) (hnu : E.NoUnsafe) (heq : EqInstalled E)
    (hfresh : ∀ ci ∈ quotInfos, E.lookup ci.name = none) :
    ∃ venv', venv.addQuot = some venv' ∧
      IsErasure E.addQuot (fun df => eqs df ∨ df = quotEqn) .safe venv' := by
  have hvf : ∀ ci ∈ quotInfos, venv.constants ci.name = none :=
    fun ci hci => he.constants_none (hfresh ci hci)
  have hadd := addQuot_eq_quotVEnv hvf
  have hle := le_quotVEnv hvf
  have hEle := Env.LE.addQuot hfresh
  obtain ⟨hord, hsim, hback⟩ := he
  obtain ⟨nP, nI, nN, all, c, r, f, u, hEq, -⟩ := heq
  have hready : venv.QuotReady := by
    have hallow : constAllowed .safe
        (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] r f u) :=
      ⟨fun h => absurd (hnu _ _ hEq) (by rw [h]; decide), fun h => by cases h⟩
    obtain ⟨vty, hvty, hv⟩ := hsim.const_sim hEq hallow
    change toV canonicalEqType = some vty at hvty
    rw [toV_canonicalEqType] at hvty
    cases hvty
    exact hv
  have hallowQ : ∀ ci ∈ quotInfos, constAllowed .safe ci := fun ci hci =>
    ⟨fun h => absurd (quotInfos_safe ci hci) (by rw [h]; decide), fun h => by
      simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
      rcases hci with rfl | rfl | rfl | rfl <;> cases h⟩
  refine ⟨_, hadd, VEnv.addQuot_WF hord hready hadd, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c ci hc ha
    rcases Env.addQuot_lookup_cases hc with ⟨hm, rfl⟩ | hc
    · simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨_, toV_quotInfos.1, quotVEnv_quot venv⟩
      · exact ⟨_, toV_quotInfos.2.2.1, quotVEnv_mk venv⟩
      · exact ⟨_, toV_quotInfos.2.2.2.2.1, quotVEnv_lift venv⟩
      · exact ⟨_, toV_quotInfos.2.2.2.2.2.2.1, quotVEnv_ind venv⟩
    · obtain ⟨vty, h1, h2⟩ := hsim.const_sim hc ha
      exact ⟨vty, h1, hle.constants h2⟩
  · intro c ci val hc ha hv
    rcases Env.addQuot_lookup_cases hc with ⟨hm, -⟩ | hc
    · simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> cases hv
    · obtain ⟨vty, vval, h1, h2, h3⟩ := hsim.delta_sim hc ha hv
      exact ⟨vty, vval, h1, h2, hle.defeqs h3⟩
  · rintro df (hdf | rfl) hal
    · obtain ⟨a, b, d, h1, h2, h3, h4⟩ := hsim.extra_sim hdf hal
      exact ⟨a, b, d, h1, h2, h3, hle.defeqs h4⟩
    · exact ⟨_, _, _, toV_quotEqn.2.1, toV_quotEqn.2.2.1, toV_quotEqn.2.2.2, Or.inl rfl⟩
  · intro n vci hn
    simp only [quotVEnv] at hn
    split at hn
    · rename_i h; subst h; cases hn
      have hm : ConstInfo.quotInfo quotIndName 1 canonicalQuotIndType .ind ∈ quotInfos := by simp [quotInfos]
      exact ⟨_, E.addQuot_lookup_quot hm, hallowQ _ hm, rfl, toV_quotInfos.2.2.2.2.2.2.1⟩
    split at hn
    · rename_i h; subst h; cases hn
      have hm : ConstInfo.quotInfo quotLiftName 2 canonicalQuotLiftType .lift ∈ quotInfos := by simp [quotInfos]
      exact ⟨_, E.addQuot_lookup_quot hm, hallowQ _ hm, rfl, toV_quotInfos.2.2.2.2.1⟩
    split at hn
    · rename_i h; subst h; cases hn
      have hm : ConstInfo.quotInfo quotMkName 1 canonicalQuotMkType .ctor ∈ quotInfos := by simp [quotInfos]
      exact ⟨_, E.addQuot_lookup_quot hm, hallowQ _ hm, rfl, toV_quotInfos.2.2.1⟩
    split at hn
    · rename_i h; subst h; cases hn
      have hm : ConstInfo.quotInfo quotName 1 canonicalQuotType .type ∈ quotInfos := by simp [quotInfos]
      exact ⟨_, E.addQuot_lookup_quot hm, hallowQ _ hm, rfl, toV_quotInfos.1⟩
    · obtain ⟨ci, h1, h2, h3, h4⟩ := hback.const_back hn
      exact ⟨ci, hEle.lookup h1, h2, h3, h4⟩
  · rintro vdf (rfl | hd)
    · exact Or.inr ⟨quotEqn, Or.inr rfl, (fun h => by cases h), rfl, toV_quotEqn.2.1,
        toV_quotEqn.2.2.1,
        toV_quotEqn.2.2.2⟩
    · rcases hback.defeq_back hd with ⟨c, ci, val, h1, h2⟩ | ⟨df, h1, h2⟩
      · exact Or.inl ⟨c, ci, val, hEle.lookup h1, h2⟩
      · exact Or.inr ⟨df, Or.inl h1, h2⟩

section Steps

variable {pg : ProjGuardPolicy} {policy : AxiomPolicy}

/-- Under a policy admitting nothing `unsafe`, admission keeps every record safe. -/
theorem TypedDeclStep.noUnsafe {ext : Bool} (hpu : policy.allowUnsafe = false)
    {st st' : Env × (Equation → Prop)} (h : TypedDeclStep ext pg policy st st')
    (hn : st.1.NoUnsafe) : st'.1.NoUnsafe := by
  have hnu : ∀ {b : Bool}, (b = true → policy.allowUnsafe = true) → b = false := fun {b} hb => by
    cases b
    · rfl
    · exact absurd (hb rfl) (by simp [hpu])
  cases h with
  | addAxiom _ _ _ _ _ _ hpol => exact hn.extend (hnu hpol.2.1)
  | addDef _ _ _ _ s _ _ _ hs =>
    refine hn.extend ?_
    cases s with
    | «unsafe» => exact absurd rfl hs
    | safe => rfl
    | «partial» => rfl
  | addMutual U s defs _ _ hpol =>
    refine hn.foldl_extend (fun ci hci => ?_)
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hci
    cases s with
    | «unsafe» => exact absurd (hpol.1 rfl) (by simp [hpu])
    | safe => rfl
    | «partial» => rfl
  | addThm => exact hn.extend rfl
  | addOpaque _ _ _ _ _ _ _ _ hpol => exact hn.extend (hnu hpol)
  | addQuot => exact hn.addQuot
  | addInductive isUnsafe decl hpol =>
    cases hnu hpol
    refine hn.foldl_extend (fun ci hci => ?_)
    cases hc : ci.isUnsafe
    · rfl
    · exact absurd ((blockInfos_allowed decl false ci hci).1 hc) (by simp)

theorem TypedEnvExt.noUnsafe {ext : Bool} (hpu : policy.allowUnsafe = false)
    {st st' : Env × (Equation → Prop)} (h : TypedEnvExt ext pg policy st st')
    (hn : st.1.NoUnsafe) : st'.1.NoUnsafe := by
  induction h with
  | refl => exact hn
  | step _ hs ih => exact hs.noUnsafe hpu ih

/-- **Each admission step keeps an erasure at the safety `safe`**, with the extensions off, under
a policy admitting nothing `unsafe`, the quotient's declaration included. -/
theorem TypedDeclStep.erasure_safe (hpu : policy.allowUnsafe = false) {E E' : Env}
    {eqs eqs' : Equation → Prop} (h : TypedDeclStep false pg policy (E, eqs) (E', eqs'))
    (hns : E.NoUnsafe) {venv : VEnv}
    (he : IsErasure E eqs .safe venv) : ∃ venv', IsErasure E' eqs' .safe venv' := by
  have hnu : ∀ {b : Bool}, (b = true → policy.allowUnsafe = true) → b = false := fun {b} hb => by
    cases b
    · rfl
    · exact absurd (hb rfl) (by simp [hpu])
  cases h with
  | addAxiom nm U ty isUnsafe u hfresh hpol hstd hscope hty =>
    cases hnu hpol.2.1
    obtain ⟨vty, vA, h1, hA, hd⟩ := typed_erase he.2.1 hty
    simp only [toV, Option.some.injEq] at hA
    subst hA
    exact (he.extend_const (ci := .axiomInfo nm U ty false) hfresh
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ rfl h1 ⟨u, hd⟩).imp fun _ => And.right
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
      exact ⟨_, he'⟩
    | «partial» => exact ⟨venv, he.extend_of_not_allowed hfresh (fun ha => ha.2 rfl rfl)⟩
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
    exact ⟨_, he'⟩
  | addOpaque nm U ty val isUnsafe u hfresh hnotq hpol hscopeT hty hval =>
    cases hnu hpol
    obtain ⟨vty, vA, h1, hA, hd⟩ := typed_erase he.2.1 hty
    simp only [toV, Option.some.injEq] at hA
    subst hA
    exact (he.extend_const (ci := .opaqueInfo nm U ty val false) hfresh
      ⟨fun h => (nomatch h), fun h => (nomatch h)⟩ rfl h1 ⟨u, hd⟩).imp fun _ => And.right
  | addQuot _ heq hfresh =>
    obtain ⟨venv', -, he'⟩ := he.addQuot hns heq hfresh
    exact ⟨venv', he'⟩
  | addInductive isUnsafe decl hpol _ hfresh hnodup hwf =>
    cases hnu hpol
    obtain ⟨v, hv, hvwf⟩ := (blockWF_core_iff (isUnsafe := false) he
      (fun ci hci => hfresh ci (typeInfos_sublist _ _ ci hci))
      (Block.typeInfos_nodup hnodup)).mp hwf
    have hB : blockInfos decl false = blockInfos (InductDecl.ofV v) false := by
      rw [← blockInfos_strip decl false, hv]
    have hQ : blockEqns decl false = blockEqns (InductDecl.ofV v) false := by
      rw [← blockEqns_strip decl false, hv]
    rw [hB] at hfresh hnodup
    rw [hB, hQ]
    obtain ⟨venv', hadd⟩ := addInduct_isSome (venv := venv) (decl := v)
      (by rw [← blockInfos_names_ofV _ false]; exact hnodup) (fun c hc => by
        obtain ⟨ci, hci, hn, -, -⟩ := blockInfos_cover_ofV v false c hc
        rw [← hn]; exact he.constants_none (hfresh ci hci))
    exact ⟨venv', IsErasure.addInductive (isUnsafe := false) he hfresh hvwf hadd⟩
  | addMutual U s defs _ hs hpol _ hfresh hnodup =>
    cases s with
    | safe => exact absurd rfl hs
    | «unsafe» => exact absurd (hpol.1 rfl) (by simp [hpu])
    | «partial» =>
      exact ⟨venv, he.foldl_extend_of_not_allowed hfresh hnodup (fun ci hci ha => by
        obtain ⟨d, -, rfl⟩ := List.mem_map.mp hci
        exact ha.2 rfl rfl)⟩


theorem TypedEnvExt.erasure_safe (hpu : policy.allowUnsafe = false)
    {st st' : Env × (Equation → Prop)} (h : TypedEnvExt false pg policy st st')
    (hnu : st.1.NoUnsafe) {venv : VEnv} (he : IsErasure st.1 st.2 .safe venv) :
    ∃ venv', IsErasure st'.1 st'.2 .safe venv' := by
  induction h with
  | refl => exact ⟨venv, he⟩
  | step hp hs ih =>
    obtain ⟨venv₂, he₂⟩ := ih
    exact TypedDeclStep.erasure_safe hpu hs (hp.noUnsafe hpu hnu) he₂

/-- **Every admitted environment has an erasure at the safety `safe`**: with the extensions off,
under a policy admitting nothing `unsafe`, from the empty environment. -/
theorem TypedEnvExt.erasure_safe_of_empty (hpu : policy.allowUnsafe = false) {E : Env}
    {eqs : Equation → Prop} (h : TypedEnvExt false pg policy (Env.empty, fun _ => False) (E, eqs)) :
    ∃ venv, IsErasure E eqs .safe venv :=
  TypedEnvExt.erasure_safe hpu h (st := (Env.empty, fun _ => False)) Env.NoUnsafe.empty
    (IsErasure.empty _)

/-- **The core judgment is lean4lean's in every such environment.** -/
theorem TypedEnvExt.typedDefEq_core_iff_safe (hpu : policy.allowUnsafe = false) {E : Env}
    {eqs : Equation → Prop} (h : TypedEnvExt false pg policy (Env.empty, fun _ => False) (E, eqs)) :
    ∃ venv : VEnv, ∀ (pg' : ProjGuardPolicy) (U : Nat) (Γ : List VExpr) (e₁ e₂ A : VExpr),
      TypedDefEq false pg' E eqs U .safe (ctxOfV Γ) (ofV e₁) (ofV e₂) (ofV A) ↔
        venv.IsDefEq U Γ e₁ e₂ A := by
  obtain ⟨venv, hord, hsim, hback⟩ := TypedEnvExt.erasure_safe_of_empty hpu h
  exact ⟨venv, fun pg' U Γ e₁ e₂ A => typedDefEq_core_iff (pg := pg') (U := U) hord hsim hback⟩

/-! ## The quotient computes -/

/-- The telescope of `quotDefEq`, outermost first. -/
private def quotTelV : List VExpr :=
  [.sort (.param 0),
   .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)),
   .sort (.param 1),
   .forallE (.bvar 2) (.bvar 1),
   .forallE (.bvar 3)
     (.forallE (.bvar 4)
       (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
         (.app (.app (.app (.const ``Eq [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
           (.app (.bvar 3) (.bvar 1))))),
   .bvar 4]

/-- The body of the left side of `quotDefEq`. -/
private def quotLiftRedexV : VExpr :=
  .app (.app (.app (.app (.app (.app (.const ``Quot.lift [.param 0, .param 1]) (.bvar 5))
    (.bvar 4)) (.bvar 3)) (.bvar 2)) (.bvar 1))
    (.app (.app (.app (.const ``Quot.mk [.param 0]) (.bvar 5)) (.bvar 4)) (.bvar 0))

private theorem quotDefEq_eq : quotDefEq = ⟨2, VExpr.lamTel quotTelV quotLiftRedexV,
    VExpr.lamTel quotTelV (.app (.bvar 2) (.bvar 0)), VExpr.forallTel quotTelV (.bvar 3)⟩ := rfl

/-- lean4lean derives the quotient's computation at the variables of its telescope, from
`quotDefEq`. -/
private theorem quot_beta_lean4lean {venv : VEnv} (henv : venv.Ordered)
    (hEq : venv.constants ``Eq = some eqConst) (hMk : venv.constants ``Quot.mk = some quotMkConst)
    (hLift : venv.constants ``Quot.lift = some quotLiftConst) (hdf : venv.defeqs quotDefEq) :
    venv.IsDefEq 2 quotTelV.reverse quotLiftRedexV (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
  have hΔ : venv.TelWF 2 [] quotTelV :=
    ⟨⟨_, by type_tac⟩, ⟨_, by type_tac⟩, ⟨_, by type_tac⟩, ⟨_, by type_tac⟩, ⟨_, by type_tac⟩,
      ⟨_, by type_tac⟩, trivial⟩
  have hL : venv.HasType 2 quotTelV.reverse quotLiftRedexV (.bvar 3) := by type_tac
  have hR : venv.HasType 2 quotTelV.reverse (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by type_tac
  have h : venv.IsDefEq 2 quotTelV.reverse (VExpr.lamTel quotTelV quotLiftRedexV)
      (VExpr.lamTel quotTelV (.app (.bvar 2) (.bvar 0))) (VExpr.forallTel quotTelV (.bvar 3)) := by
    rw [quotDefEq_eq] at hdf
    exact VEnv.IsDefEq.extra (ls := [.param 0, .param 1]) hdf (by decide) rfl
  have has := hΔ.argsWF_bvars
  have hcl : VExpr.liftTel 6 0 quotTelV = quotTelV := rfl
  simp only [List.append_nil] at has
  rw [show quotTelV.length = 6 from rfl, hcl] at has
  exact VEnv.IsDefEq.inst_closed_lamTel henv hΔ hL hR h has

/-- A record of the environment, allowed and erased with the type of `vc`, is `vc` in the
erasure. -/
theorem EnvSim.const_eq {E : Env} {eqs : Equation → Prop} {venv : VEnv}
    (hsim : EnvSim E eqs .safe venv) {c : Name} {ci : ConstInfo} (hc : E.lookup c = some ci)
    (ha : constAllowed .safe ci) {vc : VConstant} (hty : toV ci.type = some vc.type)
    (huv : ci.uvars = vc.uvars) : venv.constants c = some vc := by
  obtain ⟨vty, h1, h2⟩ := hsim.const_sim hc ha
  rw [hty] at h1
  cases h1
  rw [h2, huv]

/-- **The quotient computes in the core wherever it is installed and its rule registered**: in the
context `α, r, β, f, h, a`, `Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a : β`, in an
environment with no `unsafe` record that erases exactly to a lean4lean environment. -/
theorem IsErasure.quot_beta {E : Env} {eqs : Equation → Prop} {venv : VEnv}
    (he : IsErasure E eqs .safe venv) (hnu : E.NoUnsafe) (hq : QuotInstalled E)
    (hqe : eqs quotEqn) (pg : ProjGuardPolicy) :
    TypedDefEq false pg E eqs 2 .safe quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
  obtain ⟨hord, hsim, hback⟩ := he
  obtain ⟨-, ⟨nP, nI, nN, all, c, r, f, u, hEqL, -⟩, hrec⟩ := hq
  have hEq : venv.constants ``Eq = some eqConst :=
    hsim.const_eq hEqL ⟨fun h => absurd (hnu _ _ hEqL) (by rw [h]; decide), fun h => by cases h⟩
      toV_canonicalEqType rfl
  have hallowQ : ∀ ci ∈ quotInfos, constAllowed .safe ci := fun ci hci =>
    ⟨fun h => absurd (quotInfos_safe ci hci) (by rw [h]; decide), fun h => by
      simp only [quotInfos, List.mem_cons, List.mem_nil_iff, or_false] at hci
      rcases hci with rfl | rfl | rfl | rfl <;> cases h⟩
  have mMk : ConstInfo.quotInfo quotMkName 1 canonicalQuotMkType .ctor ∈ quotInfos := by
    simp [quotInfos]
  have mLift : ConstInfo.quotInfo quotLiftName 2 canonicalQuotLiftType .lift ∈ quotInfos := by
    simp [quotInfos]
  have hMk : venv.constants ``Quot.mk = some quotMkConst :=
    hsim.const_eq (hrec _ mMk) (hallowQ _ mMk) toV_quotInfos.2.2.1 rfl
  have hLift : venv.constants ``Quot.lift = some quotLiftConst :=
    hsim.const_eq (hrec _ mLift) (hallowQ _ mLift) toV_quotInfos.2.2.2.2.1 rfl
  have hdf : venv.defeqs quotDefEq := by
    obtain ⟨a, b, d, h1, h2, h3, h4⟩ := hsim.extra_sim hqe (fun h => by cases h)
    rw [toV_quotEqn.2.1] at h1
    rw [toV_quotEqn.2.2.1] at h2
    rw [toV_quotEqn.2.2.2] at h3
    cases h1; cases h2; cases h3
    exact h4
  exact (typedDefEq_core_iff (pg := pg) (U := 2) (Γ := quotTelV.reverse) (e₁ := quotLiftRedexV)
    (e₂ := .app (.bvar 2) (.bvar 0)) (A := .bvar 3) hord hsim hback).mpr
    (quot_beta_lean4lean hord hEq hMk hLift hdf)

/-- **The quotient computes in every admitted environment that installs it**: with the extensions
off, under a policy admitting nothing `unsafe`, from the empty environment. -/
theorem TypedEnvExt.quot_beta (hpu : policy.allowUnsafe = false) {E : Env}
    {eqs : Equation → Prop} (h : TypedEnvExt false pg policy (Env.empty, fun _ => False) (E, eqs))
    (hq : QuotInstalled E) (pg' : ProjGuardPolicy) :
    TypedDefEq false pg' E eqs 2 .safe quotCtx quotLiftRedex (.app (.bvar 2) (.bvar 0))
      (.bvar 3) := by
  obtain ⟨venv, he⟩ := TypedEnvExt.erasure_safe_of_empty hpu h
  exact he.quot_beta (h.noUnsafe hpu (st := (Env.empty, fun _ => False)) Env.NoUnsafe.empty) hq
    ((h.quotEqn_iff).mpr hq.1) pg'

end Steps

end Mettapedia.Languages.Lean.Spec