module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.SpecReading

/-!
# Growing a model of an admitted environment, stage by stage

A model of an environment (`SModel.Models`) grows with the environment, one stage at a time:

* **Records** (`SModel.Models.foldl_extend`): with records added, it is a model of the larger
  environment when each new record's type is well denoted, a type, and has the record as a
  member, and each new definition is its value.
* **Equations** (`SModel.Models.addEqns`): with equations registered, when each new equation's
  sides are well denoted, equal, and members of its type, a type.

The erasure of an environment to lean4lean (`IsErasure`) grows alike: with records that are
images of constants well formed in it (`isErasure_addRecords`), and with equations that are
images of equations well formed in it (`isErasure_addEqns`). At each stage lean4lean's typing of
the new records and equations, read back as the core's (`facts_of_isType`, `facts_of_defEqWF`),
makes their types well denoted types and their sides well denoted members, in a model of the
stage before (`stage_records`, `stage_eqns`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec

universe u

namespace SModel

variable {V : Type u} [ConLeche.SetTheory V] {M : SModel V} {E : Spec.Env}
  {eqs : Equation → Prop} {s : Lean.DefinitionSafety}

/-- **A model grows with records** whose types are well denoted types with the records as
members, and whose definitions are their values. -/
theorem Models.foldl_extend {added : List ConstInfo} (hM : M.Models E eqs s)
    (hc : ∀ ci ∈ added, constAllowed s ci → ∀ ns : List Nat, ns.length = ci.uvars →
      M.WD ns [] ci.type ∧ IsTy (M.evalS ns [] ci.type) ∧
        M.const ci.name ns ∈ˢ M.evalS ns [] ci.type)
    (hd : ∀ ci ∈ added, constAllowed s ci → ∀ val, ci.deltaValue? = some val →
      ∀ ns : List Nat, ns.length = ci.uvars → M.WD ns [] val ∧ M.const ci.name ns = M.evalS ns [] val) :
    M.Models (added.foldl Spec.Env.extend E) eqs s where
  const {c ci} hl ha ns hns := by
    rcases Spec.Env.lookup_foldl_extend hl with ⟨hm, rfl⟩ | hl
    · exact hc ci hm ha ns hns
    · exact hM.const hl ha ns hns
  delta {c ci val} hl ha hv ns hns := by
    rcases Spec.Env.lookup_foldl_extend hl with ⟨hm, rfl⟩ | hl
    · exact hd ci hm ha val hv ns hns
    · exact hM.delta hl ha hv ns hns
  eqn := hM.eqn

/-- **A model grows with one record.** -/
theorem Models.extend {ci : ConstInfo} (hM : M.Models E eqs s)
    (hc : constAllowed s ci → ∀ ns : List Nat, ns.length = ci.uvars →
      M.WD ns [] ci.type ∧ IsTy (M.evalS ns [] ci.type) ∧
        M.const ci.name ns ∈ˢ M.evalS ns [] ci.type)
    (hd : constAllowed s ci → ∀ val, ci.deltaValue? = some val →
      ∀ ns : List Nat, ns.length = ci.uvars → M.WD ns [] val ∧ M.const ci.name ns = M.evalS ns [] val) :
    M.Models (E.extend ci) eqs s :=
  Models.foldl_extend (added := [ci]) hM
    (fun _ h => by rw [List.mem_singleton.mp h]; exact hc)
    (fun _ h => by rw [List.mem_singleton.mp h]; exact hd)

/-- **A model grows with equations** whose sides are well denoted, equal members of their type,
a well denoted type. -/
theorem Models.addEqns {L : List Equation} (hM : M.Models E eqs s)
    (hL : ∀ df ∈ L, eqAllowed s df → ∀ ns : List Nat, ns.length = df.uvars →
      M.WD ns [] df.lhs ∧ M.WD ns [] df.rhs ∧ M.WD ns [] df.type ∧
        IsTy (M.evalS ns [] df.type) ∧ M.evalS ns [] df.lhs = M.evalS ns [] df.rhs ∧
          M.evalS ns [] df.lhs ∈ˢ M.evalS ns [] df.type) :
    M.Models E (fun df => eqs df ∨ df ∈ L) s where
  const := hM.const
  delta := hM.delta
  eqn {df} hdf ha ns hns := by
    rcases hdf with h | h
    · exact hM.eqn h ha ns hns
    · exact hL df h ha ns hns

/-- A model reads an environment only through its lookups. -/
theorem Models.congr_lookup {E' : Spec.Env} (h : E.lookup = E'.lookup) (hM : M.Models E eqs s) :
    M.Models E' eqs s where
  const hl := hM.const (by rw [h]; exact hl)
  delta hl := hM.delta (by rw [h]; exact hl)
  eqn := hM.eqn

end SModel

namespace Upstream

variable {V : Type u} [ConLeche.SetTheory V]

/-! ## Environments read through their lookups -/

/-- An environment's closedness is kept by smaller environments and fewer equations. -/
theorem envClosed_mono {E E' : Spec.Env} {eqs eqs' : Equation → Prop} (h : EnvClosed E' eqs')
    (hle : E.LE E') (heq : ∀ {df}, eqs df → eqs' df) : EnvClosed E eqs where
  type_closed hc := h.type_closed (hle.lookup hc)
  value_closed hc hv := h.value_closed (hle.lookup hc) hv
  eqn_closed hdf := h.eqn_closed (heq hdf)

/-- An erasure reads an environment only through its lookups. -/
theorem isErasure_congr_lookup {E E' : Spec.Env} {eqs : Equation → Prop}
    {s : Lean.DefinitionSafety} {venv : VEnv} (h : E.lookup = E'.lookup)
    (he : IsErasure E eqs s venv) : IsErasure E' eqs s venv := by
  obtain ⟨hord, hsim, hback⟩ := he
  refine ⟨hord, ⟨?_, ?_, hsim.extra_sim⟩, ⟨?_, ?_⟩⟩
  · intro c ci hl ha; rw [← h] at hl; exact hsim.const_sim hl ha
  · intro c ci val hl ha hv; rw [← h] at hl; exact hsim.delta_sim hl ha hv
  · intro n vci hv
    obtain ⟨ci, h1, h2⟩ := hback.const_back hv
    exact ⟨ci, by rw [← h]; exact h1, h2⟩
  · intro vdf hv
    rcases hback.defeq_back hv with ⟨c, ci, val, h1, h2⟩ | h'
    · exact Or.inl ⟨c, ci, val, by rw [← h]; exact h1, h2⟩
    · exact Or.inr h'

/-! ## The erasure grows -/

/-- **The erasure grows with records** that are images of constants well formed in it: fresh,
distinct, allowed records without values, whose names, universe counts and types are the
constants'. -/
theorem isErasure_addRecords {E : Spec.Env} {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} {cis : List ConstInfo} {vcs : List (Lean.Name × VConstant)}
    (he : IsErasure E eqs s venv) (hfresh : ∀ ci ∈ cis, E.lookup ci.name = none)
    (hnd : (cis.map ConstInfo.name).Nodup) (hnodelta : ∀ ci ∈ cis, ci.deltaValue? = none)
    (hallow : ∀ ci ∈ cis, constAllowed s ci)
    (hcorr : cis.map (fun ci => (ci.name, ci.uvars, ci.type)) =
      vcs.map (fun c => (c.1, c.2.uvars, ofV c.2.type)))
    (htyp : ∀ c ∈ vcs, c.2.WF venv) :
    ∃ venv', venv.addConstList vcs = some venv' ∧
      IsErasure (cis.foldl Spec.Env.extend E) eqs s venv' := by
  have hcons : ∀ ci ∈ cis, ∃ vty, ci.type = ofV vty ∧
      (ci.name, (⟨ci.uvars, vty⟩ : VConstant)) ∈ vcs := by
    intro ci hci
    have h : (ci.name, ci.uvars, ci.type) ∈ vcs.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) := by
      rw [← hcorr]; exact List.mem_map_of_mem hci
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hce
    obtain ⟨h1, h2, h3⟩ := hce
    refine ⟨c.2.type, h3.symm, ?_⟩
    rw [← h1, ← h2]
    exact hc
  have hcov : ∀ c ∈ vcs, ∃ ci ∈ cis, ci.name = c.1 ∧ ci.uvars = c.2.uvars ∧
      ci.type = ofV c.2.type := by
    intro c hc
    have h : (c.1, c.2.uvars, ofV c.2.type) ∈ cis.map (fun ci => (ci.name, ci.uvars, ci.type)) := by
      rw [hcorr]; exact List.mem_map_of_mem hc
    obtain ⟨ci, hci, hce⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at hce
    exact ⟨ci, hci, hce.1, hce.2.1, hce.2.2⟩
  have hnd' : (vcs.map Prod.fst).Nodup := by
    have hn : cis.map ConstInfo.name = vcs.map Prod.fst := by
      have := congrArg (List.map Prod.fst) hcorr
      simpa [List.map_map, Function.comp_def] using this
    rw [← hn]; exact hnd
  have hfr : ∀ c ∈ vcs, venv.constants c.1 = none := fun c hc => by
    obtain ⟨ci, hci, hn, -, -⟩ := hcov c hc
    rw [← hn]; exact he.constants_none (hfresh ci hci)
  obtain ⟨envT, hT⟩ := addConstList_isSome hnd' hfr
  obtain ⟨hord, hsim, hback⟩ := he
  have hle := VEnv.addConstList_le hT
  have hleE := Spec.Env.LE.foldl_extend hfresh hnd
  refine ⟨envT, hT, VEnv.addConstList_ordered hord htyp hT, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c ci hl ha
    rcases Spec.Env.lookup_foldl_extend hl with ⟨hm, rfl⟩ | hl
    · obtain ⟨vty, hty, hmem⟩ := hcons ci hm
      exact ⟨vty, by rw [hty, toV_ofV], VEnv.addConstList_mem hT _ hmem⟩
    · obtain ⟨vty, h1, h2⟩ := hsim.const_sim hl ha
      exact ⟨vty, h1, hle.constants h2⟩
  · intro c ci val hl ha hv
    rcases Spec.Env.lookup_foldl_extend hl with ⟨hm, -⟩ | hl
    · rw [hnodelta ci hm] at hv; cases hv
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
      refine ⟨ci, ?_, hallow ci hci, huv.symm, by rw [hty, toV_ofV]⟩
      have hn' : ci.name = n := hname
      rw [← hn']
      exact Spec.Env.lookup_foldl_extend_of_mem hnd hci
  · intro vdf hv
    rw [addConstList_defeqs hT] at hv
    rcases hback.defeq_back hv with ⟨c, ci, val, h1, h2⟩ | h
    · exact Or.inl ⟨c, ci, val, hleE.lookup h1, h2⟩
    · exact Or.inr h

/-- **The erasure grows with equations** that are images of equations well formed in it. -/
theorem isErasure_addEqns {E : Spec.Env} {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} {vdfs : List VDefEq} (he : IsErasure E eqs s venv)
    (hwf : ∀ v ∈ vdfs, v.WF venv) :
    IsErasure E (fun df => eqs df ∨ df ∈ vdfs.map Equation.ofV) s
      (vdfs.foldl VEnv.addDefEq venv) := by
  obtain ⟨hord, hsim, hback⟩ := he
  have hle : venv ≤ vdfs.foldl VEnv.addDefEq venv := VEnv.foldl_addDefEq_le
  refine ⟨VEnv.foldl_addDefEq_ordered hord hwf, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c ci hl ha
    obtain ⟨vty, h1, h2⟩ := hsim.const_sim hl ha
    exact ⟨vty, h1, hle.constants h2⟩
  · intro c ci val hl ha hv
    obtain ⟨vty, vval, h1, h2, h3⟩ := hsim.delta_sim hl ha hv
    exact ⟨vty, vval, h1, h2, hle.defeqs h3⟩
  · rintro df (hdf | hdf) hal
    · obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hsim.extra_sim hdf hal
      exact ⟨a, b, c, h1, h2, h3, hle.defeqs h4⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hdf
      exact ⟨v.lhs, v.rhs, v.type, toV_ofV _, toV_ofV _, toV_ofV _,
        VEnv.foldl_addDefEq_mem hv⟩
  · intro n vci hv
    rw [foldl_addDefEq_constants] at hv
    exact hback.const_back hv
  · intro vdf hv
    rcases foldl_addDefEq_exact hv with h | h
    · rcases hback.defeq_back h with ⟨c, ci, val, h1, h2⟩ | ⟨df, h1, h2⟩
      · exact Or.inl ⟨c, ci, val, h1, h2⟩
      · exact Or.inr ⟨df, Or.inl h1, h2⟩
    · exact Or.inr ⟨Equation.ofV vdf, Or.inr (List.mem_map_of_mem h), (fun h' => by cases h'),
        rfl, toV_ofV _, toV_ofV _, toV_ofV _⟩

/-! ## The stages -/

variable {M : SModel V}

/-- **A stage of records**: records that are images of constants well formed in the erasure, with
the model's values members of their types, keep both the erasure and the model. -/
theorem stage_records {E : Spec.Env} {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} {cis : List ConstInfo} {vcs : List (Lean.Name × VConstant)}
    (he : IsErasure E eqs s venv) (hM : M.Models E eqs s) (hE : EnvClosed E eqs)
    (hfresh : ∀ ci ∈ cis, E.lookup ci.name = none)
    (hnd : (cis.map ConstInfo.name).Nodup) (hnodelta : ∀ ci ∈ cis, ci.deltaValue? = none)
    (hallow : ∀ ci ∈ cis, constAllowed s ci)
    (hcorr : cis.map (fun ci => (ci.name, ci.uvars, ci.type)) =
      vcs.map (fun c => (c.1, c.2.uvars, ofV c.2.type)))
    (htyp : ∀ c ∈ vcs, c.2.WF venv)
    (hmem : ∀ ci ∈ cis, ∀ ns : List Nat, ns.length = ci.uvars →
      M.const ci.name ns ∈ˢ M.evalS ns [] ci.type) :
    ∃ venv', venv.addConstList vcs = some venv' ∧
      IsErasure (cis.foldl Spec.Env.extend E) eqs s venv' ∧
        M.Models (cis.foldl Spec.Env.extend E) eqs s := by
  obtain ⟨venv', hadd, he'⟩ :=
    isErasure_addRecords he hfresh hnd hnodelta hallow hcorr htyp
  refine ⟨venv', hadd, he', SModel.Models.foldl_extend hM (fun ci hci _ ns hns => ?_)
    (fun ci hci _ val hv => by rw [hnodelta ci hci] at hv; cases hv)⟩
  have h : (ci.name, ci.uvars, ci.type) ∈ vcs.map (fun c => (c.1, c.2.uvars, ofV c.2.type)) := by
    rw [← hcorr]; exact List.mem_map_of_mem hci
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at hce
  obtain ⟨-, h2, h3⟩ := hce
  have htc : venv.IsType ci.uvars [] c.2.type := by rw [← h2]; exact htyp c hc
  obtain ⟨hwd, hty⟩ := facts_of_isType he hM hE htc ns
  rw [h3] at hwd hty
  exact ⟨hwd, hty, hmem ci hci ns hns⟩

/-- **A stage of equations**: equations well formed in the erasure, whose sides the model makes
equal, keep both the erasure and the model. -/
theorem stage_eqns {E : Spec.Env} {eqs : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv : VEnv} {vdfs : List VDefEq} (he : IsErasure E eqs s venv) (hM : M.Models E eqs s)
    (hE : EnvClosed E eqs) (hwf : ∀ v ∈ vdfs, v.WF venv)
    (heq : ∀ v ∈ vdfs, ∀ ns : List Nat, ns.length = v.uvars →
      M.toV.eval ns [] v.lhs = M.toV.eval ns [] v.rhs) :
    IsErasure E (fun df => eqs df ∨ df ∈ vdfs.map Equation.ofV) s
        (vdfs.foldl VEnv.addDefEq venv) ∧
      M.Models E (fun df => eqs df ∨ df ∈ vdfs.map Equation.ofV) s := by
  refine ⟨isErasure_addEqns he hwf, SModel.Models.addEqns hM fun df hdf _ ns hns => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hdf
  obtain ⟨h1, h2, h3, h4, h5⟩ := facts_of_defEqWF he hM hE (hwf v hv) ns
  refine ⟨h1, h2, h3, h4, ?_, h5⟩
  show M.evalS ns [] (ofV v.lhs) = M.evalS ns [] (ofV v.rhs)
  rw [evalS_ofV, evalS_ofV]
  exact heq v hv ns hns

end Upstream

end Mettapedia.Languages.Lean.ConLecheModel
