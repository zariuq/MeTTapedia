module

public import Mettapedia.Languages.Lean.ConLecheModel.SafeVEnv
public import Mettapedia.Languages.Lean.Spec.AdmissionErasure
public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# The specification's `Eq` is installed on its erasure as the kernel asks

The specification declares the quotient over `EqInstalled`, the kernel's check of `Eq` on the
records of the environment. Along every history the specification admits, every erasure of the
environment then has `Eq` installed as the kernel asks, whatever block declared it
(`eqKernelInstalled_of_history`): the block's erasure was admitted into the erasure of the
environment before it, with the same split of `Eq`'s binders, the same constructor and the
recursor it generates (`eqKernelInstalled_of_block`). So the quotient the specification installs is
installed on the erasure (`quotInstalledV_of_history`).

The erasure relation relates the constants and equations of two environments, not the blocks that
declared them; the history supplies the block. Erasures grow with the environment
(`erasure_le_of_le`), so one erasure along the history gives the conclusion for every erasure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel

open Lean4Lean
open Mettapedia.Languages.Lean.Spec
open Block
open VModel

/-! ## Erasures grow with the environment -/

/-- **An erasure of an environment lies below every erasure of an extension of it.** -/
theorem erasure_le_of_le {E E' : Env} {eqs eqs' : Equation → Prop} {s : Lean.DefinitionSafety}
    {venv venv' : VEnv} (he : IsErasure E eqs s venv) (he' : IsErasure E' eqs' s venv')
    (hle : E.LE E') (heqs : ∀ df, eqs df → eqs' df) : venv ≤ venv' := by
  refine ⟨fun {n vci} hc => ?_, fun {vdf} hd => ?_⟩
  · obtain ⟨ci, hl, ha, hu, ht⟩ := he.2.2.const_back hc
    obtain ⟨vty, ht', hc'⟩ := he'.2.1.const_sim (hle.lookup hl) ha
    rw [ht] at ht'
    cases ht'
    cases vci
    simp only at hu
    rw [hu]
    exact hc'
  · rcases he.2.2.defeq_back hd with ⟨c, ci, val, hl, ha, hv, hu, hlhs, hrhs, hty⟩ |
      ⟨df, hdf, ha, hu, hlhs, hrhs, hty⟩
    · obtain ⟨vty, vval, ht', hv', hd'⟩ := he'.2.1.delta_sim (hle.lookup hl) ha hv
      rw [hty] at ht'
      cases ht'
      rw [hrhs] at hv'
      cases hv'
      cases vdf
      simp only at hu hlhs
      subst hu hlhs
      exact hd'
    · obtain ⟨vl, vr, vt, hl', hr', ht', hd'⟩ := he'.2.1.extra_sim (heqs df hdf) ha
      rw [hlhs] at hl'
      cases hl'
      rw [hrhs] at hr'
      cases hr'
      rw [hty] at ht'
      cases ht'
      cases vdf
      simp only at hu
      subst hu
      exact hd'

/-- A step keeps the equations before it. -/
theorem typedDeclStep_eqs_le {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E E' : Env} {eqs eqs' : Equation → Prop}
    (h : TypedDeclStep ext pg policy (E, eqs) (E', eqs')) : ∀ df, eqs df → eqs' df := by
  cases h <;> first | exact fun _ h => h | exact fun _ h => Or.inl h

/-! ## `Eq` installed, before and after a step -/

/-- **`Eq` installed after an extension and declared before it was installed before it**: its
constructor was declared with it. -/
theorem eqInstalled_of_le {E E' : Env} (hle : E.LE E') (hcp : CtorsPresent E)
    (hE : E.lookup eqName ≠ none) (h : EqInstalled E') : EqInstalled E := by
  obtain ⟨nP, nI, nN, all, c, r, f, uf, h₁, ci, h₂, h₃⟩ := h
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hE
  have hx' := hle.lookup hx
  rw [h₁] at hx'
  cases hx'
  obtain ⟨cj, hcj, -⟩ := hcp hx c (by simp [ConstInfo.ctorsOf])
  have e : cj = ci := Option.some.inj ((hle.lookup hcj).symm.trans h₂)
  exact ⟨nP, nI, nN, all, c, r, f, uf, hx, ci, e ▸ hcj, h₃⟩

/-- `Eq` undeclared stays uninstalled after records that list no constructor. -/
theorem not_eqInstalled_foldl {E : Env} {added : List ConstInfo} (hE : E.lookup eqName = none)
    (hnot : ∀ ci ∈ added, ci.ctorsOf = []) : ¬ EqInstalled (added.foldl Env.extend E) := by
  rintro ⟨nP, nI, nN, all, c, r, f, uf, h₁, -⟩
  rcases Env.lookup_foldl_extend h₁ with ⟨hm, -⟩ | h
  · have := hnot _ hm
    simp [ConstInfo.ctorsOf] at this
  · rw [hE] at h
    cases h

/-- **A block installing `Eq` as the kernel asks installs it so on the erasure**: its erasure is
admitted into the erasure before it, with the type former `Eq`, its one constructor, and the
recursor the block generates. -/
theorem eqKernelInstalled_of_block {E : Env} {eqs eqs' : Equation → Prop} {venv venv' : VEnv}
    {v : VInductDecl} (he : IsErasure E eqs .safe venv) (hvwf : v.WF venv)
    (hadd : venv.addInduct v = some venv')
    (hfresh : ∀ ci ∈ blockInfos (InductDecl.ofV v) false, E.lookup ci.name = none)
    (he' : IsErasure ((blockInfos (InductDecl.ofV v) false).foldl Env.extend E) eqs' .safe venv')
    (hE : E.lookup eqName = none)
    (heq : EqInstalled ((blockInfos (InductDecl.ofV v) false).foldl Env.extend E)) :
    EqKernelInstalled venv' := by
  obtain ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, hl, ci, hc, -, hcty⟩ := heq
  -- `Eq`'s record is the record of a declared type former `t` of the block
  have hmem : ConstInfo.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl
      isUnsafe ∈ blockInfos (InductDecl.ofV v) false := by
    rcases Env.lookup_foldl_extend hl with ⟨hmem, -⟩ | hold
    · exact hmem
    · rw [hE] at hold
      cases hold
  obtain ⟨t', ht', htI⟩ : ∃ t' ∈ (InductDecl.ofV v).types.take (InductDecl.ofV v).norig,
      typeInfo (InductDecl.ofV v) false t' =
        .inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl isUnsafe := by
    simp only [blockInfos, List.mem_append, List.mem_map] at hmem
    rcases hmem with (⟨t', ht', htI⟩ | ⟨p, -, hpI⟩) | ⟨k, -, hkI⟩
    · exact ⟨t', ht', htI⟩
    · simp [ctorInfo] at hpI
    · simp [recInfo] at hkI
  rw [InductDecl.types_ofV, InductDecl.norig_ofV, ← List.map_take] at ht'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
  simp only [typeInfo, ConstInfo.inductInfo.injEq, InductiveType.ofV, InductDecl.uvars_ofV] at htI
  obtain ⟨hname, huv, hty, -, -, -, -, hctors, -⟩ := htI
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp ht
  have hdn : d < v.norig := by
    rcases Nat.lt_or_ge d v.norig with h | h
    · exact h
    · simp [List.getElem?_take, Nat.not_lt.mpr h] at hd
  replace hd : v.types[d]? = some t := by
    simpa [List.getElem?_take, hdn] using hd
  -- its one constructor
  simp only [List.map_map, Function.comp_def, Constructor.ofV] at hctors
  obtain ⟨c', htc, rfl⟩ := List.map_eq_singleton_iff.mp hctors
  -- the block's stages
  have hadd' := hadd
  unfold VEnv.addInduct at hadd'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    at hadd'
  obtain ⟨envT, hT, envC, hC, envR, hR, hfin⟩ := hadd'
  have hleC : envC ≤ venv' := by
    rw [← hfin]
    exact (VEnv.addConstList_le hR).trans VEnv.foldl_addDefEq_le
  have hdc : (d, c') ∈ v.ctors := by
    simp only [VInductDecl.ctors, List.mem_flatMap, List.mem_map]
    exact ⟨(t, d), List.mk_mem_zipIdx_iff_getElem?.2 hd, c', by simp [htc], rfl⟩
  have hcm : (c'.name, (⟨v.uvars, v.ctorType d c'⟩ : VConstant)) ∈ v.ctorConstants :=
    List.mem_map.2 ⟨(d, c'), List.mem_filter.2 ⟨hdc, by simpa using hdn⟩, rfl⟩
  have hcV : venv'.constants c'.name = some ⟨v.uvars, v.ctorType d c'⟩ :=
    hleC.constants (VEnv.addConstList_mem hC _ hcm)
  -- the constructor's record is the block's, so the erasure reads its type
  have hfreshc : E.lookup c'.name = none := by
    obtain ⟨ci₀, hci₀, hn, -, -⟩ := blockInfos_cover_ofV v false (c'.name, ⟨v.uvars, v.ctorType d c'⟩)
      (by simp only [allConsts, List.mem_append]; exact Or.inl (Or.inr hcm))
    have hn' : ci₀.name = c'.name := hn
    rw [← hn']
    exact hfresh ci₀ hci₀
  have hci : ci ∈ blockInfos (InductDecl.ofV v) false := by
    rcases Env.lookup_foldl_extend hc with ⟨hm, -⟩ | hold
    · exact hm
    · rw [hfreshc] at hold
      cases hold
  obtain ⟨vty, hvty, hcV'⟩ := he'.2.1.const_sim hc (blockInfos_allowed (InductDecl.ofV v) false ci hci)
  rw [hcty] at hvty
  have hrefl : vty = eqReflConst.type := Option.some.inj (hvty.symm.trans rfl)
  subst hrefl
  rw [hcV] at hcV'
  simp only [Option.some.injEq, VConstant.mk.injEq] at hcV'
  -- `Eq`'s type
  have htype : t.type = eqConst.type := by
    have h1 := toV_ofV t.type
    rw [hty, toV_canonicalEqType] at h1
    exact (Option.some.inj h1).symm
  exact ⟨venv, v, venv', he.1, hvwf, hadd, ⟨id, id⟩, d, t, c', hdn, hd, hname, huv, htype, htc,
    hcV'.2⟩

/-- **One step keeps an erasure with `Eq` installed as the kernel asks** whenever the specification
has it installed. -/
theorem typedDeclStep_erasure_eqKernel {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    (hpu : policy.allowUnsafe = false) {E E' : Env} {eqs eqs' : Equation → Prop}
    (h : TypedDeclStep false pg policy (E, eqs) (E', eqs')) (hnu : E.NoUnsafe)
    (hcp : CtorsPresent E) {venv : VEnv} (he : IsErasure E eqs .safe venv)
    (hinv : EqInstalled E → EqKernelInstalled venv) :
    ∃ venv', IsErasure E' eqs' .safe venv' ∧ (EqInstalled E' → EqKernelInstalled venv') := by
  have hle : E.LE E' := h.le
  have heqs := typedDeclStep_eqs_le h
  by_cases hE : E.lookup eqName = none
  case neg =>
    -- `Eq` declared before the step: its installation is inherited
    obtain ⟨venv', he'⟩ := h.erasure_safe hpu hnu he
    exact ⟨venv', he', fun hq =>
      (hinv (eqInstalled_of_le hle hcp hE hq)).mono (erasure_le_of_le he he' hle heqs)⟩
  -- `Eq` undeclared before the step: only a block can install it
  have h0 := h
  cases h with
  | addInductive isUnsafe decl hpol hnotq hfresh hnodup hwf =>
    obtain rfl : isUnsafe = false := by
      cases isUnsafe
      · rfl
      · exact absurd (hpol rfl) (by simp [hpu])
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
    have he' := IsErasure.addInductive (isUnsafe := false) he hfresh hvwf hadd
    exact ⟨venv', he', eqKernelInstalled_of_block he hvwf hadd hfresh he' hE⟩
  | addQuot hinit heq hfresh =>
    obtain ⟨_, _, _, _, _, _, _, _, h₁, -⟩ := heq
    rw [hE] at h₁
    cases h₁
  | addAxiom nm U ty isUnsafe u =>
    obtain ⟨venv', he'⟩ := h0.erasure_safe hpu hnu he
    exact ⟨venv', he', fun hq => absurd hq
      (not_eqInstalled_foldl (added := [_]) hE (by simp [ConstInfo.ctorsOf]))⟩
  | addDef nm U ty val s u =>
    obtain ⟨venv', he'⟩ := h0.erasure_safe hpu hnu he
    exact ⟨venv', he', fun hq => absurd hq
      (not_eqInstalled_foldl (added := [_]) hE (by simp [ConstInfo.ctorsOf]))⟩
  | addThm nm U ty val u =>
    obtain ⟨venv', he'⟩ := h0.erasure_safe hpu hnu he
    exact ⟨venv', he', fun hq => absurd hq
      (not_eqInstalled_foldl (added := [_]) hE (by simp [ConstInfo.ctorsOf]))⟩
  | addOpaque nm U ty val isUnsafe u =>
    obtain ⟨venv', he'⟩ := h0.erasure_safe hpu hnu he
    exact ⟨venv', he', fun hq => absurd hq
      (not_eqInstalled_foldl (added := [_]) hE (by simp [ConstInfo.ctorsOf]))⟩
  | addMutual U s defs =>
    obtain ⟨venv', he'⟩ := h0.erasure_safe hpu hnu he
    exact ⟨venv', he', fun hq => absurd hq (not_eqInstalled_foldl hE (fun ci hci => by
      simp only [mutualInfos, List.mem_map] at hci
      obtain ⟨d, -, rfl⟩ := hci
      rfl))⟩

/-- Along an admitted history, an erasure of each environment has `Eq` installed as the kernel asks
whenever the specification has. -/
theorem typedEnvExt_erasure_eqKernel {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    (hpu : policy.allowUnsafe = false) {st : Env × (Equation → Prop)}
    (h : TypedEnvExt false pg policy (Env.empty, fun _ => False) st) :
    ∃ venv, IsErasure st.1 st.2 .safe venv ∧ (EqInstalled st.1 → EqKernelInstalled venv) := by
  induction h with
  | refl =>
    refine ⟨VEnv.empty, IsErasure.empty _, fun hq => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, h₁, -⟩ := hq
    cases h₁
  | @step s₂ s₃ hp hs ih =>
    obtain ⟨venv, he, hinv⟩ := ih
    obtain ⟨E₂, eqs₂⟩ := s₂
    obtain ⟨E₃, eqs₃⟩ := s₃
    exact typedDeclStep_erasure_eqKernel hpu hs (hp.noUnsafe hpu Env.NoUnsafe.empty)
      (TypedEnvExt.ctorsPresent_of_empty hp) he hinv

/-! ## The bridge -/

/-- **The specification's `Eq`, installed along an admitted history, is installed on every
erasure as the kernel asks**, whatever block declared it. -/
theorem eqKernelInstalled_of_history {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    (hpu : policy.allowUnsafe = false) {E : Env} {eqs : Equation → Prop} {venv : VEnv}
    (h : TypedEnvExt false pg policy (Env.empty, fun _ => False) (E, eqs))
    (he : IsErasure E eqs .safe venv) (heq : EqInstalled E) : EqKernelInstalled venv := by
  obtain ⟨venv₀, he₀, hinv⟩ := typedEnvExt_erasure_eqKernel hpu h
  exact (hinv heq).mono (erasure_le_of_le he₀ he (Env.LE.refl E) fun _ h => h)

/-- **The specification's quotient, installed along an admitted history with its computation rule
registered, is installed on every erasure.** -/
theorem quotInstalledV_of_history {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    (hpu : policy.allowUnsafe = false) {E : Env} {eqs : Equation → Prop} {venv : VEnv}
    (h : TypedEnvExt false pg policy (Env.empty, fun _ => False) (E, eqs))
    (he : IsErasure E eqs .safe venv) (hq : QuotInstalled E) (hqe : eqs quotEqn) :
    QuotInstalledV venv := by
  have m0 : ConstInfo.quotInfo quotName 1 canonicalQuotType .type ∈ quotInfos := by simp [quotInfos]
  have m1 : ConstInfo.quotInfo quotMkName 1 canonicalQuotMkType .ctor ∈ quotInfos := by
    simp [quotInfos]
  have m2 : ConstInfo.quotInfo quotLiftName 2 canonicalQuotLiftType .lift ∈ quotInfos := by
    simp [quotInfos]
  have m3 : ConstInfo.quotInfo quotIndName 1 canonicalQuotIndType .ind ∈ quotInfos := by
    simp [quotInfos]
  obtain ⟨v0, h0, c0⟩ := he.2.1.const_sim (hq.2.2 _ m0) ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  obtain ⟨v1, h1, c1⟩ := he.2.1.const_sim (hq.2.2 _ m1) ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  obtain ⟨v2, h2, c2⟩ := he.2.1.const_sim (hq.2.2 _ m2) ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  obtain ⟨v3, h3, c3⟩ := he.2.1.const_sim (hq.2.2 _ m3) ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  obtain ⟨hTq, -, hTm, -, hTl, -, hTi, -⟩ := toV_quotInfos
  have h0' : toV canonicalQuotType = some v0 := h0
  have h1' : toV canonicalQuotMkType = some v1 := h1
  have h2' : toV canonicalQuotLiftType = some v2 := h2
  have h3' : toV canonicalQuotIndType = some v3 := h3
  rw [hTq] at h0'; rw [hTm] at h1'; rw [hTl] at h2'; rw [hTi] at h3'
  cases h0'; cases h1'; cases h2'; cases h3'
  obtain ⟨vl, vr, vt, hl, hr, ht, hd⟩ := he.2.1.extra_sim hqe (fun h => nomatch h)
  obtain ⟨-, hl', hr', ht'⟩ := toV_quotEqn
  rw [hl'] at hl; rw [hr'] at hr; rw [ht'] at ht
  cases hl; cases hr; cases ht
  exact ⟨eqKernelInstalled_of_history hpu h he hq.2.1, c0, c1, c2, c3, hd⟩

end Mettapedia.Languages.Lean.ConLecheModel
