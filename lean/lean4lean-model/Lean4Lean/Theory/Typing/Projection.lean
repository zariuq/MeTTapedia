module

public import Lean4Lean.Theory.Typing.Rules

@[expose] public section

/-!
# Projections of structure-like type formers in any block

A structure-like type former (one constructor, no indices) of any block, mutual, recursive or
nested, has projections: its recursor at a motive taking a value to the field's type, with the
other type formers' motives going to the identity type and their minor premises the identity.
They are typed field by field, each against its field's type at the earlier projections, and
the computation rule makes each projection of a constructed value its field
(`structLikeProjections`). A minor premise binds the inductive hypotheses of its constructor's
recursive fields and ignores them; the computation goes through them by β.
-/

namespace Lean4Lean
open VExpr

namespace VEnv
variable {env : VEnv} {U : Nat}

theorem TelWF.forall_levelWF : ∀ {Γ Δ}, env.TelWF U Γ Δ →
    OnCtx Γ (fun _ A => A.LevelWF U) → ∀ A ∈ Δ, A.LevelWF U
  | _, [], _, _, _, h => nomatch h
  | _, B :: Δ, ⟨⟨_, hB⟩, hΔ⟩, W, A, hA => by
    have hBl := (hB.levelWF W).1
    cases hA with
    | head => exact hBl
    | tail _ hA => exact TelWF.forall_levelWF hΔ ⟨W, hBl⟩ A hA

theorem TelWF.onCtx_levelWF : ∀ {Γ Δ}, env.TelWF U Γ Δ →
    OnCtx Γ (fun _ A => A.LevelWF U) → OnCtx (Δ.reverse ++ Γ) (fun _ A => A.LevelWF U)
  | _, [], _, W => W
  | _, _ :: _, ⟨⟨_, hB⟩, hΔ⟩, W => by
    simpa using TelWF.onCtx_levelWF hΔ ⟨W, (hB.levelWF W).1⟩

end VEnv

namespace VExpr

theorem levelWF_appN {U : Nat} : ∀ {f : VExpr} {as : List VExpr},
    (appN f as).LevelWF U ↔ f.LevelWF U ∧ ∀ a ∈ as, a.LevelWF U
  | _, [] => by simp
  | f, a :: as => by
    show (appN (.app f a) as).LevelWF U ↔ _
    rw [levelWF_appN]; simp [LevelWF, and_assoc]

theorem levelWF_bvarsFrom {U k : Nat} : ∀ n, ∀ a ∈ bvarsFrom k n, a.LevelWF U
  | n+1, a, h => by
    simp only [bvarsFrom_succ, List.mem_cons] at h
    rcases h with rfl | h
    · trivial
    · exact levelWF_bvarsFrom n a h

end VExpr

namespace VInductDecl
variable {decl : VInductDecl} {env envT envC envR : VEnv}

theorem blockLevels_inst (hl : decl.largeElim = true) (l : VLevel) :
    decl.blockLevels.map (VLevel.inst (l :: VLevel.params decl.uvars)) =
      VLevel.params decl.uvars := by
  unfold blockLevels; rw [hl]
  simp only [↓reduceIte, List.map_map]
  apply List.ext_getElem (by simp [VLevel.params])
  intro i h1 h2
  simp only [VLevel.params, List.length_map, List.length_range] at h2
  simp [VLevel.params, VLevel.inst, List.getElem?_range h2]

theorem toRec_instL (hl : decl.largeElim = true) (l : VLevel) {e : VExpr}
    (he : e.LevelWF decl.uvars) : (decl.toRec e).instL (l :: VLevel.params decl.uvars) = e := by
  unfold toRec
  rw [instL_instL, blockLevels_inst hl, he.instL_id]

theorem typeApp_levelWF {d k : Nat} (hd : decl.containerOf d = none) :
    (decl.typeApp d k []).LevelWF decl.uvars := by
  unfold typeApp; rw [hd]
  simp only [List.append_nil]
  exact levelWF_appN.2 ⟨fun _ h => VLevel.params_wf h, levelWF_bvarsFrom _⟩

theorem ctorApp_levelWF {d k : Nat} {c : VConstructor} {fs : List VExpr}
    (hd : decl.containerOf d = none) (hfs : ∀ a ∈ fs, a.LevelWF decl.uvars) :
    (decl.ctorApp d c k fs).LevelWF decl.uvars := by
  unfold ctorApp; rw [hd]
  refine levelWF_appN.2 ⟨fun _ h => VLevel.params_wf h, fun a ha => ?_⟩
  rcases List.mem_append.1 ha with h | h
  · exact levelWF_bvarsFrom _ a h
  · exact hfs a h

theorem projectionsUpTo_length (d : Nat) (c : VConstructor) :
    ∀ n, (decl.projectionsUpTo d c n).length = n
  | 0 => rfl
  | n+1 => by simp [projectionsUpTo, projectionsUpTo_length d c n]

theorem inst_typeApp {d : Nat} (hd : decl.containerOf d = none) (a : VExpr) {j k : Nat} (hjk : j < k)
    (is : List VExpr) :
    (decl.typeApp d k is).inst a j = decl.typeApp d (k - 1) (is.map (·.inst a j)) := by
  unfold typeApp; rw [hd]
  simp only [inst_appN, inst, List.map_append, map_inst_bvarsFrom_gt a hjk]

/-- The motive of a projection, over the parameters: its body is a type. -/
theorem structMotive_hasType {envI : VEnv} (henvI : envI.Ordered) {d : Nat} {c : VConstructor}
    {i : Nat} (hi : i < c.fields.length)
    (hfi : envI.HasType decl.uvars (((c.fields.take i).map (·.type)).reverse ++ decl.params.reverse)
      c.fields[i].type (.sort c.fields[i].level))
    {prev : List VExpr}
    (hprev : envI.ArgsWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) prev
      (liftTel 1 0 ((c.fields.take i).map (·.type)))) :
    envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (substArgs (c.fields[i].type.liftN 1 i) prev) (.sort c.fields[i].level) := by
  have hti : ((c.fields.take i).map (·.type)).length = i := by
    simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have W := Ctx.LiftN.tel (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse)
    [decl.typeApp d 0 []] rfl) ((c.fields.take i).map (·.type))
  rw [hti, Nat.zero_add] at W
  have h3 := (hfi.weakN henvI W).instArgs henvI (by simpa using hprev)
  simp only [VExpr.liftN, substArgs_sort] at h3
  exact h3

theorem substArgs_ctorApp {d : Nat} (hd : decl.containerOf d = none) (c : VConstructor) (K : Nat)
    (as : List VExpr) :
    substArgs (decl.ctorApp d c (as.length + K) (bvarsFrom 0 as.length)) as = decl.ctorApp d c K as := by
  unfold ctorApp; rw [hd]
  simp only [substArgs_appN, substArgs_const, List.map_append, map_substArgs_bvarsFrom_ge,
    map_substArgs_bvarsFrom_self]

theorem substArgs_typeApp_nil {d : Nat} (hd : decl.containerOf d = none) (K : Nat) (as : List VExpr) :
    substArgs (decl.typeApp d (as.length + K) []) as = decl.typeApp d K [] := by
  unfold typeApp; rw [hd]
  simp only [substArgs_appN, substArgs_const, List.append_nil, map_substArgs_bvarsFrom_ge]

theorem structLike_spec {d : Nat} {c : VConstructor} (h : decl.structLike d = some c) :
    d < decl.norig ∧ ∃ t, decl.types[d]? = some t ∧ t.indices = [] ∧ t.ctors = [c] := by
  unfold structLike at h
  split at h
  · rename_i hd
    split at h
    · rename_i t ht
      split at h
      · rename_i hi
        split at h
        · rename_i c' hcs
          cases h; exact ⟨hd, t, ht, by simpa using hi, hcs⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem containerOf_of_lt_norig {d : Nat} (hd : d < decl.norig) : decl.containerOf d = none := by
  have hd' : d < decl.types.length :=
    Nat.lt_of_lt_of_le hd (by unfold norig; exact (List.takeWhile_sublist _).length_le)
  unfold containerOf
  rw [List.getElem?_eq_getElem hd']
  have hmem : decl.types[d] ∈ decl.types.take decl.norig := by
    have hlt2 : d < (decl.types.take decl.norig).length := by simp [List.length_take]; omega
    have := List.getElem_mem hlt2
    rwa [List.getElem_take] at this
  simpa using container_of_take hmem

theorem substArgs_forallE (A B : VExpr) (as : List VExpr) :
    substArgs (.forallE A B) as = .forallE (substArgs A as) (substArgsAt 1 B as) := by
  rw [← substArgsAt_zero, substArgsAt_forallE, substArgsAt_zero]

/-- The recursor of a structure-like type former at level `l`, at the parameters, at motives
and minor premises typed against its binders, and at the value bound last: the type former's
motive at the value. -/
theorem structLike_recApp_hasType (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (hR : envC.addConstList decl.recConstants = some envR)
    (hdecl : decl.WF env) {d : Nat} {c : VConstructor} (hsl : decl.structLike d = some c)
    (hlarge : decl.largeElim = true) {envI : VEnv} (hle : envR ≤ envI) (henvI : envI.Ordered)
    {l : VLevel} (hl : l.WF decl.uvars) {ms ns : List VExpr}
    (hms : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)) ms
      ((List.range decl.ntypes).map fun j =>
        ((decl.motiveType j).instL (l :: VLevel.params decl.uvars)).liftN 1))
    (hns : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)) ns
      (decl.ctors.map fun (j, c') =>
        substArgs (((decl.minorType j c').instL (l :: VLevel.params decl.uvars)).liftN 1 decl.ntypes) ms))
    (hd : d < ms.length) :
    envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (appN (.const (recName (decl.typeName d)) (l :: VLevel.params decl.uvars))
        (bvarsFrom 1 decl.nparams ++ ms ++ ns ++ [.bvar 0]))
      (.app ms[d] (.bvar 0)) := by
  obtain ⟨hdn, t, ht, hti, -⟩ := structLike_spec hsl
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hleC : envT ≤ envC := VEnv.addConstList_le hC
  have hleR : envC ≤ envR := VEnv.addConstList_le hR
  have hc0 := containerOf_of_lt_norig hdn
  have hls : ∀ l' ∈ l :: VLevel.params decl.uvars, l'.WF decl.uvars := by
    intro l' h; rcases List.mem_cons.1 h with rfl | h
    · exact hl
    · exact VLevel.params_wf h
  have hR1 : decl.recUvars = decl.uvars + 1 := by simp [recUvars, hlarge]
  have hmsl : ms.length = decl.ntypes := by simpa using forall₂_length hms
  have hnsl : ns.length = decl.nminors := by simpa [nminors] using forall₂_length hns
  have hdt : d < decl.ntypes := by omega
  -- the recursor constant and its type
  have hmem : (decl.recNameOf d, (⟨decl.recUvars, decl.recType d⟩ : VConstant)) ∈ decl.recConstants :=
    List.mem_map.2 ⟨d, List.mem_range.2 hdt, rfl⟩
  have hcI := hle.constants (VEnv.addConstList_mem hR _ hmem)
  have h0 := VEnv.HasType.const (env := envI) (Γ := []) (U := decl.uvars) hcI hls
    (by simp [hR1, VLevel.params])
  have hname : decl.recNameOf d = recName (decl.typeName d) := by simp [recNameOf, hdn]
  rw [hname] at h0
  have hI0 : decl.indicesOf d = [] := by simp [indicesOf, ht, hti]
  have hPl := VEnv.TelWF.forall_levelWF hdecl.params trivial
  have e1 : (decl.params.map decl.toRec).map (·.instL (l :: VLevel.params decl.uvars)) = decl.params := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id decl.params]
    exact List.map_congr_left fun a ha => toRec_instL hlarge l (hPl a ha)
  -- the recursor's type at these levels
  let ls := l :: VLevel.params decl.uvars
  let MoT := (List.range decl.ntypes).map fun j => (decl.motiveType j).instL ls
  let MiT := decl.ctors.map fun (j, c') => (decl.minorType j c').instL ls
  have hrt : (decl.recType d).instL ls =
      forallTel decl.params (forallTel (indepTel 0 MoT) (forallTel (indepTel 0 MiT)
        (.forallE (decl.typeApp d (decl.nminors + decl.ntypes) [])
          (.app (.bvar (1 + decl.nminors + (decl.ntypes - 1 - d))) (.bvar 0))))) := by
    unfold recType
    simp only [hI0, List.map_nil, List.length_nil, liftTel_nil, forallTel_nil, Nat.zero_add,
      bvarsFrom_zero, appN_nil, Nat.add_zero]
    rw [instL_forallTel, instL_forallTel, instL_forallTel, e1]
    unfold motives minors
    rw [instL_indepTel, instL_indepTel, List.map_map, List.map_map]
    simp only [VExpr.instL]
    rw [toRec_instL hlarge l (typeApp_levelWF hc0)]
    rfl
  rw [hrt] at h0
  have hP : envI.TelWF decl.uvars [] decl.params :=
    hdecl.params.mono ((hleT.trans hleC).trans (hleR.trans hle))
  have h1 := h0.appN_bvars henvI hP
  simp only [List.append_nil] at h1
  have h2 := h1.weakN henvI (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl)
  have hMo : (indepTel 0 MoT).length = decl.ntypes := by simp [MoT]
  have hMi : (indepTel 0 MiT).length = decl.nminors := by simp [MiT, nminors]
  have eA : (forallTel (indepTel 0 MoT) (forallTel (indepTel 0 MiT)
        (.forallE (decl.typeApp d (decl.nminors + decl.ntypes) [])
          (.app (.bvar (1 + decl.nminors + (decl.ntypes - 1 - d))) (.bvar 0))))).liftN 1 0 =
      forallTel (indepTel 0 (MoT.map (·.liftN 1 0))) (forallTel (indepTel 0 (MiT.map (·.liftN 1 decl.ntypes)))
        (.forallE (decl.typeApp d (decl.nminors + decl.ntypes + 1) [])
          (.app (.bvar (1 + decl.nminors + (decl.ntypes - 1 - d))) (.bvar 0)))) := by
    rw [liftN_forallTel, liftN_forallTel, hMo, hMi, Nat.zero_add]
    have l1 := liftTel_indepTel 1 0 0 MoT
    have l2 := liftTel_indepTel 1 decl.ntypes 0 MiT
    simp only [Nat.zero_add] at l1 l2
    rw [l1, l2]
    congr 2
    show VExpr.forallE ((decl.typeApp d (decl.nminors + decl.ntypes) []).liftN 1 (decl.ntypes + decl.nminors))
      (VExpr.app ((VExpr.bvar (1 + decl.nminors + (decl.ntypes - 1 - d))).liftN 1 (decl.ntypes + decl.nminors + 1))
        ((VExpr.bvar 0).liftN 1 (decl.ntypes + decl.nminors + 1))) = _
    rw [liftN_typeApp (by omega)]
    simp only [List.map_nil, VExpr.liftN, liftVar, show 1 + decl.nminors + (decl.ntypes - 1 - d) <
      decl.ntypes + decl.nminors + 1 by omega, ↓reduceIte, show 0 < decl.ntypes + decl.nminors + 1 by omega]
  rw [liftN_appN, map_liftN_bvarsFrom_le (Nat.le_refl 0), Nat.zero_add, eA] at h2
  simp only [VExpr.liftN] at h2
  -- the motives
  have hms' : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)) ms
      (MoT.map (·.liftN 1 0)) := by simpa [MoT, List.map_map, Function.comp_def] using hms
  have h3 := h2.appN_of_args (VEnv.ArgsWF.indep hms')
  rw [substArgs_forallTel, substTel_indepTel, length_indepTel, List.length_map] at h3
  -- the minor premises
  have hns' : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)) ns
      ((MiT.map (·.liftN 1 decl.ntypes)).map (substArgs · ms)) := by
    simpa [MiT, List.map_map, Function.comp_def] using hns
  have h4 := h3.appN_of_args (VEnv.ArgsWF.indep hns')
  have hMil : MiT.length = decl.nminors := by simp [MiT, nminors]
  rw [hMil, substArgsAt_forallE, substArgsAt_app,
    substArgsAt_bvar_lt (show 0 < decl.nminors + 1 by omega),
    show 1 + decl.nminors + (decl.ntypes - 1 - d) = decl.nminors + 1 + (decl.ntypes - 1 - d) by omega,
    substArgsAt_bvar_mid ms (decl.ntypes - 1 - d) (by omega)] at h4
  have emaj : decl.typeApp d (decl.nminors + decl.ntypes + 1) [] =
      (decl.typeApp d (decl.nminors + 1) []).liftN ms.length decl.nminors := by
    rw [liftN_typeApp (by omega), hmsl, List.map_nil]; congr 1; omega
  rw [emaj, substArgsAt_liftN_self] at h4
  rw [substArgs_forallE, substArgsAt_app, substArgsAt_bvar_lt (show 0 < 1 by omega),
    show decl.nminors + 1 = ns.length + 1 by omega, substArgs_typeApp_nil hc0] at h4
  have emd : (ms[ms.length - 1 - (decl.ntypes - 1 - d)]'(by omega)).liftN (ns.length + 1) =
      ((ms[d]).liftN 1).liftN ns.length 1 := by
    rw [liftN'_liftN' (Nat.zero_le _) (Nat.le_refl _)]
    have hix : ms.length - 1 - (decl.ntypes - 1 - d) = d := by omega
    simp only [hix, Nat.add_comm ns.length 1]
  rw [emd, substArgsAt_liftN_self] at h4
  -- the value
  have hS1 : (decl.typeApp d 0 []).liftN 1 = decl.typeApp d 1 [] := by
    rw [liftN_typeApp (Nat.le_refl 0)]; simp
  have hx : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) (.bvar 0)
      ((decl.typeApp d 0 []).liftN 1) := .bvar .zero
  rw [hS1] at hx
  have h5 := VEnv.HasType.app h4 hx
  rw [show (VExpr.app ((ms[d]).liftN 1) (.bvar 0)).inst (.bvar 0) = .app ms[d] (.bvar 0) by
    show VExpr.app (((ms[d]).liftN 1).inst (.bvar 0)) ((VExpr.bvar 0).inst (.bvar 0)) = _
    rw [inst_liftN]; rfl] at h5
  rw [List.append_assoc, List.append_assoc, appN_append, appN_append, appN_append]
  exact h5

/-- A motive type of the block at level `l`: over the type former's indices, from a value to
`Sort l`. -/
theorem motiveType_instL (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hdecl : decl.WF env) (hlarge : decl.largeElim = true) {j t}
    (hj : decl.types[j]? = some t) (l : VLevel) :
    (decl.motiveType j).instL (l :: VLevel.params decl.uvars) =
      forallTel t.indices (.forallE (decl.typeApp j t.indices.length (bvarsFrom 0 t.indices.length))
        (.sort l)) := by
  have ht : t ∈ decl.types := List.mem_of_getElem? hj
  have hle : env ≤ envT := VEnv.addConstList_le hT
  obtain ⟨_, _, hidx, _⟩ := hdecl.type ht
  have hI : decl.indicesOf j = t.indices := by simp [indicesOf, hj]
  have hPctx := VEnv.TelWF.onCtx_levelWF hdecl.params trivial
  have hIl := VEnv.TelWF.forall_levelWF (hidx.mono hle) (by simpa using hPctx)
  have hA := typeApp_hasType hT henvT hdecl hj
  have hAl := (hA.levelWF (VEnv.TelWF.onCtx_levelWF (hidx.mono hle) (by simpa using hPctx))).1
  unfold motiveType
  simp only [hI, List.length_map, instL_forallTel, List.map_map]
  rw [show (t.indices.map ((·.instL (l :: VLevel.params decl.uvars)) ∘ decl.toRec)) = t.indices by
    conv => rhs; rw [← List.map_id t.indices]
    exact List.map_congr_left fun a ha => toRec_instL hlarge l (hIl a ha)]
  simp only [VExpr.instL]
  rw [toRec_instL hlarge l hAl]
  simp [elimSort, hlarge, VExpr.instL, VLevel.inst]

/-- The motives of a projection onto a field of type `T`, typed against the motive types at the
field's level, over the parameters and the value. -/
theorem projMotives_hasType (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hdecl : decl.WF env) {d : Nat} {c : VConstructor}
    (hsl : decl.structLike d = some c) (hlarge : decl.largeElim = true) {envI : VEnv}
    (hle : envT ≤ envI) (henvI : envI.Ordered) {l : VLevel} (hl : l.WF decl.uvars) {T : VExpr}
    (hTt : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) T (.sort l)) :
    List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse))
      ((List.range decl.ntypes).map (decl.projMotive d T))
      ((List.range decl.ntypes).map fun j =>
        ((decl.motiveType j).instL (l :: VLevel.params decl.uvars)).liftN 1) := by
  obtain ⟨hdn, td, htd, htdi, -⟩ := structLike_spec hsl
  have hleE : env ≤ envT := VEnv.addConstList_le hT
  refine forall₂_map_of_forall _ fun j hj => ?_
  have hjt : j < decl.types.length := by simpa [ntypes] using List.mem_range.1 hj
  have htj : decl.types[j]? = some decl.types[j] := List.getElem?_eq_getElem hjt
  rw [motiveType_instL hT henvT hdecl hlarge htj l]
  obtain ⟨_, _, hidx, _⟩ := hdecl.type (List.getElem_mem hjt)
  have hidxI := hidx.mono (hleE.trans hle)
  have hA := (typeApp_hasType hT henvT hdecl htj).mono hle
  let is := decl.types[j].indices
  let ni := is.length
  -- the value's type former, over the indices, lifted past the value bound last
  have W := Ctx.LiftN.tel (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl) is
  rw [Nat.zero_add] at W
  have hA' := hA.weakN henvI W
  rw [liftN_typeApp (Nat.le_refl _), map_liftN_bvarsFrom_ge _ (by omega)] at hA'
  have hS : (decl.typeApp j ni (bvarsFrom 0 ni)).liftN 1 ni = decl.typeApp j (ni + 1) (bvarsFrom 0 ni) := by
    rw [liftN_typeApp (Nat.le_refl _), map_liftN_bvarsFrom_ge _ (by omega)]
  rw [liftN_forallTel, Nat.zero_add]
  show envI.HasType _ _ _ (forallTel (liftTel 1 0 is) ((VExpr.forallE (decl.typeApp j ni (bvarsFrom 0 ni)) (.sort l)).liftN 1 ni))
  rw [show (VExpr.forallE (decl.typeApp j ni (bvarsFrom 0 ni)) (.sort l)).liftN 1 ni =
    .forallE (decl.typeApp j (ni + 1) (bvarsFrom 0 ni)) (.sort l) by
    show VExpr.forallE ((decl.typeApp j ni (bvarsFrom 0 ni)).liftN 1 ni) (.sort l) = _
    rw [hS]]
  unfold projMotive
  by_cases hjd : j = d
  · subst hjd
    simp only [↓reduceIte]
    have hti : decl.types[j] = td := by simpa [htj] using htd
    simp only [is, hti, htdi, liftTel_nil, forallTel_nil, List.length_nil, ni] at hA' ⊢
    have W1 : Ctx.LiftN 1 1 (decl.typeApp j 0 [] :: decl.params.reverse)
        (decl.typeApp j 1 [] :: decl.typeApp j 0 [] :: decl.params.reverse) := by
      have := Ctx.LiftN.succ (A := decl.typeApp j 0 [])
        (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp j 0 []] rfl)
      rwa [liftN_typeApp (Nat.le_refl 0), List.map_nil, Nat.zero_add] at this
    exact VEnv.HasType.lam (by simpa [VExpr.liftN] using hA') (by simpa [VExpr.liftN] using hTt.weakN henvI W1)
  · simp only [hjd, ↓reduceIte]
    have hIj : decl.indicesOf j = decl.types[j].indices := by simp [indicesOf, htj]
    rw [hIj]
    refine VEnv.TelWF.hasType_lamTel (VEnv.TelWF.weakN henvI
      (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl) hidxI) ?_
    refine VEnv.HasType.lam (u := decl.types[j].level) hA' ?_
    -- `T → T` lands in `Sort (imax l l)`, which is `Sort l`
    have W2 := Ctx.LiftN.zero (n := ni + 1) (Γ := decl.typeApp d 0 [] :: decl.params.reverse)
      (decl.typeApp j (ni + 1) (bvarsFrom 0 ni) :: (liftTel 1 0 is).reverse) (by simp [ni])
    have hT1 := hTt.weakN henvI W2
    have W3 := Ctx.LiftN.zero (n := ni + 2) (Γ := decl.typeApp d 0 [] :: decl.params.reverse)
      (T.liftN (ni + 1) :: decl.typeApp j (ni + 1) (bvarsFrom 0 ni) :: (liftTel 1 0 is).reverse)
      (by simp [ni])
    have hT2 := hTt.weakN henvI W3
    simp only [VExpr.liftN, List.cons_append] at hT1 hT2
    have hF := VEnv.HasType.forallE hT1 hT2
    have hlw : (VLevel.imax l l).WF decl.uvars := by simpa [VLevel.WF] using hl
    exact (VEnv.IsDefEq.sortDF hlw hl VLevel.imax_self).defeq hF

/-- The binders and body of a projection's motive for another type former than the projected one:
over its indices and a value, `T → T`, in `Sort l`. -/
theorem projMotive_inner (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hdecl : decl.WF env) {d : Nat} {envI : VEnv}
    (hle : envT ≤ envI) (henvI : envI.Ordered) {l : VLevel} (hl : l.WF decl.uvars) {T : VExpr}
    (hTt : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) T (.sort l))
    {j t} (htj : decl.types[j]? = some t) :
    envI.TelWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (liftTel 1 0 t.indices ++ [decl.typeApp j (t.indices.length + 1) (bvarsFrom 0 t.indices.length)]) ∧
    envI.HasType decl.uvars
      ((liftTel 1 0 t.indices ++ [decl.typeApp j (t.indices.length + 1) (bvarsFrom 0 t.indices.length)]).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (.forallE (T.liftN (t.indices.length + 1)) (T.liftN (t.indices.length + 2))) (.sort l) := by
  have hleE : env ≤ envT := VEnv.addConstList_le hT
  obtain ⟨_, _, hidx, _⟩ := hdecl.type (List.mem_of_getElem? htj)
  have hidxI := hidx.mono (hleE.trans hle)
  have hA := (typeApp_hasType hT henvT hdecl htj).mono hle
  have W := Ctx.LiftN.tel (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl)
    t.indices
  rw [Nat.zero_add] at W
  have hA' := hA.weakN henvI W
  rw [liftN_typeApp (Nat.le_refl _), map_liftN_bvarsFrom_ge _ (by omega)] at hA'
  simp only [VExpr.liftN] at hA'
  refine ⟨VEnv.TelWF.append.2 ⟨VEnv.TelWF.weakN henvI
    (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl) hidxI,
    ⟨⟨_, by simpa using hA'⟩, trivial⟩⟩, ?_⟩
  have W2 := Ctx.LiftN.zero (n := t.indices.length + 1) (Γ := decl.typeApp d 0 [] :: decl.params.reverse)
    (decl.typeApp j (t.indices.length + 1) (bvarsFrom 0 t.indices.length) :: (liftTel 1 0 t.indices).reverse)
    (by simp)
  have hT1 := hTt.weakN henvI W2
  have W3 := Ctx.LiftN.zero (n := t.indices.length + 2) (Γ := decl.typeApp d 0 [] :: decl.params.reverse)
    (T.liftN (t.indices.length + 1) :: decl.typeApp j (t.indices.length + 1) (bvarsFrom 0 t.indices.length) ::
      (liftTel 1 0 t.indices).reverse) (by simp)
  have hT2 := hTt.weakN henvI W3
  simp only [VExpr.liftN, List.cons_append] at hT1 hT2
  have hF := VEnv.HasType.forallE hT1 hT2
  have hlw : (VLevel.imax l l).WF decl.uvars := by simpa [VLevel.WF] using hl
  simpa using (VEnv.IsDefEq.sortDF hlw hl VLevel.imax_self).defeq hF

theorem argsWF_levelWF {envI : VEnv} {U : Nat} : ∀ {Γ as Δ}, envI.ArgsWF U Γ as Δ →
    OnCtx Γ (fun _ A => A.LevelWF U) → ∀ a ∈ as, a.LevelWF U
  | _, [], [], _, _, _, h => nomatch h
  | _, a :: as, _ :: _, ⟨ha, has⟩, W, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (ha.levelWF W).1
    · exact argsWF_levelWF has W b hb
  | _, [], _ :: _, h, _, _, _ => h.elim
  | _, _ :: _, [], h, _, _, _ => h.elim

/-- A minor premise type is a `∀` over the minor premise's binders: the fields, then the
inductive hypotheses. -/
theorem minorType_eq_forallTel (d : Nat) (c : VConstructor) :
    decl.minorType d c = forallTel (decl.minorBinders c)
      (.app (appN (.bvar ((recFields c.fields).length + c.fields.length + (decl.ntypes - 1 - d)))
          ((c.ret.map decl.toRec).map fun e =>
            (e.liftN decl.ntypes c.fields.length).liftN (recFields c.fields).length))
        (decl.toRec (decl.ctorApp d c ((recFields c.fields).length + c.fields.length + decl.ntypes)
          (bvarsFrom (recFields c.fields).length c.fields.length)))) := by
  unfold minorType minorBinders
  rw [forallTel_append]

/-- The binders of a minor premise form a telescope over the motives and the parameters. -/
theorem minorBinders_telWF (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) {d : Nat} {c : VConstructor} (hdc : (d, c) ∈ decl.ctors) :
    envC.TelWF decl.recUvars (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      (decl.minorBinders c) := by
  have h := minorType_isType hT hC henvC hdecl hdc
  rw [minorType_eq_forallTel] at h
  exact (VEnv.IsType.forallTel_inv henvC h).1

/-- The minor premise type of a constructor, at level `l`, lifted past a value bound after the
parameters, at motives `ms`: over the minor premise's binders at these motives, the constructor's
motive at its result indices and the constructor, lifted past the inductive hypotheses. -/
theorem minorType_inst (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hdecl : decl.WF env) (hlarge : decl.largeElim = true)
    {j : Nat} {c' : VConstructor} (hdc : (j, c') ∈ decl.ctors)
    (l : VLevel) {ms : List VExpr} (hms : ms.length = decl.ntypes) (hj : j < ms.length) :
    substArgs (((decl.minorType j c').instL (l :: VLevel.params decl.uvars)).liftN 1 decl.ntypes) ms =
      forallTel (substTel (liftTel 1 decl.ntypes
          ((decl.minorBinders c').map (·.instL (l :: VLevel.params decl.uvars)))) ms)
        ((VExpr.app (appN ((ms[j]).liftN c'.fields.length) (c'.ret.map (·.liftN 1 c'.fields.length)))
          (decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length))).liftN
            (recFields c'.fields).length) := by
  have hleC : envT ≤ envC := VEnv.addConstList_le hC
  obtain ⟨hfs, hret, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs hret
  have hPctx := VEnv.TelWF.onCtx_levelWF hdecl.params trivial
  have hFctx := VEnv.TelWF.onCtx_levelWF (VEnv.TelWF.ofFields hfs) (by simpa using hPctx)
  have hRl := argsWF_levelWF hret hFctx
  have hCl := ((ctorApp_hasType hT hC henvC hdecl hdc).levelWF hFctx).1
  have hCl' : ∀ m r, (decl.ctorApp j c' (r + c'.fields.length + m) (bvarsFrom r c'.fields.length)).LevelWF
      decl.uvars := by
    intro m r
    have e2 := liftN_ctorApp (decl := decl) (n := r) (Nat.zero_le (c'.fields.length + m)) j c'
      (bvarsFrom 0 c'.fields.length)
    rw [map_liftN_bvarsFrom_le (Nat.le_refl 0)] at e2
    simp only [Nat.zero_add] at e2
    have := (hCl.liftN (n := m) (k := c'.fields.length)).liftN (n := r) (k := 0)
    have e1 := liftN_ctorApp (decl := decl) (n := m) (Nat.le_refl c'.fields.length) j c' (bvarsFrom 0 c'.fields.length)
    rw [map_liftN_bvarsFrom_ge _ (by omega)] at e1
    rw [e1, e2] at this
    rwa [show r + c'.fields.length + m = c'.fields.length + m + r by omega]
  -- the conclusion: the conclusion without inductive hypotheses, lifted past them
  have hconcl : (VExpr.app (appN (.bvar ((recFields c'.fields).length + c'.fields.length +
          (decl.ntypes - 1 - j)))
          ((c'.ret.map decl.toRec).map fun e =>
            (e.liftN decl.ntypes c'.fields.length).liftN (recFields c'.fields).length))
        (decl.toRec (decl.ctorApp j c' ((recFields c'.fields).length + c'.fields.length + decl.ntypes)
          (bvarsFrom (recFields c'.fields).length c'.fields.length)))).instL
        (l :: VLevel.params decl.uvars) =
      (VExpr.app (appN (.bvar (c'.fields.length + (decl.ntypes - 1 - j)))
          (c'.ret.map (·.liftN decl.ntypes c'.fields.length)))
        (decl.ctorApp j c' (c'.fields.length + decl.ntypes) (bvarsFrom 0 c'.fields.length))).liftN
          (recFields c'.fields).length := by
    simp only [VExpr.instL, instL_appN, List.map_map, VExpr.liftN, liftN_appN, liftVar,
      Nat.not_lt_zero, ↓reduceIte]
    rw [toRec_instL hlarge l (hCl' _ _), liftN_ctorApp (Nat.zero_le _),
      map_liftN_bvarsFrom_le (Nat.le_refl 0), Nat.zero_add,
      show (recFields c'.fields).length + c'.fields.length + decl.ntypes =
        c'.fields.length + decl.ntypes + (recFields c'.fields).length by omega,
      show (recFields c'.fields).length + c'.fields.length + (decl.ntypes - 1 - j) =
        c'.fields.length + (decl.ntypes - 1 - j) + (recFields c'.fields).length by omega]
    congr 2
    all_goals first
      | (congr 1; omega)
      | (refine List.map_congr_left fun e he => ?_
         simp only [Function.comp_def, instL_liftN, toRec_instL hlarge l (hRl e he)])
  have hMBl : ((decl.minorBinders c').map (·.instL (l :: VLevel.params decl.uvars))).length =
      c'.fields.length + (recFields c'.fields).length := by
    simp [minorBinders]
  rw [minorType_eq_forallTel, instL_forallTel, hconcl, liftN_forallTel, substArgs_forallTel]
  congr 1
  rw [length_liftTel, hMBl, show decl.ntypes + (c'.fields.length + (recFields c'.fields).length) =
      (recFields c'.fields).length + (decl.ntypes + c'.fields.length) by omega,
    ← liftN'_comm _ _ _ _ _ (Nat.zero_le _),
    show c'.fields.length + (recFields c'.fields).length = (recFields c'.fields).length + c'.fields.length by omega,
    substArgsAt_liftN_lo _ _ _ _ _ (Nat.zero_le _)]
  congr 1
  -- the conclusion without inductive hypotheses
  have hr : ∀ e : VExpr, substArgsAt c'.fields.length
      ((e.liftN decl.ntypes c'.fields.length).liftN 1 (decl.ntypes + c'.fields.length)) ms =
      e.liftN 1 c'.fields.length := by
    intro e
    rw [liftN'_liftN' (Nat.le_add_left _ _) (Nat.le_refl _),
      show decl.ntypes + 1 = 1 + ms.length by omega,
      ← liftN'_liftN' (Nat.le_refl c'.fields.length) (Nat.le_add_left _ _), substArgsAt_liftN_self]
  have hc : substArgsAt c'.fields.length
      ((decl.ctorApp j c' (c'.fields.length + decl.ntypes) (bvarsFrom 0 c'.fields.length)).liftN 1
        (decl.ntypes + c'.fields.length)) ms =
      decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length) := by
    rw [liftN_ctorApp (by omega), map_liftN_bvarsFrom_ge _ (by omega),
      show c'.fields.length + decl.ntypes + 1 = c'.fields.length + 1 + ms.length by omega]
    have e := liftN_ctorApp (decl := decl) (n := ms.length) (Nat.le_add_right c'.fields.length 1) j c'
      (bvarsFrom 0 c'.fields.length)
    rw [map_liftN_bvarsFrom_ge _ (by omega)] at e
    rw [← e, substArgsAt_liftN_self]
  simp only [VExpr.liftN, liftN_appN, substArgsAt_app, substArgsAt_appN, List.map_map,
    Function.comp_def]
  simp only [liftVar, show c'.fields.length + (decl.ntypes - 1 - j) < decl.ntypes + c'.fields.length by
    omega, ↓reduceIte, hr, hc]
  rw [substArgsAt_bvar_mid ms (decl.ntypes - 1 - j) (by omega)]
  have hix : ms.length - 1 - (decl.ntypes - 1 - j) = j := by omega
  simp only [hix]

/-- The binders of a minor premise at motives `ms`, past a value bound after the parameters: the
fields, then the inductive hypotheses at these motives. -/
theorem minorBinders_inst (hT : env.addConstList decl.typeConstants = some envT)
    (hdecl : decl.WF env) (hlarge : decl.largeElim = true) {j : Nat} {c' : VConstructor}
    (hdc : (j, c') ∈ decl.ctors) (l : VLevel) {ms : List VExpr} (hms : ms.length = decl.ntypes) :
    substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map (·.instL (l :: VLevel.params decl.uvars)))) ms =
      liftTel 1 0 (c'.fields.map (·.type)) ++
        substTelAt c'.fields.length (liftTel 1 (decl.ntypes + c'.fields.length)
          ((indepTel 0 ((recFields c'.fields).map (decl.ihType c'.fields.length))).map
            (·.instL (l :: VLevel.params decl.uvars)))) ms := by
  obtain ⟨hfs, -, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs
  have hPctx := VEnv.TelWF.onCtx_levelWF hdecl.params trivial
  have hFl := VEnv.TelWF.forall_levelWF (VEnv.TelWF.ofFields hfs) (by simpa using hPctx)
  unfold minorBinders
  rw [List.map_append, liftTel_append, substTel_append, instL_liftTel, List.map_map]
  rw [show (c'.fields.map ((·.instL (l :: VLevel.params decl.uvars)) ∘ fun f => decl.toRec f.type)) =
      c'.fields.map (·.type) from
    List.map_congr_left fun f hf => toRec_instL hlarge l (hFl _ (List.mem_map.2 ⟨f, hf, rfl⟩))]
  simp only [length_liftTel, List.length_map]
  congr 1
  rw [liftTel_liftTel _ (Nat.zero_le _) (by omega),
    show decl.ntypes + 1 = 1 + ms.length by omega, ← liftTel_liftTel _ (Nat.le_refl 0) (by omega),
    substTel_liftTel_self]

/-- The binders of a minor premise at level `l` form a telescope over the motive types and the
parameters. -/
theorem minorBinders_instL_telWF (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) (hlarge : decl.largeElim = true) {envI : VEnv} (hle : envC ≤ envI)
    {l : VLevel} (hl : l.WF decl.uvars) {j : Nat} {c' : VConstructor} (hdc : (j, c') ∈ decl.ctors) :
    envI.TelWF decl.uvars ((indepTel 0 ((List.range decl.ntypes).map fun j =>
        (decl.motiveType j).instL (l :: VLevel.params decl.uvars))).reverse ++ decl.params.reverse)
      ((decl.minorBinders c').map (·.instL (l :: VLevel.params decl.uvars))) := by
  have hls : ∀ l' ∈ l :: VLevel.params decl.uvars, l'.WF decl.uvars := by
    intro l' h; rcases List.mem_cons.1 h with rfl | h
    · exact hl
    · exact VLevel.params_wf h
  have hPl := VEnv.TelWF.forall_levelWF hdecl.params trivial
  have h1 := ((minorBinders_telWF hT hC henvC hdecl hdc).instL hls).mono hle
  have hctx : (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse).map
      (·.instL (l :: VLevel.params decl.uvars)) =
      (indepTel 0 ((List.range decl.ntypes).map fun j =>
        (decl.motiveType j).instL (l :: VLevel.params decl.uvars))).reverse ++ decl.params.reverse := by
    rw [List.map_append, List.map_reverse, List.map_reverse, motives, instL_indepTel, List.map_map,
      List.map_map]
    congr 2
    conv => rhs; rw [← List.map_id decl.params]
    exact List.map_congr_left fun a ha => toRec_instL hlarge l (hPl a ha)
  rwa [hctx] at h1

/-- The binders of a minor premise at the motives of a projection form a telescope over the
parameters and a value. -/
theorem projMinorBinders_telWF (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) (hlarge : decl.largeElim = true) {envI : VEnv} (hle : envC ≤ envI)
    (henvI : envI.Ordered) {d : Nat} {l : VLevel} (hl : l.WF decl.uvars) {ms : List VExpr}
    (hms : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)) ms
      ((List.range decl.ntypes).map fun j =>
        ((decl.motiveType j).instL (l :: VLevel.params decl.uvars)).liftN 1))
    {j : Nat} {c' : VConstructor} (hdc : (j, c') ∈ decl.ctors) :
    envI.TelWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (substTel (liftTel 1 decl.ntypes
        ((decl.minorBinders c').map (·.instL (l :: VLevel.params decl.uvars)))) ms) := by
  have hls : ∀ l' ∈ l :: VLevel.params decl.uvars, l'.WF decl.uvars := by
    intro l' h; rcases List.mem_cons.1 h with rfl | h
    · exact hl
    · exact VLevel.params_wf h
  have hPl := VEnv.TelWF.forall_levelWF hdecl.params trivial
  have h1 := ((minorBinders_telWF hT hC henvC hdecl hdc).instL hls).mono hle
  have hctx : (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse).map
      (·.instL (l :: VLevel.params decl.uvars)) =
      (indepTel 0 ((List.range decl.ntypes).map fun j =>
        (decl.motiveType j).instL (l :: VLevel.params decl.uvars))).reverse ++ decl.params.reverse := by
    rw [List.map_append, List.map_reverse, List.map_reverse, motives, instL_indepTel, List.map_map,
      List.map_map]
    congr 2
    conv => rhs; rw [← List.map_id decl.params]
    exact List.map_congr_left fun a ha => toRec_instL hlarge l (hPl a ha)
  rw [hctx] at h1
  have W := Ctx.LiftN.tel (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl)
    (indepTel 0 ((List.range decl.ntypes).map fun j =>
      (decl.motiveType j).instL (l :: VLevel.params decl.uvars)))
  simp only [length_indepTel, List.length_map, List.length_range, Nat.zero_add] at W
  have h2 := VEnv.TelWF.weakN henvI W h1
  have l1 := liftTel_indepTel 1 0 0 ((List.range decl.ntypes).map fun j =>
    (decl.motiveType j).instL (l :: VLevel.params decl.uvars))
  simp only [Nat.zero_add] at l1
  rw [l1] at h2
  have hargs : envI.ArgsWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) ms
      (indepTel 0 (((List.range decl.ntypes).map fun j =>
        (decl.motiveType j).instL (l :: VLevel.params decl.uvars)).map (·.liftN 1 0))) :=
    VEnv.ArgsWF.indep (by simpa only [List.map_map, Function.comp_def] using hms)
  exact VEnv.TelWF.substTel henvI (by simpa using h2) hargs

/-- The minor premise of a projection for a constructor of another type former than the projected
one: the identity on `T`, over the minor premise's binders (the fields, then the inductive
hypotheses at the projection's motives), typed against the minor premise type at those motives. -/
theorem dummyMinor_hasType (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hdecl : decl.WF env) {d : Nat} {envI : VEnv} (hle : envC ≤ envI)
    (henvI : envI.Ordered) {l : VLevel} (hl : l.WF decl.uvars) {T : VExpr}
    (hTt : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) T (.sort l))
    {j : Nat} {c' : VConstructor} (hdc : (j, c') ∈ decl.ctors) (hjd : j ≠ d) {IHB : List VExpr}
    (hbs : envI.TelWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (liftTel 1 0 (c'.fields.map (·.type)) ++ IHB)) :
    envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (lamTel (liftTel 1 0 (c'.fields.map (·.type)) ++ IHB)
        (.lam (T.liftN (c'.fields.length + IHB.length)) (.bvar 0)))
      (forallTel (liftTel 1 0 (c'.fields.map (·.type)) ++ IHB)
        ((VExpr.app (appN ((decl.projMotive d T j).liftN c'.fields.length) (c'.ret.map (·.liftN 1 c'.fields.length)))
          (decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length))).liftN IHB.length)) := by
  have hleT : envT ≤ envC := VEnv.addConstList_le hC
  have hleE : env ≤ envT := VEnv.addConstList_le hT
  obtain ⟨hfs, hret, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs hret
  obtain ⟨t, htj⟩ := ctor_type_mem hdc
  have hIj : decl.indicesOf j = t.indices := by simp [indicesOf, htj]
  rw [hIj] at hret
  have hctor := ctorApp_hasType hT hC henvC hdecl hdc
  have hrl : c'.ret.length = t.indices.length := by simpa using hret.length_eq
  -- the dummy motive's binders and body
  obtain ⟨hΔ, hB⟩ := projMotive_inner hT henvT hdecl (hleT.trans hle) henvI hl hTt htj
  let Δ := liftTel 1 0 t.indices ++ [decl.typeApp j (t.indices.length + 1) (bvarsFrom 0 t.indices.length)]
  have hpm : decl.projMotive d T j = lamTel Δ (.forallE (T.liftN (t.indices.length + 1)) (T.liftN (t.indices.length + 2))) := by
    unfold projMotive; rw [ite_eq_right hjd, hIj, lamTel_append]; rfl
  -- the context of the fields, past the value
  have hTs := (VEnv.TelWF.ofFields hfs).mono (hleT.trans hle)
  have W0 : Ctx.LiftN c'.fields.length 0 (decl.typeApp d 0 [] :: decl.params.reverse)
      ((liftTel 1 0 (c'.fields.map (·.type))).reverse ++ (decl.typeApp d 0 [] :: decl.params.reverse)) :=
    .zero _ (by simp)
  have W1 := Ctx.LiftN.tel (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl)
    (c'.fields.map (·.type))
  simp only [List.length_map, Nat.zero_add] at W1
  have hΔ' := VEnv.TelWF.weakN henvI W0 hΔ
  have WT := Ctx.LiftN.tel W0 Δ
  rw [Nat.zero_add] at WT
  have hB' := hB.weakN henvI WT
  -- the result indices and the constructor, typed against the dummy motive's binders
  have hargs0 := VEnv.ArgsWF.snoc ((hret.mono hleT).mono hle)
    (M := decl.typeApp j (t.indices.length + c'.fields.length) (bvarsFrom 0 t.indices.length))
    (by rw [← hrl, substArgs_typeApp]; exact hctor.mono hle)
  have hargs := hargs0.weakN henvI W1
  have eΔ : liftTel 1 c'.fields.length (liftTel c'.fields.length 0 t.indices ++
      [decl.typeApp j (t.indices.length + c'.fields.length) (bvarsFrom 0 t.indices.length)]) = liftTel c'.fields.length 0 Δ := by
    simp only [Δ, liftTel_append, length_liftTel, liftTel_cons, liftTel_nil, Nat.zero_add]
    rw [liftTel_liftTel _ (Nat.zero_le _) (by omega), liftTel_liftTel _ (Nat.le_refl 0) (by omega),
      liftN_typeApp (by omega), liftN_typeApp (by omega), map_liftN_bvarsFrom_ge _ (by omega),
      map_liftN_bvarsFrom_ge _ (by omega)]
    simp only [Nat.add_comm, Nat.add_left_comm]
    rw [Nat.add_assoc]
  have eargs : (c'.ret ++ [decl.ctorApp j c' c'.fields.length (bvarsFrom 0 c'.fields.length)]).map (·.liftN 1 c'.fields.length) =
      c'.ret.map (·.liftN 1 c'.fields.length) ++ [decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length)] := by
    rw [List.map_append, List.map_cons, List.map_nil, liftN_ctorApp (Nat.le_refl _),
      map_liftN_bvarsFrom_ge _ (by omega)]
  rw [eΔ, eargs] at hargs
  have hβ := VEnv.IsDefEq.appN_lamTel henvI hΔ' hB' hargs
  have hpm' : (decl.projMotive d T j).liftN c'.fields.length =
      lamTel (liftTel c'.fields.length 0 Δ)
        ((VExpr.forallE (T.liftN (t.indices.length + 1)) (T.liftN (t.indices.length + 2))).liftN
          c'.fields.length Δ.length) := by
    rw [hpm, liftN_lamTel, Nat.zero_add]
  rw [← hpm', appN_append] at hβ
  have hΔl : Δ.length = t.indices.length + 1 := by simp [Δ]
  have ered : substArgs ((VExpr.forallE (T.liftN (t.indices.length + 1)) (T.liftN (t.indices.length + 2))).liftN c'.fields.length Δ.length)
      (c'.ret.map (·.liftN 1 c'.fields.length) ++ [decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length)]) =
      .forallE (T.liftN c'.fields.length) (T.liftN (c'.fields.length + 1)) := by
    rw [hΔl]
    show substArgs (.forallE ((T.liftN (t.indices.length + 1)).liftN c'.fields.length (t.indices.length + 1)) ((T.liftN (t.indices.length + 2)).liftN c'.fields.length (t.indices.length + 1 + 1))) _ = _
    rw [liftN'_liftN' (Nat.zero_le _) (by omega), liftN'_liftN' (Nat.zero_le _) (by omega),
      substArgs_forallE]
    have hal : (c'.ret.map (·.liftN 1 c'.fields.length) ++ [decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length)]).length = t.indices.length + 1 := by
      simp [hrl]
    congr 1
    · rw [show t.indices.length + 1 + c'.fields.length = (c'.ret.map (·.liftN 1 c'.fields.length) ++ [decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length)]).length + c'.fields.length
        by omega, substArgs_liftN]
    · rw [show (T.liftN (t.indices.length + 2 + c'.fields.length)) = (T.liftN (c'.fields.length + 1)).liftN
          (c'.ret.map (·.liftN 1 c'.fields.length) ++ [decl.ctorApp j c' (c'.fields.length + 1) (bvarsFrom 0 c'.fields.length)]).length 1 by
        rw [liftN'_liftN' (Nat.zero_le _) (by omega)]; congr 1; omega,
        substArgsAt_liftN_self]
  rw [ered] at hβ
  simp only [VExpr.liftN, substArgs_sort] at hβ
  -- past the inductive hypotheses
  have WI : Ctx.LiftN IHB.length 0 ((liftTel 1 0 (c'.fields.map (·.type))).reverse ++
      (decl.typeApp d 0 [] :: decl.params.reverse))
      (IHB.reverse ++ ((liftTel 1 0 (c'.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))) := .zero _ (by simp)
  have hβI := hβ.weakN henvI WI
  -- the identity on `T`
  have WA : Ctx.LiftN (c'.fields.length + IHB.length) 0 (decl.typeApp d 0 [] :: decl.params.reverse)
      (IHB.reverse ++ ((liftTel 1 0 (c'.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))) := by
    have := Ctx.LiftN.zero (n := c'.fields.length + IHB.length) (Γ := decl.typeApp d 0 [] :: decl.params.reverse)
      (IHB.reverse ++ (liftTel 1 0 (c'.fields.map (·.type))).reverse) (by simp [Nat.add_comm])
    simpa [List.append_assoc] using this
  have hT0 := hTt.weakN henvI WA
  have hx : envI.HasType decl.uvars (T.liftN (c'.fields.length + IHB.length) :: (IHB.reverse ++
      ((liftTel 1 0 (c'.fields.map (·.type))).reverse ++ (decl.typeApp d 0 [] :: decl.params.reverse))))
      (.bvar 0) ((T.liftN (c'.fields.length + IHB.length)).liftN 1) := .bvar .zero
  rw [liftN_liftN] at hx
  have hid := VEnv.HasType.lam hT0 hx
  refine VEnv.TelWF.hasType_lamTel hbs ?_
  rw [List.reverse_append, List.append_assoc]
  refine hβI.symm.defeq ?_
  simp only [VExpr.liftN, Nat.zero_add]
  rw [liftN'_liftN' (n1 := c'.fields.length) (n2 := IHB.length) (k1 := 0) (k2 := 0) (by omega) (by omega),
    liftN'_liftN' (n1 := c'.fields.length + 1) (n2 := IHB.length) (k1 := 0) (k2 := 1) (by omega) (by omega)]
  rw [show c'.fields.length + 1 + IHB.length = c'.fields.length + IHB.length + 1 by omega]
  exact hid

/-- In the context of the fields past the value: the projection's motive at the constructed value
is the field's type at the earlier projections of that value; when those compute to the earlier
fields, the field's variable has this type, and the motive at the constructed value is the field's
type at the earlier fields. -/
theorem structLikeMinor_body {envI : VEnv} (henvI : envI.Ordered) {d : Nat} {c : VConstructor}
    (hm : envI.HasType decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))
      (decl.typeApp d (c.fields.length + 1) []))
    {i : Nat} (hi : i < c.fields.length)
    (hTi : envI.TelWF decl.uvars decl.params.reverse ((c.fields.take i).map (·.type)))
    (hfi : envI.HasType decl.uvars (((c.fields.take i).map (·.type)).reverse ++ decl.params.reverse)
      c.fields[i].type (.sort c.fields[i].level))
    {prev : List VExpr} (hpl : prev.length = i)
    (hbody : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (substArgs (c.fields[i].type.liftN 1 i) prev) (.sort c.fields[i].level))
    (hb : envI.ArgsDefEq decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (prev.map fun π => (π.liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
      (bvarsFrom (c.fields.length - i) i)
      (liftTel (c.fields.length + 1) 0 ((c.fields.take i).map (·.type))))
    (hc : envI.ArgsWF decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (bvarsFrom (c.fields.length - i) i)
      (liftTel (c.fields.length + 1) 0 ((c.fields.take i).map (·.type)))) :
    envI.IsDefEq decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (.app ((VExpr.lam (decl.typeApp d 1 []) ((substArgs (c.fields[i].type.liftN 1 i) prev).liftN 1 1)).liftN
          c.fields.length)
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
      (substArgs (c.fields[i].type.liftN (c.fields.length + 1) i)
        (prev.map fun π => (π.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))))
      (.sort c.fields[i].level) ∧
    envI.HasType decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (.bvar (c.fields.length - 1 - i))
      (.app ((VExpr.lam (decl.typeApp d 1 []) ((substArgs (c.fields[i].type.liftN 1 i) prev).liftN 1 1)).liftN
          c.fields.length)
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) ∧
    envI.HasType decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (.bvar (c.fields.length - 1 - i))
      (substArgs (c.fields[i].type.liftN (c.fields.length + 1) i)
        (bvarsFrom (c.fields.length - i) i)) ∧
    envI.IsDefEq decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (.app ((VExpr.lam (decl.typeApp d 1 []) ((substArgs (c.fields[i].type.liftN 1 i) prev).liftN 1 1)).liftN
          c.fields.length)
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
      (substArgs (c.fields[i].type.liftN (c.fields.length + 1) i)
        (bvarsFrom (c.fields.length - i) i))
      (.sort c.fields[i].level) := by
  -- the motive at the constructed value
  have hS1 : (decl.typeApp d 1 []).liftN c.fields.length = decl.typeApp d (c.fields.length + 1) [] := by
    rw [liftN_typeApp (Nat.zero_le _)]; simp [Nat.add_comm]
  have W : Ctx.LiftN c.fields.length 1
      (decl.typeApp d 1 [] :: decl.typeApp d 0 [] :: decl.params.reverse)
      ((decl.typeApp d 1 []).liftN c.fields.length ::
        ((liftTel 1 0 (c.fields.map (·.type))).reverse ++ (decl.typeApp d 0 [] :: decl.params.reverse))) :=
    .succ (.zero _ (by simp))
  have W1 : Ctx.LiftN 1 1 (decl.typeApp d 0 [] :: decl.params.reverse)
      (decl.typeApp d 1 [] :: decl.typeApp d 0 [] :: decl.params.reverse) := by
    have := Ctx.LiftN.succ (A := decl.typeApp d 0 [])
      (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl)
    rwa [liftN_typeApp (Nat.le_refl 0), List.map_nil, Nat.zero_add] at this
  have hb' := (hbody.weakN henvI W1).weakN henvI W
  rw [hS1] at hb'
  have hβ := VEnv.IsDefEq.beta hb' hm
  have e : (((substArgs (c.fields[i].type.liftN 1 i) prev).liftN 1 1).liftN c.fields.length 1).inst
      (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)) 0 =
      substArgs (c.fields[i].type.liftN (c.fields.length + 1) i)
        (prev.map fun π => (π.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) := by
    rw [liftN'_liftN' (Nat.le_refl 1) (by omega), liftN_substArgs, inst_substArgs]
    simp only [List.length_map, Nat.zero_add, hpl, List.map_map, Function.comp_def]
    rw [liftN'_liftN' (by omega) (by omega), show 1 + (1 + c.fields.length) = (c.fields.length + 1) + 1 by omega,
      inst_liftN']
    congr 1
    exact List.map_congr_left fun π _ => by rw [Nat.add_comm 1 c.fields.length]
  rw [e] at hβ
  have hβ' : envI.IsDefEq decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
      (.app ((VExpr.lam (decl.typeApp d 1 []) ((substArgs (c.fields[i].type.liftN 1 i) prev).liftN 1 1)).liftN
          c.fields.length)
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
      (substArgs (c.fields[i].type.liftN (c.fields.length + 1) i)
        (prev.map fun π => (π.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))))
      (.sort c.fields[i].level) := by
    simp only [VExpr.liftN, VExpr.inst] at hβ ⊢
    rw [hS1]
    exact hβ
  -- the field's variable
  have hLk := Lookup.tel (liftTel 1 0 (c.fields.map (·.type))) (Γ := decl.typeApp d 0 [] :: decl.params.reverse)
    i (by simpa using hi)
  simp only [length_liftTel, List.length_map, getElem_liftTel, List.getElem_map, Nat.zero_add] at hLk
  have hv := VEnv.HasType.bvar (env := envI) (U := decl.uvars) hLk
  have e_id : substArgs (c.fields[i].type.liftN (c.fields.length + 1) i) (bvarsFrom (c.fields.length - i) i) =
      (c.fields[i].type.liftN 1 i).liftN (c.fields.length - i) := by
    have := substArgs_liftN_bvarsFrom_add (c.fields[i].type.liftN 1 i) (c.fields.length - i) i
    rwa [liftN'_liftN' (Nat.le_refl i) (by omega), show 1 + (i + (c.fields.length - i)) =
      c.fields.length + 1 by omega] at this
  have hti : ((c.fields.take i).map (·.type)).length = i := by
    simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  have W0 : Ctx.LiftN (c.fields.length + 1) 0 decl.params.reverse
      ((liftTel 1 0 (c.fields.map (·.type))).reverse ++ (decl.typeApp d 0 [] :: decl.params.reverse)) := by
    have := Ctx.LiftN.zero (n := c.fields.length + 1) (Γ := decl.params.reverse)
      ((liftTel 1 0 (c.fields.map (·.type))).reverse ++ [decl.typeApp d 0 []]) (by simp)
    simpa using this
  have hΔ := VEnv.TelWF.weakN henvI W0 hTi
  have WT := Ctx.LiftN.tel W0 ((c.fields.take i).map (·.type))
  rw [hti, Nat.zero_add] at WT
  have hB := hfi.weakN henvI WT
  have hcong := VEnv.IsDefEq.substArgs_congr henvI hΔ hB hb hc
  rw [← e_id] at hv
  exact ⟨hβ', hβ'.symm.defeq (hcong.symm.defeq hv), hv, hβ'.trans hcong⟩

/-- The binders of the computation rule of a structure-like type former's constructor, at level
`l`: the parameters, the motive types, the minor premise types and the fields. -/
theorem ruleBinders_instL (hT : env.addConstList decl.typeConstants = some envT)
    (hdecl : decl.WF env) (hlarge : decl.largeElim = true) {d : Nat} {c : VConstructor}
    (hdc : (d, c) ∈ decl.ctors) (l : VLevel) :
    (decl.ruleBinders c).map (·.instL (l :: VLevel.params decl.uvars)) =
      decl.params ++ indepTel 0 ((List.range decl.ntypes).map fun j =>
          (decl.motiveType j).instL (l :: VLevel.params decl.uvars)) ++
        indepTel 0 (decl.ctors.map fun (j, c') => (decl.minorType j c').instL (l :: VLevel.params decl.uvars)) ++
        liftTel (decl.ntypes + decl.nminors) 0 (c.fields.map (·.type)) := by
  obtain ⟨hfs, -, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs
  have hPl := VEnv.TelWF.forall_levelWF hdecl.params trivial
  have hPctx := VEnv.TelWF.onCtx_levelWF hdecl.params trivial
  have hFl := VEnv.TelWF.forall_levelWF (VEnv.TelWF.ofFields hfs) (by simpa using hPctx)
  unfold ruleBinders motives minors
  rw [List.map_append, List.map_append, List.map_append, instL_indepTel, instL_indepTel,
    instL_liftTel, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 1
  · congr 1
    · congr 1
      conv => rhs; rw [← List.map_id decl.params]
      exact List.map_congr_left fun a ha => toRec_instL hlarge l (hPl a ha)
  · congr 1
    exact List.map_congr_left fun f hf => toRec_instL hlarge l (hFl _ (List.mem_map.2 ⟨f, hf, rfl⟩))

/-- A constructor listed for a type former is one of its constructors. -/
theorem mem_ctors_type {d : Nat} {c' : VConstructor} {t : VInductiveType}
    (hdc : (d, c') ∈ decl.ctors) (ht : decl.types[d]? = some t) : c' ∈ t.ctors := by
  simp only [ctors, List.mem_flatMap, List.mem_map] at hdc
  obtain ⟨⟨t', d'⟩, hm, c'', hc'', he⟩ := hdc
  cases he
  have := List.mk_mem_zipIdx_iff_getElem?.1 hm
  rw [ht] at this; cases this
  exact hc''

/-- The parameters of the context of the parameters and a value, motives and minor premises typed
against a structure-like type former's recursor binders at level `l`, as one argument list. -/
theorem structLike_recArgs_argsWF (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {d : Nat} {c : VConstructor}
    (hlarge : decl.largeElim = true) {envI : VEnv} (hle : envR ≤ envI) (henvI : envI.Ordered)
    {m : Nat} (hmdc : decl.ctors[m]? = some (d, c)) {l : VLevel} (hl : l.WF decl.uvars)
    {ms ns : List VExpr}
    (hms : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)) ms
      ((List.range decl.ntypes).map fun j =>
        ((decl.motiveType j).instL (l :: VLevel.params decl.uvars)).liftN 1))
    (hns : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)) ns
      (decl.ctors.map fun (j, c') =>
        substArgs (((decl.minorType j c').instL (l :: VLevel.params decl.uvars)).liftN 1 decl.ntypes) ms)) :
    envI.TelWF decl.uvars [] ((decl.ruleBinders c).map (·.instL (l :: VLevel.params decl.uvars))) ∧
    envI.ArgsWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (bvarsFrom 1 decl.nparams ++ ms ++ ns)
      (decl.params ++ indepTel 0 ((List.range decl.ntypes).map fun j =>
          (decl.motiveType j).instL (l :: VLevel.params decl.uvars)) ++
        indepTel 0 (decl.ctors.map fun (j, c') =>
          (decl.minorType j c').instL (l :: VLevel.params decl.uvars))) := by
  have hdc : (d, c) ∈ decl.ctors := List.mem_of_getElem? hmdc
  have hls : ∀ l' ∈ l :: VLevel.params decl.uvars, l'.WF decl.uvars := by
    intro l' h; rcases List.mem_cons.1 h with rfl | h
    · exact hl
    · exact VLevel.params_wf h
  have htel := ((iotaRule_parts hT henvT hC henvC hR henvR hdecl hmdc).1.instL hls).mono hle
  simp only [List.map_nil] at htel
  refine ⟨htel, ?_⟩
  rw [ruleBinders_instL hT hdecl hlarge hdc l] at htel
  have hMM := (VEnv.TelWF.append.1 htel).1
  rw [List.append_assoc] at hMM
  obtain ⟨hP, hX⟩ := VEnv.TelWF.append.1 hMM
  simp only [List.append_nil] at hX
  have ⟨hPc, hPf⟩ := VEnv.TelWF.closed henvI (Γ := []) trivial hP
  simp only [List.append_nil, List.length_nil] at hPc hPf
  have hXf := (VEnv.TelWF.fixed henvI hPc hX).1
  -- the parameters
  have hPar : envI.ArgsWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
      (bvarsFrom 1 decl.nparams) decl.params := by
    have h1 := hP.argsWF_bvars
    rw [hPf] at h1
    have h2 := h1.weakN henvI (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse ++ []) [decl.typeApp d 0 []] rfl)
    rw [map_liftN_bvarsFrom_le (Nat.le_refl 0), (VEnv.TelWF.fixed henvI (Γ := []) trivial hP).1 1 0 (Nat.le_refl _)] at h2
    simpa [nparams] using h2
  rw [List.append_assoc, List.append_assoc]
  refine VEnv.ArgsWF.append hPar ?_
  have hren := substTel_liftTel_bvarsFrom_add 1 decl.nparams
    (indepTel 0 ((List.range decl.ntypes).map fun j => (decl.motiveType j).instL (l :: VLevel.params decl.uvars)) ++
      indepTel 0 (decl.ctors.map fun (j, c') => (decl.minorType j c').instL (l :: VLevel.params decl.uvars)))
  rw [hXf _ _ (by simp [nparams])] at hren
  rw [hren, liftTel_append, length_indepTel, List.length_map, List.length_range]
  refine VEnv.ArgsWF.append ?_ ?_
  · have l1 := liftTel_indepTel 1 0 0 ((List.range decl.ntypes).map fun j =>
      (decl.motiveType j).instL (l :: VLevel.params decl.uvars))
    simp only [Nat.zero_add] at l1
    rw [l1]
    exact VEnv.ArgsWF.indep (by simpa [List.map_map, Function.comp_def] using hms)
  · have l2 := liftTel_indepTel 1 decl.ntypes 0 (decl.ctors.map fun (j, c') =>
      (decl.minorType j c').instL (l :: VLevel.params decl.uvars))
    simp only [Nat.zero_add] at l2
    rw [Nat.zero_add, l2, substTel_indepTel]
    exact VEnv.ArgsWF.indep (by simpa [List.map_map, Function.comp_def] using hns)

/-- The sides and type of the computation rule of a structure-like type former's constructor at
level `l`, with arguments substituted: parameters `P`, motives `M`, minor premises `N` and the
fields' variables. -/
theorem structLike_iotaSides (hlarge : decl.largeElim = true) {d : Nat} {c : VConstructor}
    (hdn : d < decl.norig) (hcr : c.ret = []) {m : Nat}
    (l : VLevel) {P M N : List VExpr} (hP : P.length = decl.nparams) (hM : M.length = decl.ntypes)
    (hN : N.length = decl.nminors) (hd : d < decl.ntypes) (hm : m < decl.nminors) :
    substArgs ((VExpr.app (appN (decl.recHead c.fields.length 0 d) (decl.ruleRet c))
      (decl.ruleCtorApp d c)).instL (l :: VLevel.params decl.uvars)) (P ++ M ++ N ++ bvarsFrom 0 c.fields.length) =
      .app (appN (.const (recName (decl.typeName d)) (l :: VLevel.params decl.uvars)) (P ++ M ++ N))
        (appN (.const c.name (VLevel.params decl.uvars)) (P ++ bvarsFrom 0 c.fields.length)) ∧
    substArgs ((appN (.bvar (c.fields.length + (decl.nminors - 1 - m)))
      (bvarsFrom 0 c.fields.length ++ (recFields c.fields).map (decl.ihValue c.fields.length))).instL
        (l :: VLevel.params decl.uvars)) (P ++ M ++ N ++ bvarsFrom 0 c.fields.length) =
      appN (N[m]'(by omega)) (bvarsFrom 0 c.fields.length ++
        (((recFields c.fields).map (decl.ihValue c.fields.length)).map
          (·.instL (l :: VLevel.params decl.uvars))).map
          (substArgs · (P ++ M ++ N ++ bvarsFrom 0 c.fields.length))) ∧
    substArgs ((VExpr.app (appN (.bvar (c.fields.length + decl.nminors + (decl.ntypes - 1 - d)))
      (decl.ruleRet c)) (decl.ruleCtorApp d c)).instL (l :: VLevel.params decl.uvars))
        (P ++ M ++ N ++ bvarsFrom 0 c.fields.length) =
      .app (M[d]'(by omega)) (appN (.const c.name (VLevel.params decl.uvars)) (P ++ bvarsFrom 0 c.fields.length)) := by
  have hc0 := containerOf_of_lt_norig hdn
  have hrr : decl.ruleRet c = [] := by simp [ruleRet, hcr]
  have hR1 : decl.recUvars = decl.uvars + 1 := by simp [recUvars, hlarge]
  have hname : decl.recNameOf d = recName (decl.typeName d) := by simp [recNameOf, hdn]
  have hrc : (decl.recConst d).instL (l :: VLevel.params decl.uvars) =
      .const (recName (decl.typeName d)) (l :: VLevel.params decl.uvars) := by
    simp only [recConst, VExpr.instL, hname]
    rw [VLevel.inst_map_id (by simp [hR1])]
  have hca : (decl.ruleCtorApp d c).instL (l :: VLevel.params decl.uvars) =
      appN (.const c.name (VLevel.params decl.uvars))
        (bvarsFrom (c.fields.length + decl.nminors + decl.ntypes) decl.nparams ++ bvarsFrom 0 c.fields.length) := by
    unfold ruleCtorApp
    dsimp only
    rw [toRec_instL hlarge l (ctorApp_levelWF hc0 (levelWF_bvarsFrom _))]
    unfold ctorApp; rw [hc0]
  -- substituting the variables, segment by segment
  have sP : (bvarsFrom (c.fields.length + decl.nminors + decl.ntypes) decl.nparams).map
      (substArgs · (P ++ M ++ N ++ bvarsFrom 0 c.fields.length)) = P := by
    have := map_substArgs_bvarsFrom_prefix P (M ++ N ++ bvarsFrom 0 c.fields.length)
    simp only [List.length_append, length_bvarsFrom, hP, hM, hN, ← List.append_assoc] at this
    rw [show c.fields.length + decl.nminors + decl.ntypes = decl.ntypes + decl.nminors + c.fields.length by
      omega]
    exact this
  have sM : (bvarsFrom (c.fields.length + decl.nminors) decl.ntypes).map
      (substArgs · (P ++ M ++ N ++ bvarsFrom 0 c.fields.length)) = M := by
    rw [List.append_assoc, List.append_assoc, map_substArgs_bvarsFrom_append _ _ _ (by simp [hM, hN]; omega)]
    have := map_substArgs_bvarsFrom_prefix M (N ++ bvarsFrom 0 c.fields.length)
    simp only [List.length_append, length_bvarsFrom, hM, hN] at this
    rw [show c.fields.length + decl.nminors = decl.nminors + c.fields.length by omega, ← List.append_assoc]
    rw [List.append_assoc]; exact this
  have sN : (bvarsFrom c.fields.length decl.nminors).map
      (substArgs · (P ++ M ++ N ++ bvarsFrom 0 c.fields.length)) = N := by
    rw [List.append_assoc, List.append_assoc, map_substArgs_bvarsFrom_append _ _ _ (by simp [hM, hN]; omega),
      map_substArgs_bvarsFrom_append _ _ _ (by simp [hN]; omega)]
    have := map_substArgs_bvarsFrom_prefix N (bvarsFrom 0 c.fields.length)
    simp only [length_bvarsFrom, hN] at this
    exact this
  have sF : (bvarsFrom 0 c.fields.length).map
      (substArgs · (P ++ M ++ N ++ bvarsFrom 0 c.fields.length)) = bvarsFrom 0 c.fields.length := by
    rw [map_substArgs_bvarsFrom_append _ _ _ (by simp)]
    simpa using map_substArgs_bvarsFrom_self (bvarsFrom 0 c.fields.length)
  have hsel : ∀ (i : Nat) (h : i < (P ++ M ++ N ++ bvarsFrom 0 c.fields.length).length),
      substArgs (.bvar ((P ++ M ++ N ++ bvarsFrom 0 c.fields.length).length - 1 - i))
        (P ++ M ++ N ++ bvarsFrom 0 c.fields.length) = (P ++ M ++ N ++ bvarsFrom 0 c.fields.length)[i] := by
    intro i h
    rw [substArgs_bvar_lt _ (by omega)]
    congr 1; omega
  have hlen : (P ++ M ++ N ++ bvarsFrom 0 c.fields.length).length =
      decl.nparams + decl.ntypes + decl.nminors + c.fields.length := by simp [hP, hM, hN]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hrr, appN_nil]
    simp only [VExpr.instL]
    rw [hca, recHead_eq, instL_appN, hrc, map_instL_bvarsFrom]
    simp only [substArgs_app, substArgs_appN, substArgs_const, List.map_append, sP, sF]
    have sPMN := map_substArgs_bvarsFrom_prefix (P ++ M ++ N) (bvarsFrom 0 c.fields.length)
    simp only [List.length_append, length_bvarsFrom, hP, hM, hN] at sPMN
    rw [Nat.zero_add, sPMN]
  · simp only [instL_appN, VExpr.instL, List.map_append, map_instL_bvarsFrom]
    rw [substArgs_appN, List.map_append, sF]
    have e := hsel (decl.nparams + decl.ntypes + m) (by rw [hlen]; omega)
    rw [show (P ++ M ++ N ++ bvarsFrom 0 c.fields.length).length - 1 - (decl.nparams + decl.ntypes + m) =
      c.fields.length + (decl.nminors - 1 - m) by rw [hlen]; omega] at e
    rw [e]
    congr 1
    rw [List.getElem_append_left (by simp [hP, hM, hN]; omega), List.getElem_append_right (by simp [hP, hM])]
    simp only [List.length_append, hP, hM, Nat.add_sub_cancel_left]
  · rw [hrr, appN_nil]
    simp only [VExpr.instL]
    rw [hca]
    simp only [substArgs_app, substArgs_appN, substArgs_const, List.map_append, sP, sF]
    have e := hsel (decl.nparams + d) (by rw [hlen]; omega)
    rw [show (P ++ M ++ N ++ bvarsFrom 0 c.fields.length).length - 1 - (decl.nparams + d) =
      c.fields.length + decl.nminors + (decl.ntypes - 1 - d) by rw [hlen]; omega] at e
    rw [e]
    congr 1
    rw [List.getElem_append_left (by simp [hP, hM, hN]; omega), List.getElem_append_left (by simp [hP, hM]; omega),
      List.getElem_append_right (by simp [hP])]
    simp only [hP, Nat.add_sub_cancel_left]
/-- The projections of a value of a structure-like type former of any block, field by field:
typed against the fields' types, and at the constructed value equal to the fields. -/
theorem structLikeProjections (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {d : Nat} {c : VConstructor}
    (hsl : decl.structLike d = some c) (hlarge : decl.largeElim = true)
    {envI : VEnv} (hle : envR ≤ envI) (henvI : envI.Ordered) {m : Nat}
    (hmdc : decl.ctors[m]? = some (d, c)) (hI : envI.defeqs (decl.iotaRule m d c)) :
    ∀ n, n ≤ c.fields.length →
      envI.ArgsWF decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
        (decl.projectionsUpTo d c n) (liftTel 1 0 ((c.fields.take n).map (·.type))) ∧
      envI.ArgsDefEq decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
          (decl.typeApp d 0 [] :: decl.params.reverse))
        ((decl.projectionsUpTo d c n).map fun π => (π.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
        (bvarsFrom (c.fields.length - n) n)
        (liftTel (c.fields.length + 1) 0 ((c.fields.take n).map (·.type))) ∧
      envI.ArgsWF decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
          (decl.typeApp d 0 [] :: decl.params.reverse))
        (bvarsFrom (c.fields.length - n) n)
        (liftTel (c.fields.length + 1) 0 ((c.fields.take n).map (·.type))) := by
  obtain ⟨hdn, t, ht, hti, htc⟩ := structLike_spec hsl
  have hdc : (d, c) ∈ decl.ctors := List.mem_of_getElem? hmdc
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hleC : envT ≤ envC := VEnv.addConstList_le hC
  have hleR : envC ≤ envR := VEnv.addConstList_le hR
  have hleCI : envC ≤ envI := hleR.trans hle
  have hleI : envT ≤ envI := hleC.trans hleCI
  obtain ⟨hfs, hret, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs hret
  have hI0 : decl.indicesOf d = [] := by simp [indicesOf, ht, hti]
  rw [hI0] at hret
  have hcr : c.ret = [] := by simpa using hret.length_eq
  have hfsI := hfs.mono hleI
  have hTs : envI.TelWF decl.uvars decl.params.reverse (c.fields.map (·.type)) := VEnv.TelWF.ofFields hfsI
  -- the constructed value, in the context of the fields past the value
  have W1 := Ctx.LiftN.tel (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl)
    (c.fields.map (·.type))
  simp only [List.length_map, Nat.zero_add] at W1
  have hm : envI.HasType decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
      (decl.typeApp d 0 [] :: decl.params.reverse))
      (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))
      (decl.typeApp d (c.fields.length + 1) []) := by
    have h := ((ctorApp_hasType hT hC henvC hdecl hdc).mono hleCI).weakN henvI W1
    rw [hcr, liftN_ctorApp (Nat.le_refl _), liftN_typeApp (Nat.le_refl _),
      map_liftN_bvarsFrom_ge _ (by omega)] at h
    simpa using h
  intro n
  induction n with
  | zero => intro _; simp [projectionsUpTo, VEnv.ArgsWF, VEnv.ArgsDefEq]
  | succ n ih =>
    intro hn
    obtain ⟨ha, hb, hc⟩ := ih (by omega)
    have hn' : n < c.fields.length := by omega
    have hfW := VEnv.FieldsWF.get hfsI n hn'
    have hlvl : c.fields[n].level.WF decl.uvars := hfW.1
    have hfi := hfW.2.1.hasType.1
    have hTi : envI.TelWF decl.uvars decl.params.reverse ((c.fields.take n).map (·.type)) := by
      have h := hTs
      rw [← List.take_append_drop n c.fields, List.map_append] at h
      exact (VEnv.TelWF.append.1 h).1
    have hpl := projectionsUpTo_length (decl := decl) d c n
    -- the field's type at the earlier projections, the motives and the minor premises
    have hTt := structMotive_hasType henvI hn' hfi ha
    have hms := projMotives_hasType hT henvT hdecl hsl hlarge hleI henvI hlvl hTt
    have hmsl : ((List.range decl.ntypes).map
        (decl.projMotive d (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n)))).length =
        decl.ntypes := by simp
    obtain ⟨hβm, hvb, hvv, hconv⟩ := structLikeMinor_body henvI hm hn' hTi hfi hpl hTt hb hc
    have hf : c.fields.getD n default = c.fields[n] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn']; rfl
    have hls : decl.projLevels c.fields[n].level = c.fields[n].level :: VLevel.params decl.uvars := by
      simp [projLevels, hlarge]
    have hdt : d < decl.ntypes := by
      have := (List.getElem?_eq_some_iff.1 ht).1; simpa [ntypes] using this
    -- the minor premises at these motives
    have hns : List.Forall₂ (envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse))
        (decl.ctors.map fun (j, c') =>
          lamTel (substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map
              (·.instL (c.fields[n].level :: VLevel.params decl.uvars))))
              ((List.range decl.ntypes).map (decl.projMotive d
                (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n)))))
            (if j = d then .bvar ((substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map
                (·.instL (c.fields[n].level :: VLevel.params decl.uvars))))
                ((List.range decl.ntypes).map (decl.projMotive d
                  (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n))))).length - 1 - n)
              else .lam ((substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n)).liftN
                (substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map
                  (·.instL (c.fields[n].level :: VLevel.params decl.uvars))))
                  ((List.range decl.ntypes).map (decl.projMotive d
                    (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n))))).length) (.bvar 0)))
        (decl.ctors.map fun (j, c') =>
          substArgs (((decl.minorType j c').instL (c.fields[n].level :: VLevel.params decl.uvars)).liftN 1
            decl.ntypes) ((List.range decl.ntypes).map (decl.projMotive d
              (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n))))) := by
      refine forall₂_map_of_forall _ fun p hp => ?_
      obtain ⟨j, c'⟩ := p
      dsimp only
      have hbsWF := projMinorBinders_telWF hT hC henvC hdecl hlarge hleCI henvI hlvl hms hp
      rw [minorType_inst hT hC henvC hdecl hlarge hp _ hmsl
          (by obtain ⟨t', ht'⟩ := ctor_type_mem hp
              have := (List.getElem?_eq_some_iff.1 ht').1; simpa [ntypes] using this)]
      rw [minorBinders_inst hT hdecl hlarge hp _ hmsl] at hbsWF ⊢
      generalize hIHB : substTelAt c'.fields.length (liftTel 1 (decl.ntypes + c'.fields.length)
        ((indepTel 0 ((recFields c'.fields).map (decl.ihType c'.fields.length))).map
          (·.instL (c.fields[n].level :: VLevel.params decl.uvars))))
        ((List.range decl.ntypes).map (decl.projMotive d
          (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n)))) = IHB at hbsWF ⊢
      have hIHl : IHB.length = (recFields c'.fields).length := by rw [← hIHB]; simp
      simp only [List.length_append, length_liftTel, List.length_map, hIHl, List.getElem_map,
        List.getElem_range]
      by_cases hjd : j = d
      · subst hjd
        have hcc : c' = c := by
          have := mem_ctors_type hp ht; rw [htc] at this; simpa using this
        subst hcc
        simp only [↓reduceIte, hcr, List.map_nil, appN_nil, projMotive]
        refine VEnv.TelWF.hasType_lamTel hbsWF ?_
        rw [List.reverse_append, List.append_assoc]
        have h := hvb.weakN henvI (Ctx.LiftN.zero (n := IHB.length) IHB.reverse (by simp))
        simp only [VExpr.liftN, liftVar, Nat.not_lt_zero, ↓reduceIte, hIHl] at h
        rw [show c'.fields.length + (recFields c'.fields).length - 1 - n =
          (recFields c'.fields).length + (c'.fields.length - 1 - n) by omega]
        exact h
      · simp only [hjd, ↓reduceIte]
        have h := dummyMinor_hasType hT henvT hC henvC hdecl hleCI henvI hlvl hTt hp hjd hbsWF
        rw [hIHl] at h
        exact h
    -- the projection's type
    have hπ : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse)
        (decl.projection d c (decl.projectionsUpTo d c n) n)
        (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n)) := by
      unfold projection
      dsimp only
      rw [hf, hls]
      -- the motive at the value
      have hmd : ((List.range decl.ntypes).map (decl.projMotive d
          (substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n))))[d]'(by simpa using hdt) =
          .lam (decl.typeApp d 1 []) ((substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n)).liftN 1 1) := by
        simp [projMotive]
      have W1' : Ctx.LiftN 1 1 (decl.typeApp d 0 [] :: decl.params.reverse)
          (decl.typeApp d 1 [] :: decl.typeApp d 0 [] :: decl.params.reverse) := by
        have := Ctx.LiftN.succ (A := decl.typeApp d 0 [])
          (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl)
        rwa [liftN_typeApp (Nat.le_refl 0), List.map_nil, Nat.zero_add] at this
      have hx : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) (.bvar 0)
          ((decl.typeApp d 0 []).liftN 1) := .bvar .zero
      rw [liftN_typeApp (Nat.le_refl 0), List.map_nil, Nat.zero_add] at hx
      have hβ := VEnv.IsDefEq.beta (hTt.weakN henvI W1') hx
      rw [show ((substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n)).liftN 1 1).inst
          (.bvar 0) 0 = substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n) by
        simpa using inst_liftN_succ_bvar _ 0 0, ← hmd] at hβ
      exact hβ.defeq (structLike_recApp_hasType hT hC hR hdecl hsl hlarge hle henvI hlvl hms hns
        (by simpa using hdt))
    -- abbreviations
    obtain ⟨Tn, hTn⟩ : ∃ Tn, Tn = substArgs (c.fields[n].type.liftN 1 n) (decl.projectionsUpTo d c n) :=
      ⟨_, rfl⟩
    obtain ⟨MS, hMS⟩ : ∃ MS, MS = (List.range decl.ntypes).map (decl.projMotive d Tn) := ⟨_, rfl⟩
    rw [← hTn] at hms hns hmsl hTt hvb hβm hπ hconv
    rw [← hMS] at hms hns hmsl
    obtain ⟨hTelI, hAΞ⟩ :=
      structLike_recArgs_argsWF hT henvT hC henvC hR henvR hdecl hlarge hle henvI hmdc hlvl hms hns
    have hls' : ∀ l' ∈ c.fields[n].level :: VLevel.params decl.uvars, l'.WF decl.uvars := by
      intro l' h; rcases List.mem_cons.1 h with rfl | h
      · exact hlvl
      · exact VLevel.params_wf h
    -- the closed telescopes
    rw [ruleBinders_instL hT hdecl hlarge hdc] at hTelI
    have hMM := (VEnv.TelWF.append.1 hTelI).1
    have hMMf := (VEnv.TelWF.fixed henvI (Γ := []) trivial hMM)
    obtain ⟨hP, -⟩ := VEnv.TelWF.append.1 (by rw [List.append_assoc] at hMM; exact hMM)
    obtain ⟨hPc, -⟩ := VEnv.TelWF.closed henvI (Γ := []) trivial hP
    simp only [List.append_nil] at hPc
    have hTsf := (VEnv.TelWF.fixed henvI hPc hTs).1
    -- the arguments with the value replaced by the constructed value
    have WΦ : Ctx.LiftN (c.fields.length + 1) 1 (decl.typeApp d 0 [] :: decl.params.reverse)
        ((decl.typeApp d 0 []).liftN (c.fields.length + 1) 0 ::
          ((liftTel 1 0 (c.fields.map (·.type))).reverse ++ (decl.typeApp d 0 [] :: decl.params.reverse))) := by
      refine .succ ?_
      have := Ctx.LiftN.zero (n := c.fields.length + 1) (Γ := decl.params.reverse)
        ((liftTel 1 0 (c.fields.map (·.type))).reverse ++ [decl.typeApp d 0 []]) (by simp)
      simpa using this
    have hmm0 : envI.HasType decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse))
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))
        ((decl.typeApp d 0 []).liftN (c.fields.length + 1) 0) := by
      rw [liftN_typeApp (Nat.le_refl 0), List.map_nil, Nat.zero_add]; exact hm
    have hAΦ := VEnv.ArgsWF.instN henvI hmm0 .zero (hAΞ.weakN henvI WΦ)
    rw [hMMf.1 (c.fields.length + 1) 1 (Nat.zero_le _), hMMf.2 _ 0 (Nat.zero_le _), List.map_map] at hAΦ
    -- `σ`: the value replaced by the constructed value
    have hσP : (bvarsFrom 1 decl.nparams).map (fun x => (x.liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) =
        bvarsFrom (c.fields.length + 1) decl.nparams := by
      have h1 := map_liftN_bvarsFrom_le (n := c.fields.length + 1) (Nat.le_refl 1) decl.nparams
      have h2 := map_inst_bvarsFrom_gt (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))
        (j := 0) (k := 1 + (c.fields.length + 1)) (by omega) decl.nparams
      rw [show (fun x : VExpr => (x.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) =
          (fun x => x.inst (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)) 0) ∘
            (fun x => x.liftN (c.fields.length + 1) 1) from rfl, ← List.map_map, h1, h2]
      congr 1; omega
    simp only [Function.comp_def] at hAΦ
    rw [List.map_append, List.map_append, hσP] at hAΦ
    -- the fields
    have hF : ∀ xs : List VExpr, xs.length = decl.ntypes + decl.nminors →
        envI.ArgsWF decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
          (decl.typeApp d 0 [] :: decl.params.reverse)) (bvarsFrom 0 c.fields.length)
          (substTel (liftTel (decl.ntypes + decl.nminors) 0 (c.fields.map (·.type)))
            (bvarsFrom (c.fields.length + 1) decl.nparams ++ xs)) := by
      intro xs hxs
      rw [← hxs, substTel_liftTel_append]
      have hren := substTel_liftTel_bvarsFrom_add (c.fields.length + 1) decl.nparams (c.fields.map (·.type))
      rw [hTsf _ _ (by simp [nparams])] at hren
      rw [hren]
      have hTs1 := VEnv.TelWF.weakN henvI
        (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse) [decl.typeApp d 0 []] rfl) hTs
      have h1 := hTs1.argsWF_bvars
      simp only [length_liftTel, List.length_map] at h1
      rw [liftTel_liftTel _ (Nat.le_refl 0) (by omega), Nat.add_comm 1] at h1
      exact h1
    -- the minor premises, named
    obtain ⟨NS, hNS⟩ : ∃ NS : List VExpr, NS = decl.ctors.map fun ((j, c') : Nat × VConstructor) =>
        lamTel (substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map
            (fun x : VExpr => x.instL (c.fields[n].level :: VLevel.params decl.uvars)))) MS)
          (if j = d then .bvar ((substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map
              (fun x : VExpr => x.instL (c.fields[n].level :: VLevel.params decl.uvars)))) MS).length - 1 - n)
            else .lam (Tn.liftN (substTel (liftTel 1 decl.ntypes ((decl.minorBinders c').map
              (fun x : VExpr => x.instL (c.fields[n].level :: VLevel.params decl.uvars)))) MS).length) (.bvar 0)) :=
      ⟨_, rfl⟩
    rw [← hNS] at hAΦ
    have hNSl : NS.length = decl.nminors := by simp [hNS, nminors]
    have hmlt : m < decl.nminors := by
      have := (List.getElem?_eq_some_iff.1 hmdc).1; simpa [nminors] using this
    have hdt' : d < decl.ntypes := hdt
    -- the computation rule at these arguments
    have hAΦ0 := hAΦ
    rw [List.append_assoc] at hAΦ
    have hargs := VEnv.ArgsWF.append hAΦ (hF _ (by simp [hmsl, hNSl]))
    rw [← ruleBinders_instL hT hdecl hlarge hdc] at hargs
    have hι := iotaRule_inst hT henvT hC henvC hR henvR hdecl hmdc hle henvI hI hls'
      (by simp [recUvars, hlarge, VLevel.params]) hargs
    obtain ⟨eL, eR, eT⟩ := structLike_iotaSides (decl := decl) hlarge hdn hcr (m := m) c.fields[n].level
      (P := bvarsFrom (c.fields.length + 1) decl.nparams)
      (M := MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
      (N := NS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
      (by simp) (by simp [hmsl]) (by simp [hNSl]) hdt' hmlt
    rw [show ∀ (A B C D : List VExpr), (A ++ (B ++ C)) ++ D = A ++ B ++ C ++ D from by intros; simp] at hι
    rw [eL, eR, eT] at hι
    have hctorEq : appN (.const c.name (VLevel.params decl.uvars))
        (bvarsFrom (c.fields.length + 1) decl.nparams ++ bvarsFrom 0 c.fields.length) =
        decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length) := by
      unfold ctorApp; rw [containerOf_of_lt_norig hdn]
    rw [hctorEq] at hι
    -- the motive and the minor premise of the constructor, with the value replaced
    have hMSd : (MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))[d]'(by simp [hmsl]; omega) =
        (VExpr.lam (decl.typeApp d 1 []) (Tn.liftN 1 1)).liftN c.fields.length := by
      simp only [List.getElem_map, hMS, List.getElem_range, projMotive, ↓reduceIte]
      show VExpr.lam (((decl.typeApp d 1 []).liftN (c.fields.length + 1) 1).inst _ 0)
        (((Tn.liftN 1 1).liftN (c.fields.length + 1) (1 + 1)).inst _ 1) =
        VExpr.lam ((decl.typeApp d 1 []).liftN c.fields.length 0) ((Tn.liftN 1 1).liftN c.fields.length 1)
      rw [liftN_typeApp (Nat.le_refl 1), List.map_nil, inst_typeApp (containerOf_of_lt_norig hdn) _ (by omega),
        List.map_nil, liftN_typeApp (Nat.zero_le _), List.map_nil,
        liftN'_liftN' (n1 := 1) (k1 := 1) (k2 := 1 + 1) (by omega) (by omega),
        liftN'_liftN' (n1 := 1) (k1 := 1) (k2 := 1) (Nat.le_refl 1) (by omega),
        show 1 + (c.fields.length + 1) = (c.fields.length + 1) + 1 by omega, inst_liftN']
      congr 2 <;> omega
    -- the minor premise's binders lie over the motive types and the parameters, a closed context
    have hMBc := minorBinders_instL_telWF hT hC henvC hdecl hlarge hleCI hlvl hdc
    obtain ⟨hPM, -⟩ := VEnv.TelWF.append.1 hMM
    obtain ⟨hPMc, -⟩ := VEnv.TelWF.closed henvI (Γ := []) trivial hPM
    simp only [List.append_nil] at hPMc
    have hMBc' : envI.TelWF decl.uvars (decl.params ++ indepTel 0 ((List.range decl.ntypes).map fun j =>
        (decl.motiveType j).instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse
        ((decl.minorBinders c).map (·.instL (c.fields[n].level :: VLevel.params decl.uvars))) := by
      rw [List.reverse_append]; exact hMBc
    have hMBfix := (VEnv.TelWF.fixed henvI hPMc hMBc').1
    have hMBl : ((decl.minorBinders c).map (·.instL (c.fields[n].level :: VLevel.params decl.uvars))).length =
        c.fields.length + (recFields c.fields).length := by simp [minorBinders]
    -- the minor premise of the constructor, with the value replaced
    have hNSm' : (NS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))[m]? =
        some (lamTel (substTel ((decl.minorBinders c).map (·.instL (c.fields[n].level :: VLevel.params decl.uvars)))
            (bvarsFrom (c.fields.length + 1) decl.nparams ++ MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
              (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))))
          (.bvar (c.fields.length + (recFields c.fields).length - 1 - n))) := by
      rw [List.getElem?_map, hNS, List.getElem?_map, hmdc]
      simp only [Option.map_some, ↓reduceIte]
      rw [liftN_lamTel, inst_lamTel]
      congr 2
      · have := instTel_liftTel_substTel ((decl.minorBinders c).map
          (·.instL (c.fields[n].level :: VLevel.params decl.uvars))) MS
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)) c.fields.length decl.nparams
          (hMBfix (decl.nparams + (c.fields.length + 1)) (MS.length + decl.nparams)
            (by simp only [List.length_reverse, List.length_append, length_indepTel, List.length_map,
              List.length_range, hmsl, nparams]; omega))
        rw [hmsl] at this
        exact this
      · simp only [length_liftTel, length_substTel, hMBl, VExpr.liftN, liftVar, VExpr.inst, instVar,
          show c.fields.length + (recFields c.fields).length - 1 - n <
            1 + (c.fields.length + (recFields c.fields).length) by omega,
          show c.fields.length + (recFields c.fields).length - 1 - n <
            0 + (c.fields.length + (recFields c.fields).length) by omega, ↓reduceIte]
    have hNSm := (List.getElem?_eq_some_iff.1 hNSm').2
    rw [hMSd, hNSm] at hι
    -- the binders, at the computation rule's parameters and motives: the fields first
    obtain ⟨B, hB⟩ : ∃ B, B = substTel ((decl.minorBinders c).map
        (·.instL (c.fields[n].level :: VLevel.params decl.uvars)))
        (bvarsFrom (c.fields.length + 1) decl.nparams ++ MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) := ⟨_, rfl⟩
    rw [← hB] at hι
    have hBl : B.length = c.fields.length + (recFields c.fields).length := by
      rw [hB, length_substTel, hMBl]
    have hren := substTel_liftTel_bvarsFrom_add (c.fields.length + 1) decl.nparams (c.fields.map (·.type))
    rw [hTsf _ _ (by simp [nparams])] at hren
    have hBn : B[n]'(by rw [hBl]; omega) = (c.fields[n].type).liftN (c.fields.length + 1) n := by
      have hPctx := VEnv.TelWF.onCtx_levelWF hdecl.params trivial
      have hFl := VEnv.TelWF.forall_levelWF (VEnv.TelWF.ofFields hfs) (by simpa using hPctx)
      have hB1 : B = liftTel (c.fields.length + 1) 0 (c.fields.map (·.type)) ++
          substTelAt c.fields.length ((indepTel 0 ((recFields c.fields).map (decl.ihType c.fields.length))).map
            (·.instL (c.fields[n].level :: VLevel.params decl.uvars)))
          (bvarsFrom (c.fields.length + 1) decl.nparams ++ MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
            (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) := by
        rw [hB]
        unfold minorBinders
        rw [List.map_append, substTel_append, instL_liftTel, List.map_map,
          show (c.fields.map ((fun x : VExpr => x.instL (c.fields[n].level :: VLevel.params decl.uvars)) ∘
              fun f => decl.toRec f.type)) = c.fields.map (·.type) from
          List.map_congr_left fun f hf => toRec_instL hlarge c.fields[n].level (hFl _ (List.mem_map.2 ⟨f, hf, rfl⟩))]
        congr 1
        · rw [show decl.ntypes = (MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
            (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))).length by simp [hmsl],
            substTel_liftTel_append, hren]
        · simp
      simp only [hB1]
      rw [List.getElem_append_left (by simp; omega), getElem_liftTel]
      simp
    -- typed in the context of the fields
    have hBtel : envI.TelWF decl.uvars ((liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse)) B := by
      rw [hB]
      refine VEnv.TelWF.inst_closed henvI hPM hMBc' ?_
      exact VEnv.ArgsWF.append_left hAΦ0 (by simp [hmsl, nparams])
    have hL := Lookup.tel B (Γ := (liftTel 1 0 (c.fields.map (·.type))).reverse ++
        (decl.typeApp d 0 [] :: decl.params.reverse)) n (by rw [hBl]; omega)
    have hbody := VEnv.HasType.bvar (env := envI) (U := decl.uvars) hL
    rw [hBn, hBl] at hbody
    -- the fields' variables and the recursive calls are arguments for the binders
    have hTelR := ((iotaRule_parts hT henvT hC henvC hR henvR hdecl hmdc).1.instL hls').mono hle
    simp only [List.map_nil] at hTelR
    have hmA := ((iotaRule_minorArgs hT henvT hC henvC hR henvR hdecl hdc).instL hls').mono hle
    rw [List.map_reverse, instL_liftTel, instL_liftTel] at hmA
    have hXr : envI.TelWF decl.uvars ((decl.ruleBinders c).map
        (·.instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse
        (liftTel c.fields.length 0 (liftTel decl.nminors 0 ((decl.minorBinders c).map
          (·.instL (c.fields[n].level :: VLevel.params decl.uvars))))) := by
      rw [ruleBinders_instL hT hdecl hlarge hdc, List.reverse_append, List.reverse_append,
        List.reverse_append]
      have W1 : Ctx.LiftN decl.nminors 0
          ((indepTel 0 ((List.range decl.ntypes).map fun j =>
            (decl.motiveType j).instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse ++ decl.params.reverse)
          ((indepTel 0 (decl.ctors.map fun (j, c') =>
            (decl.minorType j c').instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse ++
            ((indepTel 0 ((List.range decl.ntypes).map fun j =>
              (decl.motiveType j).instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse ++
              decl.params.reverse)) := .zero _ (by simp [nminors])
      have W2 : Ctx.LiftN c.fields.length 0
          ((indepTel 0 (decl.ctors.map fun (j, c') =>
            (decl.minorType j c').instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse ++
            ((indepTel 0 ((List.range decl.ntypes).map fun j =>
              (decl.motiveType j).instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse ++
              decl.params.reverse))
          ((liftTel (decl.ntypes + decl.nminors) 0 (c.fields.map (·.type))).reverse ++
            ((indepTel 0 (decl.ctors.map fun (j, c') =>
              (decl.minorType j c').instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse ++
              ((indepTel 0 ((List.range decl.ntypes).map fun j =>
                (decl.motiveType j).instL (c.fields[n].level :: VLevel.params decl.uvars))).reverse ++
                decl.params.reverse))) := .zero _ (by simp)
      have := VEnv.TelWF.weakN henvI W2 (VEnv.TelWF.weakN henvI W1 hMBc)
      simpa [List.append_assoc] using this
    have hargsB := VEnv.ArgsWF.inst_closed henvI hTelR hXr hmA hargs
    rw [List.map_append, List.map_append, map_instL_bvarsFrom] at hargsB
    rw [show ∀ (A B C D : List VExpr), (A ++ (B ++ C)) ++ D = A ++ B ++ C ++ D from by intros; simp] at hargsB
    rw [map_substArgs_bvarsFrom_append _ _ _ (by simp)] at hargsB
    rw [show (bvarsFrom 0 c.fields.length).map (substArgs · (bvarsFrom 0 c.fields.length)) =
      bvarsFrom 0 c.fields.length by simpa using map_substArgs_bvarsFrom_self (bvarsFrom 0 c.fields.length)] at hargsB
    have e1 := substTel_liftTel_append (liftTel decl.nminors 0 ((decl.minorBinders c).map
        (·.instL (c.fields[n].level :: VLevel.params decl.uvars))))
      (bvarsFrom (c.fields.length + 1) decl.nparams ++
        (MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) ++
        (NS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))))
      (bvarsFrom 0 c.fields.length)
    rw [length_bvarsFrom] at e1
    have e2 := substTel_liftTel_append ((decl.minorBinders c).map
        (·.instL (c.fields[n].level :: VLevel.params decl.uvars)))
      (bvarsFrom (c.fields.length + 1) decl.nparams ++
        (MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))))
      (NS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))
    simp only [List.length_map, hNSl] at e2
    rw [e1, e2, ← hB] at hargsB
    -- β through the fields and the recursive calls
    have hβ := VEnv.IsDefEq.appN_lamTel henvI hBtel hbody hargsB
    -- the recursive calls, named
    obtain ⟨IHV, hIHV⟩ : ∃ IHV : List VExpr, IHV = (((recFields c.fields).map (decl.ihValue c.fields.length)).map
        (·.instL (c.fields[n].level :: VLevel.params decl.uvars))).map
        (substArgs · (bvarsFrom (c.fields.length + 1) decl.nparams ++
          (MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
            (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) ++
          (NS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
            (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) ++
          bvarsFrom 0 c.fields.length)) := ⟨_, rfl⟩
    rw [← hIHV] at hβ hι
    have hIHVl : IHV.length = (recFields c.fields).length := by rw [hIHV]; simp
    -- the variable selected is the field's
    have hrhs : substArgs (.bvar (c.fields.length + (recFields c.fields).length - 1 - n))
        (bvarsFrom 0 c.fields.length ++ IHV) = .bvar (c.fields.length - 1 - n) := by
      rw [show c.fields.length + (recFields c.fields).length - 1 - n =
          (c.fields.length - 1 - n) + IHV.length by rw [hIHVl]; omega,
        show VExpr.bvar ((c.fields.length - 1 - n) + IHV.length) =
          (VExpr.bvar (c.fields.length - 1 - n)).liftN IHV.length by
          simp only [VExpr.liftN, liftVar, Nat.not_lt_zero, ↓reduceIte]; congr 1; omega,
        substArgs_liftN_append, substArgs_bvar_lt _ (by simp; omega), getElem_bvarsFrom]
      congr 1; simp; omega
    -- its type: past the later fields and the recursive calls, the field's type at the earlier fields
    have hsplitF : bvarsFrom 0 c.fields.length =
        bvarsFrom (c.fields.length - n) n ++ bvarsFrom 0 (c.fields.length - n) := by
      have := bvarsFrom_add 0 n (c.fields.length - n)
      rwa [show n + (c.fields.length - n) = c.fields.length by omega, Nat.zero_add] at this
    have hty : substArgs (((c.fields[n].type).liftN (c.fields.length + 1) n).liftN
        (c.fields.length + (recFields c.fields).length - n)) (bvarsFrom 0 c.fields.length ++ IHV) =
        substArgs ((c.fields[n].type).liftN (c.fields.length + 1) n) (bvarsFrom (c.fields.length - n) n) := by
      rw [hsplitF, List.append_assoc,
        show c.fields.length + (recFields c.fields).length - n =
          (bvarsFrom 0 (c.fields.length - n) ++ IHV).length by simp [hIHVl]; omega,
        substArgs_liftN_append]
    rw [hrhs, hty] at hβ
    have hβmin := VEnv.IsDefEq.defeqDF hconv.symm hβ
    have hcomp := VEnv.IsDefEq.defeqDF hβm (hι.trans hβmin)
    -- the projection at the constructed value
    have hσπ : ((decl.projection d c (decl.projectionsUpTo d c n) n).liftN (c.fields.length + 1) 1).inst
        (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)) =
        .app (appN (.const (recName (decl.typeName d)) (c.fields[n].level :: VLevel.params decl.uvars))
          (bvarsFrom (c.fields.length + 1) decl.nparams ++
            (MS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
              (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length))) ++
            (NS.map fun x => (x.liftN (c.fields.length + 1) 1).inst
              (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)))))
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)) := by
      unfold projection
      dsimp only
      rw [hf, hls, ← hTn, ← hMS, ← hNS]
      rw [liftN_appN, inst_appN, List.map_map]
      simp only [Function.comp_def, List.map_append, List.map_cons, List.map_nil]
      rw [hσP]
      have hb0 : ((VExpr.bvar 0).liftN (c.fields.length + 1) 1).inst
          (decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length)) =
          decl.ctorApp d c (c.fields.length + 1) (bvarsFrom 0 c.fields.length) := by
        simp [VExpr.liftN, liftVar, VExpr.inst]
      rw [hb0, appN_append]
      rfl
    rw [← hσπ] at hcomp
    -- extend the three lists by the `n`-th entry
    have hti_n : ((c.fields.take n).map (·.type)).length = n := by
      simp [Nat.min_eq_left (Nat.le_of_lt hn')]
    have hsplit : ∀ k, liftTel k 0 ((c.fields.take (n+1)).map (·.type)) =
        liftTel k 0 ((c.fields.take n).map (·.type)) ++ [c.fields[n].type.liftN k n] := by
      intro k
      rw [List.take_succ_eq_append_getElem hn', List.map_append, liftTel_append, hti_n]
      simp
    have hbv : bvarsFrom (c.fields.length - (n+1)) (n+1) =
        bvarsFrom (c.fields.length - n) n ++ [.bvar (c.fields.length - 1 - n)] := by
      rw [bvarsFrom_add, show c.fields.length - (n+1) + 1 = c.fields.length - n by omega]
      simp only [bvarsFrom_succ, bvarsFrom_zero, Nat.add_zero]
      rw [show c.fields.length - (n + 1) = c.fields.length - 1 - n by omega]
    have hproj : decl.projectionsUpTo d c (n+1) =
        decl.projectionsUpTo d c n ++ [decl.projection d c (decl.projectionsUpTo d c n) n] := rfl
    rw [hproj, hsplit 1, hsplit (c.fields.length + 1), hbv, List.map_append, List.map_cons, List.map_nil]
    exact ⟨VEnv.ArgsWF.snoc ha (hTn ▸ hπ), VEnv.ArgsDefEq.snoc hb hcomp, VEnv.ArgsWF.snoc hc hvv⟩

end VInductDecl
end Lean4Lean
