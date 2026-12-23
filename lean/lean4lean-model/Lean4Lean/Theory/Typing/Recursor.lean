module

public import Lean4Lean.Theory.Typing.InductiveEnv

@[expose] public section

/-!
# Typing the recursors of an inductive block

The type former applications, motive types, minor premise types and recursor types of a
well-formed block are types.
-/

namespace Lean4Lean
open VExpr

theorem VField.WF.mono {env env' : VEnv} (h : env ≤ env') {decl : VInductDecl} {Γ f}
    (hf : VField.WF env decl Γ f) : VField.WF env' decl Γ f := by
  obtain ⟨dom, type, level, kind⟩ := f
  unfold VField.WF at *
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨h1, h2.mono h, h3, ?_⟩
  cases kind with
  | nonrecursive => obtain ⟨A, hA, hm⟩ := h4; exact ⟨A, hA.mono h, hm⟩
  | recursive xs j is =>
    obtain ⟨hj, hx, hargs, hxs, his, hdef⟩ := h4
    exact ⟨hj, hx.mono h, hargs.mono h, hxs, his, hdef.mono h⟩

namespace VEnv
variable {env : VEnv} {U : Nat}

theorem FieldsWF.mono {env env' : VEnv} (h : env ≤ env') {decl : VInductDecl} :
    ∀ {Γ fs}, env.FieldsWF decl Γ fs → env'.FieldsWF decl Γ fs
  | _, [], _ => trivial
  | _, _ :: _, ⟨hf, hfs⟩ => ⟨hf.mono h, FieldsWF.mono h hfs⟩

theorem TelDefEq.mono {env env' : VEnv} (h : env ≤ env') :
    ∀ {Γ Δ Δ'}, env.TelDefEq U Γ Δ Δ' → env'.TelDefEq U Γ Δ Δ'
  | _, [], [], _ => trivial
  | _, _ :: _, _ :: _, ⟨⟨u, hA⟩, hΔ⟩ => ⟨⟨u, hA.mono h⟩, TelDefEq.mono h hΔ⟩
  | _, [], _ :: _, h' => h'.elim
  | _, _ :: _, [], h' => h'.elim

theorem TelWF.append : ∀ {Γ Δ₁ Δ₂ : List VExpr},
    env.TelWF U Γ (Δ₁ ++ Δ₂) ↔ env.TelWF U Γ Δ₁ ∧ env.TelWF U (Δ₁.reverse ++ Γ) Δ₂
  | _, [], _ => by simp [TelWF]
  | Γ, A :: Δ₁, Δ₂ => by
    have := TelWF.append (Γ := A :: Γ) (Δ₁ := Δ₁) (Δ₂ := Δ₂)
    simp only [List.cons_append, TelWF, this, List.reverse_cons, List.append_assoc,
      List.nil_append, List.cons_append, and_assoc]

variable! (henv : Ordered env) in
theorem IsType.forallTel_inv : ∀ {Γ Δ B}, env.IsType U Γ (forallTel Δ B) →
    env.TelWF U Γ Δ ∧ env.IsType U (Δ.reverse ++ Γ) B
  | _, [], _, h => ⟨trivial, h⟩
  | _, _ :: _, _, h => by
    have ⟨h1, h2⟩ := h.forallE_inv henv
    have ⟨h3, h4⟩ := IsType.forallTel_inv h2
    exact ⟨⟨h1, h3⟩, by simpa using h4⟩

theorem TelDefEq.isDefEqCtx {Γ₀ : List VExpr} : ∀ {Γ₁ Γ₂ Δ Δ'}, IsDefEqCtx env U Γ₀ Γ₁ Γ₂ →
    env.TelDefEq U Γ₁ Δ Δ' → IsDefEqCtx env U Γ₀ (Δ'.reverse ++ Γ₁) (Δ.reverse ++ Γ₂)
  | _, _, [], [], h, _ => by simpa using h
  | _, _, _ :: _, _ :: _, h, ⟨⟨_, hA⟩, hΔ⟩ => by
    simpa using TelDefEq.isDefEqCtx (h.succ hA.symm) hΔ
  | _, _, [], _ :: _, _, h => h.elim
  | _, _, _ :: _, [], _, h => h.elim

theorem TelDefEq.length_eq : ∀ {Γ Δ Δ'}, env.TelDefEq U Γ Δ Δ' → Δ.length = Δ'.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, h⟩ => by simp [TelDefEq.length_eq h]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim


theorem FieldsWF.get {decl : VInductDecl} : ∀ {Γ fs}, env.FieldsWF decl Γ fs →
    ∀ (p : Nat) (h : p < fs.length),
      (fs[p]).WF env decl (((fs.take p).map (·.type)).reverse ++ Γ)
  | _, f :: fs, ⟨hf, _⟩, 0, _ => by simpa using hf
  | _, f :: fs, ⟨_, hfs⟩, p+1, h => by
    have := FieldsWF.get hfs p (by simpa using h)
    simpa [List.take_succ_cons, List.map_cons, List.reverse_cons, List.append_assoc] using this

theorem TelWF.ofFields {decl : VInductDecl} : ∀ {Γ fs}, env.FieldsWF decl Γ fs →
    env.TelWF decl.uvars Γ (fs.map (·.type))
  | _, [], _ => trivial
  | _, _ :: _, ⟨⟨_, hd, _⟩, hfs⟩ => ⟨⟨_, hd.hasType.1⟩, TelWF.ofFields hfs⟩

theorem FieldsWF.isDefEqCtx {decl : VInductDecl} {Γ₀ : List VExpr} : ∀ {Γ₁ Γ₂ fs},
    IsDefEqCtx env decl.uvars Γ₀ Γ₁ Γ₂ → env.FieldsWF decl Γ₁ fs →
    IsDefEqCtx env decl.uvars Γ₀ ((fs.map (·.type)).reverse ++ Γ₁) ((fs.map (·.dom)).reverse ++ Γ₂)
  | _, _, [], h, _ => by simpa using h
  | _, _, _ :: _, h, ⟨⟨_, hd, _⟩, hfs⟩ => by
    simpa using FieldsWF.isDefEqCtx (h.succ hd) hfs

end VEnv

namespace VInductDecl
variable {decl : VInductDecl} {env envT : VEnv}

theorem WF.params (h : decl.WF env) : env.TelWF decl.uvars [] decl.params := h.2.2.1

theorem WF.type (h : decl.WF env) {t} (ht : t ∈ decl.types) : t.WF env decl := h.2.2.2.1 t ht

theorem WF.ctor (h : decl.WF env) (hT : env.addConstList decl.typeConstants = some envT)
    {dc} (hdc : dc ∈ decl.ctors) : dc.2.WF envT decl dc.1 := h.2.2.2.2 envT hT dc hdc

/-- A type former without a container is a declared one. -/
theorem take_length_takeWhile {α} (p : α → Bool) :
    ∀ l : List α, l.take (l.takeWhile p).length = l.takeWhile p
  | [] => rfl
  | a :: l => by
    by_cases h : p a
    · simp [List.takeWhile_cons_of_pos h, take_length_takeWhile p l]
    · simp [List.takeWhile_cons_of_neg h]

/-- A declared type former has no container. -/
theorem container_of_take {t} (ht : t ∈ decl.types.take decl.norig) : t.container = none := by
  unfold norig at ht
  rw [take_length_takeWhile] at ht
  have := List.all_eq_true.1 (List.all_takeWhile (l := decl.types)
    (p := fun t => t.container.isNone)) t ht
  simpa using this

theorem WF.mem_take (h : decl.WF env) {t} (ht : t ∈ decl.types) (hc : t.container = none) :
    t ∈ decl.types.take decl.norig := by
  have : t ∈ decl.types.take decl.norig ++ decl.types.drop decl.norig := by
    rwa [List.take_append_drop]
  rcases List.mem_append.1 this with h1 | h1
  · exact h1
  · have := h.2.1 t h1; rw [hc] at this; cases this

theorem blockLevels_wf : ∀ l ∈ decl.blockLevels, l.WF decl.recUvars := by
  intro l hl
  unfold blockLevels at hl; unfold recUvars
  split at hl <;> rename_i h <;> simp only [h, ↓reduceIte, Bool.false_eq_true]
  · simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    simp [VLevel.WF]; omega
  · exact VLevel.params_wf hl

/-- A type former applied to the parameters and its indices is a type, of its level. -/
theorem typeApp_hasType (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hdecl : decl.WF env) {j t} (hj : decl.types[j]? = some t) :
    envT.HasType decl.uvars (t.indices.reverse ++ decl.params.reverse)
      (decl.typeApp j t.indices.length (bvarsFrom 0 t.indices.length)) (.sort t.level) := by
  have ht : t ∈ decl.types := List.mem_of_getElem? hj
  have hle : env ≤ envT := VEnv.addConstList_le hT
  obtain ⟨_, _, hidx, hk⟩ := hdecl.type ht
  have hps := (hdecl.params).mono hle
  unfold typeApp containerOf nparams
  rw [hj]
  simp only [Option.bind_some]
  revert hk
  cases hc : t.container with
  | none =>
    intro ⟨v, hty⟩
    have hmem : (t.name, (⟨decl.uvars, t.type⟩ : VConstant)) ∈ decl.typeConstants :=
      List.mem_map.2 ⟨t, hdecl.mem_take ht hc, rfl⟩
    have hconst := VEnv.addConstList_mem hT _ hmem
    have hname : decl.typeName j = t.name := by simp [typeName, hj]
    have hlw := (hty.levelWF ⟨⟩).1
    have h1 : envT.HasType decl.uvars [] (.const t.name (VLevel.params decl.uvars)) t.type := by
      have := VEnv.HasType.const (env := envT) (Γ := []) (U := decl.uvars) hconst
        VLevel.params_wf (by simp [VLevel.params])
      rwa [hlw.instL_id] at this
    have h2 := (hty.mono hle).defeq h1
    have htel : envT.TelWF decl.uvars [] (decl.params ++ t.indices) :=
      VEnv.TelWF.append.2 ⟨hps, by simpa using hidx.mono hle⟩
    have := h2.appN_bvars henvT htel
    simp only [List.length_append, List.reverse_append, List.append_nil, liftN] at this
    rw [bvarsFrom_add, Nat.zero_add] at this
    dsimp only; rw [hname]; exact this
  | some C =>
    intro ⟨_, hC, _⟩
    have := (hC.mono hle).appN_bvars henvT (hidx.mono hle)
    rwa [liftN_appN, ← appN_append] at this

theorem toRec_hasType {Γ e A} (h : envT.HasType decl.uvars Γ e A) :
    envT.HasType decl.recUvars (Γ.map decl.toRec) (decl.toRec e) (decl.toRec A) :=
  h.instL blockLevels_wf

theorem TelWF.toRec {Γ Δ} (h : envT.TelWF decl.uvars Γ Δ) :
    envT.TelWF decl.recUvars (Γ.map decl.toRec) (Δ.map decl.toRec) :=
  VEnv.TelWF.instL blockLevels_wf h

theorem elimSort_hasType {Γ} : ∃ u, envT.HasType decl.recUvars Γ decl.elimSort (.sort u) := by
  unfold elimSort recUvars
  split
  · exact ⟨_, .sort (by simp [VLevel.WF])⟩
  · exact ⟨_, .sort trivial⟩

/-- A motive's type is a type, over the parameters. -/
theorem motiveType_isType (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hdecl : decl.WF env) {j t} (hj : decl.types[j]? = some t) :
    envT.IsType decl.recUvars (decl.params.map decl.toRec).reverse (decl.motiveType j) := by
  have ht : t ∈ decl.types := List.mem_of_getElem? hj
  have hle : env ≤ envT := VEnv.addConstList_le hT
  obtain ⟨_, _, hidx, _⟩ := hdecl.type ht
  have hI : decl.indicesOf j = t.indices := by simp [indicesOf, hj]
  unfold motiveType
  simp only [hI, List.length_map]
  have htel := TelWF.toRec (decl := decl) (hidx.mono hle)
  rw [List.map_reverse] at htel
  refine VEnv.TelWF.isType_forallTel htel ?_
  have hA := toRec_hasType (decl := decl) (typeApp_hasType hT henvT hdecl hj)
  simp only [List.map_append, List.map_reverse] at hA
  obtain ⟨_, hS⟩ := elimSort_hasType (decl := decl) (envT := envT)
    (Γ := decl.toRec (decl.typeApp j t.indices.length (bvarsFrom 0 t.indices.length)) ::
      ((t.indices.map decl.toRec).reverse ++ (decl.params.map decl.toRec).reverse))
  exact VEnv.IsType.forallE ⟨_, hA⟩ ⟨_, hS⟩

/-- The motives form a telescope over the parameters. -/
theorem motives_telWF (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hdecl : decl.WF env) :
    envT.TelWF decl.recUvars (decl.params.map decl.toRec).reverse decl.motives := by
  have := VEnv.TelWF.indepTel henvT (U := decl.recUvars) (Θ := []) (Γ := (decl.params.map decl.toRec).reverse)
    (Ms := (List.range decl.ntypes).map decl.motiveType) ?_
  · simpa [motives] using this
  · intro M hM
    simp only [List.mem_map, List.mem_range] at hM
    obtain ⟨j, hj, rfl⟩ := hM
    have : decl.types[j]? = some decl.types[j] := List.getElem?_eq_getElem hj
    exact motiveType_isType hT henvT hdecl this

theorem liftN_typeApp {n c k : Nat} (hck : c ≤ k) (j : Nat) (is : List VExpr) :
    (decl.typeApp j k is).liftN n c = decl.typeApp j (k + n) (is.map (·.liftN n c)) := by
  unfold typeApp
  split
  · simp only [liftN_appN, liftN, List.map_append, List.map_map]
    congr 2
    apply List.map_congr_left; intro D _
    simp only [Function.comp, liftN'_liftN' (Nat.zero_le c) (by omega : c ≤ k + 0)]
  · simp only [liftN_appN, liftN, List.map_append, map_liftN_bvarsFrom_le hck]

theorem liftN_ctorApp {n c k : Nat} (hck : c ≤ k) (d : Nat) (ctor : VConstructor) (fs : List VExpr) :
    (decl.ctorApp d ctor k fs).liftN n c = decl.ctorApp d ctor (k + n) (fs.map (·.liftN n c)) := by
  unfold ctorApp
  split
  · simp only [liftN_appN, liftN, List.map_append, List.map_map]
    congr 2
    apply List.map_congr_left; intro D _
    simp only [Function.comp, liftN'_liftN' (Nat.zero_le c) (by omega : c ≤ k + 0)]
  · simp only [liftN_appN, liftN, List.map_append, map_liftN_bvarsFrom_le hck]

theorem substArgs_typeApp (j K : Nat) (as : List VExpr) :
    substArgs (decl.typeApp j (as.length + K) (bvarsFrom 0 as.length)) as = decl.typeApp j K as := by
  unfold typeApp
  split
  · simp only [substArgs_appN, substArgs_const, List.map_append, List.map_map,
      map_substArgs_bvarsFrom_self]
    congr 2
    apply List.map_congr_left; intro D _
    simp only [Function.comp, substArgs_liftN]
  · simp only [substArgs_appN, substArgs_const, List.map_append, map_substArgs_bvarsFrom_ge,
      map_substArgs_bvarsFrom_self]

/-- A type former without a container lies among the declared ones. -/
theorem WF.lt_norig (h : decl.WF env) {d} (hd : d < decl.ntypes) (hc : decl.containerOf d = none) :
    d < decl.norig := by
  have hn : decl.norig ≤ decl.ntypes := by
    unfold norig ntypes; exact (List.takeWhile_sublist _).length_le
  refine Nat.lt_of_not_le fun hge => ?_
  have hmem : decl.types[d] ∈ decl.types.drop decl.norig := by
    rw [List.mem_iff_getElem]
    refine ⟨d - decl.norig, by simp [ntypes] at hd; simp; omega, ?_⟩
    simp only [List.getElem_drop]; congr 1; omega
  have h1 := h.2.1 _ hmem
  have hcd : decl.containerOf d = decl.types[d].container := by
    simp [containerOf, List.getElem?_eq_getElem hd]
  have h2 : decl.types[d].container = none := by rw [← hcd]; exact hc
  rw [h2] at h1; cases h1

/-- A constructor applied to the parameters and its fields has its result type, over the
fields' types and the parameters. -/
theorem appN_ctorApp (d : Nat) (ctor : VConstructor) (k : Nat) (fs gs : List VExpr) :
    appN (decl.ctorApp d ctor k fs) gs = decl.ctorApp d ctor k (fs ++ gs) := by
  unfold ctorApp; split <;> simp [← appN_append]

theorem ctorApp_hasType {envC : VEnv} (hT : env.addConstList decl.typeConstants = some envT)
    (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) {d c} (hdc : (d, c) ∈ decl.ctors) :
    envC.HasType decl.uvars ((c.fields.map (·.type)).reverse ++ decl.params.reverse)
      (decl.ctorApp d c c.fields.length (bvarsFrom 0 c.fields.length))
      (decl.typeApp d c.fields.length c.ret) := by
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  obtain ⟨hfs, _, _, hk⟩ := hdecl.ctor hT hdc
  have hd : d < decl.ntypes := by
    simp only [ctors, List.mem_flatMap, List.mem_map] at hdc
    obtain ⟨⟨t, d'⟩, hm, c', _, he⟩ := hdc
    cases he; simpa [ntypes] using (List.mem_zipIdx hm).2.1
  revert hk
  cases hc : decl.containerOf d with
  | none =>
    intro ⟨hps, hty⟩
    have hlt := hdecl.lt_norig hd hc
    have hmem : (c.name, (⟨decl.uvars, decl.ctorType d c⟩ : VConstant)) ∈ decl.ctorConstants :=
      List.mem_map.2 ⟨(d, c), List.mem_filter.2 ⟨hdc, by simpa using hlt⟩, rfl⟩
    have hconst := VEnv.addConstList_mem hC _ hmem
    obtain ⟨_, hty'⟩ := hty
    have hlw := (hty'.levelWF ⟨⟩).1
    have h1 : envC.HasType decl.uvars [] (.const c.name (VLevel.params decl.uvars)) (decl.ctorType d c) := by
      have := VEnv.HasType.const (env := envC) (Γ := []) (U := decl.uvars) hconst
        VLevel.params_wf (by simp [VLevel.params])
      rwa [hlw.instL_id] at this
    have ⟨htel, _⟩ := VEnv.IsType.forallTel_inv henvC (⟨_, hty'.mono hle⟩ : envC.IsType decl.uvars [] _)
    have h2 := h1.appN_bvars henvC htel
    simp only [List.reverse_append, List.append_nil] at h2
    have hctx : VEnv.IsDefEqCtx envC decl.uvars []
        ((c.fields.map (·.type)).reverse ++ decl.params.reverse)
        ((c.fields.map (·.dom)).reverse ++ c.params.reverse) := by
      have h0 := VEnv.TelDefEq.isDefEqCtx (Γ₀ := []) .zero (hps.mono hle)
      simp only [List.append_nil] at h0
      exact VEnv.FieldsWF.isDefEqCtx h0 (hfs.mono hle)
    have h3 := h2.defeqDFC henvC (hctx.symm henvC)
    have hnp : c.params.length = decl.nparams := hps.length_eq
    unfold ctorType at h3
    simp only [List.length_append, liftN, List.length_map, hnp] at h3
    rw [bvarsFrom_add, Nat.zero_add] at h3
    unfold ctorApp typeApp; rw [hc]; exact h3
  | some C =>
    intro hC'
    have h1 := (hC'.mono hle).appN_bvars henvC ((VEnv.TelWF.ofFields hfs).mono hle)
    rw [liftN_ctorApp (Nat.le_refl 0), Nat.zero_add, appN_ctorApp] at h1
    simpa using h1

theorem motives_length : decl.motives.length = decl.ntypes := by simp [motives]

theorem elimSort_liftN (n k : Nat) : decl.elimSort.liftN n k = decl.elimSort := by
  unfold elimSort; split <;> rfl

theorem elimSort_inst (a : VExpr) (k : Nat) : decl.elimSort.inst a k = decl.elimSort := by
  unfold elimSort; split <;> rfl

theorem substArgs_forallE_elimSort (A : VExpr) (bs : List VExpr) :
    substArgs (.forallE A decl.elimSort) bs = .forallE (substArgs A bs) decl.elimSort := by
  unfold elimSort; split <;> exact substArgs_forallE_sort _ _ _

/-- A motive's binder, seen from `Θ` binders above the motives. -/
theorem lookup_motive (Θ : List VExpr) {j : Nat} (hj : j < decl.ntypes) :
    Lookup (Θ ++ decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      (Θ.length + (decl.ntypes - 1 - j)) ((decl.motiveType j).liftN (Θ.length + decl.ntypes)) := by
  have h1 := Lookup.tel decl.motives (Γ := (decl.params.map decl.toRec).reverse) j
    (by simpa [motives_length] using hj)
  have h2 := h1.prefix Θ
  have hm : decl.motives[j]'(by simpa [motives_length] using hj) = (decl.motiveType j).liftN j := by
    simp [motives, getElem_indepTel]
  rw [hm, liftN_liftN, liftN_liftN, motives_length] at h2
  rw [List.append_assoc]
  rw [show j + (decl.ntypes - j + Θ.length) = Θ.length + decl.ntypes by omega] at h2
  exact h2

/-- A motive applied to indices typed against its type former's indices, and to a value of
the type former at those indices, lies in the motives' sort. -/
theorem motiveApp_hasType {envC : VEnv} (Θ : List VExpr) {j t}
    (hj : decl.types[j]? = some t) {as0 : List VExpr} {m : VExpr}
    (has : envC.ArgsWF decl.recUvars
      (Θ ++ decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      (as0.map decl.toRec) (liftTel (Θ.length + decl.ntypes) 0 (t.indices.map decl.toRec)))
    (hm : envC.HasType decl.recUvars
      (Θ ++ decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      m (decl.toRec (decl.typeApp j (Θ.length + decl.ntypes) as0))) :
    envC.HasType decl.recUvars (Θ ++ decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      (.app (appN (.bvar (Θ.length + (decl.ntypes - 1 - j))) (as0.map decl.toRec)) m)
      decl.elimSort := by
  have hjlt : j < decl.ntypes := by
    have := (List.getElem?_eq_some_iff.1 hj).1; simpa [ntypes] using this
  have hI : decl.indicesOf j = t.indices := by simp [indicesOf, hj]
  have h1 := VEnv.HasType.bvar (env := envC) (U := decl.recUvars) (lookup_motive Θ hjlt)
  unfold motiveType at h1
  simp only [hI, List.length_map, liftN_forallTel, liftN, Nat.zero_add, elimSort_liftN] at h1
  have h2 := h1.appN_of_args has
  rw [substArgs_forallE_elimSort] at h2
  have hlen : as0.length = t.indices.length := by simpa using has.length_eq
  have e : substArgs
      ((decl.toRec (decl.typeApp j t.indices.length (bvarsFrom 0 t.indices.length))).liftN
        (Θ.length + decl.ntypes) t.indices.length) (as0.map decl.toRec)
      = decl.toRec (decl.typeApp j (Θ.length + decl.ntypes) as0) := by
    unfold toRec
    rw [← instL_liftN, liftN_typeApp (Nat.le_refl _),
      map_liftN_bvarsFrom_ge (k := t.indices.length) _ (by omega), ← instL_substArgs, ← hlen,
      substArgs_typeApp]
  rw [e] at h2
  have := VEnv.HasType.app h2 hm
  rwa [elimSort_inst] at this

theorem mem_recFields {fs : List VField} {rf} (h : rf ∈ recFields fs) :
    ∃ (hp : rf.1 < fs.length), (fs[rf.1]).kind = .recursive rf.2.1 rf.2.2.1 rf.2.2.2 := by
  obtain ⟨p, xs, j, is⟩ := rf
  simp only [recFields, List.mem_filterMap] at h
  obtain ⟨⟨f, q⟩, hm, he⟩ := h
  have hq := List.mk_mem_zipIdx_iff_getElem?.1 hm
  revert he
  cases hk : f.kind with
  | nonrecursive => simp
  | recursive xs' j' is' =>
    intro he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hq
    exact ⟨hlt, by simp [heq, hk]⟩

theorem ArgsWF.toRec {Γ as Δ} (h : envT.ArgsWF decl.uvars Γ as Δ) :
    envT.ArgsWF decl.recUvars (Γ.map decl.toRec) (as.map decl.toRec) (Δ.map decl.toRec) :=
  VEnv.ArgsWF.instL blockLevels_wf h

theorem IsDefEq.toRec {Γ e e' A} (h : envT.IsDefEq decl.uvars Γ e e' A) :
    envT.IsDefEq decl.recUvars (Γ.map decl.toRec) (decl.toRec e) (decl.toRec e') (decl.toRec A) :=
  VEnv.IsDefEq.instL (hls := blockLevels_wf) h

theorem toRec_liftTel (n k : Nat) (Δ : List VExpr) :
    (liftTel n k Δ).map decl.toRec = liftTel n k (Δ.map decl.toRec) := instL_liftTel ..

theorem toRec_liftN (e : VExpr) (n k : Nat) : decl.toRec (e.liftN n k) = (decl.toRec e).liftN n k :=
  instL_liftN

theorem toRec_forallTel (Δ : List VExpr) (B : VExpr) :
    decl.toRec (forallTel Δ B) = forallTel (Δ.map decl.toRec) (decl.toRec B) := instL_forallTel ..

theorem map_toRec_lift2 (is : List VExpr) (a b c d : Nat) :
    ((is.map decl.toRec).map (·.liftN a b)).map (·.liftN c d) =
      (is.map fun e => (e.liftN a b).liftN c d).map decl.toRec := by
  simp only [List.map_map]; apply List.map_congr_left; intro e _; simp [Function.comp, toRec_liftN]

theorem elimSort_eq : ∃ u, decl.elimSort = .sort u := by
  unfold elimSort; split <;> exact ⟨_, rfl⟩

/-- The type of the inductive hypothesis of a recursive field is a type, over the fields, the
motives and the parameters. -/
theorem ihType_isType (hT : env.addConstList decl.typeConstants = some envT)
    {envC : VEnv} (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) {d c} (hdc : (d, c) ∈ decl.ctors) {rf} (hrf : rf ∈ recFields c.fields) :
    envC.IsType decl.recUvars
      ((liftTel decl.ntypes 0 (c.fields.map fun f => decl.toRec f.type)).reverse ++
        decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      (decl.ihType c.fields.length rf) := by
  obtain ⟨p, xs, j, is⟩ := rf
  obtain ⟨hp, hk⟩ := mem_recFields hrf
  dsimp only at hp hk
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  obtain ⟨hfs, -, -, -⟩ := hdecl.ctor hT hdc
  have hf := (hfs.mono hle).get p hp
  unfold VField.WF at hf
  rw [hk] at hf
  obtain ⟨-, -, -, hj, hxs, hargs, -, -, hdef⟩ := hf
  -- names
  let nt := decl.ntypes
  let nf := c.fields.length
  let ds := c.fields.map fun f => decl.toRec f.type
  let P := (decl.params.map decl.toRec).reverse
  let Mo := decl.motives.reverse
  have hpl : (((c.fields.take p).map (·.type)).reverse ++ decl.params.reverse).length
      - decl.nparams = p := by
    simp [nparams, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
  rw [hpl] at hargs hdef
  obtain ⟨t, hjt⟩ : ∃ t, decl.types[j]? = some t :=
    ⟨decl.types[j], List.getElem?_eq_getElem (by simpa [ntypes] using hj)⟩
  have hI : decl.indicesOf j = t.indices := by simp [indicesOf, hjt]
  rw [hI] at hargs
  -- the contexts, and the lifts between them
  have hGp0 : (((c.fields.take p).map (·.type)).reverse ++ decl.params.reverse).map decl.toRec
      = (ds.take p).reverse ++ P := by
    simp [ds, P, List.map_reverse, List.map_take, List.map_map, Function.comp_def]
  have hdsl : (ds.take p).length = p := by simp [ds, Nat.min_eq_left (Nat.le_of_lt hp)]
  have W1 : Ctx.LiftN nt p ((ds.take p).reverse ++ P)
      ((liftTel nt 0 (ds.take p)).reverse ++ (Mo ++ P)) := by
    have := Ctx.LiftN.tel (Ctx.LiftN.zero (n := nt) (Γ := P) Mo (by simp [Mo, nt, motives_length]))
      (ds.take p)
    rwa [hdsl, Nat.zero_add] at this
  have hsplit : (liftTel nt 0 ds).reverse ++ (Mo ++ P) =
      (liftTel nt p (ds.drop p)).reverse ++ ((liftTel nt 0 (ds.take p)).reverse ++ (Mo ++ P)) := by
    conv => lhs; rw [← List.take_append_drop p ds]
    rw [liftTel_append, Nat.zero_add, hdsl, List.reverse_append, List.append_assoc]
  have W2 : Ctx.LiftN (nf - p) 0 ((liftTel nt 0 (ds.take p)).reverse ++ (Mo ++ P))
      ((liftTel nt 0 ds).reverse ++ (Mo ++ P)) := by
    rw [hsplit]; exact .zero _ (by simp [ds, nf])
  dsimp only at hxs hargs hdef
  -- the binders of the hypothesis
  have hxs' := TelWF.toRec (decl := decl) hxs
  rw [hGp0] at hxs'
  have hX := VEnv.TelWF.weakN henvC W2 (VEnv.TelWF.weakN henvC W1 hxs')
  -- its indices
  have W3 := Ctx.LiftN.tel W1 (xs.map decl.toRec)
  have W4 := Ctx.LiftN.tel W2 (liftTel nt p (xs.map decl.toRec))
  have hargs' := ArgsWF.toRec (decl := decl) hargs
  rw [List.map_append, List.map_reverse, hGp0, toRec_liftTel] at hargs'
  have has := (hargs'.weakN henvC W3).weakN henvC W4
  simp only [List.length_map, length_liftTel, Nat.zero_add] at has
  rw [liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega),
    liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega)] at has
  -- the field applied to the hypothesis's binders
  have hL := Lookup.tel (liftTel nt 0 ds) (Γ := Mo ++ P) p (by simpa [ds] using hp)
  simp only [getElem_liftTel, length_liftTel] at hL
  have hfv := VEnv.HasType.bvar (env := envC) (U := decl.recUvars) hL
  have hdef' := (((IsDefEq.toRec (decl := decl) hdef).weakN henvC (by rw [hGp0]; exact W1)).weakN
    henvC W2)
  have hds : ds[p]'(by simpa [ds] using hp) = decl.toRec c.fields[p].type := by simp [ds]
  have hdsl2 : ds.length = nf := by simp [ds, nf]
  rw [hds, Nat.zero_add] at hfv
  simp only [hdsl2] at hfv
  have hfv' := hdef'.defeq hfv
  rw [toRec_forallTel, liftN_forallTel, liftN_forallTel, Nat.zero_add] at hfv'
  have hm := hfv'.appN_bvars henvC hX
  simp only [length_liftTel, List.length_map, liftN, liftVar] at hm
  rw [← toRec_liftN, ← toRec_liftN, liftN_typeApp (Nat.le_refl _),
    liftN_typeApp (by omega)] at hm
  -- the motive applied
  have e1 : ((liftTel (nf - p) 0 (liftTel nt p (xs.map decl.toRec))).reverse ++
      (liftTel nt 0 ds).reverse).length = xs.length + nf := by simp [ds, nf]
  have e3 : p + xs.length + nt + (nf - p) = xs.length + nf + nt := by omega
  have H := motiveApp_hasType (decl := decl) (envC := envC)
    ((liftTel (nf - p) 0 (liftTel nt p (xs.map decl.toRec))).reverse ++ (liftTel nt 0 ds).reverse)
    hjt (as0 := is.map fun e => (e.liftN nt (p + xs.length)).liftN (nf - p) xs.length)
    (m := appN (.bvar (xs.length + (c.fields.length - 1 - p))) (bvarsFrom 0 xs.length)) ?_ ?_
  · obtain ⟨u, hu⟩ := elimSort_eq (decl := decl)
    rw [hu, e1] at H
    unfold ihType
    rw [List.append_assoc]
    refine VEnv.TelWF.isType_forallTel hX ⟨u, ?_⟩
    simp only [List.length_map, List.append_assoc] at H ⊢
    rw [← map_toRec_lift2] at H
    simpa [List.map_map, Function.comp_def, Nat.add_comm p xs.length] using H
  · rw [e1]; simp only [List.append_assoc]
    rw [e3, map_toRec_lift2] at has
    simpa [List.map_map, Function.comp_def] using has
  · rw [e1]; simp only [List.append_assoc]
    simp only [Nat.not_lt_zero, ↓reduceIte] at hm
    rw [e3] at hm
    simpa [List.map_map, Function.comp_def] using hm

theorem ctor_type_mem {d c} (hdc : (d, c) ∈ decl.ctors) : ∃ t, decl.types[d]? = some t := by
  simp only [ctors, List.mem_flatMap, List.mem_map] at hdc
  obtain ⟨⟨t, d'⟩, hm, c', _, he⟩ := hdc
  cases he
  exact ⟨t, List.mk_mem_zipIdx_iff_getElem?.1 hm⟩

/-- A minor premise's type is a type, over the motives and the parameters. -/
theorem minorType_isType (hT : env.addConstList decl.typeConstants = some envT)
    {envC : VEnv} (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) {d c} (hdc : (d, c) ∈ decl.ctors) :
    envC.IsType decl.recUvars (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      (decl.minorType d c) := by
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  obtain ⟨hfs, hret, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs hret
  obtain ⟨t, hdt⟩ := ctor_type_mem hdc
  have hI : decl.indicesOf d = t.indices := by simp [indicesOf, hdt]
  rw [hI] at hret
  let nt := decl.ntypes
  let nf := c.fields.length
  let ds := c.fields.map fun f => decl.toRec f.type
  let P := (decl.params.map decl.toRec).reverse
  let Mo := decl.motives.reverse
  let rs := recFields c.fields
  let ihs := indepTel 0 (rs.map (decl.ihType nf))
  have hctx : ((c.fields.map (·.type)).reverse ++ decl.params.reverse).map decl.toRec = ds.reverse ++ P := by
    simp [ds, P, List.map_reverse, List.map_map, Function.comp_def]
  -- the fields
  have hds0 : envC.TelWF decl.recUvars P ds := by
    have := TelWF.toRec (decl := decl) ((VEnv.TelWF.ofFields hfs).mono hle)
    simpa [ds, P, List.map_reverse, List.map_map, Function.comp_def] using this
  have W0 : Ctx.LiftN nt 0 P (Mo ++ P) := .zero Mo (by simp [Mo, nt, motives_length])
  have hF := VEnv.TelWF.weakN henvC W0 hds0
  -- the inductive hypotheses
  have hIh : envC.TelWF decl.recUvars ((liftTel nt 0 ds).reverse ++ (Mo ++ P)) ihs := by
    have := VEnv.TelWF.indepTel henvC (U := decl.recUvars) (Θ := [])
      (Γ := (liftTel nt 0 ds).reverse ++ (Mo ++ P)) (Ms := rs.map (decl.ihType nf)) ?_
    · simpa [ihs] using this
    · intro M hM
      obtain ⟨rf, hrf, rfl⟩ := List.mem_map.1 hM
      have := ihType_isType hT hC henvC hdecl hdc hrf
      simpa [List.append_assoc] using this
  -- the conclusion
  have hr : ihs.length = rs.length := by simp [ihs]
  have W1 : Ctx.LiftN nt nf (ds.reverse ++ P) ((liftTel nt 0 ds).reverse ++ (Mo ++ P)) := by
    have := Ctx.LiftN.tel W0 ds; simpa [ds, nf] using this
  have W2 : Ctx.LiftN rs.length 0 ((liftTel nt 0 ds).reverse ++ (Mo ++ P))
      (ihs.reverse ++ ((liftTel nt 0 ds).reverse ++ (Mo ++ P))) := .zero _ (by simp [hr])
  have e1 : (ihs.reverse ++ (liftTel nt 0 ds).reverse).length = rs.length + nf := by
    simp [hr, ds, nf]
  have H := motiveApp_hasType (decl := decl) (envC := envC) (ihs.reverse ++ (liftTel nt 0 ds).reverse)
    hdt (as0 := c.ret.map fun e => (e.liftN nt nf).liftN rs.length)
    (m := decl.toRec (decl.ctorApp d c (rs.length + nf + nt) (bvarsFrom rs.length nf))) ?_ ?_
  · obtain ⟨u, hu⟩ := elimSort_eq (decl := decl)
    rw [hu, e1] at H
    unfold minorType
    refine VEnv.TelWF.isType_forallTel hF (VEnv.TelWF.isType_forallTel hIh ⟨u, ?_⟩)
    simp only [List.append_assoc] at H
    rw [← map_toRec_lift2, show rs.length + nf + (nt - 1 - d) = rs.length + nf + (nt - 1 - d) from rfl] at H
    simpa [ihs, rs, nf, nt, List.map_map, Function.comp_def, toRec_liftN] using H
  · rw [e1]; simp only [List.append_assoc]
    have h1 := ArgsWF.toRec (decl := decl) (hret.mono hle)
    rw [hctx, toRec_liftTel] at h1
    have h2 := (h1.weakN henvC W1).weakN henvC W2
    rw [liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega),
      liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega), map_toRec_lift2] at h2
    rw [show rs.length + nf + nt = nf + nt + rs.length by omega]
    exact h2
  · rw [e1]; simp only [List.append_assoc]
    have h1 := toRec_hasType (decl := decl) (ctorApp_hasType hT hC henvC hdecl hdc)
    rw [hctx] at h1
    have h2 := (h1.weakN henvC W1).weakN henvC W2
    rw [← toRec_liftN, ← toRec_liftN, ← toRec_liftN, ← toRec_liftN,
      liftN_ctorApp (Nat.le_refl _), liftN_ctorApp (Nat.zero_le _),
      liftN_typeApp (Nat.le_refl _), liftN_typeApp (Nat.zero_le _),
      map_liftN_bvarsFrom_ge (k := nf) _ (by omega), map_liftN_bvarsFrom_le (Nat.le_refl 0)] at h2
    rw [show rs.length + nf + nt = nf + nt + rs.length by omega]
    simpa [List.map_map, Function.comp_def] using h2

theorem minors_length : decl.minors.length = decl.nminors := by simp [minors, nminors]

theorem map_toRec_bvarsFrom (k n : Nat) : (bvarsFrom k n).map decl.toRec = bvarsFrom k n :=
  map_instL_bvarsFrom ..

/-- The minor premises form a telescope over the motives and the parameters. -/
theorem minors_telWF (hT : env.addConstList decl.typeConstants = some envT)
    {envC : VEnv} (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) :
    envC.TelWF decl.recUvars (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
      decl.minors := by
  have := VEnv.TelWF.indepTel henvC (U := decl.recUvars) (Θ := [])
    (Γ := decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)
    (Ms := decl.ctors.map fun (d, c) => decl.minorType d c) ?_
  · simpa [minors] using this
  · intro M hM
    obtain ⟨⟨d, c⟩, hdc, rfl⟩ := List.mem_map.1 hM
    exact minorType_isType hT hC henvC hdecl hdc

/-- A recursor's type is a type. -/
theorem recType_isType (hT : env.addConstList decl.typeConstants = some envT) (henvT : envT.Ordered)
    {envC : VEnv} (hC : envT.addConstList decl.ctorConstants = some envC) (henvC : envC.Ordered)
    (hdecl : decl.WF env) {d t} (hdt : decl.types[d]? = some t) :
    envC.IsType decl.recUvars [] (decl.recType d) := by
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  have ht : t ∈ decl.types := List.mem_of_getElem? hdt
  obtain ⟨_, _, hidx, _⟩ := hdecl.type ht
  have hI : decl.indicesOf d = t.indices := by simp [indicesOf, hdt]
  let nt := decl.ntypes
  let nm := decl.nminors
  let P := (decl.params.map decl.toRec).reverse
  let Mo := decl.motives.reverse
  let Mi := decl.minors.reverse
  let is := t.indices.map decl.toRec
  let ni := is.length
  -- the telescopes
  have hP : envC.TelWF decl.recUvars [] (decl.params.map decl.toRec) := by
    simpa using TelWF.toRec (decl := decl) ((hdecl.params.mono hleT).mono hle)
  have hMo : envC.TelWF decl.recUvars P decl.motives :=
    (motives_telWF hT henvT hdecl).mono hle
  have hMi : envC.TelWF decl.recUvars (Mo ++ P) decl.minors := minors_telWF hT hC henvC hdecl
  have his0 : envC.TelWF decl.recUvars P is := by
    have := TelWF.toRec (decl := decl) ((hidx.mono hleT).mono hle)
    simpa [P, is, List.map_reverse] using this
  have W0 : Ctx.LiftN (nt + nm) 0 P (Mi ++ (Mo ++ P)) := by
    have := Ctx.LiftN.zero (n := nt + nm) (Γ := P) (Mi ++ Mo)
      (by simp [Mi, Mo, nm, motives_length, minors_length, Nat.add_comm, nt])
    simpa [List.append_assoc] using this
  have his := VEnv.TelWF.weakN henvC W0 his0
  -- the major premise
  have hA0 := toRec_hasType (decl := decl) ((typeApp_hasType hT henvT hdecl hdt).mono hle)
  rw [List.map_append, List.map_reverse, List.map_reverse] at hA0
  have W1 : Ctx.LiftN (nt + nm) ni (is.reverse ++ P) ((liftTel (nt + nm) 0 is).reverse ++ (Mi ++ (Mo ++ P))) := by
    have := Ctx.LiftN.tel W0 is; simpa [ni] using this
  have hA := hA0.weakN henvC W1
  have hni : ni = t.indices.length := by simp [ni, is]
  rw [hni] at hA
  rw [← toRec_liftN, liftN_typeApp (Nat.le_refl _),
    map_liftN_bvarsFrom_ge (k := t.indices.length) _ (by simp)] at hA
  -- the conclusion
  have hargs0 := (VEnv.TelWF.argsWF_bvars his).weakN henvC
    (Ctx.LiftN.zero (n := 1) [decl.toRec (decl.typeApp d (t.indices.length + (nt + nm))
      (bvarsFrom 0 t.indices.length))] rfl)
  rw [liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega),
    liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega),
    map_liftN_bvarsFrom_le (Nat.le_refl 0)] at hargs0
  have H := motiveApp_hasType (decl := decl) (envC := envC)
    ([decl.toRec (decl.typeApp d (t.indices.length + (nt + nm)) (bvarsFrom 0 t.indices.length))] ++
      (liftTel (nt + nm) 0 is).reverse ++ Mi) hdt (as0 := bvarsFrom 1 ni) (m := .bvar 0) ?_ ?_
  · obtain ⟨u, hu⟩ := elimSort_eq (decl := decl)
    rw [hu] at H
    unfold recType
    simp only [hI]
    refine VEnv.TelWF.isType_forallTel hP (VEnv.TelWF.isType_forallTel (by simpa using hMo)
      (VEnv.TelWF.isType_forallTel (by simpa [P, Mo] using hMi) (VEnv.TelWF.isType_forallTel
        (by simpa [Mi, Mo, P, List.append_assoc] using his) ?_)))
    refine VEnv.IsType.forallE ⟨t.level.inst decl.blockLevels, ?_⟩ ⟨u, ?_⟩
    · simpa [ni, is, Mi, Mo, P, nm, nt, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc, toRec, VExpr.instL, VExpr.liftN] using hA
    · simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse,
        length_liftTel] at H
      simpa [ni, is, Mi, Mo, P, nm, nt, List.append_assoc, map_toRec_bvarsFrom, minors_length,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using H
  · simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      List.length_reverse, length_liftTel, map_toRec_bvarsFrom] at hargs0 ⊢
    have e : 0 + 1 + (is.length + Mi.length) + decl.ntypes = nt + nm + (is.length + 1) := by
      simp only [Mi, List.length_reverse, minors_length, nt, nm]; omega
    rw [e]
    simpa [ni, is] using hargs0
  · have hb := VEnv.HasType.bvar (env := envC) (U := decl.recUvars)
      (Lookup.zero (ty := decl.toRec (decl.typeApp d (t.indices.length + (nt + nm))
        (bvarsFrom 0 t.indices.length)))
        (Γ := (liftTel (nt + nm) 0 is).reverse ++ (Mi ++ (Mo ++ P))))
    simp only [VExpr.lift] at hb
    rw [← toRec_liftN, liftN_typeApp (Nat.zero_le _), map_liftN_bvarsFrom_le (Nat.le_refl 0)] at hb
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      List.length_reverse, length_liftTel] at hb ⊢
    have e : 0 + 1 + (is.length + Mi.length) + decl.ntypes = t.indices.length + (nt + nm) + 1 := by
      simp only [Mi, List.length_reverse, minors_length, nt, nm, is, List.length_map]; omega
    rw [e]
    simpa [ni, is] using hb

end VInductDecl
end Lean4Lean
