module

public import Lean4Lean.Theory.Typing.Recursor

@[expose] public section

/-!
# Typing the computation rules and η rules of an inductive block

A recursor applied to the parameters, motives and minor premises, to indices typed against its
type former's indices and to a value of the type former at them, is its motive applied to the
same. The two sides of each computation rule, and of each η rule, have the rule's type.
-/

namespace Lean4Lean
open VExpr

namespace VInductDecl
variable {decl : VInductDecl} {env envT envC envR : VEnv}

/-- A recursor has its generated type. -/
theorem recConst_hasType (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (hdecl : decl.WF env) {j t} (hj : decl.types[j]? = some t) {Γ : List VExpr} :
    envR.HasType decl.recUvars Γ (decl.recConst j) (decl.recType j) := by
  have hjlt : j < decl.ntypes := by
    have := (List.getElem?_eq_some_iff.1 hj).1; simpa [ntypes] using this
  have hmem : (decl.recNameOf j, (⟨decl.recUvars, decl.recType j⟩ : VConstant)) ∈
      decl.recConstants := List.mem_map.2 ⟨j, List.mem_range.2 hjlt, rfl⟩
  have hc := VEnv.addConstList_mem hR _ hmem
  obtain ⟨_, hty⟩ := recType_isType hT henvT hC henvC hdecl hj
  have hlw := (hty.levelWF ⟨⟩).1
  have := VEnv.HasType.const (env := envR) (Γ := Γ) (U := decl.recUvars) hc VLevel.params_wf
    (by simp [VLevel.params])
  unfold recConst
  rwa [hlw.instL_id] at this

theorem recHead_eq (nf n j : Nat) : decl.recHead nf n j =
    appN (decl.recConst j) (bvarsFrom (n + nf) (decl.nparams + decl.ntypes + decl.nminors)) := by
  unfold recHead
  dsimp only
  rw [bvarsFrom_add, bvarsFrom_add, List.append_assoc]

/-- A recursor applied to the parameters, motives and minor premises bound below `Θ`, to indices
typed against its type former's indices and to a value of the type former at them, is its
motive applied to the same. -/
theorem recApp_hasType (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) (Θ : List VExpr) {j t}
    (hj : decl.types[j]? = some t) {as0 : List VExpr} {m : VExpr}
    (has : envR.ArgsWF decl.recUvars
      (Θ ++ (decl.minors.reverse ++ (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)))
      (as0.map decl.toRec)
      (liftTel (decl.ntypes + decl.nminors + Θ.length) 0 (t.indices.map decl.toRec)))
    (hm : envR.HasType decl.recUvars
      (Θ ++ (decl.minors.reverse ++ (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)))
      m (decl.toRec (decl.typeApp j (decl.nminors + decl.ntypes + Θ.length) as0))) :
    envR.HasType decl.recUvars
      (Θ ++ (decl.minors.reverse ++ (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)))
      (.app (appN (appN (decl.recConst j)
        (bvarsFrom Θ.length (decl.nparams + decl.ntypes + decl.nminors))) (as0.map decl.toRec)) m)
      (.app (appN (.bvar (Θ.length + decl.nminors + (decl.ntypes - 1 - j))) (as0.map decl.toRec)) m) := by
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  have hleR : envC ≤ envR := VEnv.addConstList_le hR
  have hI : decl.indicesOf j = t.indices := by simp [indicesOf, hj]
  have hrec := recConst_hasType hT henvT hC henvC hR hdecl hj (Γ := [])
  unfold recType at hrec
  simp only [hI] at hrec
  rw [← forallTel_append, ← forallTel_append] at hrec
  -- the parameter, motive and minor premise telescope
  have hP : envR.TelWF decl.recUvars [] (decl.params.map decl.toRec) := by
    simpa using TelWF.toRec (decl := decl) (((hdecl.params.mono hleT).mono hle).mono hleR)
  have hMo := ((motives_telWF hT henvT hdecl).mono hle).mono hleR
  have hMi := (minors_telWF hT hC henvC hdecl).mono hleR
  have htel : envR.TelWF decl.recUvars [] (decl.params.map decl.toRec ++ decl.motives ++ decl.minors) :=
    VEnv.TelWF.append.2 ⟨VEnv.TelWF.append.2 ⟨hP, by simpa using hMo⟩, by simpa using hMi⟩
  have h1 := hrec.appN_bvars henvR htel
  have h2 := h1.weakN henvR (Ctx.LiftN.zero (n := Θ.length) (Γ := _) Θ rfl)
  simp only [liftN_appN, List.length_append, List.length_map, motives_length,
    minors_length, List.reverse_append, List.append_nil, List.append_assoc] at h2
  rw [map_liftN_bvarsFrom_le (Nat.zero_le _), Nat.zero_add, liftN_forallTel] at h2
  simp only [recConst, liftN, length_liftTel, List.length_map] at h2
  rw [liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega), Nat.zero_add,
    ← forallTel_snoc] at h2
  have hlen : as0.length = t.indices.length := by simpa using has.length_eq
  -- the major premise's type, after the indices
  have hm' : envR.HasType decl.recUvars
      (Θ ++ (decl.minors.reverse ++ (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)))
      m (substArgs (liftN Θ.length (decl.toRec (decl.typeApp j
        (t.indices.length + decl.nminors + decl.ntypes) (bvarsFrom 0 t.indices.length)))
        t.indices.length) (as0.map decl.toRec)) := by
    unfold toRec
    rw [← instL_liftN, liftN_typeApp (by omega),
      map_liftN_bvarsFrom_ge (k := t.indices.length) _ (by omega), ← instL_substArgs, ← hlen,
      show as0.length + decl.nminors + decl.ntypes + Θ.length =
        as0.length + (decl.nminors + decl.ntypes + Θ.length) by omega, substArgs_typeApp]
    exact hm
  have h3 := h2.appN_of_args (has.snoc hm')
  rw [appN_append] at h3
  simp only [appN, liftN_appN, liftN, liftVar, substArgs_app, substArgs_appN] at h3
  rw [map_liftN_bvarsFrom_ge (k := t.indices.length + 1) _ (by omega)] at h3
  simp only [show ¬ (1 + t.indices.length + decl.nminors + (decl.ntypes - 1 - j) <
      t.indices.length + 1) by omega, ↓reduceIte, show (0 < t.indices.length + 1) from by omega] at h3
  rw [substArgs_bvar_ge _ (by simp; omega), substArgs_bvar_lt _ (by simp)] at h3
  have hpre := map_substArgs_bvarsFrom_prefix (as0.map decl.toRec) [m]
  simp only [List.length_map, List.length_cons, List.length_nil, hlen] at hpre
  rw [hpre] at h3
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hlen] at h3
  rw [show Θ.length + (1 + t.indices.length + decl.nminors + (decl.ntypes - 1 - j)) -
      (t.indices.length + 1) = Θ.length + decl.nminors + (decl.ntypes - 1 - j) by omega] at h3
  have hlast : (List.map decl.toRec as0 ++ [m])[t.indices.length]'(by simp [hlen]) = m := by
    rw [List.getElem_append_right (by simp [hlen])]; simp [hlen]
  simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.sub_zero] at h3
  rw [hlast] at h3
  simpa [recConst, nparams, Nat.add_assoc] using h3

theorem lift3 (e : VExpr) {nm nt nf p nx : Nat} (hp : p ≤ nf) :
    liftN nm (liftN (nf - p) (liftN nt e (nx + p)) nx) (nf + nx) =
      liftN (nf - p) (liftN (nt + nm) e (nx + p)) nx := by
  have h1 := liftN'_comm (liftN nt e (nx + p)) nm (nf - p) (nx + p) nx (by omega)
  rw [show nf - p + (nx + p) = nf + nx by omega] at h1
  rw [← h1, liftN'_liftN' (Nat.le_refl _) (by omega)]

/-- The recursive call on a recursive field has the field's inductive hypothesis type, over the
fields, minor premises, motives and parameters of a computation rule. -/
theorem ihValue_hasType (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {d c} (hdc : (d, c) ∈ decl.ctors) {rf}
    (hrf : rf ∈ recFields c.fields) :
    envR.HasType decl.recUvars
      ((liftTel (decl.ntypes + decl.nminors) 0 (c.fields.map fun f => decl.toRec f.type)).reverse ++
        (decl.minors.reverse ++ (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)))
      (decl.ihValue c.fields.length rf)
      ((decl.ihType c.fields.length rf).liftN decl.nminors c.fields.length) := by
  obtain ⟨p, xs, j, is⟩ := rf
  obtain ⟨hp, hk⟩ := mem_recFields hrf
  dsimp only at hp hk
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  have hleR : envC ≤ envR := VEnv.addConstList_le hR
  obtain ⟨hfs, -, -, -⟩ := hdecl.ctor hT hdc
  have hf := ((hfs.mono hle).mono hleR).get p hp
  unfold VField.WF at hf
  rw [hk] at hf
  obtain ⟨-, -, -, hj, hxs, hargs, -, -, hdef⟩ := hf
  dsimp only at hxs hargs hdef
  let nt := decl.ntypes
  let nm := decl.nminors
  let nf := c.fields.length
  let ds := c.fields.map fun f => decl.toRec f.type
  let P := (decl.params.map decl.toRec).reverse
  let G := decl.minors.reverse ++ (decl.motives.reverse ++ P)
  have hpl : (((c.fields.take p).map (·.type)).reverse ++ decl.params.reverse).length
      - decl.nparams = p := by
    simp [nparams, List.length_take, Nat.min_eq_left (Nat.le_of_lt hp)]
  rw [hpl] at hargs hdef
  obtain ⟨t, hjt⟩ : ∃ t, decl.types[j]? = some t :=
    ⟨decl.types[j], List.getElem?_eq_getElem (by simpa [ntypes] using hj)⟩
  have hI : decl.indicesOf j = t.indices := by simp [indicesOf, hjt]
  rw [hI] at hargs
  have hGp0 : (((c.fields.take p).map (·.type)).reverse ++ decl.params.reverse).map decl.toRec
      = (ds.take p).reverse ++ P := by
    simp [ds, P, List.map_reverse, List.map_take, List.map_map, Function.comp_def]
  have hdsl : (ds.take p).length = p := by simp [ds, Nat.min_eq_left (Nat.le_of_lt hp)]
  have hG : (decl.minors.reverse ++ decl.motives.reverse).length = nt + nm := by
    simp [minors_length, motives_length, nt, nm, Nat.add_comm]
  have W1 : Ctx.LiftN (nt + nm) p ((ds.take p).reverse ++ P)
      ((liftTel (nt + nm) 0 (ds.take p)).reverse ++ G) := by
    have := Ctx.LiftN.tel (Ctx.LiftN.zero (n := nt + nm) (Γ := P)
      (decl.minors.reverse ++ decl.motives.reverse) hG) (ds.take p)
    rw [hdsl, Nat.zero_add, List.append_assoc] at this; exact this
  have hsplit : (liftTel (nt + nm) 0 ds).reverse ++ G =
      (liftTel (nt + nm) p (ds.drop p)).reverse ++ ((liftTel (nt + nm) 0 (ds.take p)).reverse ++ G) := by
    conv => lhs; rw [← List.take_append_drop p ds]
    rw [liftTel_append, Nat.zero_add, hdsl, List.reverse_append, List.append_assoc]
  have W2 : Ctx.LiftN (nf - p) 0 ((liftTel (nt + nm) 0 (ds.take p)).reverse ++ G)
      ((liftTel (nt + nm) 0 ds).reverse ++ G) := by
    rw [hsplit]; exact .zero _ (by simp [ds, nf])
  -- the binders of the value
  have hxs' := TelWF.toRec (decl := decl) hxs
  rw [hGp0] at hxs'
  have hX := VEnv.TelWF.weakN henvR W2 (VEnv.TelWF.weakN henvR W1 hxs')
  -- the indices of the recursive call
  have W3 := Ctx.LiftN.tel W1 (xs.map decl.toRec)
  have W4 := Ctx.LiftN.tel W2 (liftTel (nt + nm) p (xs.map decl.toRec))
  have hargs' := ArgsWF.toRec (decl := decl) hargs
  rw [List.map_append, List.map_reverse, hGp0, toRec_liftTel] at hargs'
  have has := (hargs'.weakN henvR W3).weakN henvR W4
  simp only [List.length_map, length_liftTel, Nat.zero_add] at has
  rw [liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega),
    liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega), map_toRec_lift2] at has
  -- the field applied to the binders
  have hL := Lookup.tel (liftTel (nt + nm) 0 ds) (Γ := G) p (by simpa [ds] using hp)
  simp only [getElem_liftTel, length_liftTel] at hL
  have hfv := VEnv.HasType.bvar (env := envR) (U := decl.recUvars) hL
  have hdef' := (((IsDefEq.toRec (decl := decl) hdef).weakN henvR (by rw [hGp0]; exact W1)).weakN
    henvR W2)
  have hds : ds[p]'(by simpa [ds] using hp) = decl.toRec c.fields[p].type := by simp [ds]
  have hdsl2 : ds.length = nf := by simp [ds, nf]
  rw [hds, Nat.zero_add] at hfv
  simp only [hdsl2] at hfv
  have hfv' := hdef'.defeq hfv
  rw [toRec_forallTel, liftN_forallTel, liftN_forallTel, Nat.zero_add] at hfv'
  have hm := hfv'.appN_bvars henvR hX
  simp only [length_liftTel, List.length_map, liftN, liftVar] at hm
  rw [← toRec_liftN, ← toRec_liftN, liftN_typeApp (Nat.le_refl _),
    liftN_typeApp (by omega)] at hm
  simp only [Nat.not_lt_zero, ↓reduceIte, List.map_map] at hm
  -- the recursive call
  have hΘ : ((liftTel (nf - p) 0 (liftTel (nt + nm) p (xs.map decl.toRec))).reverse ++
      (liftTel (nt + nm) 0 ds).reverse).length = xs.length + nf := by simp [ds, nf]
  have H := recApp_hasType hT henvT hC henvC hR henvR hdecl
    ((liftTel (nf - p) 0 (liftTel (nt + nm) p (xs.map decl.toRec))).reverse ++
      (liftTel (nt + nm) 0 ds).reverse)
    hjt (as0 := is.map fun e => (e.liftN (nt + nm) (p + xs.length)).liftN (nf - p) xs.length)
    (m := appN (.bvar (xs.length + (nf - 1 - p))) (bvarsFrom 0 xs.length)) ?_ ?_
  · rw [hΘ] at H
    unfold ihValue ihType
    dsimp only
    rw [liftN_forallTel]
    have hc := liftTel_liftTel_comm nm (nf - p) p 0 (liftTel nt p (xs.map decl.toRec)) (Nat.zero_le _)
    rw [show p + (nf - p) = nf by omega, liftTel_liftTel _ (Nat.le_refl _) (by omega)] at hc
    simp only [List.length_map, length_liftTel] at hc ⊢
    rw [hc, recHead_eq]
    refine VEnv.TelWF.hasType_lamTel hX ?_
    simp only [List.append_assoc] at H
    simp only [liftN, liftN_appN, liftVar, List.map_map, Function.comp_def,
      map_liftN_bvarsFrom_ge (k := c.fields.length + xs.length) _ (by omega : 0 + xs.length ≤ _)]
    have hlt1 : xs.length + (c.fields.length - 1 - p) < c.fields.length + xs.length := by omega
    have hlt2 : ¬ (xs.length + c.fields.length + (decl.ntypes - 1 - j) <
        c.fields.length + xs.length) := by omega
    simp only [hlt1, hlt2, ↓reduceIte]
    have e1 : List.map decl.toRec (List.map (fun e => liftN (nf - p) (liftN (nt + nm) e
        (p + xs.length)) xs.length) is) = List.map (fun x => liftN (c.fields.length - p)
        (liftN (decl.ntypes + decl.nminors) (decl.toRec x) (xs.length + p)) xs.length) is := by
      simp only [List.map_map]; apply List.map_congr_left; intro x _
      simp only [Function.comp, toRec_liftN, nf, nt, nm, Nat.add_comm p xs.length]
    have e3 : List.map (fun x => liftN decl.nminors (liftN (c.fields.length - p)
        (liftN decl.ntypes (decl.toRec x) (xs.length + p)) xs.length) (c.fields.length + xs.length)) is
        = List.map (fun x => liftN (c.fields.length - p)
          (liftN (decl.ntypes + decl.nminors) (decl.toRec x) (xs.length + p)) xs.length) is := by
      apply List.map_congr_left; intro x _; exact lift3 _ (Nat.le_of_lt hp)
    rw [e1, show xs.length + nf + decl.nminors + (decl.ntypes - 1 - j) =
      decl.nminors + (xs.length + c.fields.length + (decl.ntypes - 1 - j)) by simp only [nf]; omega] at H
    rw [e3]; exact H
  · rw [hΘ]; simp only [List.append_assoc]
    rw [show p + xs.length + (nt + nm) + (nf - p) = decl.ntypes + decl.nminors +
      (xs.length + nf) by simp only [nt, nm]; omega] at has
    exact has
  · rw [hΘ]; simp only [List.append_assoc]
    rw [show p + xs.length + (nt + nm) + (nf - p) = decl.nminors + decl.ntypes +
      (xs.length + nf) by simp only [nt, nm]; omega] at hm
    simpa [Function.comp_def] using hm

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [forall₂_length h]

theorem forall₂_map_of_forall {α β γ : Type} {f : α → β} {g : α → γ} {R : β → γ → Prop} :
    ∀ l : List α, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons (h x (.head _)) (forall₂_map_of_forall l fun y hy => h y (.tail _ hy))

theorem ctors_getElem {m d c} (h : decl.ctors[m]? = some (d, c)) :
    decl.minors[m]? = some ((decl.minorType d c).liftN m) := by
  have hm : m < decl.ctors.length := (List.getElem?_eq_some_iff.1 h).1
  have hc : decl.ctors[m] = (d, c) := (List.getElem?_eq_some_iff.1 h).2
  rw [List.getElem?_eq_getElem (by simpa [minors_length, nminors] using hm)]
  simp [minors, getElem_indepTel, hc]

/-- The conclusion of a minor premise, lifted over the other minor premises and with the
inductive hypotheses' values substituted, is the conclusion of the computation rule. -/
theorem minorConcl_subst (d : Nat) (c : VConstructor) (ihv : List VExpr)
    (hl : ihv.length = (recFields c.fields).length) :
    substArgs ((VExpr.app (appN (.bvar ((recFields c.fields).length + c.fields.length +
        (decl.ntypes - 1 - d))) ((c.ret.map decl.toRec).map fun e =>
          (e.liftN decl.ntypes c.fields.length).liftN (recFields c.fields).length))
      (decl.toRec (decl.ctorApp d c ((recFields c.fields).length + c.fields.length + decl.ntypes)
        (bvarsFrom (recFields c.fields).length c.fields.length)))).liftN decl.nminors
        (c.fields.length + (recFields c.fields).length)) ihv =
    .app (appN (.bvar (c.fields.length + decl.nminors + (decl.ntypes - 1 - d))) (decl.ruleRet c))
      (decl.ruleCtorApp d c) := by
  generalize hr : (recFields c.fields).length = r at hl
  generalize hnf : c.fields.length = nf
  simp only [liftN, liftN_appN, liftVar, substArgs_app, substArgs_appN]
  rw [ite_eq_right (by omega), substArgs_bvar_ge _ (by omega)]
  congr 2
  · congr 1; omega
  · unfold ruleRet
    simp only [List.map_map, Function.comp_def, hnf]
    apply List.map_congr_left; intro e _
    rw [show nf + r = r + nf by omega, ← liftN'_comm _ _ _ _ _ (Nat.zero_le _), ← hl,
      substArgs_liftN_self, liftN'_liftN' (Nat.le_refl _) (by omega)]
  · unfold ruleCtorApp
    dsimp only
    rw [hnf, ← toRec_liftN, liftN_ctorApp (by omega), map_liftN_bvarsFrom_ge (k := nf + r) _ (by omega),
      show r + nf + decl.ntypes + decl.nminors = (nf + decl.nminors + decl.ntypes) + r by omega,
      show bvarsFrom r nf = (bvarsFrom 0 nf).map (·.liftN r) by
        rw [map_liftN_bvarsFrom_le (Nat.le_refl 0)]; simp,
      ← liftN_ctorApp (Nat.zero_le _), toRec_liftN, ← hl, substArgs_liftN_self]

/-- The binders of a computation rule form a telescope, and under them both sides have the
rule's type. -/
theorem iotaRule_parts (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {m d c}
    (hmdc : decl.ctors[m]? = some (d, c)) :
    envR.TelWF decl.recUvars [] (decl.ruleBinders c) ∧
    envR.HasType decl.recUvars (decl.ruleBinders c).reverse
      (.app (appN (decl.recHead c.fields.length 0 d) (decl.ruleRet c)) (decl.ruleCtorApp d c))
      (.app (appN (.bvar (c.fields.length + decl.nminors + (decl.ntypes - 1 - d))) (decl.ruleRet c))
        (decl.ruleCtorApp d c)) ∧
    envR.HasType decl.recUvars (decl.ruleBinders c).reverse
      (appN (.bvar (c.fields.length + (decl.nminors - 1 - m)))
        (bvarsFrom 0 c.fields.length ++ (recFields c.fields).map (decl.ihValue c.fields.length)))
      (.app (appN (.bvar (c.fields.length + decl.nminors + (decl.ntypes - 1 - d))) (decl.ruleRet c))
        (decl.ruleCtorApp d c)) := by
  have hdc : (d, c) ∈ decl.ctors := List.mem_of_getElem? hmdc
  have hmlt : m < decl.nminors := by
    have := (List.getElem?_eq_some_iff.1 hmdc).1; simpa [nminors] using this
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  have hleR : envC ≤ envR := VEnv.addConstList_le hR
  obtain ⟨hfs, hret, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs hret
  obtain ⟨t, hdt⟩ := ctor_type_mem hdc
  have hI : decl.indicesOf d = t.indices := by simp [indicesOf, hdt]
  rw [hI] at hret
  let nt := decl.ntypes
  let nm := decl.nminors
  let nf := c.fields.length
  let ds := c.fields.map fun f => decl.toRec f.type
  let P := (decl.params.map decl.toRec).reverse
  let G := decl.minors.reverse ++ (decl.motives.reverse ++ P)
  let F := (liftTel (nt + nm) 0 ds).reverse
  have hG : (decl.minors.reverse ++ decl.motives.reverse).length = nt + nm := by
    simp [minors_length, motives_length, nt, nm, Nat.add_comm]
  have W0 : Ctx.LiftN (nt + nm) 0 P G := by
    have := Ctx.LiftN.zero (n := nt + nm) (Γ := P) (decl.minors.reverse ++ decl.motives.reverse) hG
    simpa [G, List.append_assoc] using this
  have W1 : Ctx.LiftN (nt + nm) nf (ds.reverse ++ P) (F ++ G) := by
    have := Ctx.LiftN.tel W0 ds; simpa [ds, nf, F] using this
  have hctx : ((c.fields.map (·.type)).reverse ++ decl.params.reverse).map decl.toRec = ds.reverse ++ P := by
    simp [ds, P, List.map_reverse, List.map_map, Function.comp_def]
  -- the binders
  have hP : envR.TelWF decl.recUvars [] (decl.params.map decl.toRec) := by
    simpa using TelWF.toRec (decl := decl) (((hdecl.params.mono hleT).mono hle).mono hleR)
  have hMo := ((motives_telWF hT henvT hdecl).mono hle).mono hleR
  have hMi := (minors_telWF hT hC henvC hdecl).mono hleR
  have hds0 : envR.TelWF decl.recUvars P ds := by
    have := TelWF.toRec (decl := decl) (((VEnv.TelWF.ofFields hfs).mono hle).mono hleR)
    simpa [ds, P, List.map_reverse, List.map_map, Function.comp_def] using this
  have hF := VEnv.TelWF.weakN henvR W0 hds0
  have htel : envR.TelWF decl.recUvars [] (decl.ruleBinders c) := by
    unfold ruleBinders
    refine VEnv.TelWF.append.2 ⟨VEnv.TelWF.append.2 ⟨VEnv.TelWF.append.2 ⟨hP, by simpa using hMo⟩,
      by simpa using hMi⟩, ?_⟩
    simpa [G, P, List.append_assoc] using hF
  have hbs : (decl.ruleBinders c).reverse ++ [] = F ++ G := by
    simp [ruleBinders, F, G, P, ds, nt, nm, List.append_assoc]
  have hFl : F.length = nf := by simp [F, ds, nf]
  -- the left side
  have hrr : decl.ruleRet c = (c.ret.map fun e => e.liftN (nt + nm) nf).map decl.toRec := by
    simp [ruleRet, List.map_map, Function.comp_def, toRec_liftN, nt, nm, nf]
  have hlhs : envR.HasType decl.recUvars (F ++ G)
      (.app (appN (decl.recHead nf 0 d) (decl.ruleRet c)) (decl.ruleCtorApp d c))
      (.app (appN (.bvar (nf + nm + (nt - 1 - d))) (decl.ruleRet c)) (decl.ruleCtorApp d c)) := by
    have H := recApp_hasType hT henvT hC henvC hR henvR hdecl F hdt
      (as0 := c.ret.map fun e => e.liftN (nt + nm) nf) (m := decl.ruleCtorApp d c) ?_ ?_
    · rw [recHead_eq, Nat.zero_add, hrr]; rw [hFl] at H; exact H
    · have h1 := ArgsWF.toRec (decl := decl) ((hret.mono hle).mono hleR)
      rw [hctx, toRec_liftTel] at h1
      have h2 := h1.weakN henvR W1
      rw [liftTel_liftTel (k1 := 0) _ (Nat.zero_le _) (by omega)] at h2
      rw [hFl, show decl.ntypes + decl.nminors + nf = nf + (nt + nm) by simp only [nt, nm]; omega]
      simpa [List.map_map, Function.comp_def, toRec_liftN] using h2
    · have h1 := toRec_hasType (decl := decl) ((ctorApp_hasType hT hC henvC hdecl hdc).mono hleR)
      rw [hctx] at h1
      have h2 := h1.weakN henvR W1
      rw [← toRec_liftN, ← toRec_liftN, liftN_ctorApp (Nat.le_refl _), liftN_typeApp (Nat.le_refl _),
        map_liftN_bvarsFrom_ge (k := nf) _ (by omega)] at h2
      rw [hFl, show decl.nminors + decl.ntypes + nf = nf + (nt + nm) by simp only [nt, nm]; omega]
      unfold ruleCtorApp
      dsimp only
      rw [show c.fields.length + decl.nminors + decl.ntypes = nf + (nt + nm) by
        simp only [nt, nm, nf]; omega]
      exact h2
  -- the right side: the minor premise, applied to the fields and the recursive calls
  have hmm : decl.minors[m]'(by simpa [minors_length] using hmlt) = (decl.minorType d c).liftN m := by
    have := ctors_getElem hmdc
    rw [List.getElem?_eq_getElem (by simpa [minors_length] using hmlt)] at this
    exact Option.some.inj this
  have hL := Lookup.tel decl.minors (Γ := decl.motives.reverse ++ P) m
    (by simpa [minors_length] using hmlt)
  rw [hmm, liftN_liftN, minors_length, show m + (decl.nminors - m) = decl.nminors by omega] at hL
  have hv := VEnv.HasType.bvar (env := envR) (U := decl.recUvars) hL
  unfold minorType at hv
  dsimp only at hv
  rw [liftN_forallTel, Nat.zero_add, liftTel_liftTel _ (Nat.le_refl _) (by omega)] at hv
  have h1 := hv.appN_bvars henvR hF
  rw [liftN_forallTel] at h1
  have hli := liftTel_indepTel decl.nminors (c.fields.map fun f => decl.toRec f.type).length 0
    ((recFields c.fields).map (decl.ihType c.fields.length))
  rw [Nat.zero_add] at hli
  simp only [List.length_map, length_liftTel] at h1 hli
  rw [hli] at h1
  have hargs : envR.ArgsWF decl.recUvars (F ++ G)
      ((recFields c.fields).map (decl.ihValue nf))
      (indepTel 0 (((recFields c.fields).map (decl.ihType nf)).map (·.liftN decl.nminors nf))) := by
    refine VEnv.ArgsWF.indep ?_
    rw [List.map_map]
    exact forall₂_map_of_forall _ fun rf hrf => ihValue_hasType hT henvT hC henvC hR henvR hdecl hdc hrf
  have h2 := h1.appN_of_args (by simpa [F, G, P, ds, nt, nm, nf, List.append_assoc] using hargs)
  rw [← appN_append] at h2
  simp only [length_indepTel, List.length_map] at h2
  rw [minorConcl_subst d c _ (by simp)] at h2
  -- assemble
  refine ⟨htel, ?_, ?_⟩
  · rw [show (decl.ruleBinders c).reverse = F ++ G by simpa using hbs]
    exact hlhs
  · rw [show (decl.ruleBinders c).reverse = F ++ G by simpa using hbs]
    simpa [F, G, P, ds, nt, nm, nf, List.append_assoc, liftN, liftVar] using h2

/-- In the context of a computation rule, the fields' variables and the recursive calls on the
recursive fields are arguments for the binders of the constructor's minor premise. -/
theorem iotaRule_minorArgs (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {d c} (hdc : (d, c) ∈ decl.ctors) :
    envR.ArgsWF decl.recUvars (decl.ruleBinders c).reverse
      (bvarsFrom 0 c.fields.length ++ (recFields c.fields).map (decl.ihValue c.fields.length))
      (liftTel c.fields.length 0 (liftTel decl.nminors 0 (decl.minorBinders c))) := by
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hle : envT ≤ envC := VEnv.addConstList_le hC
  have hleR : envC ≤ envR := VEnv.addConstList_le hR
  obtain ⟨hfs, -, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hfs
  have hG : (decl.minors.reverse ++ decl.motives.reverse).length = decl.ntypes + decl.nminors := by
    simp [minors_length, motives_length, Nat.add_comm]
  have W0 : Ctx.LiftN (decl.ntypes + decl.nminors) 0 (decl.params.map decl.toRec).reverse
      (decl.minors.reverse ++ (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)) := by
    have := Ctx.LiftN.zero (n := decl.ntypes + decl.nminors) (Γ := (decl.params.map decl.toRec).reverse)
      (decl.minors.reverse ++ decl.motives.reverse) hG
    simpa [List.append_assoc] using this
  have hds0 : envR.TelWF decl.recUvars (decl.params.map decl.toRec).reverse
      (c.fields.map fun f => decl.toRec f.type) := by
    have := TelWF.toRec (decl := decl) (((VEnv.TelWF.ofFields hfs).mono hle).mono hleR)
    simpa [List.map_reverse, List.map_map, Function.comp_def] using this
  have hF := VEnv.TelWF.weakN henvR W0 hds0
  have hbs : (decl.ruleBinders c).reverse =
      (liftTel (decl.ntypes + decl.nminors) 0 (c.fields.map fun f => decl.toRec f.type)).reverse ++
        (decl.minors.reverse ++ (decl.motives.reverse ++ (decl.params.map decl.toRec).reverse)) := by
    simp [ruleBinders, List.append_assoc]
  have h1 := hF.argsWF_bvars
  simp only [length_liftTel, List.length_map] at h1
  have hargs : envR.ArgsWF decl.recUvars (decl.ruleBinders c).reverse
      ((recFields c.fields).map (decl.ihValue c.fields.length))
      (indepTel 0 (((recFields c.fields).map (decl.ihType c.fields.length)).map
        (·.liftN decl.nminors c.fields.length))) := by
    refine VEnv.ArgsWF.indep ?_
    rw [List.map_map]
    refine forall₂_map_of_forall _ fun rf hrf => ?_
    rw [hbs]
    simpa [Function.comp_def] using ihValue_hasType hT henvT hC henvC hR henvR hdecl hdc hrf
  have hli := liftTel_indepTel decl.nminors c.fields.length 0
    ((recFields c.fields).map (decl.ihType c.fields.length))
  rw [Nat.zero_add] at hli
  unfold minorBinders
  rw [liftTel_append, length_liftTel, List.length_map, Nat.zero_add, hli, liftTel_append,
    length_liftTel, length_liftTel, List.length_map, Nat.zero_add,
    liftTel_liftTel (n1 := decl.ntypes) (n2 := decl.nminors) (k1 := 0) (k2 := 0) _ (Nat.le_refl _)
      (by omega)]
  rw [hbs] at hargs ⊢
  refine VEnv.ArgsWF.append h1 ?_
  rw [substTel_liftTel_bvarsFrom]
  exact hargs

/-- The computation rules' sides have the rules' types. -/
theorem iotaRule_WF (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {m d c}
    (hmdc : decl.ctors[m]? = some (d, c)) : (decl.iotaRule m d c).WF envR := by
  obtain ⟨htel, hl, hr⟩ := iotaRule_parts hT henvT hC henvC hR henvR hdecl hmdc
  unfold VDefEq.WF iotaRule
  dsimp only
  exact ⟨VEnv.TelWF.hasType_lamTel htel (by simpa using hl),
    VEnv.TelWF.hasType_lamTel htel (by simpa using hr)⟩

/-- A computation rule at universe arguments and at arguments typed against its binders, in any
context: its two sides, with the arguments substituted, are definitionally equal. -/
theorem iotaRule_inst (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {m d c}
    (hmdc : decl.ctors[m]? = some (d, c)) {envI : VEnv} (hle : envR ≤ envI) (henvI : envI.Ordered)
    (hI : envI.defeqs (decl.iotaRule m d c)) {U : Nat} {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF U) (hlen : ls.length = decl.recUvars) {Γ as : List VExpr}
    (has : envI.ArgsWF U Γ as ((decl.ruleBinders c).map (·.instL ls))) :
    envI.IsDefEq U Γ
      (substArgs ((VExpr.app (appN (decl.recHead c.fields.length 0 d) (decl.ruleRet c))
        (decl.ruleCtorApp d c)).instL ls) as)
      (substArgs ((appN (.bvar (c.fields.length + (decl.nminors - 1 - m)))
        (bvarsFrom 0 c.fields.length ++ (recFields c.fields).map (decl.ihValue c.fields.length))).instL ls) as)
      (substArgs ((VExpr.app (appN (.bvar (c.fields.length + decl.nminors + (decl.ntypes - 1 - d)))
        (decl.ruleRet c)) (decl.ruleCtorApp d c)).instL ls) as) := by
  obtain ⟨htel, hL, hRr⟩ := iotaRule_parts hT henvT hC henvC hR henvR hdecl hmdc
  have htel' := (htel.instL hls).mono hle
  simp only [List.map_nil] at htel'
  have hL' := (hL.instL hls).mono hle
  have hR' := (hRr.instL hls).mono hle
  rw [List.map_reverse] at hL' hR'
  have hx := VEnv.IsDefEq.extra (env := envI) (uvars := U) (Γ := Γ) hI hls (by simpa [iotaRule] using hlen)
  unfold iotaRule at hx
  dsimp only at hx
  rw [instL_lamTel, instL_lamTel, instL_forallTel] at hx
  exact VEnv.IsDefEq.inst_closed_lamTel henvI htel' hL' hR' hx has

end VInductDecl
end Lean4Lean
