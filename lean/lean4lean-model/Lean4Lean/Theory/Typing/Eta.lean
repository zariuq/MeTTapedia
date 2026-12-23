module

public import Lean4Lean.Theory.Typing.Projection

@[expose] public section

/-!
# Typing the η rules of structure-like type formers

A structure-like type former of a block in which no constructor domain mentions the block (the
kernel's test), whose recursor eliminates into every universe, has an η rule: a value is its
constructor applied to its projections. The
projections are typed field by field (`structLikeProjections`), so the constructor applied to
them has the type former's type, which types both sides of the rule.
-/

namespace Lean4Lean
open VExpr

namespace VInductDecl
variable {decl : VInductDecl} {env envT envC envR : VEnv}

theorem structCtor_spec {d : Nat} {c : VConstructor} (h : decl.structCtor d = some c) :
    decl.structLike d = some c ∧ ∀ p ∈ decl.ctors, recFields p.2.fields = [] := by
  unfold structCtor at h
  split at h
  · rename_i hc
    refine ⟨h, fun p hp => ?_⟩
    simpa using List.all_eq_true.1 hc.2 p hp
  · cases h

/-- The η rule of a structure-like type former is well formed once its computation rule is
declared: a value and its constructor applied to its projections both have the type former's
type. -/
theorem etaRule_WF (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env) {d : Nat} {c : VConstructor}
    (hsc : decl.structCtor d = some c) (hlarge : decl.largeElim = true) {envI : VEnv}
    (hle : envR ≤ envI) (henvI : envI.Ordered)
    (hI : ∀ m, decl.ctors[m]? = some (d, c) → envI.defeqs (decl.iotaRule m d c)) :
    (decl.etaRule d c).WF envI := by
  obtain ⟨hsl, -⟩ := structCtor_spec hsc
  obtain ⟨hdn, t, ht, hti, htc⟩ := structLike_spec hsl
  have hdc : (d, c) ∈ decl.ctors := by
    simp only [ctors, List.mem_flatMap, List.mem_map]
    exact ⟨(t, d), List.mk_mem_zipIdx_iff_getElem?.2 ht, c, by simp [htc], rfl⟩
  obtain ⟨m, hmdc⟩ := List.mem_iff_getElem?.1 hdc
  have hleT : env ≤ envT := VEnv.addConstList_le hT
  have hleC : envT ≤ envC := VEnv.addConstList_le hC
  have hleR : envC ≤ envR := VEnv.addConstList_le hR
  have hleI : envT ≤ envI := (hleC.trans hleR).trans hle
  obtain ⟨-, hret, -, -⟩ := hdecl.ctor hT hdc
  dsimp only at hret
  have hI0 : decl.indicesOf d = [] := by simp [indicesOf, ht, hti]
  rw [hI0] at hret
  have hcr : c.ret = [] := by simpa using hret.length_eq
  have hc0 := containerOf_of_lt_norig hdn
  have hP : envI.TelWF decl.uvars [] decl.params := hdecl.params.mono (hleT.trans hleI)
  have hS : envI.HasType decl.uvars decl.params.reverse (decl.typeApp d 0 []) (.sort t.level) := by
    have := typeApp_hasType hT henvT hdecl (j := d) (t := t) ht
    rw [hti] at this
    simpa using this.mono hleI
  have hm0 : envI.HasType decl.uvars ((c.fields.map (·.type)).reverse ++ decl.params.reverse)
      (decl.ctorApp d c c.fields.length (bvarsFrom 0 c.fields.length))
      (decl.typeApp d c.fields.length []) := by
    have := ctorApp_hasType hT hC henvC hdecl hdc
    rw [hcr] at this
    exact this.mono (hleR.trans hle)
  -- the projections are typed against the fields' types
  obtain ⟨hprojs, -, -⟩ := structLikeProjections hT henvT hC henvC hR henvR hdecl hsl hlarge
    hle henvI hmdc (hI m hmdc) c.fields.length (Nat.le_refl _)
  rw [List.take_length] at hprojs
  have hpl := projectionsUpTo_length (decl := decl) d c c.fields.length
  -- so the constructor at the projections has the type former's type
  have W := Ctx.LiftN.tel (Ctx.LiftN.zero (n := 1) (Γ := decl.params.reverse)
    [decl.typeApp d 0 []] rfl) (c.fields.map (·.type))
  simp only [List.length_map, Nat.zero_add] at W
  have h1 := hm0.weakN henvI W
  rw [liftN_ctorApp (Nat.le_refl _), liftN_typeApp (Nat.le_refl _),
    map_liftN_bvarsFrom_ge _ (by omega), List.map_nil] at h1
  have h2 := h1.instArgs henvI hprojs
  have e1 := substArgs_ctorApp hc0 c 1 (decl.projectionsUpTo d c c.fields.length)
  have e2 := substArgs_typeApp_nil hc0 1 (decl.projectionsUpTo d c c.fields.length)
  rw [hpl] at e1 e2
  rw [e1, e2] at h2
  have hS1 : (decl.typeApp d 0 []).liftN 1 = decl.typeApp d 1 [] := by
    rw [liftN_typeApp (Nat.le_refl 0)]; simp
  have hx : envI.HasType decl.uvars (decl.typeApp d 0 [] :: decl.params.reverse) (.bvar 0)
      ((decl.typeApp d 0 []).liftN 1) := .bvar .zero
  rw [hS1] at hx
  unfold VDefEq.WF etaRule projections
  dsimp only
  refine ⟨VEnv.TelWF.hasType_lamTel hP ?_, VEnv.TelWF.hasType_lamTel hP ?_⟩
  · simpa using VEnv.HasType.lam (u := t.level) hS hx
  · simpa using VEnv.HasType.lam (u := t.level) hS h2

/-- The η rules of a block are well formed once its computation rules are declared. -/
theorem etaRules_WF (hT : env.addConstList decl.typeConstants = some envT)
    (henvT : envT.Ordered) (hC : envT.addConstList decl.ctorConstants = some envC)
    (henvC : envC.Ordered) (hR : envC.addConstList decl.recConstants = some envR)
    (henvR : envR.Ordered) (hdecl : decl.WF env)
    (henvI : (decl.iotaRules.foldl VEnv.addDefEq envR).Ordered) :
    ∀ df ∈ decl.etaRules, df.WF (decl.iotaRules.foldl VEnv.addDefEq envR) := by
  intro df hdf
  unfold etaRules at hdf
  split at hdf
  · rename_i hlarge
    obtain ⟨d, -, hdf⟩ := List.mem_filterMap.1 hdf
    cases hsc : decl.structCtor d with
    | none => rw [hsc] at hdf; cases hdf
    | some c =>
      rw [hsc, Option.map_some] at hdf
      cases hdf
      refine etaRule_WF hT henvT hC henvC hR henvR hdecl hsc hlarge VEnv.foldl_addDefEq_le henvI
        fun m hm => VEnv.foldl_addDefEq_mem ?_
      have hml : m < decl.ctors.length := (List.getElem?_eq_some_iff.1 hm).1
      exact List.mem_mapIdx.2 ⟨m, hml, by rw [(List.getElem?_eq_some_iff.1 hm).2]⟩
  · cases hdf

end VInductDecl
end Lean4Lean
