module

public import Mettapedia.Languages.Lean.Spec.Admission

/-!
# Computation rules generated from the recursor's record

`iotaEqnOf` reads a computation rule from records alone: the recursor's record (its name, numbers
of universe parameters, parameters, motives and minor premises, the type formers of its block), the
record of the rule's constructor (its type, from which the indices of its result are read) and the
rule itself (its number of fields and its right side, whose binders are the rule's binders).
`iotaOf E rn i` looks the records up in the environment.

**The generated rules are the block's computation rules.** For a block without auxiliary type
formers that passes the block check (`Block.WF`) over any judgment, and whose records have distinct
names:
- `iotaEqnOf_block`: from the records of the `d`-th recursor and of a constructor `c` of the `d`-th
  type former, and the rule the recursor holds for `c`, `iotaEqnOf` generates the block's
  computation rule of `c`;
- `iotaOf_sound`: every rule of every recursor's record generates, in the environment the block
  is added to, a computation rule of the block, and that rule is among the equations
  `blockEqns` admits;
- `iotaOf_complete`: every computation rule of the block is generated so.

A block with auxiliary type formers (a nested block) is outside these statements: the records of
its auxiliary constructors are not among the block's installed records, so the rules of its
auxiliary recursors are not read from the block's own records.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean
open Block

namespace Iota

/-- The universe arguments of a block's constants inside its recursor, read from the numbers of
universe parameters of the block and of the recursor: shifted by one when the recursor has an
extra universe parameter, for the motives. -/
def blockLevelsOf (U U' : Nat) : List VLevel :=
  if U' = U + 1 then (List.range U).map fun i => .param (i + 1) else VLevel.params U

/-- **A computation rule from records**: the recursor's record, the record of the rule's
constructor and the rule; the rule is marked `unsafe` with the recursor. -/
def iotaEqnOf : ConstInfo → ConstInfo → RecRule → Option Equation
  | .recInfo rn U' _ all nP _ nMot nMin _ _ u, .ctorInfo cn U cty ind _ _ _ _, rule => do
      let nf := rule.nfields
      let p ← Expr.peelLam (nP + nMot + nMin + nf) rule.rhs
      let q ← Expr.peelForall (nP + nf) cty
      let ret := (Expr.unApp q.2).2.drop nP
      let d := all.idxOf ind
      let toRec := fun e : Expr => e.instL (blockLevelsOf U U')
      let rRet := ret.map fun e => (toRec e).liftN (nMot + nMin) nf
      let rCtor := toRec (Expr.appN (.const cn (VLevel.params U))
        (Expr.bvarsFrom (nf + nMin + nMot) nP ++ Expr.bvarsFrom 0 nf))
      let head := Expr.appN (.const rn (VLevel.params U'))
        (Expr.bvarsFrom (nf + nMin + nMot) nP ++ Expr.bvarsFrom (nf + nMin) nMot ++
          Expr.bvarsFrom nf nMin)
      pure ⟨U', Expr.lamTel p.1 (.app (head.appN rRet) rCtor), rule.rhs,
        Expr.forallTel p.1 (.app ((Expr.bvar (nf + nMin + (nMot - 1 - d))).appN rRet) rCtor), u⟩
  | _, _, _ => none

/-- **The `i`-th computation rule of the recursor `rn`, generated from the environment's
records.** -/
def iotaOf (E : Env) (rn : Name) (i : Nat) : Option Equation :=
  match E.lookup rn with
  | some (.recInfo n U' ty all nP nI nMot nMin rules k u) =>
      match rules[i]? with
      | some rule =>
          match E.lookup rule.ctor with
          | some cr => iotaEqnOf (.recInfo n U' ty all nP nI nMot nMin rules k u) cr rule
          | none => none
      | none => none
  | _ => none

/-! ## The generated rules are the block's computation rules -/

theorem telDefEq_length {J : Block.Judgment} {U : Nat} :
    ∀ {Γ Δ Δ' : List Expr}, Block.Judgment.TelDefEq J U Γ Δ Δ' → Δ.length = Δ'.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, h => by simp [telDefEq_length h.2]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem all_of_takeWhile_length {α : Type} (p : α → Bool) :
    ∀ {l : List α}, (l.takeWhile p).length = l.length → ∀ x ∈ l, p x = true
  | [], _, _, h => nomatch h
  | a :: l, h, x, hx => by
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff]
        at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact all_of_takeWhile_length p h x hx
    · simp only [List.takeWhile_cons, ha, Bool.false_eq_true, ↓reduceIte, List.length_nil,
        List.length_cons] at h
      omega

section Block

variable {decl : InductDecl} {marked : Bool}

/-- A block without auxiliary type formers has no containers. -/
theorem containerOf_none (hnest : decl.norig = decl.ntypes) (d : Nat) : decl.containerOf d = none := by
  unfold InductDecl.containerOf
  cases ht : decl.types[d]? with
  | none => rfl
  | some t =>
    have hall := all_of_takeWhile_length (fun t : InductiveType => t.container.isNone) hnest t
      (List.mem_of_getElem? ht)
    simpa [Option.isNone_iff_eq_none] using hall

theorem typeNames_eq (hnest : decl.norig = decl.ntypes) :
    decl.typeNames = decl.types.map (·.name) := by
  unfold InductDecl.typeNames
  rw [hnest, InductDecl.ntypes, List.take_length]

theorem typeNames_nodup {isUnsafe : Bool}
    (hnd : ((blockInfos decl isUnsafe).map ConstInfo.name).Nodup) : decl.typeNames.Nodup := by
  have h := hnd
  rw [blockInfos_names, List.map_append, List.map_append] at h
  have h' := (List.nodup_append.mp (List.nodup_append.mp h).1).1
  simpa [InductDecl.typeConstants, InductDecl.typeNames, Function.comp_def] using h'

theorem idxOf_typeName (hnest : decl.norig = decl.ntypes) (hnd : decl.typeNames.Nodup) {d : Nat}
    (hd : d < decl.ntypes) : decl.typeNames.idxOf (decl.typeName d) = d := by
  have hd' : d < (decl.types.map (·.name)).length := by simpa [InductDecl.ntypes] using hd
  have hnm : decl.typeName d = (decl.types.map (·.name))[d] := by
    simp [InductDecl.typeName, List.getElem?_eq_getElem (by simpa [InductDecl.ntypes] using hd)]
    rfl
  rw [hnm, typeNames_eq hnest]
  rw [typeNames_eq hnest] at hnd
  exact hnd.idxOf_getElem d hd'

theorem blockLevelsOf_eq : blockLevelsOf decl.uvars decl.recUvars = decl.blockLevels := by
  unfold blockLevelsOf InductDecl.recUvars InductDecl.blockLevels
  cases decl.largeElim <;> simp

/-- A constructor of a block that passes the block check has the block's parameters. -/
theorem ctor_params_length {J JT : Block.Judgment} {inEnv : InductDecl → Prop}
    (hwf : Block.WF J inEnv JT decl marked) (hnest : decl.norig = decl.ntypes) {d : Nat}
    {c : Constructor} (h : (d, c) ∈ decl.ctors) : c.params.length = decl.nparams := by
  have hc := hwf.2.2.2.2 (d, c) h
  unfold Block.CtorWF at hc
  have h4 := hc.2.2.2
  rw [containerOf_none hnest] at h4
  exact telDefEq_length h4.1

/-- **A generated computation rule is the block's computation rule**: from the record of the
`d`-th recursor, the record of a constructor `c` of the `d`-th type former and the rule the
recursor's record holds for it, `iotaEqnOf` generates the computation rule of `c`. -/
theorem iotaEqnOf_block {J JT : Block.Judgment} {inEnv : InductDecl → Prop} (isUnsafe : Bool)
    (hwf : Block.WF J inEnv JT decl marked) (hnd : ((blockInfos decl isUnsafe).map ConstInfo.name).Nodup)
    (hnest : decl.norig = decl.ntypes) {m d : Nat}
    {c : Constructor} (hm : decl.ctors[m]? = some (d, c)) :
    iotaEqnOf (recInfo decl isUnsafe d) (ctorInfo decl isUnsafe d c)
      ⟨c.name, c.fields.length, (decl.iotaRule m d c).rhs⟩ =
      some { decl.iotaRule m d c with isUnsafe } := by
  have hmem : (d, c) ∈ decl.ctors := List.mem_of_getElem? hm
  have hpar := ctor_params_length hwf hnest hmem
  have hidx := idxOf_typeName hnest (typeNames_nodup hnd) (InductDecl.lt_ntypes_of_mem_ctors hmem)
  have hcon := containerOf_none (decl := decl) hnest d
  have hpeel : ∀ X : Expr, Expr.peelLam (decl.nparams + decl.ntypes + decl.nminors +
      c.fields.length) (Expr.lamTel (decl.ruleBinders c) X) = some (decl.ruleBinders c, X) :=
    fun X => by rw [← InductDecl.ruleBinders_length]; exact Expr.peelLam_lamTel _ _
  have hpeelF : ∀ X : Expr, Expr.peelForall (decl.nparams + c.fields.length)
      (Expr.forallTel (c.params ++ c.fields.map (·.dom)) X) =
        some (c.params ++ c.fields.map (·.dom), X) := fun X => by
    have : (c.params ++ c.fields.map (·.dom)).length = decl.nparams + c.fields.length := by
      simp [hpar]
    rw [← this]; exact Expr.peelForall_forallTel _ _
  have hret : ((Expr.unApp (Expr.appN (.const (decl.typeName d) (VLevel.params decl.uvars))
      (Expr.bvarsFrom c.fields.length decl.nparams ++ c.ret))).2).drop decl.nparams = c.ret := by
    rw [Expr.unApp_appN]
    simp [Expr.unApp]
  simp only [iotaEqnOf, recInfo, ctorInfo, InductDecl.iotaRule, hpeel,
    InductDecl.ctorType, hpeelF, hret, hidx, blockLevelsOf_eq, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  simp only [InductDecl.recHead, InductDecl.ruleRet, InductDecl.ruleCtorApp,
    InductDecl.ctorApp, InductDecl.recConst, InductDecl.toRec, hcon, Nat.zero_add]

end Block

section Env

variable {E : Env} {decl : InductDecl} {isUnsafe marked : Bool} {J JT : Block.Judgment}
  {inEnv : InductDecl → Prop}

theorem iotaOf_of_rule (hwf : Block.WF J inEnv JT decl marked)
    (hnd : ((blockInfos decl isUnsafe).map ConstInfo.name).Nodup)
    (hnest : decl.norig = decl.ntypes) {d i m : Nat} {c : Constructor}
    (hm : decl.ctors[m]? = some (d, c))
    (hr : (recRules decl d)[i]? = some ⟨c.name, c.fields.length, (decl.iotaRule m d c).rhs⟩) :
    iotaOf ((blockInfos decl isUnsafe).foldl Env.extend E) (decl.recNameOf d) i =
      some { decl.iotaRule m d c with isUnsafe } := by
  have hmem : (d, c) ∈ decl.ctors := List.mem_of_getElem? hm
  have hd := InductDecl.lt_ntypes_of_mem_ctors hmem
  have hR : ((blockInfos decl isUnsafe).foldl Env.extend E).lookup (decl.recNameOf d) =
      some (recInfo decl isUnsafe d) :=
    Env.lookup_foldl_extend_of_mem (ci := recInfo decl isUnsafe d) hnd
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hd)))
  have hC : ((blockInfos decl isUnsafe).foldl Env.extend E).lookup c.name =
      some (ctorInfo decl isUnsafe d c) :=
    Env.lookup_foldl_extend_of_mem (ci := ctorInfo decl isUnsafe d c) hnd
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun p => ctorInfo decl isUnsafe p.1 p.2)
          (List.mem_filter.mpr ⟨hmem, by simpa [hnest] using hd⟩))))
  unfold iotaOf
  rw [hR]
  dsimp only [recInfo]
  rw [hr]
  dsimp only
  rw [hC]
  exact iotaEqnOf_block isUnsafe hwf hnd hnest hm

/-- **Every rule the recursor's record holds generates a computation rule of the block.** -/
theorem iotaOf_sound (hwf : Block.WF J inEnv JT decl marked)
    (hnd : ((blockInfos decl isUnsafe).map ConstInfo.name).Nodup)
    (hnest : decl.norig = decl.ntypes) {d i : Nat} {rule : RecRule}
    (hr : (recRules decl d)[i]? = some rule) :
    ∃ m c, decl.ctors[m]? = some (d, c) ∧
      iotaOf ((blockInfos decl isUnsafe).foldl Env.extend E) (decl.recNameOf d) i =
        some { decl.iotaRule m d c with isUnsafe } ∧
        { decl.iotaRule m d c with isUnsafe } ∈ blockEqns decl isUnsafe := by
  have hmem := List.mem_of_getElem? hr
  simp only [recRules, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨⟨⟨d', c⟩, m⟩, ⟨hz, hdd⟩, rfl⟩ := hmem
  simp only at hdd
  subst hdd
  have hm : decl.ctors[m]? = some (d', c) := List.mem_zipIdx_iff_getElem?.mp hz
  refine ⟨m, c, hm, iotaOf_of_rule hwf hnd hnest hm hr,
    List.mem_map_of_mem (f := fun df : Equation => { df with isUnsafe })
      (List.mem_append_left _ ?_)⟩
  simp only [InductDecl.iotaRules, List.mem_mapIdx]
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hm
  exact ⟨m, hlt, by rw [heq]⟩

/-- **Every computation rule of the block is generated from the recursor's record.** -/
theorem iotaOf_complete (hwf : Block.WF J inEnv JT decl marked)
    (hnd : ((blockInfos decl isUnsafe).map ConstInfo.name).Nodup)
    (hnest : decl.norig = decl.ntypes) {m d : Nat} {c : Constructor}
    (hm : decl.ctors[m]? = some (d, c)) :
    ∃ i, iotaOf ((blockInfos decl isUnsafe).foldl Env.extend E) (decl.recNameOf d) i =
      some { decl.iotaRule m d c with isUnsafe } := by
  have hz : ((d, c), m) ∈ decl.ctors.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hm
  have hin : (⟨c.name, c.fields.length, (decl.iotaRule m d c).rhs⟩ : RecRule) ∈ recRules decl d := by
    simp only [recRules, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨((d, c), m), ⟨hz, rfl⟩, rfl⟩
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hin
  exact ⟨i, iotaOf_of_rule hwf hnd hnest hm (List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩)⟩

/-- **Generated rules persist**: `iotaOf` reads only records, which a larger environment keeps. -/
theorem iotaOf_mono {E E' : Env} (hle : E.LE E') {rn : Name} {i : Nat} {df : Equation}
    (h : iotaOf E rn i = some df) : iotaOf E' rn i = some df := by
  unfold iotaOf at h ⊢
  split at h
  · rename_i n U' ty all nP nI nMot nMin rules k u hr
    rw [hle.lookup hr]
    dsimp only
    split at h
    · split at h
      · rename_i cr hc
        rw [hle.lookup hc]
        exact h
      · cases h
    · cases h
  · cases h

end Env

end Iota

end Mettapedia.Languages.Lean.Spec
