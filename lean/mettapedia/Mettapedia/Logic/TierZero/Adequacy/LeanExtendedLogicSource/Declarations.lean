module

public import Mettapedia.Languages.Lean.Spec.AdmissionIota
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Structures

/-!
# Which declarations declare a structure

Lean's kernel admits inductive types in blocks. A type former of a block with a single constructor is a structure:
`StructureDecl.ofBlock` reads its parts from the declaration.

`declaredIn_block` says that the environment which the block builds declares this structure, so that the inferences for
its fields, for its constructor and for the elements built from their projections are among those of the environment.
It asks that the declared type of the type former is written as a product over the parameters and the indices. A type
that only unfolds to one has no projections in the specification. The other conditions hold for every admitted block:
it passes the check, its names are distinct, and the environment is closed (`TypedDeclStep.envClosed`).

A declared structure stays declared in every later environment (`StructureDecl.DeclaredIn.mono`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.StructureDecl

open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.Spec.Expr (forallTel bvarsFrom)

/-- A declared structure stays declared when the environment grows. -/
theorem DeclaredIn.mono {S : StructureDecl} {E E' : Env} (declared : S.DeclaredIn E) (grown : E.LE E') :
    S.DeclaredIn E' where
  type := let ⟨nested, all, reflexive, isUnsafe, found⟩ := declared.type
    ⟨nested, all, reflexive, isUnsafe, grown.lookup found⟩
  ctor := let ⟨isUnsafe, found⟩ := declared.ctor
    ⟨isUnsafe, grown.lookup found⟩
  telescope_length := declared.telescope_length
  type_closed := declared.type_closed
  closed := declared.closed

/-- **The structure that a block declares** with its type former `t` at position `d`, whose only constructor is `c`. -/
def ofBlock (decl : InductDecl) (d : ℕ) (t : InductiveType) (c : Constructor) : StructureDecl where
  name := t.name
  levels := decl.uvars
  params := decl.nparams
  indices := t.indices.length
  signature := decl.params ++ t.indices
  sort := t.level
  recursive := Block.isRecB decl
  ctor := c.name
  ctorLevels := decl.uvars
  fields := c.fields.length
  telescope := c.params ++ c.fields.map (·.dom)
  result := (Expr.const (decl.typeName d) (VLevel.params decl.uvars)).appN
    (bvarsFrom c.fields.length decl.nparams ++ c.ret)
  declared := t.type

variable {decl : InductDecl} {isUnsafe : Bool} {E : Env} {eqs : Equation → Prop} {d : ℕ} {t : InductiveType}
  {c : Constructor} {J J' : Block.Judgment} {inEnv : InductDecl → Prop}

/-- The only constructor of a type former is its first one. -/
theorem ctorIdx_only (found : decl.types[d]? = some t) (only : t.ctors = [c]) : Block.ctorIdx decl d c = 0 := by
  rw [Block.ctorIdx, found, Option.map_some, only]
  simp [List.findIdx_cons, nameEqB_iff]

/-- In a block that passes the check, a constructor takes the parameters of the block. -/
theorem params_length (checked : Block.WF J inEnv J' decl) (own : d < decl.norig) (here : (d, c) ∈ decl.ctors) :
    c.params.length = decl.nparams := by
  have form := (checked.2.2.2.2 (d, c) here).2.2.2
  rw [InductDecl.containerOf_of_lt_norig own] at form
  exact Iota.telDefEq_length form.1

/-- **The environment that a block builds declares its structures.** -/
theorem declaredIn_block (checked : Block.WF J inEnv J' decl)
    (distinct : ((Block.blockInfos decl isUnsafe).map ConstInfo.name).Nodup)
    (closed : EnvClosed ((Block.blockInfos decl isUnsafe).foldl Env.extend E) eqs)
    (found : decl.types[d]? = some t) (own : d < decl.norig) (only : t.ctors = [c]) :
    (ofBlock decl d t c).DeclaredIn ((Block.blockInfos decl isUnsafe).foldl Env.extend E) := by
  have here : (d, c) ∈ decl.ctors := List.mem_flatMap.mpr
    ⟨(t, d), List.mem_zipIdx_iff_getElem?.mpr found, List.mem_map.mpr ⟨c, only ▸ .head _, rfl⟩⟩
  have type : Block.typeInfo decl isUnsafe t ∈ Block.blockInfos decl isUnsafe :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_of_getElem? ((List.getElem?_take_of_lt own).trans found))))
  have ctor : Block.ctorInfo decl isUnsafe d c ∈ Block.blockInfos decl isUnsafe :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (f := fun p : ℕ × Constructor => Block.ctorInfo decl isUnsafe p.1 p.2) (a := (d, c))
      (List.mem_filter.mpr ⟨here, decide_eq_true own⟩)))
  have type' := Env.lookup_foldl_extend_of_mem (E := E) distinct type
  have ctor' := Env.lookup_foldl_extend_of_mem (E := E) distinct ctor
  have closed' := closed.type_closed ctor'
  have typeClosed := closed.type_closed type'
  have name : decl.typeName d = t.name := by rw [InductDecl.typeName, found]; rfl
  rw [Block.typeInfo, only] at type'
  rw [Block.ctorInfo, ctorIdx_only found only, name] at ctor'
  exact
    { type := ⟨_, _, _, _, type'⟩
      ctor := ⟨_, ctor'⟩
      telescope_length := by
        rw [ofBlock, List.length_append, List.length_map, params_length checked own here]
      type_closed := typeClosed
      closed := closed' }

/-- Its declared type stands for the parameters, the indices and the level of the block, if it is written so. -/
theorem stands_block (written : t.type = forallTel (decl.params ++ t.indices) (.sort t.level)) :
    (ofBlock decl d t c).Stands :=
  stands_of_written _ written List.length_append

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.StructureDecl
