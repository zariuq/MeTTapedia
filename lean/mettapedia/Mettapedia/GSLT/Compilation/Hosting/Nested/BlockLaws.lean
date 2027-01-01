module

public import Mettapedia.GSLT.Compilation.Hosting.Nested.Realization

/-!
# Laws of blocks: reordering and garbage

* **Reordered blocks are equivalent processes** (`Reordered.equivalent`): the restrictions are put in the other order
  by exchanging neighbours (`block_reorder_equivalent`), and the components in another order are the same bag
  (`body_perm_equivalent`).
* **The restriction of a fresh name is garbage** (`blockOf_fresh_equivalent`): the block of a state with a name issued
  last that no atom holds is equivalent to its block without that name. Closed under the name, the atoms are the atoms
  closed without it, lifted past it; their block is their bag (`decomposeList_sound`), and one restriction around the
  lifted bag is garbage (`garbage_equivalent`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.RestrictionBlocks

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr LanguageDef.Source)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)

/-- **Restrictions added outside a block** are restrictions around the block read back. -/
theorem Prenex.toPattern_restrictOuter (block : Block) (count : Nat) (form : Prenex) :
    Prenex.toPattern block (form.restrictOuter count) = Prenex.restricts block count (Prenex.toPattern block form) := by
  simp only [Prenex.restrictOuter, Prenex.toPattern]
  rw [restricts_add, Nat.add_comm]

namespace Reordered

/-- **Reordered blocks are equivalent processes**: the restrictions are put in the other order by exchanging
neighbours, and the components are then the same bag in another order. -/
theorem equivalent {language : LanguageDef.Source} {block : Block} [BlockSignature language block]
    {free : FreeTypeContext} {bound : List TypeExpr} {first second : Prenex}
    (reordered : Reordered first second)
    (members : Members language block free (List.replicate first.count (TypeExpr.base block.name) ++ bound)
      first.components) :
    ProcEquiv language block free bound (Prenex.toPattern block first) (Prenex.toPattern block second) := by
  obtain ⟨count, firstComponents⟩ := first
  obtain ⟨count', secondComponents⟩ := second
  obtain ⟨countEq, order, isOrder, permutation⟩ := reordered
  simp only at countEq isOrder permutation
  subst countEq
  obtain ⟨renamedMembers, renamed⟩ :=
    block_reorder_equivalent (orders_reorders _ _ (orders_complete _ _ isOrder)) members
  exact renamed.trans _ _ _ (restricts_congr count (body_perm_equivalent renamedMembers permutation))

end Reordered

end Mettapedia.GSLT.LanguageDef.RestrictionBlocks

namespace Mettapedia.GSLT.Compilation.Hosting.Nested

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars liftBVars liftBVarsList_eq_map
  liftBVars_eq_self_of_isWellScopedAt)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (Prenex ProcEquiv Members BlockSignature decomposeList
  decomposeList_sound bag_typed restrict_fill garbage_equivalent restricts_congr restricts_add)
open Mettapedia.Languages.ProcessCalculi.Ambient.Located (locatedCalc locatedBlock locatedLanguage)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)

/-- **The restriction of a fresh name is garbage**: the block of a state with a name issued last that no atom holds is
equivalent, with the root as the one bound name of the context, to its block without that name. -/
theorem blockOf_fresh_equivalent {root fresh : String} {names : List String} {atoms : List Pattern}
    (typed : ∀ atom ∈ atoms, HasType locatedCalc nameContext [] atom procType)
    (absent : ∀ atom ∈ atoms, fresh ∉ freeVars atom) :
    ProcEquiv locatedCalc locatedBlock nameContext [nameType]
      (Prenex.toPattern locatedBlock (blockOf root (names ++ [fresh]) atoms))
      (Prenex.toPattern locatedBlock (blockOf root names atoms)) := by
  have signature : BlockSignature locatedCalc locatedBlock := locatedLanguage.toBlockSignature
  -- closed under the fresh name, the atoms are the atoms closed without it, lifted past it
  have lifted : atoms.map (closeNamesAt 0 (root :: (names ++ [fresh]))) =
      (atoms.map (closeNamesAt 0 (root :: names))).map (liftBVars 0 1) := by
    rw [List.map_map]
    refine List.map_congr_left fun atom member => ?_
    have kept : closeNamesAt 0 [fresh] atom = atom :=
      closeNamesAt_of_not_mem fun name inFresh => List.mem_singleton.mp inFresh ▸ absent atom member
    have inert : liftBVars 0 1 atom = atom :=
      liftBVars_eq_self_of_isWellScopedAt (typed atom member).isWellScopedAt
    rw [Function.comp_apply, liftBVars_closeNamesAt, inert, ← List.cons_append, closeNamesAt_append, kept,
      List.length_singleton, Nat.zero_add]
  have members : Members locatedCalc locatedBlock nameContext (List.replicate names.length nameType ++ [nameType])
      (atoms.map (closeNamesAt 0 (root :: names))) := fun element member => by
    obtain ⟨atom, atomMember, rfl⟩ := List.mem_map.mp member
    have closedAtom := closeNamesAt_typed (typed atom atomMember) (fun _ => rfl) (root :: names)
    rw [List.length_cons, List.replicate_succ'] at closedAtom
    exact closedAtom
  have liftedMembers : Members locatedCalc locatedBlock nameContext
      (nameType :: (List.replicate names.length nameType ++ [nameType]))
      ((atoms.map (closeNamesAt 0 (root :: names))).map (liftBVars 0 1)) :=
    members.lift [nameType]
  -- one restriction around the lifted bag is garbage
  have bagLifted : liftBVars 0 1 (.collection .hashBag (atoms.map (closeNamesAt 0 (root :: names))) none) =
      .collection .hashBag ((atoms.map (closeNamesAt 0 (root :: names))).map (liftBVars 0 1)) none := by
    simp only [liftBVars, liftBVarsList_eq_map]
  have garbage := garbage_equivalent (bag_typed members (rest := none))
  rw [bagLifted] at garbage
  -- each block is its bag
  have inner : ProcEquiv locatedCalc locatedBlock nameContext (List.replicate names.length nameType ++ [nameType])
      (Prenex.restricts locatedBlock 1 (Prenex.toPattern locatedBlock
        (decomposeList locatedBlock ((atoms.map (closeNamesAt 0 (root :: names))).map (liftBVars 0 1)))))
      (Prenex.toPattern locatedBlock (decomposeList locatedBlock (atoms.map (closeNamesAt 0 (root :: names))))) :=
    .trans _ _ _ (restrict_fill (language := locatedCalc) (block := locatedBlock)
      (.symm _ _ (decomposeList_sound liftedMembers).2))
      (.trans _ _ _ garbage (decomposeList_sound members).2)
  unfold blockOf
  rw [lifted, Prenex.toPattern_restrictOuter, Prenex.toPattern_restrictOuter, List.length_append,
    List.length_singleton, ← restricts_add]
  exact restricts_congr names.length inner

end Mettapedia.GSLT.Compilation.Hosting.Nested

#print axioms Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Reordered.equivalent
#print axioms Mettapedia.GSLT.Compilation.Hosting.Nested.blockOf_fresh_equivalent
