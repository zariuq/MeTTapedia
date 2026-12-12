module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEFocused
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming

/-! Renaming a focused computation acts on the same terms as renaming its enclosed configuration. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming

open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Continuation Control)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result)
open HEFocused (Leaf Focus Parent enclose restore focus)

def renameLeaf (names : Equiv.Perm String) : Leaf → Leaf
  | .work task => .work (task.rename names)
  | .returning answers => .returning (answers.map (Result.rename names))

def renameParent {Context : Type} (names : Equiv.Perm String) (parent : Parent Context) : Parent Context :=
  ⟨parent.scope, parent.stack.map (Continuation.rename names)⟩

def renameFocus {Context World : Type} (names : Equiv.Perm String) (worlds : Equiv.Perm World)
    (state : Focus Context World) : Focus Context World :=
  ⟨worlds state.world, state.scope, renameLeaf names state.leaf,
    state.stack.map (Continuation.rename names), state.parents.map (renameParent names),
    state.emitted.map (Result.rename names)⟩

theorem rename_enclose {Context World : Type} (names : Equiv.Perm String) (worlds : Equiv.Perm World)
    (world : World) (scope : Context) (control : Control Context) (stack : List Continuation)
    (parents : List (Parent Context)) (emitted : List Result) :
    configuration names worlds (enclose world scope control stack parents emitted) =
      enclose (worlds world) scope (renameControl names control) (stack.map (Continuation.rename names))
        (parents.map (renameParent names)) (emitted.map (Result.rename names)) := by
  induction parents generalizing scope control stack with
  | nil => rfl
  | cons parent rest ih =>
    exact ih parent.scope (.context scope control stack) parent.stack

@[simp] theorem restore_renameFocus {Context World : Type} (names : Equiv.Perm String) (worlds : Equiv.Perm World)
    (state : Focus Context World) :
    restore (renameFocus names worlds state) = configuration names worlds (restore state) := by
  rcases state with ⟨world, scope, leaf, stack, parents, emitted⟩
  cases leaf with
  | work task =>
    simpa only [restore, renameFocus, renameLeaf, Leaf.control, renameControl] using
      (rename_enclose names worlds world scope (.work task) stack parents emitted).symm
  | returning answers =>
    simpa only [restore, renameFocus, renameLeaf, Leaf.control, renameControl] using
      (rename_enclose names worlds world scope (.returning answers) stack parents emitted).symm

theorem renameFocus_fixed {Context World : Type} {names : Equiv.Perm String} {worlds : Equiv.Perm World}
    {state : Focus Context World} (fixed : configuration names worlds (restore state) = restore state) :
    renameFocus names worlds state = state := by
  have restores := congrArg focus ((restore_renameFocus names worlds state).trans fixed)
  simpa only [HEFocused.focus_restore] using restores

@[simp] theorem renameFocus_refl {Context World : Type} (state : Focus Context World) :
    renameFocus (Equiv.refl String) (Equiv.refl World) state = state := by
  apply renameFocus_fixed
  cases restore state
  simp [configuration]

theorem renameFocus_extend {Context World : Type} (prior adjust : Equiv.Perm String)
    (worlds : Equiv.Perm World) (state : Focus Context World) :
    renameFocus adjust (Equiv.refl World) (renameFocus prior worlds state) =
      renameFocus (adjust * prior) worlds state := by
  apply HEFocused.focusing.symm.injective
  change restore _ = restore _
  simp only [restore_renameFocus]
  cases restore state
  simp [configuration, renameControl_comp, List.map_map, Function.comp_def, Continuation.rename_comp, Result.rename_comp]

end Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldStepRenaming
