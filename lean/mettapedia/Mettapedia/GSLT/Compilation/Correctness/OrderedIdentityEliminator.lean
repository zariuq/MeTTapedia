module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIndexedScopes
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.AccessibleRecursion.Transport
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerEliminator
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.PathAction
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# A based eliminator over the checked indexed declarations

The original declaration environment has no J rule. Add the existing
based eliminator and its reflexivity computation to the same tower.
Its declared type is derived in the constant-free tower. All previous
declarations retain their types, and no new path constant is added.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

open Mettapedia.TypeTheory.UniverseLevel

def J : DeclName := `IndexedScopes.J
abbrev U : Tower.Head := .sort Tower.zero
abbrev U1 : Tower.Head := .sort (.succ Tower.zero)
abbrev base := rules entry

set_option maxHeartbeats 0 in
set_option maxRecDepth 70000 in
theorem declarations :
    base.constantType J = none ∧
    base.constantType `Nat = some (.head U) ∧
    base.constantType `Zero = some nat ∧
    base.constantType `Succ = some (.pi nat nat) ∧
    base.constantType `TagValue = some (.pi nat (.head U)) ∧
    base.constantType `Tag = some (.pi nat (value (.var 0))) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def extension : Rules Tower.Head :=
  {base with
    constantType := fun name => if name = J then some (elimType U U) else base.constantType name
    computation := TowerEliminatorModel.computation J}

theorem included : RulesSub base extension where
  headTyping := id
  isUniverse := id
  join := id
  cumulative := id
  headEq := id
  constantType := by
    intro name type known
    change (if name = J then _ else _) = _
    split
    · subst name;rw [declarations.1] at known;contradiction
    · exact known
  computation := by intro n t u step;exact step.elim

def setting : Setting Tower.Head Nat where
  R := extension
  roles := TowerEliminatorModel.roles J
  E := declarative extension
  levels := { TowerEliminatorModel.levels J U U (fun _ => 0) with }
  shape := { TowerEliminatorModel.shape J U U with }
  constructors := (TowerEliminatorModel.setting J U U (fun _ => 0)).constructors

theorem declared : DeclaresEliminator setting J U U where
  role := by simp [setting,TowerEliminatorModel.roles]
  declared := by simp [setting,extension]
  rule := (TowerEliminatorModel.declares J Tower.zero Tower.zero (fun _ => 0)).rule
  hu := .sort _
  hv := .sort _
  typed := (TowerEliminatorModel.declares J Tower.zero Tower.zero (fun _ => 0)).typed

theorem eliminator : AccessibleRecursion.Eliminator extension J U U where
  declared := declared.declared
  formed := by
    obtain ⟨w,hw,typed⟩ := TowerEliminatorModel.elimType_typed Tower.zero Tower.zero
    refine ⟨w,hw,TypedEquality.Normalization.Derivable.mono ?_ typed⟩
    exact
      { headTyping := id
        isUniverse := id
        join := id
        cumulative := id
        headEq := id
        constantType := fun h => nomatch h
        computation := fun h => h.elim }
  carrier_universe := .sort _
  motive_universe := .sort _
  above := ⟨U1,.sort _,.sort _,.sort (.max Tower.zero (.succ Tower.zero)),.sorts _ _,
    fun _ => by simp [LevelExpr.eval,LevelTower.zero]⟩

abbrev Has {n : Nat} (Γ : Context n) (x t : Term n) := TypedEquality.Typed extension Γ x t

variable {n : Nat} {Γ : Context n} {x : Term n}

theorem natural : Has Γ nat (.head U) :=
  TypedEquality.Derivable.const (included.constantType declarations.2.1)
    (.headType (.sort _)) (.sort _)

theorem origin : Has Γ zero nat :=
  TypedEquality.Derivable.const (included.constantType declarations.2.2.1) natural (.sort _)

theorem arrow : Has Γ (.pi nat nat) (.head (.sort (.max Tower.zero Tower.zero))) :=
  .piForm natural (.sort _) natural (.sort _) (.sorts _ _)

theorem successor (h : Has Γ x nat) : Has Γ (succ x) nat := by
  have f : Has Γ (.const `Succ) (.pi nat nat) :=
    TypedEquality.Derivable.const (included.constantType declarations.2.2.2.1) arrow (.sort _)
  exact TypedEquality.Derivable.appElim f h

theorem constructor_type : Has Γ (.const `TagValue) (.pi nat (.head U)) := by
  have form : Has (.nil : Context 0) (.pi nat (.head U))
      (.head (.sort (.max Tower.zero (.succ Tower.zero)))) :=
    .piForm natural (.sort _) (.headType (.sort _)) (.sort _) (.sorts _ _)
  exact TypedEquality.Derivable.const (included.constantType declarations.2.2.2.2.1) form (.sort _)

theorem family (h : Has Γ x nat) : Has Γ (value x) (.head U) :=
  TypedEquality.Derivable.appElim constructor_type h

theorem constructor_term : Has Γ (.const `Tag) (.pi nat (value (.var 0))) := by
  have form : Has (.nil : Context 0) (.pi nat (value (.var 0)))
      (.head (.sort (.max Tower.zero Tower.zero))) :=
    .piForm natural (.sort _) (family (.var 0)) (.sort _) (.sorts _ _)
  exact TypedEquality.Derivable.const (included.constantType declarations.2.2.2.2.2) form (.sort _)

theorem section_typed (h : Has Γ x nat) : Has Γ (tag x) (value x) :=
  TypedEquality.Derivable.appElim constructor_term h

#print axioms declarations
#print axioms included
#print axioms eliminator
#print axioms section_typed

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
