module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerEliminator
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerNumbers
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DeclaredComputations
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CheckingAlgorithm
import all Init.Prelude

/-!
# Natural recursion together with based identity elimination

The universe of the carrier, that of the path motive and that of
the natural recursor are independent. In particular a path can be
between types, not only between elements of a small type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NumbersWithIdentity

open Mettapedia.TypeTheory.UniverseLevel
open TowerNumbersModel (num zero succ numRec ctors u)

structure Levels where
  number : LevelExpr Nat
  carrier : LevelExpr Nat
  motive : LevelExpr Nat

def J : DeclName := .mkSimple "id-elim"

variable (l : Levels)

def rules : Rules Tower.Head :=
  { TowerNumbersModel.rules l.number with
    constantType := fun name =>
      if name = J then some (elimType (.sort l.carrier) (.sort l.motive))
      else TowerNumbersModel.constantType l.number name
    computation := RootComputation.union (iotaComputation numRec ctors)
      (eliminatorComputation J) }

def roles : Roles Tower.Head := fun name =>
  if name = J then .computes 6 (.split 5 .constructor fun _ => .leaf)
  else TowerNumbersModel.roles name

theorem numbers : RulesSub (TowerNumbersModel.rules l.number) (rules l) where
  headTyping := id
  isUniverse := id
  join := id
  cumulative := id
  headEq := id
  computation h := .inl h
  constantType := by
    intro name type atName
    by_cases h : name = J
    · subst name
      have empty : (TowerNumbersModel.rules l.number).constantType J = none := rfl
      rw [empty] at atName
      contradiction
    simp only [rules,ite_eq_right h]
    exact atName

theorem numbers_role : roles num = .inductive ctors := by rfl
theorem recursion_role : roles numRec = .computes 4 (.split 3 .constructor fun _ => .leaf) := by rfl
theorem identity_role : roles J = .computes 6 (.split 5 .constructor fun _ => .leaf) := by rfl

theorem inductive_role {name : DeclName} {cs : List (DeclName × List (Field Tower.Head))}
    (role : roles name = .inductive cs) : name = num ∧ cs = ctors := by
  unfold roles at role
  split at role
  · contradiction
  exact TowerNumbersModel.roles_inductive role

theorem constructors : ConstructorsDeclared roles where
  arity := by
    intro T cs k fields role mem
    obtain ⟨rfl,rfl⟩ := inductive_role role
    simp only [ctors,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  distinct := by
    intro T cs role
    obtain ⟨rfl,rfl⟩ := inductive_role role
    exact TowerNumbersModel.constructorsDeclared.distinct TowerNumbersModel.roles_num

theorem shape : RootShape (rules l) roles where
  spine := by
    intro n t v step
    rcases step with nat | path
    · exact IotaStep.spine numbers_role recursion_role constructors nat
    exact eliminatorComputation_spine identity_role path
  deterministic := by
    intro n t v w a b
    exact RootComputation.union_deterministic (first := iotaComputation numRec ctors)
      (second := eliminatorComputation J) (c := numRec) (c' := J) (by decide)
      (fun h => iotaComputation_headed h) (fun h => eliminatorComputation_headed h)
      (fun x y => IotaStep.deterministic numbers_role constructors x y)
      (fun x y => eliminatorComputation_deterministic x y) b a

def levels : LevelModel (rules l) Nat :=
  { TowerNumbersModel.levels l.number (fun _ => 0) with }

def settingAt (E : GenericEquality Tower.Head) : Setting Tower.Head Nat where
  R := rules l
  roles := roles
  E := E
  levels := levels l
  shape := shape l
  constructors := constructors

def setting : Setting Tower.Head Nat := settingAt l (declarative (rules l))

theorem laws : (setting l).E.Laws (rules l) roles :=
  declarative_laws roles (levels l)

theorem identityAt (E : GenericEquality Tower.Head) :
    DeclaresEliminator (settingAt l E) J (.sort l.carrier) (.sort l.motive) where
  role := identity_role
  declared := by rfl
  rule := fun {_ a x f d y z} => .inr ⟨a,x,f,d,y,z,rfl,rfl⟩
  hu := .sort _
  hv := .sort _
  typed := (TowerEliminatorModel.declares J l.carrier l.motive (fun _ => 0)).typed

theorem identity : DeclaresEliminator (setting l) J (.sort l.carrier) (.sort l.motive) :=
  identityAt l _

private theorem previous : DeclaresInductive (TowerNumbersModel.setting l.number (fun _ => 0))
    (constantFreeRules (TowerNumbersModel.rules l.number)) TowerNumbersModel.rules₁
    TowerNumbersModel.rules₂ num u ctors numRec (.sort l.number) :=
  TowerNumbersModel.declares l.number (fun _ => 0)

theorem naturalAt (E : GenericEquality Tower.Head) :
    DeclaresInductive (settingAt l E) (constantFreeRules (rules l))
    TowerNumbersModel.rules₁ TowerNumbersModel.rules₂ num u ctors numRec (.sort l.number) where
  role := numbers_role
  recRole := recursion_role
  hu := .sort _
  hv := .sort _
  sub₀ := RulesSub.constantFree _
  sub₁ := (previous l).sub₁.trans (numbers l)
  sub₂ := (previous l).sub₂.trans (numbers l)
  semantic₀ := fun h => nomatch h
  stage₁ := (previous l).stage₁
  stage₂ := (previous l).stage₂
  declared := (numbers l).constantType (previous l).declared
  ctorDeclared mem := (numbers l).constantType ((previous l).ctorDeclared mem)
  recDeclared := (numbers l).constantType (previous l).recDeclared
  fieldTyped := (previous l).fieldTyped
  ctorTyped := (previous l).ctorTyped
  recTyped := (previous l).recTyped
  iota a b c d := .inl ((previous l).iota a b c d)

theorem natural : DeclaresInductive (setting l) (constantFreeRules (rules l))
    TowerNumbersModel.rules₁ TowerNumbersModel.rules₂ num u ctors numRec (.sort l.number) :=
  naturalAt l _

theorem formed : DeclaredTypesFormed (rules l) := by
  intro name type known
  change (if name = J then some _ else TowerNumbersModel.constantType _ _) = _ at known
  split at known
  · cases known
    obtain ⟨_,hu,ty⟩ := (identity l).typed
    exact ⟨_,hu,Derivable.mono (RulesSub.constantFree _) ty⟩
  · have decl := natural l
    unfold TowerNumbersModel.constantType at known
    split at known
    · cases known; exact ⟨_,.sort _,.headType (.sort _)⟩
    split at known
    · cases known; exact ⟨_,.sort _,Derivable.mono decl.sub₁ TowerNumbersModel.ctorType_zero_typed⟩
    split at known
    · cases known; exact ⟨_,.sort _,Derivable.mono decl.sub₁ TowerNumbersModel.ctorType_succ_typed⟩
    split at known
    · cases known; exact decl.toRecursor.recTyped
    contradiction

/-- Both computation heads have their semantic interpretation
in the same setting, including the dependent motive at J. -/
theorem constantsAt {E : GenericEquality Tower.Head} (model : E.Laws (rules l) roles) :
    SemanticConstants (settingAt l E) := by
  intro name type level declared _ _
  change (if name = J then some _ else TowerNumbersModel.constantType _ _) = _ at declared
  split at declared
  · rename_i h
    subst name
    cases declared
    exact (identityAt l E).semantic model
  have D := naturalAt l E
  unfold TowerNumbersModel.constantType at declared
  split at declared
  · rename_i h
    subst name
    cases declared
    intro m Δ formed P r
    exact D.type_semantic model formed r
  split at declared
  · rename_i h
    subst name
    cases declared
    intro m Δ formed P r
    exact D.ctor_semantic model TowerNumbersModel.mem_zero formed r
  split at declared
  · rename_i h
    subst name
    cases declared
    intro m Δ formed P r
    exact D.ctor_semantic model TowerNumbersModel.mem_succ formed r
  split at declared
  · rename_i h
    subst name
    cases declared
    intro m Δ formed P r
    exact D.rec_semantic model formed r
  contradiction

theorem constants : SemanticConstants (setting l) := constantsAt l (laws l)

theorem facts : FormFacts (rules l) roles :=
  .ofSemantic (S := setting l) (laws l) (constants l)

theorem roots : RootPreserving (rules l) := by
  intro n Γ x y A formed step source
  rcases step with nat | path
  · exact (natural l).toRecursor.step_preserves (facts l) (RulesSub.refl _) formed nat source
  obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := path
  exact (identity l).rule_preserves (facts l) (RulesSub.refl _) formed source

theorem heads : HeadPreserving (rules l) :=
  TowerModel.heads_of_level_policy rfl rfl rfl

theorem algebra : CumulativeAlgebra (rules l) :=
  { TowerModel.algebra (L := Nat) with }

theorem preservation {n : Nat} {Γ : Ctx Tower.Head n} {a b T : Tm Tower.Head n}
    (good : CtxFormed (rules l) Γ) (r : Reduces (rules l) a b) (typed : Typed (rules l) Γ a T) :
    Typed (rules l) Γ b T ∧ Equal (rules l) Γ a b T :=
  Reduces.preserve (S := setting l) (facts l) (roots l) (heads l) good r typed

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NumbersWithIdentity
