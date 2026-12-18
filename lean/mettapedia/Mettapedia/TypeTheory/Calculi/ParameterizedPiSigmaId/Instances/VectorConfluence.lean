module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorPrograms
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorSystemDevelopment
public import Mathlib.Data.Fin.VecNotation

/-!
# Uniqueness of computed vector answers

Present the two raw vector equations by left-linear constructor
patterns. The stored parameter and the index get independent slots:
consistency of their values is a typing question, not a second
occurrence of a pattern variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

open FamilyVectors FamilyVectorsEliminator FamilyVectorsEliminatorExamples
open AlgebraicSchema AlgebraicParallel ConversionCoherence ConstructorSystem

namespace Equations

open VectorComputations (call)

def nilLeft : Term 6 := call (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (.app (.const vnil) (.var 5))

def consLeft : Term 9 := call (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (appSpine (.const vcons) [.var 5,.var 6,.var 7,.var 8])

def consRight : Term 9 := appSpine (.var 3) [.var 6,.var 7,.var 8,
    call (.var 0) (.var 1) (.var 2) (.var 3) (.var 6) (.var 8)]

inductive Rule : {n : ℕ} → Term n → Term n → Prop where
  | nil : Rule nilLeft (.var 2)
  | cons : Rule consLeft consRight

theorem instance_step {n m : ℕ} {l r : Term n} (rule : Rule l r)
    (σ : Sub Tower.Head n m) : VecIota (subst σ l) (subst σ r) := by
  cases rule
  · exact .vnil (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5)
  · exact .vcons (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8)

def presentation : SchemaPresentation rulesElim where
  schema := Rule
  sound := instance_step
  cover := by
    intro n l r step
    change VecIota l r at step
    cases step with
    | vnil a p _ h k b => exact ⟨_,_,_,![a,p,r,h,k,b],.nil,rfl,rfl⟩
    | vcons a p z h k b m x xs => exact ⟨_,_,_,![a,p,z,h,k,b,m,x,xs],.cons,rfl,rfl⟩

def defined (k : DeclName) := k = vecElim

theorem side {m : ℕ} {l r : Term m} (rule : Rule l r) :
    LeftSide defined l vecElim 6 := by
  cases rule
  · have ne : ¬ defined vnil := by simp [defined,vnil,vecElim]
    exact .app (.app (.app (.app (.app (.app (.const _) (.var _)) (.var _)) (.var _))
      (.var _)) (.var _)) (.app (.const ne) (.var _))
  have ne : ¬ defined vcons := by simp [defined,vcons,vecElim]
  exact .app (.app (.app (.app (.app (.app (.const _) (.var _)) (.var _)) (.var _))
      (.var _)) (.var _)) (.app (.app (.app (.app (.const ne) (.var _)) (.var _)) (.var _)) (.var _))

theorem once {m : ℕ} {l r : Term m} (rule : Rule l r) :
    ∀ i, variableMultiplicity i l = 1 := by
  cases rule <;> decide +kernel

theorem covered {m : ℕ} {l r : Term m} (rule : Rule l r) (i : Fin m)
    (_ : 0 < variableMultiplicity i r) : 0 < variableMultiplicity i l := by
  rw [once rule i]
  decide

def system : ConstructorSystem.System Tower.Head where
  schema := Rule
  defined := defined
  arity := fun _ => 6
  left h := ⟨vecElim,rfl,by decide,side h⟩
  linear := fun h i => (once h i).le
  covered := covered
  determined := determined_of_disjoint (defined := defined)
    (fun h => ⟨_,_,side h⟩) covered (by
      intro m n l r a b first second overlap
      cases first <;> cases second <;> first | rfl |
        simp [nilLeft,consLeft,call,appSpine,unifiable,vnil,vcons] at overlap)

def package : ConstructorPresentation rulesElim where
  presentation := presentation
  system := system
  same _ _ := .rfl
  symmetric := ⟨fun _ _ => levelsElim.headEq_symm⟩

theorem church_rosser : ChurchRosser rulesElim := package.churchRosser

variable {n : ℕ}

theorem const_normal (name : DeclName) : Normal rulesElim (.const name : Term n) := by
  apply Normal.const
  intro t step
  change VecIota _ _ at step
  cases step

theorem lit_normal (k : ℕ) : Normal rulesElim (lit k : Term n) := by
  induction k with
  | zero => exact const_normal _
  | succ k ih =>
    apply Normal.app (const_normal succ) ih
    · intro body e; cases e
    intro t step
    change VecIota _ _ at step
    cases step

theorem vector_normal (xs : List ℕ) :
    Normal rulesElim (spine .num (xs.map lit) : Term n) := by
  induction xs with
  | nil =>
    apply Normal.app (const_normal vnil) (const_normal num)
    · intro body e; cases e
    intro t step
    change VecIota _ _ at step
    cases step
  | cons x xs ih =>
    rw [List.map_cons,spine,consC]
    refine Normal.app ?_ ih ?_ ?_
    · refine Normal.app ?_ (lit_normal x) ?_ ?_
      · refine Normal.app ?_ (lit_normal _) ?_ ?_
        · apply Normal.app (const_normal vcons) (const_normal num)
          · intro body e; cases e
          intro t step; change VecIota _ _ at step; cases step
        · intro body e; cases e
        intro t step; change VecIota _ _ at step; cases step
      · intro body e; cases e
      intro t step; change VecIota _ _ at step; cases step
    · intro body e; cases e
    intro t step; change VecIota _ _ at step; cases step

end Equations

/-- Not just existence: every normal result has exactly the constructor
tree calculated independently in the list model. -/
theorem Program.vector_unique {k : ℕ} {t : Term 0} {v : Env vacant → Val (.vec .num k)}
    (p : Program vacant (.vec .num k) t v) :
    ∃! result, Run t result ∧ Normal rulesElim result := by
  obtain ⟨ys,_,_,reduced⟩ := p.vector_normal
  refine ⟨_,⟨reduced,Equations.vector_normal ys⟩,?_⟩
  rintro other ⟨steps,normal⟩
  exact Equations.package.eq_of_normal normal (Equations.vector_normal ys)
    (.trans _ _ _ (.symm _ _ (stepStar_implies_conv (rules := rulesElim) steps))
      (stepStar_implies_conv (rules := rulesElim) reduced))

theorem Program.vector_join {k : ℕ} {t : Term 0} {v : Env vacant → Val (.vec .num k)}
    (p : Program vacant (.vec .num k) t v) {a : Term 0} (run : Run t a) :
    Run a (spine .num ((v empty).val.map lit)) := by
  obtain ⟨ys,_,rfl,reduced⟩ := p.vector_normal
  have conv : Conv rulesElim.headEq a (spine .num ((v empty).val.map lit)) rulesElim.computation :=
    .trans _ _ _ (.symm _ _ (stepStar_implies_conv (rules := rulesElim) run))
      (stepStar_implies_conv (rules := rulesElim) reduced)
  obtain ⟨join,first,second⟩ := Equations.church_rosser conv
  rwa [Normal.stepStar (rules := rulesElim) (Equations.vector_normal _) second] at first

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
