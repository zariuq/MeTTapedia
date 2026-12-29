module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorParameters
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# From named constants to the initial recursor question

Opening a declaration adds a fresh head without assuming any
properties of the family. The type question does not ask for
an equation. The constructor questions use the same signature.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RecursorOpening

open Elimination (block)
open UnseenValues (head const)
open ContainerInstance (substitute)
open ConstructorLookup (first)
open DeclaredFeatures (recTy)
open RecursionSteps (question)
open MethodTargets (code)
open MethodRows (Permits)
open EquationRendering (Writes)
open MotiveTable (member)
open ScopedConstructors (Width)
open InductiveAdmission (shift recursorAt test Method)
open RecursorParameters (Aligned Prefix)
open Introductions (Clear)
open Mettapedia.Languages.Lean
open Spec.RecursorQuestions (Request answered)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {env : FieldIndices.Scope B Γ} {decl : InductDecl}
    {owner : T B Γ head} {m : T B Γ level} {flag : T B Γ recTy}
    {b : T B (head :: Γ) block} {d : T B Γ block} {r : Request}

/-- No part of a recursive call is supplied yet. The initial operation
is a function of the type former. -/
noncomputable def start (owner : T B Γ head) (m : T B Γ level) (flag : T B Γ recTy) :
    MethodSteps.State B Γ :=
  ⟨owner,flag,const (.var .zero),const (recursorAt noSorts (.var .zero) (shift m))⟩

theorem start_at (i : Nat) :
    substitute (start owner m flag).recursors (member owner i) =
      const (recursorAt noSorts (member owner i) m) := by
  change const (recursorAt noSorts (member owner i) (substitute (shift m) (member owner i))) = _
  rw [show substitute (shift m) (member owner i) = m from inst_weaken _ _]

/-- At the outer boundary the freshly bound family, the recursor
names and the target universe have to be those of this declaration.
An arbitrary rendering of constants would allow an unrelated
family's recursor to be used in a recursive field. -/
structure Signature (env : FieldIndices.Scope B Γ) (decl : InductDecl)
    (owner : T B Γ head) (m : T B Γ level) : Prop where
  valid : decl.Scoped
  locals : Width env 0
  atLevel : env.universeAt (RecursorProducts.destination decl) = m
  constants : ∀ j, j < decl.ntypes →
    env.constantAt (decl.recNameOf j) (VLevel.params decl.recUvars) =
      recursorAt noSorts (member owner j) m

structure Fresh (hs : Facts Judged B Γ) : Prop where
  active : MethodContext.Local hs
  separate : ∀ a ∈ hs, Clear (judgment% "motive") a ∧ Clear (judgment% "method") a

theorem initial (names : Signature env decl owner m) (facts : Fresh hs) :
    Prefix hs (start owner m flag) env [] decl 0 m := by
  refine ⟨names.valid,facts.active,facts.separate,names.locals,rfl,names.atLevel,?_⟩
  intro i known
  rw [RecursorQuestions.start,InductDecl.recConst,FieldIndices.Scope.write]
  change _ = some (substitute (start owner m flag).recursors (member owner i))
  rw [start_at]
  exact congrArg (fun h => some (const h)) (names.constants i known)

theorem agrees [DecidableEq V] (lib : MethodContext.Library A)
    (names : Signature env decl owner m) (facts : Fresh hs)
    (rows : Aligned decl hs (start owner m flag) env [] 0 b d)
    (valid : r.valid decl) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question (start owner m flag) m first b d (code (start owner m flag) r) out⟩ ↔
      Permits (start owner m flag) (ConstructorOrder.table decl) ∧ Writes env (answered decl r) out :=
  RecursorParameters.whole lib valid (initial names facts) rows out

/-- Under the declaration binder the goal in Declare is exactly
the type question for the first member at universe zero. -/
noncomputable def initialState (flag : T B Γ recTy) : MethodSteps.State B (head :: Γ) :=
  start (.var .zero) (zeroAt noSorts) (shift flag)

theorem test_at (d : T B Γ block) (out : EquationSteps.Equation B (head :: Γ)) :
    test flag d out.left out.right out.type =
      question (initialState flag) (zeroAt noSorts) first (shift (shift d)) (shift d)
        (code (initialState flag) (.typeOf 0)) out := by
  rfl

theorem method_iff [DecidableEq V] (lib : MethodContext.Library A)
    {opened : FieldIndices.Scope B (head :: Γ)}
    (names : Signature opened decl (.var .zero) (zeroAt noSorts))
    (facts : Fresh (FamilyFormation.below head hs))
    (rows : Aligned decl (FamilyFormation.below head hs) (initialState flag) opened [] 0
      (shift (shift d)) (shift d))
    (nonempty : 0 < decl.ntypes) :
    Method (From A) hs flag d ↔ Permits (initialState flag) (ConstructorOrder.table decl) := by
  have valid : Request.valid decl (.typeOf 0) := nonempty
  constructor
  · rintro ⟨x,y,t,read⟩
    rw [test_at d ⟨x,y,t⟩] at read
    exact ((agrees lib names facts rows valid _).mp read).1
  · intro authorized
    obtain ⟨out,hit,_⟩ := (RecursorParameters.determined lib valid (initial names facts) rows).mpr authorized
    exact ⟨out.left,out.right,out.type,(test_at d out).symm ▸ hit⟩

end RecursorOpening
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
