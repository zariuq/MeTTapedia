module

public import Mettapedia.GSLT.Core.StoppingMonitor
public import Mettapedia.GSLT.Core.ComputationQuotient
public import Mettapedia.GSLT.Compilation.Uniform.CompiledGSLT

/-! # Observing sequences of object moves

Every source move contributes its destination, including a move whose
destination coincides with its source. An observer reads its initial
object before this word. Object rows outside the encoded image cannot
appear halfway through a trace starting at an encoded object.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.CompiledMoveObservations

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open ComputationQuotient (Split)
open IndexedOperational (ExecutionPath)
open StoppingMonitor (Reading letters)

variable {X Y : Type*}

def reading (step : X → X → Prop) (encode : X → Y) : Reading (equalityGSLT X step) Y where
  read := encode
  congr equal := congrArg encode equal

theorem records (step : X → X → Prop) (encode : X → Y) (s t : X) (word : List Y) :
    Split.Trace (fun l a b => step a b ∧ encode b = l) s word t ↔
      ∃ p : ExecutionPath (equalityGSLT X step) s t, letters (reading step encode) p = word := by
  constructor
  · intro path
    induction path with
    | nil => exact ⟨.refl _,rfl⟩
    | cons edge _ ih =>
      obtain ⟨p,rfl⟩ := ih
      exact ⟨.cons ⟨edge.1⟩ p,congrArg (· :: _) edge.2⟩
  · rintro ⟨p,rfl⟩
    induction p with
    | refl => exact .nil _
    | cons head _ ih => exact .cons ⟨head.down,rfl⟩ ih

/-- Exact one-step readback gives a single decoded path for the whole
word, including its endpoint. Intermediate existential choices must
belong to that same path. -/
theorem readback (step : X → X → Prop) (next : Y → Y → Prop) (encode : X → Y)
    (exactMoves : ∀ x y, next (encode x) y ↔ ∃ t, y = encode t ∧ step x t)
    (s : X) (word : List Y) (out : Y) :
    Split.Trace (fun l a b => next a b ∧ b = l) (encode s) word out ↔
      ∃ t, Split.Trace (fun l a b => step a b ∧ encode b = l) s word t ∧ encode t = out := by
  induction word generalizing s out with
  | nil =>
    constructor
    · intro path; cases path; exact ⟨s,.nil _,rfl⟩
    · rintro ⟨t,path,eq⟩; cases path; exact eq ▸ .nil _
  | cons letter word ih =>
    constructor
    · intro path
      cases path with
      | cons head tail =>
        obtain ⟨u,same,edge⟩ := (exactMoves s _).mp head.1
        obtain ⟨t,rest,outEq⟩ := (ih u out).mp (same ▸ tail)
        exact ⟨_,.cons ⟨edge,same.symm.trans head.2⟩ rest,outEq⟩
    · rintro ⟨t,path,rfl⟩
      cases path with
      | cons head tail =>
        exact .cons ⟨(exactMoves _ _).mpr ⟨_,rfl,head.1⟩,head.2⟩ ((ih _ _).mpr ⟨_,tail,rfl⟩)

theorem path_readback (step : X → X → Prop) (next : Y → Y → Prop) (encode : X → Y)
    (exactMoves : ∀ x y, next (encode x) y ↔ ∃ t, y = encode t ∧ step x t) (s : X) (word : List Y) (out : Y) :
    Split.Trace (fun l a b => next a b ∧ b = l) (encode s) word out ↔
      ∃ (t : X) (p : ExecutionPath (equalityGSLT X step) s t), letters (reading step encode) p = word ∧ encode t = out := by
  rw [readback step next encode exactMoves]
  constructor
  · rintro ⟨t,path,eq⟩
    obtain ⟨p,wordEq⟩ := (records step encode _ _ _).mp path
    exact ⟨t,p,wordEq,eq⟩
  · rintro ⟨t,p,wordEq,eq⟩
    exact ⟨t,(records step encode _ _ _).mpr ⟨p,wordEq⟩,eq⟩

theorem map_letters {Z : Type*} (step : X → X → Prop) (encode : X → Y) (observe : Y → Z)
    {s t : X} (p : ExecutionPath (equalityGSLT X step) s t) :
    (letters (reading step encode) p).map observe = letters (reading step (observe ∘ encode)) p := by
  induction p with
  | refl => rfl
  | cons _ _ ih => exact congrArg (_ :: ·) ih

namespace Language

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.Uniform

def row (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr)
    (s : ObjectTerm language bound type) := EquationRules.placeRow bound type s.val

abbrev objectSystem (env : RelationEnv) (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr) :=
  equalityGSLT (ObjectTerm language bound type) (TypedEquations.ObjectMove env language bound type)

theorem compiled_words {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply) :
    ∃ program, EquationRules.clausesOf canonical supply = .ok program ∧
      EquationRules.compile authored supply = .ok (DemandTransformation.runRules program EquationRules.moves) ∧
      ∀ (bound : List TypeExpr), bound ∈ collectionFreeContexts FreeTypeContext.empty →
      ∀ (s : ObjectTerm canonical bound type) (word : List Expr) (out : Expr),
      Split.Trace (fun l a b => DemandTransformation.Moves (DemandRules.premiseRelations env canonical)
        program EquationRules.moves a b ∧ b = l) (row canonical bound type s) word out ↔
      ∃ (t : ObjectTerm canonical bound type) (p : ExecutionPath (objectSystem env canonical bound type) s t),
        letters (reading (TypedEquations.ObjectMove env canonical bound type) (row canonical bound type)) p = word ∧
          row canonical bound type t = out := by
  obtain ⟨program,clauses,output,semantics⟩ := verified
  refine ⟨program,clauses,output,?_⟩
  intro bound admitted s word out
  exact path_readback (TypedEquations.ObjectMove env canonical bound type) _ (row canonical bound type)
    (semantics admitted).1 s word out

end Language
end Mettapedia.GSLT.Compilation.CompiledMoveObservations
