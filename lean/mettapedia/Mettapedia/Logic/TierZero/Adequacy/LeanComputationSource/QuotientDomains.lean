module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OpenQuotient

/-!
# Domains of the quotient computation in the source theory

The relation, codomain and function introduce independent binders.
Respect for the relation uses the equality type at the codomain's
level. All evaluations below that binder use the original function
and the two bound representatives.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Spec
open FamilyFormation.WrittenOut (T noSorts)
open Files (Names Issued)
open Ordinary (From params context)
open FieldIndices (Scope)
open Lean4Lean (VLevel)
open UnseenValues (expr level head sortAt convert)
open Elimination (inside under)
open GuardedPremises (Facts)
open CodedDerivations (Places)
open JudgmentsWithProofs (exists_interpretation pageOf)
open LogicRange (Judged)
open DeclarationOrder (Library)
open PublicDirectory (Book)
open OpenContributions (Extension aligned)
open MixedAnswers (Compared Imported Spelled)
open PrimitiveEquation (Input Row)
open _root_.Lean (Name)

namespace OpenEquation

noncomputable section

open QuotientReduction (specLiftInvType)

variable {N : Type} {M : Places N} {U : Nat} {D : Book N} {old : Library N}
    {Γ : List LocalDecl} {u v : VLevel} {x y A B : Expr} {i : Nat}

abbrev relation : Expr := .forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))

abbrev function : Expr := .forallE (.bvar 2) (.bvar 1)

abbrev respect (v : VLevel) : Expr :=
  specLiftInvType v (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)

abbrev inputs (u v : VLevel) : List LocalDecl :=
  [.cdecl function,.cdecl (.sort v),.cdecl relation,.cdecl (.sort u)]

abbrev both (u v : VLevel) : List LocalDecl :=
  .cdecl (.bvar 4) :: .cdecl (.bvar 3) :: inputs u v

abbrev related : Expr := .app (.app (.bvar 4) (.bvar 1)) (.bvar 0)

theorem relation_sort :
    Has M D old U [.cdecl (.sort u)] relation (.sort (.imax u (.imax u (.succ .zero)))) :=
  product (slot .zeroC) (product (slot (.succ .zeroC)) (sort (u := .zero) trivial))

theorem function_sort : Has M D old U [.cdecl (.sort v),.cdecl relation,.cdecl (.sort u)]
    function (.sort (.imax u v)) :=
  product (slot (.succ (.succ .zeroC))) (slot (.succ .zeroC))

theorem related_sort : Has M D old U (both u v) related (.sort .zero) := by
  have rel : Has M D old U (both u v) (.bvar 4)
      (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) :=
    slot (.succ (.succ (.succ (.succ .zeroC))))
  have second : Has M D old U (both u v) (.app (.bvar 4) (.bvar 1))
      (.forallE (.bvar 5) (.sort .zero)) :=
    app rel (slot (.succ .zeroC))
  exact app second (slot .zeroC)

theorem equal_images (eq : Imported old (D.scope M U) (context N U) eqName [v] [v]
    (canonicalEqType.instL [v])) :
    Has M D old U (.cdecl related :: both u v)
      (.app (.app (.app (.const eqName [v]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
        (.app (.bvar 3) (.bvar 1))) (.sort .zero) := by
  let ctx := LocalDecl.cdecl related :: both u v
  have fn : Has M D old U ctx (.bvar 3) (.forallE (.bvar 6) (.bvar 5)) :=
    slot (.succ (.succ (.succ .zeroC)))
  have left : Has M D old U ctx (.app (.bvar 3) (.bvar 2)) (.bvar 4) :=
    app fn (slot (.succ (.succ .zeroC)))
  have right : Has M D old U ctx (.app (.bvar 3) (.bvar 1)) (.bvar 4) :=
    app fn (slot (.succ .zeroC))
  have equality : Has M D old U ctx (.const eqName [v])
      (.forallE (.sort v) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :=
    constant eq
  have atType : Has M D old U ctx (.app (.const eqName [v]) (.bvar 4))
      (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) :=
    app equality (slot (.succ (.succ (.succ (.succ .zeroC)))))
  have first : Has M D old U ctx (.app (.app (.const eqName [v]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
      (.forallE (.bvar 4) (.sort .zero)) :=
    app atType left
  exact app first right

theorem respect_sort (eq : Imported old (D.scope M U) (context N U) eqName [v] [v]
    (canonicalEqType.instL [v])) : Has M D old U (inputs u v) (respect v)
      (.sort (.imax u (.imax u (.imax .zero .zero)))) :=
  product (slot (.succ (.succ (.succ .zeroC))))
    (product (slot (.succ (.succ (.succ (.succ .zeroC)))))
      (product related_sort (equal_images eq)))

end
end OpenEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
