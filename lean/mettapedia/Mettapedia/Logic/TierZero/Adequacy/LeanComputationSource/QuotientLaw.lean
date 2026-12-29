module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientDomains

/-!
# The closed six-binder quotient law in the source theory

Every specialization is generated from the equality declaration,
the quotient header and the actual type of the partial lift. No
conversion using the quotient equation is needed as an input.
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

open BranchSchedule (Index Listed Key)
open QuotientReduction (specLiftPartial specLiftDomain specLiftRedex specLiftInvType)
open QuotientMembers (quotientScheme quotHead classHead liftHead)
open UnseenValues (headSays)
open NumeralHeader (named)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

variable {N : Type} {M : Places N} {U : Nat} {D : Book N} {old : Library N}
    {Γ : List LocalDecl} {u v : VLevel} {x y A B : Expr} {i : Nat}
    {large : Bool} {directory : Index N} {addresses : Key → N}

abbrev telescope (u v : VLevel) : List LocalDecl :=
  .cdecl (.bvar 4) :: .cdecl (respect v) :: inputs u v

theorem call (lift : Imported old (D.scope M U) (context N U) quotLiftName [u,v] [u,v]
    (canonicalQuotLiftType.instL [u,v])) :
    Has M D old U (telescope u v)
      (specLiftPartial u v (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1))
      (specLiftDomain u (.bvar 5) (.bvar 4) (.bvar 3)) := by
  let ctx := telescope u v
  have domain : Has M D old U ctx (.bvar 5) (.sort u) :=
    slot (.succ (.succ (.succ (.succ (.succ .zeroC)))))
  have rel : Has M D old U ctx (.bvar 4) (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) :=
    slot (.succ (.succ (.succ (.succ .zeroC))))
  have target : Has M D old U ctx (.bvar 3) (.sort v) :=
    slot (.succ (.succ (.succ .zeroC)))
  have fn : Has M D old U ctx (.bvar 2) (.forallE (.bvar 5) (.bvar 4)) :=
    slot (.succ (.succ .zeroC))
  have proof : Has M D old U ctx (.bvar 1)
      (specLiftInvType v (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2)) :=
    slot (.succ .zeroC)
  have first := app (constant (Γ := ctx) lift) domain
  have second := app first rel
  have third := app second target
  have fourth := app third fn
  exact app fourth proof

theorem primitive (ordered : (old.map Prod.fst).Nodup)
    (seen : Listed addresses directory old large (.standard .quotient)) (left : u.WF U) (right : v.WF U)
    (eq : Imported old (directory.book.scope M U) (context N U) eqName [v] [v] (canonicalEqType.instL [v]))
    (lift : Imported old (directory.book.scope M U) (context N U) quotLiftName [u,v] [u,v]
      (canonicalQuotLiftType.instL [u,v])) :
    Row old (directory.book.scope M U) (context N U) quotEqn [u,v] := by
  have representative : Has M directory.book old U (telescope u v) (.bvar 0) (.bvar 5) := slot .zeroC
  have field : Has M directory.book old U (.cdecl (respect v) :: inputs u v) (.bvar 4) (.sort u) :=
    slot (.succ (.succ (.succ (.succ .zeroC))))
  apply row
  exact binder ordered (sort left) (binder ordered relation_sort (binder ordered (sort right)
    (binder ordered function_sort (binder ordered (respect_sort eq)
      (binder ordered field (reduction ordered seen left (call lift) representative))))))

end
end OpenEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
