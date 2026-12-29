module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorContext
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Every recursor answer comes from a motive or method of the block

Induction on the source judgments follows the actual binders through
both stages of a recursor. The final question reads a local motive or
method. Its recorded range determines the permitted public slot.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head sameLevel sortAt zeroAt convert prop)
open FieldIndices (Scope)
open Elimination (inside bindsAt under)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec (Expr LocalDecl Revision LocalTyLookup LocalValLookup)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open ContextualAssumptions (Locals letFacts)
open SelectedSpine (TermAt)
open ScopeReflection (Separates Slots)
open AppliedFamily (field appAt)
open ContainerInstance (substitute)
open ReadbackScope (Reads)
open OpenContributions (Extension)
open _root_.Lean (Name DefinitionSafety)


open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open Mettapedia.GSLT.LanguageDef
open CoreReadback (Book)
open GuardedPremises (unit empty)

open Articles (scheme issued)
open UnseenValues (headSays saying sameHead declared atLevel forLevels operationOf secondOf
  saysOperation levelsOperation saysJudgment)
open HeadInstantiation (inContext openAt)
open ParametricSource (ParameterTerms)
open GuardedPremises (Local)

open ReadbackOrigins (Path tag reached)
open UnseenValues (const primitive defined)
open EquationPermission (elimination)
open Elimination (block)
open InductiveAdmission (declaration typeOfAt recursorAt)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos)
open ConstructorMember (ctorName)
open RecursorConclusions (demand)
open QuotientMembers (member quotientSchemeRaw classSortAt quotHead classHead liftHead indHead
  quotType classType liftType indType)

open FieldIndices.Scope (position)
open ConstructorLookup (first following nth after seqTy Row tableOfRows chosen)
open ConstructorLookup.Written (Skip Pick)
open RecordSources (rows)
open Elimination (paramAt whereAt formerAt)

open BlockFormation (nestedAt)
open InductiveAdmission (goal memberAt)
open MethodSources (ruleOfAt)
open ConstructorLookup (ctor done stop marker)
open ConstructorFormation (repeats)
open RepeatedRows (row)
open RecursorSubstitution (Map apply)
open MemberBounds (position_under)

namespace RecursorRanges

noncomputable section

variable {N : Type} {Ω Δ : List (Ty H Empty)} {h : T (Names N) Ω head}
    {widths : List Nat} {j i : Nat} {d : T (Names N) Ω seqTy} {b : T (Names N) Ω block}
    {g : T (Names N) Ω goal}

open Introductions (Clear)
open RecursorFacts (motive method raiseFact)
open RecursionInstances (withMotive withFamily)
open MethodInstances (bindMethod)

open Introductions (Predicate)
open RecursionInstances (real)

inductive AtMethods (widths : List Nat) : Predicate (Names N) where
  | checked {Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Δ}
      {h : T (Names N) Δ head} {k i r p s b d g l v y} :
      (Context widths h hs → ∀ j n, k = position j → i = position n →
        Rows widths j n d → Legal widths h g) →
      AtMethods widths ⟨Δ,hs,MethodSources.ask h k i r p s b d g l v y⟩

inductive AtBlock (widths : List Nat) : Predicate (Names N) where
  | checked {Δ : List (Ty H Empty)} {hs : Facts Judged (Names N) Δ}
      {h : T (Names N) Δ head} {m k r p s b d g l v y} :
      (Context widths h hs → ∀ j, k = position j → Block widths j d → Legal widths h g) →
      AtBlock widths ⟨Δ,hs,RecursionInputs.ask h m k r p s b d g l v y⟩

variable {old : Library N} {hs : Facts Judged (Names N) Ω} {r : T (Names N) Ω recTy}
    {p s : T (Names N) (head :: Ω) expr} {l v y : TermAt N Ω} {m : T (Names N) Ω level}

theorem method_request {src : T (Names N) (head :: Ω) seqTy}
    (ctx : Context widths h hs) (rows : Rows widths j i d)
    (seen : From (Issued old)
      ⟨Ω,hs,MethodSources.ask h (position j) (position i) r p s src d g l v y⟩) :
    Legal widths h g := by
  have known := MethodDerivations.introductions.induct
    (by rintro _ ⟨_,_,rfl⟩; nofun) (AtMethods widths) (by
      intro q step _ _
      cases step with
      | ordinary h k i r p s f w n b d g l v y _ _ more =>
        refine .checked ?_
        intro ctx j slot atK atI layout
        subst k i
        cases layout with
        | ordinary found lt tail =>
          have next := ctx.withMethod found lt f w
            (substitute p (ctorName h (position j) (position slot)))
          cases more.2 next.methods rfl with
          | checked ih =>
            exact Legal.pull (ih next j (slot+1) (position_under _)
              (congrArg following (position_under _)) tail.push)
      | restored h k i r p s a c f w n b d g l v y _ more =>
        refine .checked ?_
        intro ctx j slot atK atI layout
        subst k i
        cases layout with
        | restored found lt tail =>
          have next := ctx.withMethod found lt f w c
          cases more.2 next.methods rfl with
          | checked ih =>
            exact Legal.pull (ih next j (slot+1) (position_under _)
              (congrArg following (position_under _)) tail.push)
      | nextFamily h k i r p s b d g l v y more =>
        refine .checked ?_
        intro ctx j slot atK atI layout
        subst k i
        cases layout with
        | boundary _ tail =>
          cases more.2 ctx.methods rfl with
          | checked ih => exact ih ctx (j+1) 0 rfl rfl tail
      | record h k r p s w n f witness u c t b d g l v y _ _ more =>
        refine .checked ?_
        intro ctx j slot atK atI layout
        cases layout with
        | label tail =>
          cases more.2 ctx.methods rfl with
          | checked ih => exact ih ctx j slot atK atI tail
      | repeatGroup h k i r p s b d g l v y more =>
        refine .checked ?_
        intro ctx j slot atK atI layout
        cases layout with
        | copies tail =>
          cases more.2 ctx.methods rfl with
          | checked ih => exact ih ctx j slot atK atI tail
      | typeGoal h k i r p s d t f w q y hit _ =>
        refine .checked ?_
        intro ctx _ _ _ _ _
        exact ctx.motiveAt ((RecursorFacts.motive_iff
          (by rintro _ ⟨_,_,rfl⟩; nofun) d t f w q).mp hit.1)
      | ruleGoal h k i r p s c f w b z l v y hit _ =>
        refine .checked ?_
        intro ctx _ _ _ _ _
        exact ctx.methodAt ((RecursorFacts.method_iff
          (by rintro _ ⟨_,_,rfl⟩; nofun) c f w b z).mp hit.1)) seen ctx.methods rfl
  cases known with
  | checked ih => exact ih ctx j i rfl rfl rows

theorem block_request {src : T (Names N) (head :: Ω) block}
    (ctx : Context widths h hs) (layout : Block widths j b)
    (seen : From (Issued old)
      ⟨Ω,hs,RecursionInputs.ask h m (position j) r p s src b g l v y⟩) :
    Legal widths h g := by
  have known := RecursionDerivations.introductions.induct
    (by rintro _ ⟨_,_,rfl⟩; nofun) (AtBlock widths) (by
      intro q step _ _
      cases step with
      | parameter h m r p s a b d g l v y more =>
        refine .checked ?_
        intro ctx j _ shape
        cases shape with
        | param tail =>
          cases more.2 ctx.push.recursion rfl with
          | checked ih => exact Legal.pull (ih ctx.push 0 rfl tail)
      | member h m k r p s t a b d g l v y _ more =>
        refine .checked ?_
        intro ctx j atK shape
        subst k
        cases shape with
        | family lt tail =>
          have next := ctx.withFamily lt p t
          cases more.2 next.recursion rfl with
          | checked ih =>
            exact Legal.pull (ih next (j+1) (congrArg following (position_under _))
              (tail.opened (real h (position j) p)))
      | nested h m k r p s f w t a b d g l v y _ more =>
        refine .checked ?_
        intro ctx j atK shape
        subst k
        cases shape with
        | nested lt tail =>
          have next := ctx.withType lt p t w
          cases more.2 next.recursion rfl with
          | checked ih =>
            exact Legal.pull (ih next (j+1) (congrArg following (position_under _)) (tail.opened w))
      | methods h m k r p s b d g l v y request =>
        refine .checked ?_
        intro ctx j _ shape
        cases shape with
        | finish rows => exact method_request ctx rows request.1) seen ctx.recursion rfl
  cases known with
  | checked ih => exact ih ctx j rfl layout

theorem request (locals : Locals hs) (layout : Block widths 0 b)
    (seen : From (Issued old) ⟨Ω,hs,demand h m r b g l v y⟩) :
    Legal widths h g :=
  block_request (Context.start locals) layout seen

end
end RecursorRanges
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
