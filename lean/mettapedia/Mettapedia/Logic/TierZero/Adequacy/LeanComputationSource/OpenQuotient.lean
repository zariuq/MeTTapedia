module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OpenEquation

/-!
# The lift computation below a telescope

The quotient line is available unchanged when the caller introduces
new local variables. The partial lift and the representative supply
the two independent typing premises of the primitive instruction.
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
    {Ω : List (Ty H Empty)} {env : Scope (Names N) Ω} {hs : Facts Judged (Names N) Ω}
    {large : Bool} {directory : Index N} {addresses : Key → N}
    {R f p a : Expr}

def Available (old : Library N) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω)
    (u v : VLevel) :=
  ∃ h e,
    From (Issued old) ⟨Ω,hs,headSays h (quotientScheme e (env.universeAt u) .v438)⟩ ∧
    env.constantAt quotName [u] = quotHead h ∧ env.constantAt quotMkName [u] = classHead h ∧
    env.constantAt quotLiftName [u,v] = liftHead h (env.universeAt v)

theorem Available.push (known : Available old env hs u v)
    {next : Facts Judged (Names N) (expr :: Ω)} (keep : FamilyFormation.below expr hs ⊆ next) :
    Available old env.push next u v := by
  obtain ⟨h,e,line,quot,mk,lift⟩ := known
  refine ⟨under h,under e,?_,congrArg under quot,congrArg under mk,congrArg under lift⟩
  exact Substitutive.more (MixedTransport.move old)
    (Substitutive.weaken (MixedTransport.move old) [expr] line) (fun _ m => keep m)

theorem available (seen : Listed addresses directory old large (.standard .quotient))
    (valid : u.WF U) (path : Extension (directory.book.scope M U) env hs Γ) :
    Available old env hs u v := by
  induction path with
  | start =>
    exact ⟨_,_,seen.quotient M valid,seen.found.quot M U u,seen.found.classOf M U u,
      seen.found.lift M U u v⟩
  | next _ _ ih => exact ih.push (fun _ m => .tail _ m)
  | letE _ _ _ ih => exact ih.push (fun _ m => .tail _ (.tail _ m))

theorem reduction (ordered : (old.map Prod.fst).Nodup)
    (seen : Listed addresses directory old large (.standard .quotient)) (valid : u.WF U)
    (partialLift : Has M directory.book old U Γ (specLiftPartial u v A R B f p) (specLiftDomain u A R B))
    (representative : Has M directory.book old U Γ a A) :
    Proves M directory.book old U Γ (specLiftRedex u v A R B f p a) (.app f a) B := by
  intro Ω env hs path
  obtain ⟨h,e,line,quot,mk,lift⟩ := available (v := v) seen valid path
  obtain ⟨w,_,ty,left,right,typeAt,partialOk⟩ := partialLift path
  obtain rfl := Option.some.inj (left.symm.trans right)
  obtain ⟨arg,_,α,wa,wb,wA,argOk⟩ := representative path
  obtain rfl := Option.some.inj (wa.symm.trans wb)
  obtain ⟨_,_,prior,wp,_⟩ := ArithmeticContext.recover left
  obtain ⟨_,_,prior,wf,_⟩ := ArithmeticContext.recover prior
  obtain ⟨_,_,prior,wB,_⟩ := ArithmeticContext.recover prior
  obtain ⟨_,_,_,wR,_⟩ := ArithmeticContext.recover prior
  obtain ⟨partialWord,_,redex,rhs,domainWord⟩ :=
    QuotientReduction.write_specLiftRedex quot mk lift wA wR wB wf wp wa
  obtain rfl := Option.some.inj (left.symm.trans partialWord)
  obtain rfl := Option.some.inj (typeAt.symm.trans domainWord)
  exact ⟨_,_,_,redex,rhs,wB,.quotient (MixedAnswers.observe M ordered (fun _ m => m) line)
    (MixedAnswers.observe M ordered (fun _ m => m) argOk)
    (MixedAnswers.observe M ordered (fun _ m => m) partialOk)⟩

end
end OpenEquation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
