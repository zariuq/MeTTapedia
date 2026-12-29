module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalQuestion
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening the natural family at the caller's universe parameters

The declaration has no universe arguments of its own. Its recursor
has a new target universe, which can refer to any of the caller's
parameters. In the published directory all four names already have
exactly their addresses in the block. Preparing the recursor only
instantiates the motive level.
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
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Judged)
open UnseenValues (sortAt saying primitive headSays sameHead)
open Mettapedia.Languages.Lean
open GuardedPremises (Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec Spec.Revision
open Spec.Revision.HistoryControls (largeNat)
open Files (Issued)
open _root_.Lean (Name)
open ThreeFamilies (Symbol M Base)
open NaturalEquations (page library)
open Lean4Lean (VLevel)

open NaturalConversion (recInfo)
open NumeralHeader (named)
open QuotientMembers (member constructorOf recursor)
open ConstructorLookup (first following)

namespace NaturalNames

noncomputable section

open Mettapedia.GSLT.LanguageDef
open ReadbackOrigins (Path)
open NaturalPublication (mode)
open Elimination (oneAt under)
open UnseenValues (const)
open AppliedFamily (field)
open InductiveAdmission (declaration)
open ContextualAssumptions (Locals)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {U : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged Base Ω}

open Spec.Revision.CanonicalRecursion (display)
open MotiveTemplate (template)

variable {u : VLevel}

open OpenContributions (Extension)
open DeclarationOrigins (Origin)

theorem initial (U : Nat) : Extension (vocabulary U) (vocabulary U) (context Symbol U) [] :=
  .start (fun _ => rfl)

theorem initial_context (U : Nat) : (book U).Context (vocabulary U) (context Symbol U) [] :=
  ⟨ReadbackScope.State.start rfl (separate U),.initial,.plain (initial U)⟩

abbrev internal := template (display natDecl)

theorem choices (U : Nat) (u : VLevel) (c : Name) (ls : List VLevel) :
    MotiveInstance.choose (vocabulary U) (named 0) u internal c ls = (vocabulary U).constantAt c ls := by
  classical
  unfold MotiveInstance.choose internal
  rw [PublishedNames.template]
  cases hit : BlockNames.find c (PublishedNames.entries natDecl) with
  | none => rfl
  | some role =>
    simp only
    split
    · rename_i selected
      subst ls
      have inside := (PublishedNames.find_iff NumericOwner.distinct).mp hit
      change (c,role) ∈ [(natName,.member 0),(natZeroName,.ctor 0 0),
        (natSuccName,.ctor 0 1),(recName,.recursor 0)] at inside
      simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at inside
      rcases inside with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [MotiveInstance.member]
        exact (layout U).typeOf.symm
      · rw [MotiveInstance.constructor]
        exact (layout U).zero.symm
      · rw [MotiveInstance.constructor]
        exact (layout U).succ.symm
      · rw [MotiveInstance.recursor]
        exact (recursor_at U u).symm
    · rfl

theorem actual (U : Nat) (u : VLevel) :
    MotiveInstance.actual (vocabulary U) (named 0) u internal = vocabulary U := by
  have known : MotiveInstance.choose (vocabulary U) (named 0) u internal = (vocabulary U).constantAt :=
    funext fun c => funext (choices U u c)
  rw [MotiveInstance.actual,known]
  rfl

theorem prepared (U : Nat) (u : VLevel) (x : Expr) :
    (MotiveInstance.prepared (vocabulary U) (named 0) u internal).write x =
      (vocabulary U).write (x.instL [u]) := by
  rw [MotiveInstance.read,actual]
  rfl

theorem published (hs : Facts Judged Base Ω) :
    Path library hs (named 0) (declaration (oneAt noSorts) (mode .large)
      (NumeralHeader.recursiveAt noSorts) contents) :=
  .start NaturalMembers.present

theorem same_name (hs : Facts Judged Base Ω) :
    From (Issued library) ⟨Ω,hs,sameHead (named 0) (named 0)⟩ :=
  (HeadIntroductions.seen NaturalMembers.present).1

theorem type_header (locals : Locals hs) :
    From (Issued library) ⟨Ω,hs,headSays (member (named 0) first)
      (saying (sortAt noSorts (oneAt noSorts)) primitive)⟩ := by
  have layout : MemberBounds.Formers (named 0) (const (.var .zero)) 0
      (contents (Ω := Ω)) [sortAt noSorts (oneAt noSorts)] := .next .finish
  exact (Origin.former (published hs) ((layout.selected locals).mpr ⟨0,rfl,rfl⟩)).source

theorem zero_header (locals : Locals hs) :
    From (Issued library) ⟨Ω,hs,headSays (constructorOf (member (named 0) first) first)
      (saying natType primitive)⟩ :=
  (Origin.constructorAt (published hs) ((MemberBounds.constructor_iff M locals opened).mpr
    ⟨0,0,typeRow,rfl,rfl,rfl,rfl⟩)).source

theorem succ_header (locals : Locals hs) :
    From (Issued library) ⟨Ω,hs,headSays (constructorOf (member (named 0) first) (following first))
      (saying (field natType (under natType)) primitive)⟩ :=
  (Origin.constructorAt (published hs) ((MemberBounds.constructor_iff M locals opened).mpr
    ⟨0,1,typeRow,rfl,rfl,rfl,rfl⟩)).source

theorem into (wf : u.WF U) :
    From (Issued library) ⟨params U,context Symbol U,RecursorTarget.ask
      (mode .large) ((vocabulary U).universeAt u)⟩ := by
  obtain ⟨C⟩ := exists_interpretation Base
  have known := (LevelFacts.levels M C library wf wf).mpr rfl
  exact (RecursorTarget.available noParameters M (D := From (Issued library))
    (pageOf logicText).derivesBy_closed (context Symbol U)).any _ known

theorem rec_header (wf : u.WF U) :
    ∃ t, (vocabulary U).write (recInfo.type.instL [u]) = some t ∧
      From (Issued library) ⟨params U,context Symbol U,headSays (recursor (member (named 0) first)
        ((vocabulary U).universeAt u)) (saying t primitive)⟩ := by
  have start := ready (initial_context U)
  have valid : RecursorQuestions.Request.valid internal (.typeOf 0) := by
    change 0 < internal.ntypes
    decide +kernel
  obtain ⟨out,found,_⟩ := MotivePolicy.unique u start (MethodContext.issued library) valid
  erw [SpecializedOutput.type_input _ _ _ page.input.shape] at found
  have signature := (SpecializedOutput.type_iff (vocabulary U) (named 0) u page.input.shape
    start (MethodContext.issued library) page.policy (j := 0) (by decide +kernel) out.type).mp
    ⟨_,_,found⟩
  have stated : (MotiveInstance.actual (vocabulary U) (named 0) u internal).write
      ((page.policy.signature (display largeNat.d) 0).instL [u]) = some out.type := signature
  rw [actual,DisplayedRecursor.fixed (show DisplayedRecursor.Canonical largeNat.d from NaturalEquations.canonical)]
    at stated
  exact ⟨out.type,stated,(Origin.eliminator (published _) (into wf) found).source⟩

end
end NaturalNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
