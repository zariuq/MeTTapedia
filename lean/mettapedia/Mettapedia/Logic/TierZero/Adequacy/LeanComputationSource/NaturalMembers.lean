module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalEquations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorMember
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecordOpening
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The natural numbers, their constructors and their recursor

The same sealed declaration supplies the three public signatures and both equations in one scope.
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
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace NaturalMembers

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (head convert const saying sameHead headSays sortAt primitive)
open Files (Names Issued)
open Ordinary (From params context)
open DeclarationOrder (Library)
open MixedAnswers (Compared Spelled Aligned Imported)
open Spec Spec.Revision
open Spec.Revision.HistoryControls (admitted largeNat)
open NaturalPublication (line header family oneLevel mode)
open ThreeFamilies (Symbol M Base Host)
open Spec.NatLitArith (litE natE zeroE succE succC)
open Spec.CheckControls (motive succMinor tNat tZ tS)
open NaturalEquations (page release scope library theory zeroSlot succSlot)
open IndependentWitnesses (Piece)
open MixedTransport (Enabled)
open ConstructorOrder (Slot)
open MotiveSpecialization (arguments)
open RecursorScope (issued)
open EquationRegistration (row)
open Lean4Lean (VLevel)

noncomputable section

abbrev Proof (x y T : Expr) := Piece M library theory 0 .safe scope [] [] x y T

open NumeralHeader (named)
open QuotientMembers (member constructorOf)
open ConstructorLookup (ctor done stop)
open DeclaredFeatures (recurs)
open AppliedFamily (field)

abbrev nat : T Base [] head := member (named 0) first
abbrev typeOf : T Base [] expr := const nat
abbrev data := ctor typeOf (ctor (field typeOf (under typeOf)) (stop done))
abbrev block := InductiveFiles.body header [family]

theorem present : ((0 : Symbol),line .large) ∈ library := by
  rw [NaturalEquations.same_library]
  exact List.mem_cons_self

theorem ordered : (library.map Prod.fst).Nodup := by
  rw [NaturalEquations.same_library]
  simp [NaturalSession.library]

theorem aligned : Aligned Symbol scope [] [] :=
  RecursorImport.aligned page 0

theorem closed : EnvClosed theory.visible theory.equations := NumericOwner.large_installed.closed

theorem announced :
    From (Issued library) ⟨[],[],sameHead (named 0) (named 0)⟩ ∧
    From (Issued library) ⟨[],[],headSays (named 0) (InductiveAdmission.declaration oneLevel
      (mode .large) recurs block)⟩ :=
  HeadIntroductions.seen present

theorem table : From (Issued library) ⟨[],[],RecordSources.rows (named 0) first (const (.var .zero))
    block data⟩ := by
  apply RecordOpening.Opens.read
  exact .family .finish

theorem layout :
    scope.constantAt natName [] = nat ∧
    scope.constantAt natZeroName [] = constructorOf nat first ∧
    scope.constantAt natSuccName [] = constructorOf nat (following first) := by
  have memberAt : BlockNames.find natName (PublishedNames.entries largeNat.d) = some (.member 0) :=
    (PublishedNames.find_iff NumericOwner.distinct).mpr List.mem_cons_self
  have zeroAt : BlockNames.find natZeroName (PublishedNames.entries largeNat.d) = some (.ctor 0 0) :=
    (PublishedNames.find_iff NumericOwner.distinct).mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have succAt : BlockNames.find natSuccName (PublishedNames.entries largeNat.d) = some (.ctor 0 1) :=
    (PublishedNames.find_iff NumericOwner.distinct).mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have small : VLevel.params (MotiveTemplate.template (CanonicalRecursion.display largeNat.d)).uvars = [] :=
    rfl
  simp only [NaturalEquations.scope,RecursorScope.issued,PublicAnswers.familyScope,MotiveInstance.actual,
    MotiveInstance.choose,PublishedNames.template,memberAt,zeroAt,succAt,
    MotiveInstance.member,MotiveInstance.constructor,small,BlockEnvironment.denote]
  exact ⟨rfl,rfl,rfl⟩

theorem heads :
    From (Issued library) ⟨[],[],headSays nat (saying (sortAt noSorts oneLevel) primitive)⟩ ∧
    From (Issued library) ⟨[],[],headSays (constructorOf nat first) (saying typeOf primitive)⟩ ∧
    From (Issued library) ⟨[],[],headSays (constructorOf nat (following first))
      (saying (field typeOf (under typeOf)) primitive)⟩ := by
  have hold : (pageOf logicText).Closed Base (From (Issued library)) :=
    (pageOf logicText).derivesBy_closed
  have rows := ConstructorLookup.available noParameters M hold ([] : Facts Judged Base [])
  exact ⟨FamilyMember.statement [] hold announced.2 .start,
    ConstructorMember.find [] hold announced.2 table (rows.here data) (rows.head _ _),
    ConstructorMember.find [] hold announced.2 table (rows.here data)
      (rows.tail _ _ _ _ (rows.head _ _))⟩

theorem self : From (Issued library) ⟨[],[],sameHead nat nat⟩ :=
  HeadIntroductions.member (pageOf logicText).derivesBy_closed first announced.1

theorem cites {c : Lean.Name} {h : T Base [] head} {v : T Base [] expr} {T : Expr}
    (key : scope.constantAt c [] = h) (written : scope.write T = some v)
    (value : From (Issued library) ⟨[],[],headSays h (saying v primitive)⟩)
    (same : From (Issued library) ⟨[],[],sameHead h h⟩) :
    Imported library scope [] c [] [] T := by
  refine ⟨v,primitive,written,?_,?_⟩
  · rw [key]
    exact MixedAnswers.observe M ordered (fun _ x => x) value
  · rw [key]
    exact MixedAnswers.observe M ordered (fun _ x => x) same

theorem natural : Proof natE natE (.sort (.succ .zero)) :=
  .imported (ci := natInductInfo)
    ⟨NumericOwner.large_installed.family,⟨by nofun,by nofun⟩,by trivial,by simp,by simp,rfl,.nil⟩
    (cites layout.1 rfl heads.1 self)

theorem zero : Proof zeroE zeroE natE := by
  have key : scope.write natE = some typeOf := by rw [natE,Scope.write,layout.1]; rfl
  exact .imported (ci := natZeroInfo)
    ⟨NumericOwner.large_installed.zero,⟨by nofun,by nofun⟩,by trivial,by simp,by simp,rfl,.nil⟩
    (cites layout.2.1 key heads.2.1
      (HeadIntroductions.ctor (pageOf logicText).derivesBy_closed _ self))

theorem successor : Proof succC succC (.forallE natE natE) := by
  have key : scope.write natE = some typeOf := by rw [natE,Scope.write,layout.1]; rfl
  have written : scope.write (.forallE natE natE) = some (field typeOf (under typeOf)) := by
    have high : scope.push.write natE = some (under typeOf) := ArithmeticContext.lift key
    rw [Scope.write,key,high]
    rfl
  exact .imported (ci := natSuccInfo)
    ⟨NumericOwner.large_installed.successor,⟨by nofun,by nofun⟩,by constructor <;> trivial,
      by simp,by simp,rfl,.nil⟩
    (cites layout.2.2 written heads.2.2
      (HeadIntroductions.ctor (pageOf logicText).derivesBy_closed _ self))

theorem recursor (F : Host) {u : VLevel} (wf : u.WF 0) :
    Proof (RecursorImport.call page u 0) (RecursorImport.call page u 0) (PublicAnswers.signature page u 0) :=
  RecursorDeployment.published page 0 [] F release (ContainerParameters.ordinary (by decide +kernel))
    rfl (by simp) (by simp) (NaturalEquations.used F) (by decide +kernel) wf wf
    (fun _ => by rfl) (.same NaturalEquations.canonical)

theorem equations (F : Host) {u : VLevel} (wf : u.WF 0) :
    let takes := fun (i : Nat) (s : Slot) =>
      let df := row largeNat page.policy i s
      Proof (df.lhs.instL [u]) (df.rhs.instL [u]) (df.type.instL [u])
    takes 0 zeroSlot ∧ takes 1 succSlot := by
  obtain ⟨a,b⟩ := NaturalEquations.publish F wf
  exact ⟨.equation a,.equation b⟩

end

end NaturalMembers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
