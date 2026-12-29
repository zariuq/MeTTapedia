module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedPublication
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Using an indexed constructor at a computed index

For every natural number `m`, the constructor applied to `m` has
type `Box (m + m)`. The source and reference judgments both use the
newly published constructor, while the conversion of its index
comes from the preceding library.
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
open Articles (Terms Judged J image Policy publishing)
open UnseenValues (expr level head sortAt convert saying primitive headSays sameHead declared)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context Expression)
open CodedDerivations
open Spec (Revision ConstInfo AxiomPolicy natDecl natInductInfo natName natZeroName natSuccName)
open Spec.Revision (Theory History Grows)
open Spec.Revision.Core (Event result)
open Spec.Revision.HistoryControls (largeNat)
open Spec.NatLitArith (natE binTy)
open Spec.CheckControls (addVal)
open Files (Names Issued)
open DeclarationOrder (Library Allows after)
open MixedAnswers (Observation)
open LevelTransport (publish)
open _root_.Lean (Name)
open LeanDeclarations.Revised (Admits Builds collect)
open OriginalArticle (Steps)
open Execution (Checks)
open FieldIndices (Scope)
open ThreeFamilies (Symbol M Base Host env)
open NaturalPublication (line oneLevel header family)
open NaturalEquations (scope library theory)
open IndependentWitnesses (Piece)
open MixedFamily (Questions)
open MixedHistory (Plan Decision)
open Lean4Lean (VLevel)

open Spec (Expr LocalDecl InductDecl InductiveType Features Env)
open Spec.Revision.Layout (Request)
open NaturalHistory (one carrier seed addition)
open NaturalMembers (typeOf)
open PublishedAddition (file resultOf)
open AppliedFamily (field appAt)
open OpenContributions (Extension)
open UnseenValues (const headSays sameHead defined)
open ConstructorLookup (first)
open Elimination (inside under)
open HeadLevels (spine)

open IndexedDouble (before source current indexType stage rawAdd argument row body proposal request)
open FormationSpine (enter)
open EquationPermission (large)
open UnseenValues (sameLevel)
open SelectedSpine (reuse)

open IndexedDouble (doubled doubledVar plus box signature resultType kind firstRecord decl constructor)
open IndexedPublication (issued events statements publication)
open PublishedAddition (destination usual)
open NumeralHeader (named)
open QuotientMembers (member constructorOf)
open ConstructorLookup (ctor done stop)
open Spec.NatLitArith (litE)
open MixedAnswers (Compared Spelled)
open RecursorScope (Outside)

namespace IndexedApplication

noncomputable section

abbrev lib : Library Symbol := (3,issued) :: source
abbrev final := (Event.family request).commit current
abbrev secondRecord := Spec.Block.ctorInfo decl false 0 constructor
abbrev introBox := Expr.const `Box.make []
abbrev owner : T Base [] head := member (named 3) first
abbrev builder := constructorOf owner first
abbrev boxWord := const owner
abbrev value := const builder
abbrev index : T Base [expr] expr :=
  appAt noSorts (appAt noSorts (under rawAdd) (.var .zero)) (.var .zero)
abbrev constructorType := field typeOf (appAt noSorts (under boxWord) index)
abbrev table := ctor constructorType (stop done)

def previous := destination 1 `Nat.add

def post : Scope Base [] :=
  { previous with constantAt := fun c ls =>
    if Spec.nameEqB c `Box then member (spine (LevelFacts.read M 0) 3 ls) first
    else if Spec.nameEqB c `Box.make then constructorOf (member (spine (LevelFacts.read M 0) 3 ls) first) first
    else previous.constantAt c ls }

theorem publicLibrary : after [] statements = lib := by
  change ((3 : Symbol),issued) :: after [] NaturalHistory.statements = lib
  rw [IndexedDouble.existing]

theorem publicTheory : result .empty events = final := by
  rw [events,result,List.foldl_append]
  change (([Event.family request]).foldl _ (result .empty NaturalHistory.events)) = _
  rw [IndexedDouble.theory_at,List.foldl_cons,Event.next_eq]
  rfl

theorem admitted : Admits .standard current (.family request) :=
  (FamilyAdmission.admissible IndexedDouble.accepted.valid).mpr (proposal.basis .standard)

theorem grown : Grows current final := (admitted.step.preserves IndexedDouble.accepted.valid).1

theorem history : History .standard final := .step IndexedDouble.accepted admitted.step

theorem ordered : (lib.map Prod.fst).Nodup :=
  List.nodup_cons.mpr ⟨IndexedPublication.available,IndexedDouble.source_ordered⟩

theorem previous_nat : previous.constantAt natName [] = NaturalMembers.nat :=
  (congrFun ((DefinitionLink.outside scope `Nat.add 1).constants natName
    (by simp [natName])) []).symm.trans NaturalMembers.layout.1

theorem before_add : previous.constantAt `Nat.add [] = named 1 :=
  DefinitionLink.same scope `Nat.add 1

theorem preserve : Outside [`Box,`Box.make] previous post := by
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro c absent
  have one : Spec.nameEqB c `Box = false := Bool.eq_false_iff.mpr fun h =>
    absent (List.mem_cons.mpr (.inl (Spec.nameEqB_iff.mp h)))
  have two : Spec.nameEqB c `Box.make = false := Bool.eq_false_iff.mpr fun h =>
    absent (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (Spec.nameEqB_iff.mp h))))
  simp only [post,one,two,Bool.false_eq_true,ite_false]

theorem nat : post.constantAt natName [] = NaturalMembers.nat := previous_nat
theorem add : post.constantAt `Nat.add [] = named 1 := before_add

theorem origin :
    From (Issued lib) ⟨[],[],sameHead (named 3) (named 3)⟩ ∧
    From (Issued lib) ⟨[],[],headSays (named 3) (InductiveAdmission.declaration oneLevel
      large (DeclaredFeatures.simpleAt noSorts) body)⟩ := by
  have present : ((3 : Symbol),issued) ∈ lib := List.mem_cons_self
  rw [IndexedPublication.printed] at present
  obtain ⟨same,seen⟩ := HeadIntroductions.seen (Ω := []) (facts := []) present
  rw [DefinitionLink.empty] at seen
  exact ⟨same,seen⟩

theorem rows : From (Issued lib) ⟨[],[],RecordSources.rows (named 3) first (const (.var .zero))
    body table⟩ :=
  RecordOpening.Opens.read (.family .finish)

theorem heads :
    From (Issued lib) ⟨[],[],headSays owner (saying indexType primitive)⟩ ∧
    From (Issued lib) ⟨[],[],headSays builder (saying constructorType primitive)⟩ := by
  have closed : (pageOf logicText).Closed Base (From (Issued lib)) := (pageOf logicText).derivesBy_closed
  have selected := ConstructorLookup.available noParameters M closed ([] : Facts Judged Base [])
  exact ⟨FamilyMember.statement [] closed origin.2 .start,
    ConstructorMember.find [] closed origin.2 rows (selected.here table) (selected.head _ _)⟩

theorem name : From (Issued lib) ⟨[],[],sameHead owner owner⟩ :=
  HeadIntroductions.member (pageOf logicText).derivesBy_closed first origin.1

theorem visible : final.visible.lookup `Box = some firstRecord ∧
    final.visible.lookup `Box.make = some secondRecord := by
  have first : final.env.lookup `Box = some firstRecord :=
    admitted.lookup_iff.mpr (.inl ⟨List.mem_cons_self,rfl⟩)
  have second : final.env.lookup `Box.make = some secondRecord :=
    admitted.lookup_iff.mpr (.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩)
  exact ⟨Env.lookup_hideProofs first,Env.lookup_hideProofs second⟩

set_option smartUnfolding true in
theorem writes : post.write kind = some indexType ∧ post.write signature = some constructorType := by
  have atBox : post.constantAt `Box [] = owner := rfl
  simp only [natE,Scope.write,Scope.push,atBox,add,nat]
  exact ⟨rfl,rfl⟩

abbrev Have (x y A : Expr) := Piece M lib final 0 .safe post [] [] x y A

theorem typeHead : Have box box kind :=
  .imported (ci := firstRecord)
    ⟨visible.1,⟨by nofun,by nofun⟩,⟨by nofun,trivial⟩,by simp,by simp,rfl,.nil⟩
    ⟨indexType,primitive,writes.1,MixedAnswers.observe M ordered (fun _ x => x) heads.1,
      MixedAnswers.observe M ordered (fun _ x => x) name⟩

theorem make : Have introBox introBox signature := by
  refine .imported (ci := secondRecord)
    ⟨visible.2,⟨by nofun,by nofun⟩,?_,by simp,by simp,rfl,.nil⟩
    ⟨constructorType,primitive,writes.2,MixedAnswers.observe M ordered (fun _ x => x) heads.2,
      MixedAnswers.observe M ordered (fun _ x => x) (HeadIntroductions.ctor
        (pageOf logicText).derivesBy_closed first name)⟩
  exact ⟨by nofun,by nofun,⟨by nofun,trivial⟩,trivial⟩

theorem reuse {x y A : Expr} (left : x.mentions [`Box,`Box.make] = false)
    (right : y.mentions [`Box,`Box.make] = false) (ty : A.mentions [`Box,`Box.make] = false)
    (old : Compared source previous [] x y A) : Compared lib post [] x y A := by
  obtain ⟨_,_,_,x,y,A,q⟩ := old
  rw [preserve.write left] at x
  rw [preserve.write right] at y
  rw [preserve.write ty] at A
  exact ⟨_,_,_,x,y,A,SelectedSpine.reuse (fun _ h => List.mem_cons_of_mem _ h) q⟩

abbrev made (m : Nat) := Expr.app introBox (litE m)
abbrev atSum (m : Nat) := Expr.app box (litE (m+m))

theorem indexed (F : Host) (m : Nat) :
    Compared lib post [] (made m) (made m) (atSum m) ∧
    Revision.Derives final 0 .safe [] (made m) (made m) (atSum m) := by
  obtain ⟨number,typed⟩ := PublishedAddition.numeral usual m
  obtain ⟨_,_,_,sum,plus⟩ :=
    PublishedAddition.sum F usual ((NaturalAddition.digits m m (m+m)).mpr rfl)
  obtain ⟨c,ctor⟩ := make.assemble (.start (n := 0) (base := post) (fun _ => rfl))
  obtain ⟨b,former⟩ := typeHead.assemble (.start (n := 0) (base := post) (fun _ => rfl))
  have raw : Compared lib post [] (made m) (made m) (.app box (doubled (litE m))) :=
    c.app (reuse rfl rfl rfl number)
  have out : Revision.Derives final 0 .safe [] (made m) (made m) (.app box (doubled (litE m))) :=
    .appDF ctor (Revision.Derives.weakenTheory grown typed)
  exact ⟨(b.app (reuse rfl rfl rfl sum)).change raw,
    .defeqDF (.appDF former (Revision.Derives.weakenTheory grown plus)) out⟩

theorem checked (F : Host) (m : Nat) :
    Checks F .sealed [] statements ∧ History .standard final ∧
    Spelled post (made m) (made m) (atSum m) (fun x y A =>
      ContextualAnswer.Selected F (Issued lib) ⟨[],[],convert x y A⟩) ∧
    Spec.TypedDefEq true final.guard final.visible final.equations 0 .safe [] (made m) (made m) (atSum m) := by
  obtain ⟨derived,typed⟩ := indexed F m
  exact ⟨(IndexedPublication.both F).1,history,derived.receive M F,history.typed typed⟩

end
end IndexedApplication
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
