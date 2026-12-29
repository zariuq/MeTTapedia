module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedRecursor
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Typing the indexed eliminator under open binders

The recursor, the previous addition and both heads of the indexed
family are used in the same scope. The minor method receives the
original field. Its result has the motive applied at the computed
index and the actual constructor.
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
open ThreeFamilies (Symbol M Base Host)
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

open IndexedApplication (lib final introBox owner builder)
open Spec Spec.Revision
open Spec.ConstructorOrder (Slot)
open MotiveSpecialization (arguments)
open Spec.Revision.CanonicalRecursion (display)

open IndexedRecursor (env Proof atIndex made motive answer branch recursor run recType)
open IndexedApplication (ordered)
open IndexedDouble (sortOne)
open NaturalRecursion (push_inst push_lift)

namespace IndexedOpen

noncomputable section

abbrev Has {Ω : List (Ty H Empty)} (dst : Scope Base Ω) (hs : Facts Judged Base Ω)
    (Γ : List LocalDecl) (x A : Expr) := Piece M lib final 0 .safe dst hs Γ x x A
abbrev Pair {Ω : List (Ty H Empty)} (dst : Scope Base Ω) (hs : Facts Judged Base Ω)
    (Γ : List LocalDecl) (x y A : Expr) := Piece M lib final 0 .safe dst hs Γ x y A

theorem closed : EnvClosed final.visible final.equations := IndexedApplication.history.valid.hidden

theorem spell :
    env.constantAt natName [] = NaturalMembers.nat ∧
    env.constantAt `Nat.add [] = named 1 ∧
    env.constantAt `Box [] = owner ∧
    env.constantAt `Box.make [] = builder := by
  have distinct : (PublishedNames.names request.d).Nodup := IndexedDouble.distinct
  have boxAt : BlockNames.find `Box (PublishedNames.entries request.d) = some (.member 0) :=
    (PublishedNames.find_iff distinct).mpr List.mem_cons_self
  have mkAt : BlockNames.find `Box.make (PublishedNames.entries request.d) = some (.ctor 0 0) :=
    (PublishedNames.find_iff distinct).mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have natAt := PublishedNames.reserved request.d natName (by decide +kernel)
  have addAt := PublishedNames.reserved request.d `Nat.add (by decide +kernel)
  have small : VLevel.params (MotiveTemplate.template (display request.d)).uvars = [] := rfl
  simp only [IndexedRecursor.env,RecursorScope.issued,PublicAnswers.familyScope,MotiveInstance.actual,
    MotiveInstance.choose,PublishedNames.template,boxAt,mkAt,natAt,addAt,
    MotiveInstance.member,MotiveInstance.constructor,small,BlockEnvironment.denote]
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option smartUnfolding true in
theorem words : env.write (binTy natE) = some NaturalSignature.statement ∧
    env.write kind = some indexType ∧ env.write signature = some IndexedApplication.constructorType := by
  simp only [natE,binTy,Scope.write,Scope.push,spell.1,spell.2.1,spell.2.2.1]
  exact ⟨rfl,rfl,rfl⟩

theorem natural : Proof natE natE sortOne :=
  IndexedDouble.natural (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    (IndexedApplication.grown.visible.lookup IndexedDouble.natural_lookup) spell.1 rfl

theorem plus_at : Proof plus plus (binTy natE) := by
  have line : ((1 : Symbol),NaturalSignature.lineAt) ∈ lib := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨same,seen⟩ := HeadIntroductions.seen (Ω := []) (facts := []) line
  rw [DefinitionLink.empty] at seen
  refine .imported (ci := addition)
    ⟨IndexedApplication.grown.visible.lookup (DefinitionLink.visible _ _ _ _),
      ⟨by nofun,by nofun⟩,?_,by simp,by simp,rfl,.nil⟩
    ⟨NaturalSignature.statement,defined NaturalSignature.value,words.1,?_,?_⟩
  · exact ⟨by nofun,by nofun,by nofun⟩
  · rw [spell.2.1]
    exact MixedAnswers.observe M ordered (fun _ x => x) seen
  · rw [spell.2.1]
    exact MixedAnswers.observe M ordered (fun _ x => x) same

theorem box_at : Proof box box kind := by
  refine .imported (ci := firstRecord)
    ⟨IndexedApplication.visible.1,⟨by nofun,by nofun⟩,⟨by nofun,trivial⟩,by simp,by simp,rfl,.nil⟩
    ⟨indexType,primitive,words.2.1,?_,?_⟩
  · rw [spell.2.2.1]
    exact MixedAnswers.observe M ordered (fun _ x => x) IndexedApplication.heads.1
  · rw [spell.2.2.1]
    exact MixedAnswers.observe M ordered (fun _ x => x) IndexedApplication.name

theorem constructor_at : Proof introBox introBox signature := by
  refine .imported (ci := IndexedApplication.secondRecord)
    ⟨IndexedApplication.visible.2,⟨by nofun,by nofun⟩,
      ⟨by nofun,by nofun,⟨by nofun,trivial⟩,trivial⟩,by simp,by simp,rfl,.nil⟩
    ⟨IndexedApplication.constructorType,primitive,words.2.2,?_,?_⟩
  · rw [spell.2.2.2]
    exact MixedAnswers.observe M ordered (fun _ x => x) IndexedApplication.heads.2
  · rw [spell.2.2.2]
    exact MixedAnswers.observe M ordered (fun _ x => x) (HeadIntroductions.ctor
      (pageOf logicText).derivesBy_closed first IndexedApplication.name)

abbrev motiveBody (u : VLevel) (x : Expr) := Expr.forallE (IndexedRecursor.atIndex x) (.sort u)
abbrev atValue (m i : Expr) : Expr := .forallE (IndexedRecursor.atIndex i) (answer m.lift i.lift (.bvar 0))
abbrev allIndices (m : Expr) := Expr.forallE natE (atValue m.lift (.bvar 0))
abbrev allMethods (m : Expr) := Expr.forallE (branch m) (allIndices m.lift)

theorem branch_put (m a : Expr) (k : Nat) :
    (branch m).inst a k = branch (m.inst a k) := by
  change Expr.forallE natE (answer (m.lift.inst a (k+1)) doubledVar (made (.bvar 0))) = _
  rw [push_inst]

theorem branch_push (m : Expr) (k : Nat) :
    (branch m).liftN 1 k = branch (m.liftN 1 k) := by
  change Expr.forallE natE (answer (m.lift.liftN 1 (k+1)) doubledVar (made (.bvar 0))) = _
  rw [NaturalRecursion.push_lift]

theorem indices_put (m a : Expr) (k : Nat) :
    (allIndices m).inst a k = allIndices (m.inst a k) := by
  change Expr.forallE natE (.forallE (IndexedRecursor.atIndex (.bvar 0))
    (answer (m.lift.lift.inst a (k+1+1)) (.bvar 1) (.bvar 0))) = _
  rw [push_inst,push_inst]
  rfl

theorem first_argument (m : Expr) : (allMethods (.bvar 0)).inst m = allMethods m := by
  rw [allMethods,Expr.inst,branch_put,indices_put,push_inst,Expr.inst_bvar_self,Expr.liftN_zero]

theorem at_index (m i : Expr) :
    (atValue m.lift (.bvar 0)).inst i = atValue m i := by
  change Expr.forallE (IndexedRecursor.atIndex (i.liftN 0))
    (answer (m.lift.lift.inst i 1) i.lift (.bvar 0)) = _
  rw [Expr.liftN_zero,push_inst,Expr.inst_lift_self]

theorem result_put (m x : Expr) :
    (answer m.lift doubledVar (made (.bvar 0))).inst x = answer m (doubled x) (made x) := by
  change answer (m.lift.inst x) (doubled (x.liftN 0)) (made (x.liftN 0)) = _
  rw [Expr.inst_lift_self,Expr.liftN_zero]

variable {Ω : List (Ty H Empty)} {dst : Scope Base Ω} {hs : Facts Judged Base Ω}
    {Γ : List LocalDecl} {u : VLevel} {x y i m f A B : Expr} {d : T Base Ω expr}

theorem ask (pm : Has dst hs Γ m (motive u)) (index : Has dst hs Γ i natE)
    (obj : Has dst hs Γ x (IndexedRecursor.atIndex i)) : Has dst hs Γ (answer m i x) (.sort u) := by
  have first : Has dst hs Γ (.app m i) (motiveBody u i) := by
    have result := Piece.apply (A := natE) (B := motiveBody u (.bvar 0)) pm index
    change Has dst hs Γ (.app m i) (motiveBody u (i.liftN 0)) at result
    rwa [Expr.liftN_zero] at result
  exact .apply (B := .sort u) first obj

theorem method_applied (arg : Has dst hs Γ x natE) (handler : Has dst hs Γ f (branch m)) :
    Has dst hs Γ (.app f x) (answer m (doubled x) (made x)) := by
  have result := Piece.apply (A := natE) (B := answer m.lift doubledVar (made (.bvar 0))) handler arg
  rwa [result_put] at result

variable (path : Extension env dst hs Γ)
include path

theorem shift (p : Has dst hs Γ x A) (word : dst.write B = some d) :
    Has dst.push (inside hs d) (.cdecl B :: Γ) x.lift A.lift :=
  .shift closed (OpenContributions.aligned path) word p

theorem nat : Has dst hs Γ natE sortOne :=
  OpenContributions.reuse path closed natural

theorem twice (arg : Has dst hs Γ x natE) : Has dst hs Γ (doubled x) natE := by
  have fn := OpenContributions.reuse path closed plus_at
  have once : Has dst hs Γ (.app plus x) (.forallE natE natE) :=
    .apply (B := .forallE natE natE) fn arg
  exact .apply (B := natE) once arg

theorem indexType_at (arg : Has dst hs Γ i natE) : Has dst hs Γ (IndexedRecursor.atIndex i) sortOne :=
  .apply (B := sortOne) (OpenContributions.reuse path closed box_at) arg

theorem make (arg : Has dst hs Γ x natE) : Has dst hs Γ (made x) (IndexedRecursor.atIndex (doubled x)) := by
  have result := Piece.apply (A := natE) (B := resultType)
    (OpenContributions.reuse path closed constructor_at) arg
  change Has dst hs Γ (made x) (IndexedRecursor.atIndex (doubled (x.liftN 0))) at result
  rwa [Expr.liftN_zero] at result

theorem eliminate (level : u.WF 0) (pm : Has dst hs Γ m (motive u)) (handler : Has dst hs Γ f (branch m))
    (index : Has dst hs Γ i natE) (obj : Has dst hs Γ x (IndexedRecursor.atIndex i)) :
    Has dst hs Γ (IndexedRecursor.run u m f i x) (answer m i x) := by
  have root := OpenContributions.reuse path closed (IndexedRecursor.signature_at level)
  have first := Piece.apply (A := motive u) (B := allMethods (.bvar 0)) root pm
  rw [first_argument] at first
  have second := Piece.apply (A := branch m) (B := allIndices m.lift) first handler
  rw [indices_put,Expr.inst_lift_self] at second
  have third := Piece.apply (A := natE) (B := atValue m.lift (.bvar 0)) second index
  rw [at_index] at third
  have output := Piece.apply (A := IndexedRecursor.atIndex i) (B := answer m.lift i.lift (.bvar 0)) third obj
  change Has dst hs Γ _ (answer (m.lift.inst x) (i.lift.inst x) (x.liftN 0)) at output
  rwa [Expr.inst_lift_self,Expr.inst_lift_self,Expr.liftN_zero] at output

end
end IndexedOpen
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
