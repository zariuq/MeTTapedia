module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndexedIota
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the stored number with the indexed eliminator

The motive returns `Nat` at each index and member. Its method is
the identity on the bound field. The eliminator therefore returns
that field. The open equation can be instantiated in any context
where the supplied argument is available in both judgments.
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
open NaturalPublication (line oneLevel header)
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

open IndexedDouble (before source current indexType stage rawAdd row body proposal request)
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

open IndexedOpen (Has Pair closed nat ask twice make shift eliminate method_applied
  branch_put branch_push result_put)
open NaturalRecursion (Side)

open IndexedOpen (indexType_at atValue allIndices allMethods)
open IndexedIota (compute)

namespace IndexedValue

noncomputable section

def family := Expr.lam natE (.lam (IndexedRecursor.atIndex (.bvar 0)) natE)
def identityMethod := Expr.lam natE (.bvar 0)
abbrev read (i x : Expr) := IndexedRecursor.run one family identityMethod i (made x)
abbrev resultAt (x : Expr) := answer family (doubled x) (made x)

variable {Ω : List (Ty H Empty)} {dst : Scope Base Ω} {hs : Facts Judged Base Ω}
    {Γ : List LocalDecl} {u : VLevel} {x i y A B : Expr}
    (path : Extension env dst hs Γ)

section
include path

theorem motive_at : Has dst hs Γ family (motive one) := by
  refine OpenContributions.abstraction path (nat path) ?_
  intro _ _ next
  exact OpenContributions.abstraction next (indexType_at next (.slot (.zeroC (ty := natE))))
    (fun _ _ inner => nat inner)

theorem constant (index : Has dst hs Γ i natE) (obj : Has dst hs Γ y (IndexedRecursor.atIndex i)) :
    Pair dst hs Γ (answer family i y) natE sortOne := by
  have act := OpenContributions.reduce (x := Expr.lam (IndexedRecursor.atIndex (.bvar 0)) natE)
    (B := IndexedOpen.motiveBody one (.bvar 0)) path index (by
      intro _ _ next
      exact OpenContributions.abstraction next (indexType_at next (.slot (.zeroC (ty := natE))))
        (fun _ _ inner => nat inner))
  change Pair _ _ _ (.app family i) (.lam (IndexedRecursor.atIndex (i.liftN 0)) natE)
    (IndexedOpen.motiveBody one (i.liftN 0)) at act
  rw [Expr.liftN_zero] at act
  exact .chain (.apply (B := sortOne) act obj)
    (OpenContributions.reduce (x := natE) (B := sortOne) path obj (fun _ _ inner => nat inner))

theorem target (arg : Has dst hs Γ x natE) : Pair dst hs Γ (resultAt x) natE sortOne :=
  constant path (twice path arg) (make path arg)

theorem method_at : Has dst hs Γ identityMethod (branch family) := by
  refine OpenContributions.abstraction path (nat path) ?_
  intro d _ next
  have field : Has dst.push (inside hs d) (.cdecl natE :: Γ) (.bvar 0) natE :=
    .slot (.zeroC (ty := natE))
  exact .change (.reverse (target next field)) field

theorem partial_call :
    Has dst hs Γ (.app (.app (recursor one) family) identityMethod) (allIndices family) := by
  have root := OpenContributions.reuse path closed (IndexedRecursor.signature_at (u := one) trivial)
  have first := Piece.apply (A := motive one) (B := allMethods (.bvar 0)) root (motive_at path)
  rw [IndexedOpen.first_argument] at first
  have second := Piece.apply (A := branch family) (B := allIndices family.lift) first (method_at path)
  rw [IndexedOpen.indices_put,Expr.inst_lift_self] at second
  exact second

theorem recover (arg : Has dst hs Γ x natE) : Pair dst hs Γ (read (doubled x) x) x natE := by
  have step := IndexedIota.compute path (u := one) trivial (motive_at path) (method_at path) arg
  have beta := OpenContributions.reduce (x := .bvar 0) (B := natE) path arg
    (fun _ _ _ => .slot (.zeroC (ty := natE)))
  rw [Expr.inst_bvar_self,Expr.liftN_zero] at beta
  exact .chain (.change (target path arg) step) beta

end

theorem root : Extension env env [] [] := .start (fun _ => rfl)

theorem typeWord : env.write natE = some typeOf := by
  rw [natE,Scope.write,IndexedOpen.spell.1]
  rfl

abbrev Together (x y A : Expr) :=
  Compared lib env [] x y A ∧ Revision.Derives final 0 .safe [] x y A

theorem substitute (p : Pair env.push (inside [] typeOf) [.cdecl natE] x y A)
    {arg : Expr} (input : Together arg arg natE) :
    Together (x.inst arg) (y.inst arg) (A.inst arg) := by
  obtain ⟨left,right⟩ := p.assemble (OpenContributions.aligned (root.next typeWord))
  exact ⟨MixedTransport.supply left typeWord input.1,right.inst_cdecl closed input.2⟩

theorem preserves {x y : Expr}
    (left : (destination 1 `Nat.add).write x = env.write x)
    (right : (destination 1 `Nat.add).write y = env.write y)
    (input : Compared source (destination 1 `Nat.add) [] x y natE)
    (typed : Revision.Derives current 0 .safe [] x y natE) :
    Together x y natE := by
  obtain ⟨a,b,t,x,y,A,p⟩ := input
  have types : (destination 1 `Nat.add).write natE = env.write natE := by
    change IndexedApplication.previous.write natE = _
    rw [natE,Scope.write,Scope.write,IndexedApplication.previous_nat,IndexedOpen.spell.1]
    rfl
  rw [left] at x
  rw [right] at y
  rw [types] at A
  exact ⟨⟨_,_,_,x,y,A,SelectedSpine.reuse (fun _ h => List.mem_cons_of_mem _ h) p⟩,
    typed.weakenTheory IndexedApplication.grown⟩

theorem argument (m : Nat) : Together (litE m) (litE m) natE := by
  obtain ⟨raw,typed⟩ := PublishedAddition.numeral usual m
  exact preserves rfl rfl raw typed

theorem addition (F : Host) (m : Nat) : Together (doubled (litE m)) (litE (m+m)) natE := by
  obtain ⟨_,_,_,raw,typed⟩ := PublishedAddition.sum F usual ((NaturalAddition.digits m m (m+m)).mpr rfl)
  have old : (destination 1 `Nat.add).write plus = env.write plus := by
    change IndexedApplication.previous.write plus = _
    rw [plus,Scope.write,Scope.write,IndexedApplication.before_add,IndexedOpen.spell.2.1]
    rfl
  apply preserves _ rfl raw typed
  change (destination 1 `Nat.add).write (.app (.app plus (litE m)) (litE m)) = _
  rw [Scope.write,Scope.write,old]
  rfl

theorem reduced (m : Nat) :
    Together (read (doubled (litE m)) (litE m)) (litE m) natE := by
  have p := recover (root.next typeWord) (.slot (.zeroC (ty := natE)))
  exact substitute p (argument m)

theorem constructed (m : Nat) :
    Together (made (litE m)) (made (litE m)) (IndexedRecursor.atIndex (doubled (litE m))) := by
  have p := make (root.next typeWord) (.slot (.zeroC (ty := natE)))
  exact substitute p (argument m)

theorem output (m : Nat) : Together (resultAt (litE m)) natE sortOne := by
  have p := target (root.next typeWord) (.slot (.zeroC (ty := natE)))
  exact substitute p (argument m)

theorem change_index (F : Host) (m : Nat) :
    Together (read (doubled (litE m)) (litE m)) (read (litE (m+m)) (litE m)) natE := by
  obtain ⟨fn,typed⟩ := (partial_call root).assemble (OpenContributions.aligned root)
  obtain ⟨sum,eq⟩ := addition F m
  obtain ⟨obj,term⟩ := constructed m
  obtain ⟨display,sort⟩ := output m
  have left := MixedAnswers.Compared.app (A := natE) (B := atValue family.lift (.bvar 0)) fn sum
  have right := Revision.Derives.appDF (A := natE) (B := atValue family.lift (.bvar 0)) typed eq
  rw [IndexedOpen.at_index] at left right
  exact ⟨display.change (left.app obj),.defeqDF sort (.appDF right term)⟩

/-- This call uses the evaluated index explicitly. The change to
that index is itself a typed comparison in the final library. -/
theorem evaluated (F : Host) (m : Nat) : Together (read (litE (m+m)) (litE m)) (litE m) natE := by
  obtain ⟨incoming,equality⟩ := change_index F m
  obtain ⟨source,typed⟩ := reduced m
  exact ⟨MixedTransport.transitive (MixedTransport.symmetric incoming) source,.trans equality.symm typed⟩

theorem checked (F : Host) (m : Nat) :
    Checks F .sealed [] statements ∧ History .standard final ∧
    Spelled env (read (litE (m+m)) (litE m)) (litE m) natE (fun x y A =>
      ContextualAnswer.Selected F (Issued lib) ⟨[],[],convert x y A⟩) ∧
    TypedDefEq true final.guard final.visible final.equations 0 .safe []
      (read (litE (m+m)) (litE m)) (litE m) natE := by
  obtain ⟨source,typed⟩ := evaluated F m
  exact ⟨(IndexedPublication.both F).1,IndexedApplication.history,source.receive M F,
    IndexedApplication.history.typed typed⟩

theorem changed (m : Nat) : ¬ NaturalAddition.proposed m m (m+m+1) :=
  fun bad => Nat.succ_ne_self _ ((NaturalAddition.digits _ _ _).mp bad)

end
end IndexedValue
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
