module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ComputedArticles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Two dependent articles using the same two private names

Each article publishes a definition, checks a requirement and then publishes an opaque value referring to its own definition. The operators may choose either order of publication between the two articles.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Label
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

namespace PrivateNames

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ArticleControls (Label E number T₁ program universeOne ref)
open ArticleEncoding (Vocabulary Written)
open ComputedArticles (Piece)
open IndependentFamilies (Sequence)
open LeanDeclarations.Revised (Builds Library collect)
open _root_.Lean (Name)
open Spec (Revision ConstInfo)
open Spec.Revision.Core (Event result)
open Files (Names)

noncomputable section

def label (owner : Nat) (x : Label) : Name := .num (.num `Local owner) x.val

def external : Name → Label
  | .num _ (_+1) => 1
  | _ => 0

def vocabulary : Vocabulary Label :=
  fun U => LiteralSyntax.scope number U external (fun n => (external n,0)) 0 1

def A (owner : Nat) := ConstInfo.defnInfo (label owner 0) 0 T₁ (.sort .zero) .safe
def B (owner : Nat) := ConstInfo.opaqueInfo (label owner 1) 0 T₁ (.const (label owner 0) []) false
def events (owner : Nat) : List Event := [.constant (A owner),.constant (B owner)]

theorem distinct (owner : Nat) : Function.Injective (label owner) := by
  intro i j h
  exact Fin.ext (Name.num.inj h).2

theorem permitted (owner : Nat) :
    ∀ c ∈ [A owner,B owner], Spec.isQuotFamily c.name = false := by
  intro c m
  rcases List.mem_cons.mp m with rfl | m
  · simp [A,ConstInfo.name,label,Spec.isQuotFamily,Spec.quotName,Spec.quotMkName,
      Spec.quotLiftName,Spec.quotIndName]
  · obtain rfl := List.mem_singleton.mp m
    simp [B,ConstInfo.name,label,Spec.isQuotFamily,Spec.quotName,Spec.quotMkName,
      Spec.quotLiftName,Spec.quotIndName]

theorem file (owner : Nat) :
    ArticleEncoding.File vocabulary external (label owner) .sealed program [A owner,B owner] := by
  have sort : Written vocabulary external (label owner) 0 T₁ universeOne :=
    ⟨rfl,trivial,trivial⟩
  have prop : Written vocabulary external (label owner) 0 (.sort .zero) UnseenValues.prop :=
    ⟨rfl,trivial,trivial⟩
  have old : Written vocabulary external (label owner) 0 (.const (label owner 0) []) (ref 0) :=
    ⟨rfl,(fun _ m => nomatch m),rfl⟩
  exact .publish rfl (.definition sort prop)
    (.require (ci := .defnInfo (label owner 1) 0 T₁ (.const (label owner 0) []) .safe)
      (.definition sort old) (.publish rfl (.opaqueValue sort old) .empty))

def worker (owner : Nat) : ComputedArticles.Prefix Label .standard where
  M := number
  env := vocabulary
  external := external
  refer := label owner
  faithful := ArticleEncoding.initial number external (fun n => (external n,0)) 0 1
  distinct := distinct owner
  policy := .sealed
  compatible := by nofun
  statements := program
  constants := [A owner,B owner]
  permitted := permitted owner
  file := file owner

theorem checked (owner : Nat) : Piece .standard (events owner) := by
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices E)
  exact Piece.ordinary (worker owner) F (ArticleControls.runs F)

theorem swap (i j : Nat) (different : i ≠ j) :
    let a := events i ++ events j
    let b := events j ++ events i
    Builds .standard (result .empty a) (collect .empty Library.empty b) ∧
    result .empty a = result .empty b := by
  have pieces : ∀ xs ∈ [events i,events j], Piece .standard xs := by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨checked i,checked j⟩
  have clear : ∀ xs ∈ [events i,events j], ∀ e ∈ xs, PublicationOrder.Vacant .empty e :=
    fun _ _ _ _ => ⟨fun _ _ => rfl,fun _ => rfl⟩
  have scope : (IndependentFamilies.names .empty [events i,events j].flatten).Nodup := by
    change [label i 0,label i 1,label j 0,label j 1].Nodup
    simp [label,different]
  have yes := ComputedArticles.publish (Y := [events j,events i]) .empty pieces clear scope
    (List.Perm.swap _ _ _)
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using yes

theorem repeat_fails (i : Nat) :
    ¬ CollectedFamilies.Justified .standard .empty (events i ++ events i) := by
  intro accepted
  have unique := (accepted.access Revision.Theory.init).1
  change [label i 0,label i 1,label i 0,label i 1].Nodup at unique
  exact (List.nodup_cons.mp unique).1 (by simp)

end

end PrivateNames
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
