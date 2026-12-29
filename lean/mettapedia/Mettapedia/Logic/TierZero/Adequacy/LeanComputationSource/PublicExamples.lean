module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicSchedule
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrderedParameters
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleExamples
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchDeclarations

/-!
# A polymorphic definition, a dependent question and an opaque value

The definition is applied at two different levels. The same
application is used by a question and an opaque declaration.
All eight standard topics can follow in either of the legal orders.
Moving the question before its dependency changes no publication
but rules out every continuation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open FamilyFormation.WrittenOut (noSorts)
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open FamilyControls (Directory)
open OrdinaryAgreement (Distinct)
open OrdinaryPrefix (active printed)
open OrdinaryArticleAgreement (Action Encoding)
open OriginalArticle (Steps)
open UnseenValues (sortAt saying defined hidden const)
open SelectedSpine (TermAt Host)
open Ordinary (params)
open CanonicalSchedule (Item index owner ordered article Command)
open OrderedParameters (first probe second declarations levels unreserved)
open PublicPrefix (Apart Accepted)
open Execution (Checks)

namespace PublicExamples

noncomputable section

abbrev Label := Fin 12
abbrev M := Places.fin 12
def address (i : Item) : Label := (index i).castSucc.castSucc.castSucc.castSucc

def refer : Label → Name
  | 0 => eqName
  | 1 => iffName
  | 2 => nonemptyName
  | 3 => quotName
  | 4 => propextName
  | 5 => quotSoundName
  | 6 => choiceName
  | 7 => natName
  | 8 => first.name
  | 9 => second.name
  | 10 => MutualBranches.vertex 0 0
  | 11 => MutualBranches.vertex 1 0

def locate : Name → Label
  | .num (.num _ 0) _ | .str (.num (.num _ 0) _) _ => 10
  | .num (.num _ _) _ | .str (.num (.num _ _) _) _ => 11
  | .num _ 0 => 8
  | .num _ _ => 9
  | n => address ((CanonicalSchedule.catalogue.find? fun i => nameEqB (owner i) n).getD .natural)

def directory : Directory Label := ⟨locate,fun c => (locate c,0),7,9⟩

theorem labels : Distinct directory (active directory refer) := by
  apply OrdinaryPrefix.distinct
  intro c d left right fields
  exact left.symm.trans ((congrArg refer (congrArg Prod.fst fields)).trans right)

theorem one : Function.Injective address := by
  intro i j eq
  have raw := congrArg (fun a : Label => a.val) eq
  exact CanonicalSchedule.separate (Fin.ext raw)

theorem names (i : Item) : refer (address i) = owner i := by cases i <;> rfl

theorem locate_owner (i : Item) : locate (owner i) = address i := by cases i <;> rfl

abbrev domain : TermAt Label (params 2) := sortAt noSorts (LevelFacts.read M 2 (.succ (.param 0)))
abbrev value : TermAt Label (params 2) := sortAt noSorts (LevelFacts.read M 2 (.param 0))
abbrev typeOne : TermAt Label [] := sortAt noSorts (LevelFacts.read M 0 (.succ .zero))
abbrev applied : TermAt Label [] := const (HeadLevels.spine (LevelFacts.read M 0) 8 levels)
abbrev start := LevelTransport.publish (n := 2) (saying domain (defined value))
abbrev query := saying typeOne (defined applied)
abbrev finish := saying typeOne (hidden applied)

def input : Steps Label .open := [.publish 8 start,.require query,.publish 9 finish]
def early : Steps Label .open := [.require query,.publish 8 start,.publish 9 finish]
def reversed : List Action := [.ask probe,.publish first,.publish second]

theorem emitted : printed M directory refer first start :=
  .definition ⟨rfl,by decide +kernel,trivial⟩ ⟨rfl,by decide +kernel,trivial⟩

theorem use : OrdinaryAcceptance.At M directory refer 0 OrderedParameters.use applied :=
  ⟨rfl,OrderedParameters.called.levels,rfl⟩

theorem domain_written : OrdinaryAcceptance.At M directory refer 0 OrderedParameters.typeOne typeOne :=
  ⟨rfl,trivial,trivial⟩

theorem late : Encoding M directory refer .standard .open input declarations :=
  .publish ⟨rfl,rfl,emitted⟩ ⟨unreserved 0,by nofun⟩
    (.ask (ci := probe) (.definition domain_written use) ⟨unreserved 1,by nofun⟩
      (.publish (ci := second) ⟨rfl,rfl,.opaqueValue domain_written use⟩ ⟨unreserved 1,by nofun⟩ .empty))

theorem early_input : Encoding M directory refer .standard .open early reversed :=
  .ask (ci := probe) (.definition domain_written use) ⟨unreserved 1,by nofun⟩
    (.publish ⟨rfl,rfl,emitted⟩ ⟨unreserved 0,by nofun⟩
      (.publish (ci := second) ⟨rfl,rfl,.opaqueValue domain_written use⟩ ⟨unreserved 1,by nofun⟩ .empty))

theorem apart : Apart declarations := by
  intro ci mem i
  rcases List.mem_cons.mp mem with rfl | mem
  · apply not_mem_of_any_nameEqB
    cases i <;> rfl
  obtain rfl := List.mem_singleton.mp mem
  apply not_mem_of_any_nameEqB
  cases i <;> rfl

theorem result (large : Bool) (xs : List Command) (F : Host Label) :
    Checks F .open [] (input ++ article address large xs) ↔ ordered [] xs = true := by
  have previous := (PrintedNames.agreement late labels F).mpr (OrderedParameters.checks _)
  have scope := DeclarationOrder.scoped_steps previous
  have file := PublicPrefix.file late OrdinaryPrefix.initial labels scope names apart
  have terms := (file.checks F (StandardDirectory.initial _) rfl Revision.Theory.init .nil .nil
    rfl (PublicPrefix.fits late scope)).mp previous
  rw [PublicPrefix.every_order apart late names one labels]
  exact ⟨fun h => h.2.1,fun accepted => ⟨scope,accepted,terms.2⟩⟩

theorem schedules (large : Bool) (F : Host Label) :
    Checks F .open [] (input ++ article address large CanonicalSchedule.sequential) ∧
    Accepted declarations large CanonicalSchedule.interleaved := by
  exact ⟨(result large _ F).mpr CanonicalSchedule.orders.1,
    (PublicPrefix.agreement apart late names one labels large _ F).mp
      ((result large _ F).mpr CanonicalSchedule.orders.2)⟩

theorem too_soon (large : Bool) (xs : List Command) : ¬ Accepted reversed large xs := by
  intro yes
  have question := yes.2 (.empty,.constant probe) List.mem_cons_self
  have seen := (PrintedNames.Signature.initial directory).single (ci := probe) rfl question.2
  have required : (8 : Label) ∈ PrintedNames.mentions directory probe := by exact List.mem_cons_self
  exact List.not_mem_nil (seen required)

theorem rejected (large : Bool) (xs : List Command) (F : Host Label) :
    ¬ Checks F .open [] (early ++ article address large xs) := by
  have free : Apart reversed := apart
  rw [PublicPrefix.agreement free early_input names one labels]
  exact too_soon large xs

end
end PublicExamples
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
