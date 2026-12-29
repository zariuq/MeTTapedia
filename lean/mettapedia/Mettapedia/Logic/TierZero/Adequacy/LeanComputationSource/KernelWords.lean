module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.TermInstantiation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationAnswer
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationMeaning
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeSubstitution
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a scoped term in the vocabulary of Lean computation

An inclusion changes the operation vocabulary. The binder positions
and the substitution used in an application remain the same.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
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

namespace KernelWords

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open GuardedPremises (Query Facts)
open ParametricSource (objects)
open SuppliedJudgments
open ApplicationReading
open RelativeInduction (Witness)
open Files (Names Issued)
open Ordinary (From)

variable {B : Frame (objects logicText Empty)}
    {M : Places B.Names}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices B)}
    {A : Files.Closed B → Prop} (lines : DeclaresOnce M (recordedLines logic A))

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (mapHeads mapHeads_comp)
open SignatureIndexedABT.Scheme (supplied)
open CommonABT (lower index)
open ParametricSource (ParameterTerms)
open UnseenValues (convert)
open LocalSyntax (sort pi app)
open ContainerInstance (substitute)
open ContextualAssumptions (code)
open AppliedFamily (appAt field)

variable {Ω : List (Ty H Empty)} {s : Ty H Empty}

noncomputable section

abbrev mor (B : Frame (objects logicText Empty)) :=
  (logic.withSplices.morphism Empty).withFamily B.arity

abbrev embedded (x : T B Ω s) :=
  mapTerm (mor B) (Γ := Ω) (Δ := Ω.map (Ty.weaken extends_logic))
    (fun s y => mapVar (Ty.weaken extends_logic) s y) x

abbrev heads (M : Places B.Names) :=
  (codeHead (A := movedFrame logic.withSplices B) inNumbers noParameters.number M.number) ∘
    CommonABT.changeHead (mor B)

def word (M : Places B.Names) (x : T B Ω s) := mapHeads (heads (B := B) M) (lower x)

end

theorem embedded_word (M : Places B.Names) (x : T B Ω s) :
    (coding (A := movedFrame logic.withSplices B) inNumbers noParameters M).tree (embedded x) =
      word M x := by
  unfold CommonABT.Coding.tree embedded word heads
  erw [CommonABT.lower_mapTerm,mapHeads_comp]
  · rfl
  · intro s y
    exact CommonABT.index_mapVar (S := ParameterTerms Terms B)
      (A := ParameterTerms (FamilyFormation.WrittenOut.Terms text.constructors)
        (movedFrame logic.withSplices B)) (Ty.weaken extends_logic) s y

theorem compared (M : Places B.Names) (a b T : T B Ω expr) :
    code M (convert a b T) = LocalJudgments.equation (word M a) (word M b) (word M T) := by
  rw [← embedded_word M a,← embedded_word M b,← embedded_word M T]
  kernel_rfl

theorem variable_word (M : Places B.Names) (x : Var Ω s) :
    word M (.var x : T B Ω s) = .idx (index (S := ParameterTerms Terms B) x) := rfl

theorem applied (M : Places B.Names) (f a : T B Ω expr) :
    word M (appAt noSorts f a) = app (word M f) (word M a) := by kernel_rfl

theorem product (M : Places B.Names) (a : T B Ω expr) (b : T B (expr :: Ω) expr) :
    word M (field a b) = pi (word M a) (word M b) := by kernel_rfl

theorem sort_word (M : Places B.Names) (u : T B Ω level) :
    word M (UnseenValues.sortAt noSorts u) = sort (word M u) := by kernel_rfl


theorem instantiate (M : Places B.Names) (b : T B (expr :: Ω) expr) (a : T B Ω expr) :
    word M (substitute b a) = (word M b).substituteMany (supplied 0 [word M a]) := by
  exact TermInstantiation.mapped (S := ParameterTerms Terms B) (heads (B := B) M) b a

theorem declaration (M : Places B.Names) (x : Var Ω expr) (A : T B Ω expr) :
    code M (Elimination.bindsAt noSorts (.var x) A) =
      LocalJudgments.known (word M (.var x : T B Ω expr)) (word M A) := by
  rw [← embedded_word M A,← embedded_word M (.var x : T B Ω expr)]
  kernel_rfl

theorem localValue (M : Places B.Names) (x : Var Ω expr) (v A : T B Ω expr) :
    code M (ContextualAssumptions.valueAt noSorts (.var x) v A) =
      LocalJudgments.defined (word M (.var x : T B Ω expr)) (word M v) (word M A) := by
  rw [← embedded_word M A,← embedded_word M v,← embedded_word M (.var x : T B Ω expr)]
  kernel_rfl

theorem plain {hs : Facts Judged B Ω} (M : Places B.Names)
    (locals : ContextualAssumptions.Locals hs) : Plain (hs.map (code M)) := by
  intro t h watched
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp h
  cases locals j mem with
  | parameter x =>
    change watch equalAt = true at watched
    cases watched
  | guard =>
    change watch 0 = true at watched
    cases watched
  | family x =>
    change watch LocalJudgments.memberAt = true at watched
    cases watched
  | lookup x A => exact .inl ⟨_,_,declaration M x A⟩
  | value x v A => exact .inr ⟨_,_,_,localValue M x v A⟩


abbrev localList (hs : Facts Judged B Ω) :=
  hs.map ContextualAssumptions.imageOf

theorem written (M : Places B.Names) (hs : Facts Judged B Ω) :
    (localList hs).map (codeJudgment (A := movedFrame logic.withSplices B) inNumbers noParameters M) =
      hs.map (code M) := by
  rw [localList,List.map_map]
  rfl

theorem original {hs : Facts Judged B Ω} (j : J B Ω) :
    (ContextualAnswer.placed ⟨Ω,hs,j⟩).hypotheses = localList hs := by
  change (((hs.map (inKernel logic)).map _).map _) = _
  erw [List.map_map,List.map_map]
  rfl

theorem admitted {hs : Facts Judged B Ω} (M : Places B.Names) (A : Files.Closed B → Prop)
    (locals : ContextualAssumptions.Locals hs) (j : J B Ω) :
    ApplicationAnswer.Permitted M A (localList hs) := by
  rw [← original j]
  exact ContextualAssumptions.admitted M (A := A) (j := j) fun _ mem => (locals _ mem).allowed M

/-- Return a comparison in the program's local world to the
original higher-order language. -/
theorem recover {hs : Facts Judged B Ω} (M : Places B.Names) (A : Files.Closed B → Prop)
    (ctx : ApplicationAnswer.Permitted M A (localList hs)) {a b D : T B Ω expr}
    (holds : LogicWorld.Holds
      (N := inNumbers) (X := noParameters) (B := movedFrame logic.withSplices B)
      (M := M) (m := levelSemantics) (kinds := leanKinds)
      (D := (logic.recorded text).DerivesBy (Lines (recordedLines logic A)))
      ⟨_, .inl ⟨_,ctx⟩⟩ (LocalJudgments.equation (word M a) (word M b) (word M D))) :
    From A ⟨Ω,hs,convert a b D⟩ := by
  let j := convert a b D
  rw [← compared M a b D] at holds
  have fromLogic := derived_of_holds (hs := ⟨_,ctx⟩)
    (j := ContextualAssumptions.imageOf j) (by kernel_rfl) holds
  obtain ⟨C⟩ := exists_interpretation B
  refine (Ordinary.from_iff C _).mpr
    (derived_of_recorded (E := logic) formers fits_logic (Files.wayBack Empty) Files.newToOpen C ?_)
  erw [show allProved (kernelSequent logic ⟨Ω,hs,j⟩) =
      ⟨_,localList hs,ContextualAssumptions.imageOf j⟩ by
    exact congrArg (fun js => HypotheticalJudgments.Sequent.mk _ js (ContextualAssumptions.imageOf j)) (original j)]
  exact fromLogic

/-- An application premise exposes a proof of its argument at the
chosen domain under exactly the original hypotheses. -/
theorem argument {hs : Facts Judged B Ω} (locals : ContextualAssumptions.Locals hs)
    {f S B' : Tree} {a D : T B Ω expr}
    (seen : ApplicationAnswer.here lines (localList hs)
      (ApplicationReading.applies f (word M a) S (word M D) B')) :
    From A ⟨Ω,hs,convert a a D⟩ := by
  let j := convert a a D
  have ctx := admitted M A locals j
  have fact := ApplicationAnswer.holds lines ctx seen
  have holds := ApplicationMeaning.argument lines (by nofun) fact
  exact recover M A ctx holds

end KernelWords
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
