module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.KernelWords
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a sequence of applications from a synthesis answer

The path runs in argument order, even though the last application
was the first to be encountered when reading the question.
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

namespace ApplicationPath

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

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (supplied)
open LocalSyntax (sort pi app)
open KernelWords (word localList)
open ContextualAssumptions (code types)
open AppliedFamily (appAt)
open ApplicationAnswer (Question Seen)

variable {hs : List Tree} {R : Tree → Prop} {x f S outTy : Tree} {args : List Tree}

/-- One step records the domain, binder and argument of the actual
application question. Arguments run from the leftmost to the last. -/
inductive Calls (R : Tree → Prop) : Tree → Tree → List Tree → Tree → Prop
  | endAt {f S : Tree} : Calls R f S [] S
  | next {f a S A B T : Tree} {args : List Tree} :
      Opens S A B → R (applies f a S A B) →
      Calls R (app f a) (B.substituteMany (supplied 0 [a])) args T →
      Calls R f S (a::args) T

theorem spine (typed : Spelling R hs (args.foldl app f) outTy) :
    ∃ S, Spelling R hs f S ∧ Calls R f S args outTy := by
  induction args generalizing f with
  | nil => exact ⟨_,typed,.endAt⟩
  | cons a xs ih =>
    obtain ⟨t,earlier,rest⟩ := ih (f := app f a) typed
    obtain ⟨s,A,B,first,step,proof,rfl⟩ := earlier.call
    exact ⟨s,first,.next step proof rest⟩

theorem Calls.product {a D B : Tree} (p : Calls R f (pi D B) (a::args) outTy) :
    R (applies f a (pi D B) D B) ∧
    Calls R (app f a) (B.substituteMany (supplied 0 [a])) args outTy := by
  cases p with
  | next step evidence rest =>
    obtain ⟨rfl,rfl⟩ := step.product
    exact ⟨evidence,rest⟩

theorem Calls.excess {u a : Tree} : ¬ Calls R f (sort u) (a::args) outTy := by
  intro p
  cases p with | next step => exact Opens.no_sort step

theorem Calls.missing {D B u : Tree} : ¬ Calls R f (pi D B) [] (sort u) := by
  intro p
  cases p

variable {Ω : List (Ty H Empty)} {localFacts : Facts Judged B Ω}

/-- A question about synthesis in the larger vocabulary. Its inputs
are the original binding context and a specific term of the logic.
The type in the answer is left open. -/
def Synthesizes (M : Places B.Names)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    (A : Files.Closed B → Prop) (localFacts : Facts Judged B Ω) (e : T B Ω expr) (out : Tree) :=
  ∃ (ps : List Nat) (q : Question B), (∀ i ∈ ps, i < firstFact) ∧
    codeSequent (A := movedFrame logic.withSplices B) noParameters M inNumbers (allProved q) =
      ⟨types Ω,localFacts.map (code M),synthesizes (word M e) out⟩ ∧
    Selection.Runs text F ps (EqualityLaw ⊔ Told (Files.inputs A)) q

abbrev Observed (lines : DeclaresOnce M (recordedLines logic A)) (localFacts : Facts Judged B Ω) :=
  ApplicationAnswer.here lines (localList localFacts)

theorem read {e : T B Ω expr} {out : Tree}
    (locals : ContextualAssumptions.Locals localFacts)
    (ok : Synthesizes M F A localFacts e out) :
    Spelling (Observed lines localFacts) (localFacts.map (code M)) (word M e) out := by
  obtain ⟨ps,q,inside,encoded,ran⟩ := ok
  have observed := (ApplicationAnswer.inspect lines inside ran).2
  rw [encoded] at observed
  have result := Observation.type (observed (KernelWords.plain M locals))
  unfold Observed ApplicationAnswer.here
  erw [KernelWords.written]
  exact result

theorem words (M : Places B.Names) (fn : T B Ω expr) (xs : List (T B Ω expr)) :
    word M (Returned.indices fn xs) = (xs.map (word M)).foldl app (word M fn) := by
  unfold Returned.indices
  induction xs generalizing fn with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih,KernelWords.applied]

theorem arguments {fn : T B Ω expr} {xs : List (T B Ω expr)} {out : Tree}
    (locals : ContextualAssumptions.Locals localFacts)
    (ok : Synthesizes M F A localFacts (Returned.indices fn xs) out) :
    ∃ S, Spelling (Observed lines localFacts) (localFacts.map (code M)) (word M fn) S ∧
      Calls (Observed lines localFacts) (word M fn) S (xs.map (word M)) out := by
  have typed := read lines locals ok
  rw [words] at typed
  exact spine typed


theorem meaning {e : T B Ω expr} {out : Tree} (ok : Synthesizes M F A localFacts e out) :
    Observed lines localFacts (synthesizes (word M e) out) := by
  obtain ⟨ps,q,inside,encoded,ran⟩ := ok
  have observed := (ApplicationAnswer.inspect lines inside ran).1
  unfold Observed ApplicationAnswer.here
  erw [KernelWords.written]
  exact ⟨_,encoded,observed⟩

include lines in
theorem typed {e t : T B Ω expr} (locals : ContextualAssumptions.Locals localFacts)
    (ok : Synthesizes M F A localFacts e (word M t)) :
    From A ⟨Ω,localFacts,UnseenValues.convert e e t⟩ := by
  have ctx := KernelWords.admitted M A locals (UnseenValues.convert e e t)
  have visible := ApplicationAnswer.holds lines ctx (meaning lines ok)
  exact KernelWords.recover M A ctx (ApplicationMeaning.typed lines (by nofun) visible)

end ApplicationPath
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
