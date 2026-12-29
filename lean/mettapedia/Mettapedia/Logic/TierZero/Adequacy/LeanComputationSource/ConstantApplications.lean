module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationPath
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A computed application starts from the published constant type

Head uniqueness applies in the local context of a question, even
when a constant is a recursor or is instantiated at several levels.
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

namespace ConstantApplications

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
open ParametricSource (ParameterTerms)
open KernelWords (word localList)
open ContextualAssumptions (Locals code)
open ApplicationPath (Observed Synthesizes Calls)
open ConstantSchemes (statement)
open UnseenValues (head headSays saying const)
open FamilyFormation (reconstructed DerivesWith)
open Articles (scheme)

variable {Ω : List (Ty H Empty)} {hs : Facts Judged B Ω} {j : J B Ω}
    {h : T B Ω head} {tp : T B Ω expr} {val : T B Ω UnseenValues.value}

theorem seen (proof : From A ⟨Ω,hs,j⟩) :
    Observed lines hs (code M j) := by
  obtain ⟨G⟩ := exists_interpretation (movedFrame logic.withSplices B)
  obtain ⟨ps,inside,ran⟩ := ContextualAnswer.run (B := B) M G proof
  have ok := (ApplicationAnswer.inspect lines inside ran).1
  refine ⟨ContextualAnswer.placed ⟨Ω,hs,j⟩,?_,ok⟩
  exact congrArg (fun ys : Facts (JudgmentsWithProofs.table TextJudgments (nothing K))
    (movedFrame logic.withSplices B) (Ω.map (Ty.weaken extends_logic)) =>
    SequentCode.mk (ContextualAssumptions.types Ω)
    (ys.map (codeJudgment (A := movedFrame logic.withSplices B) inNumbers noParameters M))
      (code M j)) (KernelWords.original (hs := hs) j)

theorem constant (M : Places B.Names) (h : T B Ω head) :
    word M (const h) = constTree (word M h) := by kernel_rfl

theorem said (M : Places B.Names) (h : T B Ω head) (tp : T B Ω expr)
    (v : T B Ω UnseenValues.value) :
    code M (headSays h (saying tp v)) = saysTree (word M h) (statement (word M tp) (word M v)) := by
  rw [← KernelWords.embedded_word,← KernelWords.embedded_word,← KernelWords.embedded_word]
  kernel_rfl

theorem means {w : (leanWorlds (B := movedFrame logic.withSplices B) M (recordedLines logic A)).World}
    {x e : Tree} (yes : MeaningApart lines w (saysTree x e)) : w.Holds (saysTree x e) := by
  have tag : statedBy (saysTree x e) = some saysNumber := rfl
  have answer := (excepting_iff (T := Meaning lines) tag
    (by decide +kernel : aboutClaims saysNumber = false) w).mp
    ((excepting_iff (T := Excepting aboutClaims (Meaning lines)) tag
      (by decide +kernel : aboutArticles saysNumber = false) w).mp yes)
  exact (Layers.holds_already tag (by kernel_reflexivity : rankAt saysNumber = 0)).mp answer

theorem unique (locals : Locals hs) (published : From A ⟨Ω,hs,headSays h (saying tp val)⟩)
    {S : Tree}
    (read : Spelling (Observed lines hs) (hs.map (code M)) (word M (const h)) S) :
    S = word M tp := by
  rw [constant] at read
  obtain ⟨v,fact⟩ := read.named
  have actual := seen lines published
  rw [said] at actual
  have ctx := KernelWords.admitted M A locals (headSays h (saying tp val))
  have same := says_one_thing M lines.issues lines.once rfl
    (means lines (ApplicationAnswer.holds lines ctx fact))
    (means lines (ApplicationAnswer.holds lines ctx actual))
  injection same with _ fields
  injection fields

theorem arguments (locals : Locals hs) (published : From A ⟨Ω,hs,headSays h (saying tp val)⟩)
    {xs : List (T B Ω expr)} {out : Tree}
    (ok : Synthesizes M F A hs (Returned.indices (const h) xs) out) :
    Calls (Observed lines hs) (word M (const h)) (word M tp) (xs.map (word M)) out := by
  obtain ⟨_,first,path⟩ := ApplicationPath.arguments lines locals ok
  rw [unique lines locals published first] at path
  exact path

end ConstantApplications
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
