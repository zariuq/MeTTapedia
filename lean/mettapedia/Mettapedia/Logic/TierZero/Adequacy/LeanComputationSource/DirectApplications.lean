module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArgumentExtraction
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.DirectSelection
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructing successful applications in the selected program

Five clauses suffice for a direct application in a binder context.
They include the transfer from a logical lookup to a declared local,
the variable and application syntheses and reflexive agreement.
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

namespace DirectApplications

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LocalSyntax (sort sortOp piOp pi app appOp)
open LocalJudgments (known)
open ConstantSchemes (statement)


open ParametricSource (objects ParameterTerms)
open GuardedPremises (Query Facts)
open FamilyFormation (Site reconstructed)
open Files (Names Issued)
open ApplicationReading (synthesizes applies)
open ApplicationPath (Synthesizes)
open KernelWords (word embedded)
open ContextualAssumptions (types code)

def places : List Nat := evaluated%
  (["AssumedDeclared","TypeOfVariable","AgreeSame","Applies","TypeOfApplication"].map names.idxOf)

def direct : List InferenceCode := evaluated% (part codes places)

theorem executable : ∀ i ∈ places, i < firstFact := by decide +kernel

theorem internal : ∀ i ∈ places, i < text.rules.length :=
  fun _ mem => (executable _ mem).trans_le Files.firstFact_inside

abbrev portion := withRules text (part text.rules places)

theorem written : part codes places = direct := by kernel_reflexivity

theorem plain : ∀ c ∈ direct, c.isPlain = true := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem compatible : fits portion = true := by kernel_reflexivity

variable {B : Frame (objects logicText Empty)} {M : Places B.Names}
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices B)}
    {A : Files.Closed B → Prop} {Ω : List (Ty H Empty)} {hs : Facts Judged B Ω}

abbrev answers (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    (A : Files.Closed B → Prop) : ApplicationAnswer.Question B → Prop :=
  Answers portion F (Files.inputs A)

theorem closed (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    (A : Files.Closed B → Prop) :
    (pageOf portion).Closed (movedFrame logic.withSplices B) (answers F A) :=
  ((pageOf portion).closed_logic _ F _).mp
    ((closedOf_split (inferences portion) F (ofClaims_of_fits compatible) _).mpr
      (FamilyFormation.derivesWith_closed (reconstructed portion) _ F
        (EqualityLaw ⊔ Told (Files.inputs A))).1)

abbrev kb (hs : Facts Judged B Ω) :=
  (hs.map (inKernel logic)).map (logic.declared.withTests (claims K)).judgment

abbrev HasAnswer (M : Places B.Names)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    (A : Files.Closed B → Prop) (hs : Facts Judged B Ω) :=
  Has (B := movedFrame logic.withSplices B) inNumbers noParameters M (answers F A) (kb hs)

theorem step (M : Places B.Names)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    (A : Files.Closed B → Prop) (hs : Facts Judged B Ω) :
    ∀ c ∈ direct, ForValues (B := movedFrame logic.withSplices B) inNumbers noParameters M
      (Ω.map (Ty.weaken extends_logic)) (fun vs =>
        (∀ p ∈ c.premises, HasAnswer M F A hs (instanceOf [] vs 0 p.judgment)) →
          HasAnswer M F A hs (instanceOf [] vs 0 c.conclusion))
        (c.unknowns.map (fieldAt [])) := by
  intro c mem
  exact DirectSelection.direct (d := text) (B := movedFrame logic.withSplices B)
    formers noParameters M text_coded.1 text_coded.2 internal (written.symm ▸ mem)
    (plain c mem) (closed F A) (kb hs)

theorem selected {x : T B Ω expr} {t : Tree}
    (proof : HasAnswer M F A hs (synthesizes (word M x) t)) :
    Synthesizes M F A hs x t := by
  obtain ⟨j,tree,yes⟩ := proof
  refine ⟨places,⟨_,kb hs,j⟩,executable,?_,(FamilyFormation.executionWith_iff _ _ _ _ _).mpr yes⟩
  have shape : (kb hs).map (JudgmentsWithProofs.plain (tests := nothing K)) =
      KernelWords.localList hs := KernelWords.original (UnseenValues.convert x x x)
  exact congrArg₂ (SequentCode.mk (types Ω))
    ((congrArg (List.map (codeJudgment (A := movedFrame logic.withSplices B) inNumbers noParameters M))
      shape).trans (KernelWords.written M hs)) tree


abbrev expTy : Ty K Empty := Ty.weaken extends_logic expr
abbrev Target (B : Frame (objects logicText Empty)) :=
  ParameterTerms (FamilyFormation.WrittenOut.Terms text.constructors) (movedFrame logic.withSplices B)

theorem one {Γ : List (Ty K Empty)} {P : List Tree → Prop} {fields : List Arity} :
    ForValues (B := movedFrame logic.withSplices B) inNumbers noParameters M Γ P
      (([],.former 0 [])::fields) ↔
    ∀ x : Mettapedia.OSLF.Binding.Term (Target B) Γ expTy,
      ForValues (B := movedFrame logic.withSplices B) inNumbers noParameters M Γ
        (fun vs => P ((coding (A := movedFrame logic.withSplices B) inNumbers noParameters M).tree x::vs))
        fields :=
  forValues_cons ([],expTy)

theorem body {Γ : List (Ty K Empty)} {P : List Tree → Prop} {fields : List Arity} :
    ForValues (B := movedFrame logic.withSplices B) inNumbers noParameters M Γ P
      (([.former 0 []],.former 0 [])::fields) ↔
    ∀ x : Mettapedia.OSLF.Binding.Term (Target B) (expTy::Γ) expTy,
      ForValues (B := movedFrame logic.withSplices B) inNumbers noParameters M Γ
        (fun vs => P ((coding (A := movedFrame logic.withSplices B) inNumbers noParameters M).tree x::vs))
        fields :=
  forValues_cons ([expTy],expTy)

set_option smartUnfolding true

local macro "open_program " h:ident : tactic => `(tactic| (
  simp only [direct,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,true_implies,
    List.map_cons,List.map_nil,fieldAt,SortCode.substAll,SortCode.subst,
    one,body,forValues_nil,instanceOf,fill,fillFields,children,HeadCode.subst,here,LocalSteps.same,
    Nat.reduceAdd,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at $h ⊢))

theorem local_type (M : Places B.Names)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    (A : Files.Closed B → Prop) {x : Var Ω expr} {D : T B Ω expr}
    (givenType : Elimination.bindsAt noSorts (.var x) D ∈ hs) :
    HasAnswer M F A hs (synthesizes (word M (.var x : T B Ω expr)) (word M D)) := by
  have rules := step M F A hs
  open_program rules
  obtain ⟨assume,variableAt,_⟩ := rules
  have present : LocalJudgments.known (word M (.var x : T B Ω expr)) (word M D) ∈
      (KernelWords.localList hs).map
        (codeJudgment (A := movedFrame logic.withSplices B) inNumbers noParameters M) := by
    rw [KernelWords.written,← KernelWords.declaration M x D]
    exact List.mem_map_of_mem givenType
  have shape : (kb hs).map (JudgmentsWithProofs.plain (tests := nothing K)) =
      KernelWords.localList hs := KernelWords.original (Elimination.bindsAt noSorts (.var x) D)
  erw [← shape] at present
  obtain ⟨j,mem,eq⟩ := List.mem_map.mp present
  obtain ⟨u,seen,rfl⟩ := List.mem_map.mp mem
  have entry := (closed F A).hypothesis seen
  rw [← KernelWords.embedded_word,← KernelWords.embedded_word] at eq ⊢
  refine variableAt (embedded (.var x : T B Ω expr)) (embedded D)
    (assume (embedded (.var x : T B Ω expr)) (embedded D) ?_)
  exact ⟨u,eq,entry⟩

theorem applied (M : Places B.Names)
    (F : GuardedPremises.Interpretation (movedFrame logic.withSplices B))
    (A : Files.Closed B → Prop) {f a D : T B Ω expr} {R : T B (expr::Ω) expr}
    (fn : HasAnswer M F A hs (synthesizes (word M f) (word M (AppliedFamily.field D R))))
    (arg : HasAnswer M F A hs (synthesizes (word M a) (word M D))) :
    HasAnswer M F A hs (synthesizes (word M (AppliedFamily.appAt noSorts f a))
      (word M (ContainerInstance.substitute R a))) := by
  have rules := step M F A hs
  open_program rules
  obtain ⟨_,_,refl,applyTy,appTy⟩ := rules
  rw [KernelWords.product] at fn
  rw [KernelWords.applied,KernelWords.instantiate]
  simp only [← KernelWords.embedded_word] at fn arg ⊢
  refine appTy (embedded f) (embedded a) (embedded (AppliedFamily.field D R)) (embedded D) (embedded R) ?_
  have valid := applyTy (embedded f) (embedded a) (embedded D) (embedded R) (embedded D)
    ⟨fn,arg,refl (embedded D)⟩
  have same := (KernelWords.embedded_word M (AppliedFamily.field D R)).trans (KernelWords.product M D R)
  rw [← KernelWords.embedded_word,← KernelWords.embedded_word] at same
  erw [same]
  exact valid

end DirectApplications
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
