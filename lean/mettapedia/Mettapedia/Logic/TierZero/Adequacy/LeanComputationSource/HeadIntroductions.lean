module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationJudgment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Congruence for an inductive member and its constructor

The GSLT asks for the same selected position under equivalent heads. A bare declared head requires a line in the current library.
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

namespace HeadIntroductions

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open AppliedFamily (appAt field)
open UnseenValues (convert convertAt sortAt sameLevel)
open Introductions (Predicate)

open UnseenValues (head sameHead sameHeadAt declared atLevel headSays)
open QuotientMembers (memberAt constructorOfAt constructorOf)

def sites : List Nat := evaluated% (["SameMember","SameConstructor"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

noncomputable section

def memberRule : Rule :=
  let E := scope (names := []) [("g",head),("h",head),("k",pos)] [("g",0),("h",0),("k",0)]
  let g : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 3))) .nil
  let h : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 3))) .nil
  let k : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (sameHead g h)],sameHead (memberAt noSorts g k) (memberAt noSorts h k))

def constructorRule : Rule :=
  let E := scope (names := []) [("d",head),("e",head),("i",pos)] [("d",0),("e",0),("i",0)]
  let d : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 3))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 3))) .nil
  let i : T (unknowns E) [] pos := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (sameHead d e)],sameHead (constructorOf d i) (constructorOf e i))

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [memberRule,constructorRule] := by
  kernel_reflexivity

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {C : GuardedPremises.Interpretation B} {D : Predicate B}
    {hs : Facts Judged B Γ} {g h : T B Γ head}

theorem member_use (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)
    (θ : Given memberRule σ B Γ) :
    let g : T B Γ head := kernel! θ (0 : Fin 3)
    let h : T B Γ head := kernel! θ (1 : Fin 3)
    let i : T B Γ pos := kernel! θ (2 : Fin 3)
    Goes C D hs memberRule σ θ ↔ (D ⟨Γ,hs,sameHead g h⟩ →
      D ⟨Γ,hs,sameHead (memberAt noSorts g i) (memberAt noSorts h i)⟩) := by
  intro g h i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,sameHeadAt (image σ) (written g) (written h)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := sameHeadAt (image σ) (memberAt (image σ) (written g) (written i))
      (memberAt (image σ) (written h) (written i)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem constructor_use (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)
    (θ : Given constructorRule σ B Γ) :
    let g : T B Γ head := kernel! θ (0 : Fin 3)
    let h : T B Γ head := kernel! θ (1 : Fin 3)
    let i : T B Γ pos := kernel! θ (2 : Fin 3)
    Goes C D hs constructorRule σ θ ↔ (D ⟨Γ,hs,sameHead g h⟩ →
      D ⟨Γ,hs,sameHead (constructorOf g i) (constructorOf h i)⟩) := by
  intro g h i
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,sameHeadAt (image σ) (written g) (written h)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := sameHeadAt (image σ) (constructorOfAt (image σ) (written g) (written i))
      (constructorOfAt (image σ) (written h) (written i)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem member (closed : (pageOf logicText).Closed B D) (i : T B Γ pos) (same : D ⟨Γ,hs,sameHead g h⟩) :
    D ⟨Γ,hs,sameHead (memberAt noSorts g i) (memberAt noSorts h i)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I memberRule List.mem_cons_self
  exact (member_use hs noSorts (three (kernel! g) (kernel! h) (kernel! i))).mp (yes _ _ _ hs) same

theorem ctor (closed : (pageOf logicText).Closed B D) (i : T B Γ pos) (same : D ⟨Γ,hs,sameHead g h⟩) :
    D ⟨Γ,hs,sameHead (constructorOf g i) (constructorOf h i)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I constructorRule
    (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (constructor_use hs noSorts (three (kernel! g) (kernel! h) (kernel! i))).mp (yes _ _ _ hs) same

open Files (Names Issued)
open QuotientAdmission (nameConst)
open Articles (issued)

variable {N : Type} {Ω : List (Ty H Empty)} {facts : Facts Judged (Names N) Ω}
    {old : DeclarationOrder.Library N} {i : N} {S : Files.Says N}

theorem seen (present : (i,S) ∈ old) :
    From (Issued old) ⟨Ω,facts,sameHead (declared (nameConst i)) (declared (nameConst i))⟩ ∧
    From (Issued old) ⟨Ω,facts,headSays (declared (nameConst i)) (HeadInstantiation.inContext Ω S)⟩ := by
  have src : Issued old (issued (nameConst i) S) := ⟨(i,S),present,rfl⟩
  have line := HeadLevels.line (hs := facts) src
  exact ⟨HeadLevels.sufficient (.start line),HeadInstantiation.sufficient (.start line)⟩

end

end HeadIntroductions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
