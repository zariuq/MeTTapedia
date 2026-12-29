module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantInformation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Using constants under binders in an ordinary prefix

The premise on the left of congruence fixes the declaration and
the lengths of the two argument lists. The defining equation is
available only on a statement carrying a transparent value.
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

namespace ConstantSteps

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied fill fillFields children)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open ConstantInformation
open UnseenValues (saysJudgment)

set_option smartUnfolding true

variable {D : ConstantTable.Table} {Δ : List SortCode} {hs : List Tree} {h v : Tree}

theorem statement (law : ∀ U Γ, LocalJudgments.Context D U Γ hs →
    ConstantSchemes.Says D U Γ.length h v) : SupportedQuery D ⟨Δ,hs,states h v⟩ :=
  ⟨LocalJudgments.beyond (i := saysJudgment) rfl (by decide +kernel),
    fun U Γ ctx => .opening (law U Γ ctx)⟩

theorem heads (law : ∀ U Γ, LocalJudgments.Context D U Γ hs →
    ConstantSchemes.Same U Γ.length h v) : SupportedQuery D ⟨Δ,hs,same h v⟩ :=
  ⟨LocalJudgments.beyond (i := sameJudgment) rfl (by decide +kernel),
    fun U Γ ctx => .agreement (law U Γ ctx)⟩

local macro "open_clause " h:ident : tactic => `(tactic| (
  intro sorts vs Ω hs $h
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,true_implies,
    PremiseCode.sequent,instanceOf,fill,fillFields,children,HeadCode.subst,SortCode.substAll,
    List.map_nil,List.map_cons,List.nil_append,List.cons_append,List.length_nil,
    List.length_singleton,LocalSteps.no_lift,here,LocalSteps.same,Nat.reduceAdd] at $h ⊢))

theorem start : (evaluated% (codeOf "Start") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply statement
  intro U Γ ctx
  obtain ⟨i,eq,seen⟩ := inputs.published ctx
  rw [eq]
  exact ConstantSchemes.start seen U Γ.length

theorem specialize : (evaluated% (codeOf "Level") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply statement
  intro U Γ ctx
  obtain ⟨l,_,wf,_,eq,_,_⟩ := inputs.2.core.levels ctx
  rw [eq]
  exact (inputs.1.opening ctx).next wf

theorem sameStart : (evaluated% (codeOf "SameStart") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  exact heads (fun _ _ _ => ConstantSchemes.Same.refl _)

theorem sameLevel : (evaluated% (codeOf "SameLevel") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply heads
  intro U Γ ctx
  obtain ⟨_,_,_,wf,a,b,eq⟩ := inputs.2.core.levels ctx
  rw [a,b]
  exact (inputs.1.agreement ctx).next wf eq

theorem constant : (evaluated% (codeOf "Constant") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply regular (i := 0) rfl rfl
  exact LocalJudgments.result fun _ _ ctx =>
    ConstantSchemes.constant (inputs.1.opening ctx) (inputs.2.agreement ctx)

theorem delta : (evaluated% (codeOf "Unfold") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply regular (i := 0) rfl rfl
  exact LocalJudgments.result fun _ _ ctx => ConstantSchemes.unfold_value (inputs.opening ctx)


theorem sameMember : (evaluated% (codeOf "SameMember") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply heads
  intro _ _ _ _ ls eq
  cases ls <;> cases eq

theorem sameConstructor : (evaluated% (codeOf "SameConstructor") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply heads
  intro _ _ _ _ ls eq
  cases ls <;> cases eq

theorem sameRecursor : (evaluated% (codeOf "SameRecursor") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply heads
  intro _ _ _ _ ls eq
  cases ls <;> cases eq

theorem sameInduction : (evaluated% (codeOf "SameInduction") : InferenceCode).Keeps (SupportedQuery D) := by
  open_clause inputs
  apply heads
  intro _ _ _ _ ls eq
  cases ls <;> cases eq

def introductions : List InferenceCode := evaluated%
  (["Start","Level","SameStart","SameLevel","Constant","Unfold",
    "SameMember","SameConstructor","SameRecursor","SameInduction"].map codeOf)

theorem all : ∀ c ∈ introductions, c.Keeps (SupportedQuery D) := by
  unfold introductions
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨start,specialize,sameStart,sameLevel,constant,delta,
    sameMember,sameConstructor,sameRecursor,sameInduction⟩

end ConstantSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
