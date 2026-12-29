module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryLine
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inverting the admission judgment over an ordinary prefix

The extra invariant observes admission under any number of fresh
level parameters. It puts no condition on the conclusion of an
unrelated judgment.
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

namespace AdmissionCases

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied fill fillFields children)
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open ConstantInformation
open OrdinaryLine (Classification inductiveOp)
open LocalJudgments (Context)

set_option smartUnfolding true

def result := query 4

structure Explained (D : ConstantTable.Table) (q : SequentCode) : Prop where
  valid : SupportedQuery D q
  classified : ∀ U, Context D U [] q.hypotheses →
    ∀ p b, q.conclusion = result p b → Classification D U p b

variable {D : ConstantTable.Table} {Δ : List SortCode} {hs : List Tree} {p v : Tree}
    {U i : Nat} {q : SequentCode} {c : InferenceCode}

theorem ordinary (ok : SupportedQuery D q) (tag : statedBy q.conclusion = some i) (other : i ≠ 4) :
    Explained D q := by
  refine ⟨ok,fun _ _ _ _ eq => ?_⟩
  rw [eq] at tag
  cases tag
  exact (other rfl).elim

theorem hyp {t : Tree} (mem : t ∈ hs) : Explained D ⟨Δ,hs,t⟩ := by
  refine ⟨ConstantInformation.hypothesis mem,fun _ ctx _ _ eq => ?_⟩
  change t = _ at eq
  cases ctx _ mem <;> cases eq

theorem admission (h : ∀ U, Context D U [] hs → Classification D U p v) :
    Explained D ⟨Δ,hs,result p v⟩ := by
  refine ⟨regular (i := 4) rfl rfl (LocalJudgments.beyond (i := 4) rfl le_rfl),?_⟩
  intro U ctx p' b' eq
  change result p v = result p' b' at eq
  simp only [result,ConstantInformation.query,Term.node.injEq,Fields.cons.injEq,true_and,and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact h _ ctx

theorem next (ctx : Context D U [] hs) :
    Context D (U+1) [] (equal (.idx 0) (.idx 0) :: hs.map (·.lift 0 1)) := by
  intro j hit
  rcases List.mem_cons.mp hit with rfl | old
  · exact .parameter (i := 0) (Nat.succ_pos _)
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp old
  cases ctx _ mem with
  | @parameter i lt =>
    simp only [List.length_nil,Nat.zero_add]
    have shifted := LocalJudgments.Assumption.parameter (D := D) (Γ := []) (Nat.succ_lt_succ lt)
    simp only [List.length_nil,Nat.zero_add] at shifted
    exact shifted
  | family bound | variableAt bound | valueAt bound => exact (Nat.not_lt_zero _ bound).elim

local macro "open_clause " h:ident g:ident : tactic => `(tactic| (
  intro sorts vs Ω hs $h
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,true_implies,
    PremiseCode.sequent,instanceOf,fill,fillFields,children,HeadCode.subst,SortCode.substAll,
    List.map_nil,List.map_cons,List.nil_append,List.cons_append,List.length_nil,
    List.length_singleton,LocalSteps.no_lift,here,LocalSteps.same,LocalSteps.above,Nat.reduceAdd] at $h ⊢
  apply admission
  intro U $g))

theorem definition : (evaluated% (codeOf "Definition") : InferenceCode).Keeps (Explained D) := by
  open_clause inputs ctx
  exact OrdinaryLine.definition (inputs.1.valid.core.comparison ctx)
    (inputs.2.valid.core.comparison ctx)

theorem proof : (evaluated% (codeOf "Theorem") : InferenceCode).Keeps (Explained D) := by
  open_clause inputs ctx
  exact OrdinaryLine.proof (inputs.1.valid.core.comparison ctx)
    (inputs.2.valid.core.comparison ctx)

theorem opaqueValue : (evaluated% (codeOf "Opaque") : InferenceCode).Keeps (Explained D) := by
  open_clause inputs ctx
  exact OrdinaryLine.opaqueValue (inputs.1.valid.core.comparison ctx)
    (inputs.2.valid.core.comparison ctx)

theorem assumption : (evaluated% (codeOf "Axiom") : InferenceCode).Keeps (Explained D) := by
  open_clause inputs ctx
  exact OrdinaryLine.assumption (inputs.valid.core.comparison ctx)

theorem levels : (evaluated% (codeOf "Polymorphic") : InferenceCode).Keeps (Explained D) := by
  open_clause inputs ctx
  exact OrdinaryLine.bind (inputs.classified _ (next ctx) _ _ rfl)

theorem family : (evaluated% (codeOf "Declare") : InferenceCode).Keeps (Explained D) := by
  open_clause inputs ctx
  exact .inl ⟨0,_,rfl⟩


/-- The quotient premise looks through a binder. Instantiate the
level at zero. The exposed head would be an inductive scheme, which
no ordinary entry can supply. -/
theorem quotient : (evaluated% (codeOf "DeclareQuotient") : InferenceCode).Keeps (Explained D) := by
  open_clause inputs ctx
  have status := (inputs.2.valid.opening ctx).next (l := .zero) trivial
  have conflict := shell status
  rcases conflict with eq | eq <;> cases eq

theorem excluded {c : InferenceCode} (tag : judgmentOf c.conclusion = some 4)
    (miss : obstructed c = true) : c.Keeps (Explained D) := by
  intro sorts vs Δ hs args
  refine ⟨obstructed_keeps tag (by decide) miss sorts vs Δ hs (fun a h => (args a h).valid),?_⟩
  intro U ctx
  exact (obstruction miss sorts vs (fun a h => (args a h).valid) ctx).elim

def applicable : List InferenceCode := evaluated%
  (["Axiom","Definition","Theorem","Opaque","Polymorphic","Declare","DeclareQuotient"].map codeOf)

theorem direct : ∀ c ∈ applicable, c.Keeps (Explained D) := by
  unfold applicable
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨assumption,definition,proof,opaqueValue,levels,family,quotient⟩

end AdmissionCases
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
