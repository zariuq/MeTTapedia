module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ExportSpelling
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralSyntax
public import Mettapedia.Languages.Lean.Spec.NameSupport
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading an expression after writing it in a scoped vocabulary

The encoding assigns finite positions to the names used in a
particular article. It is enough to check those names.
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

namespace OrdinaryTerms

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open CodedDerivations
open LogicRange (numbers)
open Files (Names)
open Ordinary (params)
open HeaderContexts (atTerm)
open Lean4Lean (VLevel)
open LocalSyntax (Reads universeAt)
open _root_.Lean (Name Literal)

variable {N : Type} (M : Places N) {Ω : List (Ty H Empty)} {U n : Nat}
    {env : Scope (Names N) Ω} {D : ConstantTable.Table} {external : Name → N}
    {e x : Spec.Expr} {a : T (Names N) Ω expr}

/-- A successful lookup at the article position chosen for this name
must have the same external name. This property is required only on
the actual support of the input. -/
def Named (M : Places N) (D : ConstantTable.Table) (external : Name → N) (c : Name) :=
  ∀ ci, D (M.number (external c)) = some ci → ci.name = c

def Bound (M : Places N) (D : ConstantTable.Table) (external : Name → N) (U : Nat) (e : Spec.Expr) :=
  e.LevelWF U ∧ e.NamesIn (Named M D external)

structure Aligned (M : Places N) (external : Name → N) (U n : Nat)
    (env : Scope (Names N) Ω) : Prop where
  locals : ∀ i x, env.localAt i = some x → atTerm M x = .idx i
  levels : ∀ l : VLevel, l.WF U → atTerm M (env.universeAt l) = universeAt n l
  names : ∀ c (ls : List VLevel), (∀ u ∈ ls, u.WF U) →
    atTerm M (env.constantAt c ls) = LocalSyntax.head n (M.number (external c)) ls.reverse

theorem initial (external : Name → N) (fields : Name → N × Nat) (naturals strings : N) (U : Nat) :
    Aligned M external U 0 (LiteralSyntax.scope M U external fields naturals strings) where
  locals _ _ eq := nomatch eq
  levels _ wf := BinderOrder.level_read M wf
  names c _ good := BinderOrder.spine M (external c) good

theorem push (start : Aligned M external U n env) :
    Aligned M external U (n+1) env.push where
  locals i x found := by
    cases i with
    | zero => cases found; rfl
    | succ i =>
      obtain ⟨y,hit,rfl⟩ := Option.map_eq_some_iff.mp found
      rw [HeaderContexts.shift,start.locals i y hit]
      rfl
  levels l wf := by
    rw [Scope.push,HeaderContexts.shift,start.levels l wf,LocalSyntax.universe_lift (Nat.zero_le n)]
  names c ls good := by
    rw [Scope.push,HeaderContexts.shift,start.names c ls good,LocalSyntax.head_lift (Nat.zero_le n)]

theorem origin (start : Aligned M external U n env) {c : Name} {ls : List VLevel}
    (good : ∀ u ∈ ls, u.WF U)
    (read : Reads D U n (atTerm M (UnseenValues.const (env.constantAt c ls))) x) :
    ∃ ci, D (M.number (external c)) = some ci ∧ x = .const ci.name ls := by
  change Reads D U n (constTree (atTerm M (env.constantAt c ls))) x at read
  rw [start.names c ls good] at read
  generalize eq : LocalSyntax.head n (M.number (external c)) ls.reverse = raw at read
  cases read with
  | constant hit _ =>
    obtain ⟨index,args⟩ := LocalSyntax.head_unique eq
    rw [← index] at hit
    exact ⟨_,hit,congrArg _ (by rw [← args,List.reverse_reverse])⟩

set_option smartUnfolding true in
/-- No well-scoped expression using declared names can be silently
read as a different expression. A literal or projection cannot acquire
an ordinary reading by passing through the common representation. -/
theorem agree (start : Aligned M external U n env)
    (bound : Bound M D external U e)
    (written : env.write e = some a)
    (read : Reads D U n (atTerm M a) x) : x = e := by
  obtain ⟨wf,names⟩ := bound
  induction e generalizing Ω n x with
  | bvar i =>
    rw [start.locals i a written] at read
    cases read
    rfl
  | sort l =>
    cases written
    change Reads _ _ _ (LocalSyntax.sort (atTerm M (env.universeAt l))) _ at read
    rw [start.levels l wf] at read
    exact read.unique (.sort wf)
  | const c ls =>
    cases written
    obtain ⟨ci,hit,rfl⟩ := origin M (c := c) (ls := ls) start wf read
    rw [show ci.name = c from names ci hit]
  | lit =>
    cases written
    cases read
  | proj s i e ih =>
    simp only [Scope.write, Option.bind_eq_bind,Option.bind_eq_some_iff] at written
    obtain ⟨_,_,eq⟩ := written
    cases eq
    cases read
  | app f b left right =>
    simp only [Scope.write, Option.bind_eq_bind,Option.bind_eq_some_iff] at written
    obtain ⟨_,fw,_,bw,eq⟩ := written
    cases eq
    cases read with
    | app r s =>
      exact congrArg₂ _ (left start fw r wf.1 names.1) (right start bw s wf.2 names.2)
  | lam d b left right | forallE d b left right =>
    simp only [Scope.write, Option.bind_eq_bind,Option.bind_eq_some_iff] at written
    obtain ⟨_,dw,_,bw,eq⟩ := written
    cases eq
    cases read
    exact congrArg₂ _ (left start dw (by assumption) wf.1 names.1)
      (right (push M start) bw (by assumption) wf.2 names.2)
  | letE d v b first mid last =>
    simp only [Scope.write, Option.bind_eq_bind,Option.bind_eq_some_iff] at written
    obtain ⟨_,dw,_,vw,_,bw,eq⟩ := written
    cases eq
    cases read with
    | bind r s h =>
      rw [first start dw r wf.1 names.1,mid start vw s wf.2.1 names.2.1,
        last (push M start) bw h wf.2.2 names.2.2]


theorem supported {refer : N → Name} {old : DeclarationOrder.Library N} {t : Spec.Revision.Theory}
    (seen : Publication.Prefix M refer old D t) (wf : e.LevelWF U)
    (names : e.NamesIn (fun c => refer (external c) = c)) : Bound M D external U e := by
  refine ⟨wf,names.mono ?_⟩
  intro c ok entry hit
  obtain ⟨j,_,same,identified⟩ := seen.origin hit
  rw [identified,← M.injective same]
  exact ok

theorem under_lift (bound : Bound M D external U e) (j k : Nat) :
    Bound M D external U (e.liftN j k) :=
  ⟨(Spec.Expr.levelWF_liftN _ _ _).mpr bound.1,(Spec.Expr.namesIn_liftN ..).mpr bound.2⟩

end OrdinaryTerms
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
