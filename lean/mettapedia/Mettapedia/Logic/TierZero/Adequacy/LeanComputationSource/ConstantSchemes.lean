module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReferenceSupply
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ExportOrder
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The entry at a constant name

Universe arguments are supplied one by one. Once the telescope is
exhausted, the type and the observable body agree with simultaneous
instantiation in the mathematical environment.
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

namespace ConstantSchemes

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied underBinders_underBinders)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Lean4Lean (VLevel)
open LocalSyntax (Reads universeAt)
open ConstantTable (Entry)
open ReferenceSupply (assignment)
open ExportOrder (Displays)

def quantifyOp : HeadCode := evaluated% (operationNamed "ForLevels")
def saysOp : HeadCode := evaluated% (operationNamed "Says")
def defOp : HeadCode := evaluated% (operationNamed "Defined")
def proofOp : HeadCode := evaluated% (operationNamed "Proved")
def opaqueOp : HeadCode := evaluated% (operationNamed "Hidden")
def assumedOp : HeadCode := evaluated% (operationNamed "Assumed")

def statement (t v : Tree) : Tree := .node saysOp (.cons 0 t (.cons 0 v .nil))
def defined (v : Tree) : Tree := .node defOp (.cons 0 v .nil)
def quantified (b : Tree) : Tree := .node quantifyOp (.cons 1 b .nil)

def wrap : Nat → Tree → Tree
  | 0,b => b
  | n+1,b => quantified (wrap n b)

variable {D D' : ConstantTable.Table} {U n k i : Nat} {s t a b v h : Tree}
    {e : Entry} {x y : Spec.Expr} {l : VLevel} {ls : List VLevel}

theorem snoc (n : Nat) (b : Tree) : wrap n (quantified b) = wrap (n+1) b := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg quantified ih

theorem under (n : Nat) (b : Tree) (σ : Nat → Tree) :
    (wrap n b).substituteMany σ = wrap n (b.substituteMany (underBinders n σ)) := by
  induction n generalizing σ with
  | zero => rw [underBinders_zero]; rfl
  | succ n ih =>
    rw [wrap,quantified,substitute_node,substitute_fields_cons,ih,
      underBinders_underBinders,Nat.add_comm 1 n]
    rfl

theorem supported (n : Nat) (b : Tree) (k : Nat) :
    (wrap n b).supportedAt k = b.supportedAt (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change ((wrap n b).supportedAt (k+1) && true) = _
    rw [Bool.and_true,ih,show k+1+n = k+(n+1) by omega]

/-- A later table keeps the interpretation of a term if its
declared names have not been rebound. -/
theorem grow (keep : ∀ ⦃j c⦄, D j = some c → D' j = some c)
    (read : Reads D U n t x) : Reads D' U n t x := by
  induction read with
  | var lt => exact .var lt
  | sort good => exact .sort good
  | constant hit good => exact .constant (keep hit) good
  | app _ _ f a => exact .app f a
  | lam _ _ a b => exact .lam a b
  | pi _ _ a b => exact .pi a b
  | bind _ _ _ a v b => exact .bind a v b

theorem display_grows (keep : ∀ ⦃j c⦄, D j = some c → D' j = some c)
    (read : Displays D U a x) : Displays D' U a x := by
  obtain ⟨_,prior,rfl⟩ := read
  exact ⟨_,grow keep prior,rfl⟩

theorem at_caller {V : Nat} {ls : List VLevel} (n : Nat) (read : Displays D U a x)
    (good : ∀ l ∈ ls, l.WF V) (size : ls.length = U) :
    x.LevelWF U ∧ Reads D V n (a.substituteMany (assignment n ls)) (x.instL ls.reverse) := by
  obtain ⟨y,read,rfl⟩ := read
  rw [ExportOrder.assigned _ ((show ls.reverse.length = ls.length from List.length_reverse).trans size),List.reverse_reverse]
  exact ⟨ExportOrder.bounded _ _,ReferenceSupply.specialize n read good⟩

/-- Only one kind of value is visible to an unfolding question. -/
inductive Value (D : ConstantTable.Table) (e : Entry) : Tree → Prop
  | assumption : e.body = none → Value D e (.node assumedOp .nil)
  | proof {b : Tree} : e.body = none → Value D e (.node proofOp (.cons 0 b .nil))
  | opaqueValue {b : Tree} : e.body = none → Value D e (.node opaqueOp (.cons 0 b .nil))
  | definition {b : Tree} {v : Spec.Expr} :
      e.body = some v → Displays D e.levels b v → Value D e (defined b)

theorem Value.grow (keep : ∀ ⦃j c⦄, D j = some c → D' j = some c)
    (seen : Value D e b) : Value D' e b := by
  cases seen with
  | assumption ok => exact .assumption ok
  | proof ok => exact .proof ok
  | opaqueValue ok => exact .opaqueValue ok
  | definition here read => exact .definition here (display_grows keep read)

/-- This relates an issued scheme to its library entry. The relation
records the actual syntax of a type and the value a caller can see. -/
inductive EntryAt (D : ConstantTable.Table) (i : Nat) : Tree → Prop
  | mk {e : Entry} {a v : Tree} :
      D i = some e → Displays D e.levels a e.type → Value D e v →
      (statement a v).supportedAt e.levels = true →
      EntryAt D i (wrap e.levels (statement a v))

theorem EntryAt.grow (keep : ∀ ⦃j c⦄, D j = some c → D' j = some c)
    (seen : EntryAt D i b) : EntryAt D' i b := by
  cases seen with
  | mk here type value bound =>
    exact .mk (keep here) (display_grows keep type) (value.grow keep) bound


def residual (n k : Nat) (ls : List VLevel) (b : Tree) :=
  b.substituteMany (underBinders k (assignment n ls))

inductive Says (D : ConstantTable.Table) (U n : Nat) : Tree → Tree → Prop
  | view {i k : Nat} {e : Entry} {a v : Tree} {ls : List VLevel} :
      D i = some e → Displays D e.levels a e.type → Value D e v →
      k + ls.length = e.levels → (∀ l ∈ ls, l.WF U) →
      Says D U n (LocalSyntax.head n i ls) (wrap k (residual n k ls (statement a v)))

theorem start (entry : EntryAt D i t) (U n : Nat) : Says D U n (LocalSyntax.declared i) t := by
  cases entry with
  | @mk e a v found type value scope =>
    have ok := Says.view (U := U) (n := n) (k := e.levels) (ls := []) found type value rfl
      (fun _ m => nomatch m)
    rw [residual,ReferenceSupply.starting _ _ _ scope] at ok
    exact ok

theorem Says.next (view : Says D U n h (quantified b)) (wf : l.WF U) :
    Says D U n (LocalSyntax.applyLevel h (universeAt n l)) (b.substituteMany (supplied 0 [universeAt n l])) := by
  generalize eq : quantified b = t at view
  cases view with
  | @view i k e a v ls found type value length ok =>
    cases k with
    | zero =>
      rw [wrap,residual,statement,substitute_node] at eq
      cases eq
    | succ k =>
      rw [wrap] at eq
      have openEq : b = wrap k (residual n (k+1) ls (statement a v)) := by
        simpa only [quantified,Term.node.injEq,Fields.cons.injEq,true_and,and_true] using eq
      rw [openEq,under,residual,ReferenceSupply.one_more]
      exact .view (k := k) (ls := l::ls) found type value (by rw [List.length_cons]; omega)
        (List.forall_mem_cons.mpr ⟨wf,ok⟩)

theorem Says.finish (view : Says D U n h (statement a v)) :
    ∃ (i : Nat) (e : Entry) (ls : List VLevel),
      h = LocalSyntax.head n i ls ∧ D i = some e ∧ ls.length = e.levels ∧
      (∀ l ∈ ls, l.WF U) ∧ e.type.LevelWF e.levels ∧
      Reads D U n a (e.type.instL ls.reverse) ∧
      ∀ b, v = defined b →
        ∃ body, e.body = some body ∧ body.LevelWF e.levels ∧ Reads D U n b (body.instL ls.reverse) := by
  generalize eq : statement a v = t at view
  cases view with
  | @view i k e type value ls hit form visible length good =>
    cases k with
    | succ k =>
      rw [wrap] at eq
      cases eq
    | zero =>
      rw [wrap,residual,underBinders_zero,statement,statement,substitute_node,
        substitute_fields_cons,substitute_fields_cons,underBinders_zero,substitute_fields_nil] at eq
      simp only [Term.node.injEq,Fields.cons.injEq,true_and,and_true] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have size := (Nat.zero_add _).symm.trans length
      obtain ⟨scopedType,specialized⟩ := at_caller n form good size
      refine ⟨i,e,ls,rfl,hit,size,good,scopedType,specialized,?_⟩
      intro b declared
      cases visible with
      | assumption | proof | opaqueValue =>
        rw [substitute_node] at declared
        cases declared
      | definition ok read =>
        rw [defined,substitute_node,substitute_fields_cons,underBinders_zero,substitute_fields_nil,
          defined] at declared
        simp only [Term.node.injEq,Fields.cons.injEq,true_and,and_true] at declared
        subst b
        exact ⟨_,ok,at_caller n read good size⟩


variable {m : VLevel} {g : Tree} {Γ : List Spec.LocalDecl}

/-- The left head of a congruence with an ordinary type identifies
its name and the exact list of level arguments. -/
def Same (U n : Nat) (h g : Tree) :=
  ∀ i ls, h = LocalSyntax.head n i ls → (∀ l ∈ ls, l.WF U) →
    ∃ ms, g = LocalSyntax.head n i ms ∧ (∀ l ∈ ms, l.WF U) ∧ List.Forall₂ (· ≈ ·) ls ms

theorem Same.refl (h : Tree) : Same U n h h := by
  intro i ls eq good
  refine ⟨ls,eq,good,?_⟩
  clear eq good
  induction ls with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (by rfl) ih

theorem Same.next (step : Same U n h g) (wf : m.WF U) (same : l ≈ m) :
    Same U n (LocalSyntax.applyLevel h (universeAt n l))
      (LocalSyntax.applyLevel g (universeAt n m)) := by
  intro i ls eq good
  cases ls with
  | nil => cases eq
  | cons u us =>
    change LocalSyntax.applyLevel h _ = LocalSyntax.applyLevel (LocalSyntax.head n i us) (universeAt n u) at eq
    simp only [LocalSyntax.applyLevel,Term.node.injEq,Fields.cons.injEq,true_and,and_true] at eq
    obtain rfl := LocalSyntax.universe_injective eq.2
    obtain ⟨ms,rfl,good',agree⟩ := step i us eq.1 (List.forall_mem_cons.mp good).2
    exact ⟨m::ms,rfl,List.forall_mem_cons.mpr ⟨wf,good'⟩,.cons same agree⟩

theorem constant (seen : Says D U Γ.length h (statement a v))
    (same : Same U Γ.length h g) :
    LocalJudgments.Comparison D U Γ (constTree h) (constTree g) a := by
  obtain ⟨i,e,ls,rfl,entry,size,wf,scope,read,_⟩ := seen.finish
  obtain ⟨ms,rfl,wf',levels⟩ := same i ls rfl wf
  refine ⟨_,_,_,.constant entry wf,.constant entry wf',read,?_⟩
  intro base safety ok
  obtain ⟨ci,access⟩ := ok entry
  rw [← access.type]
  exact .constDF access.seen access.safe (by rw [access.type,access.count]; exact scope)
    (fun _ m => wf _ (List.mem_reverse.mp m)) (fun _ m => wf' _ (List.mem_reverse.mp m))
    ((show ls.reverse.length = ls.length from List.length_reverse).trans (size.trans access.count.symm)) (ExportOrder.equivalent levels)

theorem unfold_value (seen : Says D U Γ.length h (statement a (defined v))) :
    LocalJudgments.Comparison D U Γ (constTree h) v a := by
  obtain ⟨i,e,ls,rfl,entry,size,wf,scope,read,expose⟩ := seen.finish
  obtain ⟨body,definition,closed,result⟩ := expose v rfl
  refine ⟨_,_,_,.constant entry wf,result,read,?_⟩
  intro base safety ok
  obtain ⟨ci,access⟩ := ok entry
  rw [← access.type]
  exact .delta access.seen access.safe (access.delta definition)
    (by rw [access.type,access.count]; exact scope) (by rwa [access.count])
    (fun _ m => wf _ (List.mem_reverse.mp m)) ((show ls.reverse.length = ls.length from List.length_reverse).trans (size.trans access.count.symm))

end ConstantSchemes
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
