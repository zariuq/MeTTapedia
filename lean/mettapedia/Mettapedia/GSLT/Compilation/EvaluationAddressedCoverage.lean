module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRefusals
public import Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck
import all Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck
import all Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedCoverage
import all Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInventory
import all Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Admission and occurrence order for mixed addressed evaluation -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Mettapedia.OSLF.Binding Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax ScopedElaboration.SchemaElaboration
open Substitution (freeVars)
open ScopedElaboration.TargetReification (CanonicalObject)
open EvaluationAuthoredScopedRule (Shape effective)
open Uniform.WellFormedCheck (ruleSorts)
open private fromSides_total from Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedCoverage
open private projected from Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedInventory
open private mapM_total_iff from Mettapedia.GSLT.Compilation.EvaluationMachineLowering

open private checked_tree from Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck

/-- Constructor and variable terms on both sides, a capture reading, and
every result variable bound in the input. This condition is on the source row. -/
def ConstructorRow (r : RewriteRule) : Prop :=
  GeneralFirstOrderProjection.FirstOrder r.left ∧ GeneralFirstOrderProjection.FirstOrder r.right ∧
  ReferenceStep.leftByCapture r = true ∧ ReferenceStep.readsByCapture r = true ∧
  ∀ x ∈ freeVars r.right, x ∈ freeVars r.left

theorem ordinary_iff (r : RewriteRule) : ordinary r = true ↔ ConstructorRow r := by
  simp [ordinary,captureConvention,ConstructorRow,checked_tree,and_assoc]

/-- The input template retains its ordered constructor positions. Each
declared capture is read below the taken root, and the result uses only
names bound by this input. -/
def CaptureRow (r : RewriteRule) (ports : List (List Nat)) : Prop :=
  ReferenceStep.leftByCapture r = true ∧ ReferenceStep.readsByCapture r = true ∧ positionalInput r.left = true ∧
  ports ≠ [] ∧ (∀ p ∈ ports, p ≠ []) ∧ ∀ x ∈ freeVars r.right, x ∈ freeVars r.left

theorem captures_iff (r : RewriteRule) (ports : List (List Nat)) : captures r ports = true ↔ CaptureRow r ports := by
  simp [captures,captureConvention,CaptureRow,and_assoc]

def LiteralAt (l : LanguageDef.Source) (r : RewriteRule) (t : TypeExpr) : Prop :=
  ConstructorRow r ∧ freeVars r.left = [] ∧
  (∃ a : Term (signatureOf l) [] t, CanonicalObject a ∧ erase a = r.left) ∧
  (∃ b : Term (signatureOf l) [] t, CanonicalObject b ∧ erase b = r.right)

theorem literal_iff (l : LanguageDef.Source) (r : RewriteRule) (t : TypeExpr) :
    (∃ sides, literalSides? l r t = some sides) ↔ LiteralAt l r t := by
  simp only [LiteralAt,←ordinary_iff,←EvaluationAuthoredScopedRule.WorldObjects.object_exact]
  by_cases eligible : ordinary r = true ∧ freeVars r.left = []
  · obtain ⟨ord,closed⟩ := eligible
    cases a : EvaluationAuthoredScopedRule.WorldObjects.object? l t r.left <;> cases b : EvaluationAuthoredScopedRule.WorldObjects.object? l t r.right <;>
      simp [literalSides?,ord,closed,a,b]
  · have no : (ordinary r && (freeVars r.left).isEmpty) = false := by
      apply Bool.eq_false_iff.mpr
      simpa using eligible
    simp [literalSides?,no,guard]
    tauto

def CoveredAt (l : LanguageDef.Source) (j : Fin l.rewrites.length) (t : TypeExpr) : Prop :=
  ((l.rewrites.get j).premises = [] ∧ (LiteralAt l (l.rewrites.get j) t ∨
    ∃ a b, elaborateAuthoredSchema? l j .left t = some a ∧ elaborateAuthoredOutput? l j .right t = some b ∧
      (Shape a b ∨ ConstructorRow (l.rewrites.get j) ∨ CaptureRow (l.rewrites.get j) (inputPorts a)))) ∨
    ((l.rewrites.get j).premises ≠ [] ∧ ∃ qs, qs.map EvaluationPremiseMachine.Request.premise = (l.rewrites.get j).premises ∧
      EvaluationPremiseMachine.Descending (l.rewrites.get j) qs)

theorem prepared_iff (l : LanguageDef.Source) (j : Fin l.rewrites.length) (t : TypeExpr) :
    (∃ c, prepare l j t = .ok c) ↔ CoveredAt l j t := by
  simp only [CoveredAt,←ordinary_iff,←captures_iff,List.get_eq_getElem]
  by_cases quiet : l.rewrites[j.val].premises = []
  · simp only [quiet,true_and,ne_eq,not_true_eq_false,false_and,or_false,←literal_iff]
    cases raw : literalSides? l l.rewrites[j.val] t with
    | some sides =>
      rcases sides with ⟨a,b⟩
      simp [prepare,quiet,raw]
    | none =>
      cases left : elaborateAuthoredSchema? l j .left t with
      | none => simp [prepare,quiet,raw,left]
      | some a =>
        cases right : elaborateAuthoredOutput? l j .right t with
        | none => simp [prepare,quiet,raw,left,right]
        | some b =>
          rw [show (∃ a' b', some a = some a' ∧ some b = some b' ∧
                (Shape a' b' ∨ ordinary l.rewrites[j.val] = true ∨ captures l.rewrites[j.val] (inputPorts a') = true)) ↔
                Shape a b ∨ ordinary l.rewrites[j.val] = true ∨ captures l.rewrites[j.val] (inputPorts a) = true by simp]
          rw [←fromSides_total]
          cases chosen : EvaluationAuthoredScopedRule.fromSides a b <;> cases ord : ordinary l.rewrites[j.val] <;>
            cases cap : captures l.rewrites[j.val] (inputPorts a) <;> simp [prepare,quiet,raw,left,right,chosen,ord,cap]
  · simp only [quiet,false_and,false_or,ne_eq,not_false_eq_true,true_and]
    cases calls : EvaluationPremiseMachine.requests? l.rewrites[j.val] with
    | none =>
      simp [prepare,List.get_eq_getElem,quiet,calls]
      intro qs syntax_ d
      have impossible := (EvaluationPremiseMachine.requests_iff _ _).mpr ⟨syntax_,Or.inr d⟩
      rw [calls] at impossible; contradiction
    | some qs =>
      have fields := (EvaluationPremiseMachine.requests_iff _ _).mp calls
      obtain nil | desc := fields.2
      · subst qs; exact (quiet fields.1.symm).elim
      · simp [prepare,List.get_eq_getElem,quiet,calls,show ∃ qs, qs.map EvaluationPremiseMachine.Request.premise = l.rewrites[j.val].premises ∧
            EvaluationPremiseMachine.Descending l.rewrites[j.val] qs from ⟨qs,fields.1,desc⟩]

def Covered (l : LanguageDef.Source) : Prop :=
  ∀ j : Fin l.rewrites.length, ruleSorts l (l.rewrites.get j) ≠ [] ∧
    ∀ t ∈ ruleSorts l (l.rewrites.get j), CoveredAt l j t

private theorem built_at (l : LanguageDef.Source) (j : Fin l.rewrites.length) :
    (∃ rows, atSorts l j = .ok rows) ↔ ruleSorts l (l.rewrites.get j) ≠ [] ∧
      ∀ t ∈ ruleSorts l (l.rewrites.get j), CoveredAt l j t := by
  dsimp only [atSorts,EvaluationAuthoredScopedRule.scanSorts]
  split
  · rename_i eq
    constructor
    · rintro ⟨_,h⟩
      cases h
    · intro h
      exact (h.1 eq).elim
  · rename_i ne
    rw [and_iff_right ne,mapM_total_iff]
    apply forall_congr'; intro t
    apply forall_congr'; intro _
    rw [←prepared_iff]
    cases h : prepare l j t <;> simp [buildRow,h,Except.mapError,Except.map]

theorem table_iff (l : LanguageDef.Source) : (∃ rows, buildRows l = .ok rows) ↔ Covered l := by
  have inv := mapM_total_iff (atSorts l) (List.finRange l.rewrites.length)
  simp only [List.mem_finRange,forall_true_left,built_at] at inv
  unfold Covered
  rw [←inv]
  cases h : (List.finRange l.rewrites.length).mapM (atSorts l) <;>
    simp [buildRows,EvaluationAuthoredScopedRule.scanRows,h,Except.map]

theorem public_coverage (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Module) (text : String)
    (policy : LanguageDef.ModuleSource.ApplicationPolicy) :
    (∃ p, compile lib src text policy = .ok p) ↔
      ∃ m, Control.AuthoredEvaluation.RecursiveSearch.readModule lib src text policy = .ok m ∧ Covered (effective m.language) := by
  cases h : Control.AuthoredEvaluation.RecursiveSearch.readModule lib src text policy with
  | error why => simp [compile,h,Except.mapError,Bind.bind,Except.bind]
  | ok m =>
    simp only [Except.ok.injEq,exists_eq_left']
    rw [←table_iff]
    simp only [compile,compileSearch,h,Except.mapError,Bind.bind,Except.bind]
    split <;> rename_i eq
    · constructor <;> rintro ⟨_,bad⟩
      · cases bad
      · cases eq.symm.trans bad
    · exact ⟨fun _ => ⟨_,eq⟩,fun _ => ⟨_,rfl⟩⟩

theorem Compiled.guest_admitted (p : Compiled) : EvaluationPremiseMachine.Admitted (effective p.machine.language) := by
  let l := effective p.machine.language
  have checked := (table_iff l).mp ⟨p.rows,p.sourceRows⟩
  intro r inside
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp inside
  obtain ⟨sort,hasSort⟩ := List.exists_mem_of_ne_nil _ (checked j).1
  apply Option.isSome_iff_exists.mpr
  rcases (checked j).2 sort hasSort with pureRow | guarded
  · exact ⟨[],(EvaluationPremiseMachine.requests_iff _ _).mpr ⟨pureRow.1.symm,Or.inl rfl⟩⟩
  · obtain ⟨_,qs,syntax_,decreases⟩ := guarded
    exact ⟨qs,(EvaluationPremiseMachine.requests_iff _ _).mpr ⟨syntax_,Or.inr decreases⟩⟩

/-- Report every missing sort and unsupported row, including those after the first refusal. -/
def admissionIssues (l : LanguageDef.Source) := EvaluationAuthoredScopedRule.inspectRows (prepare l)

theorem issues_empty_iff (l : LanguageDef.Source) : admissionIssues l = [] ↔ Covered l := by
  simp only [admissionIssues,EvaluationAuthoredScopedRule.inspectRows_empty,prepared_iff,Covered]

def Row.key {l : LanguageDef.Source} (r : Row l) := (r.ordinal.val,r.sort)

private theorem sort_word {l : LanguageDef.Source} (j : Fin l.rewrites.length) (rows : List (Row l))
    (ok : atSorts l j = .ok rows) :
    rows.map Row.key = (ruleSorts l (l.rewrites.get j)).map (fun t => (j.val,t)) := by
  dsimp only [atSorts,EvaluationAuthoredScopedRule.scanSorts] at ok
  split at ok
  · contradiction
  · apply projected (buildRow l j) Row.key _ _ _ _ ok
    intro t r made
    cases h : prepare l j t with
    | error e => simp [buildRow,h,Except.mapError,Except.map] at made
    | ok c => cases made.symm.trans (show buildRow l j t = .ok ⟨j,t,c⟩ by simp [buildRow,h,Except.mapError,Except.map]); rfl

theorem inventory (p : Compiled) :
    let l := effective p.machine.language
    p.rows.map Row.key = (List.finRange l.rewrites.length).flatMap (fun j =>
      (ruleSorts l (l.rewrites.get j)).map (fun t => (j.val,t))) := by
  let l := effective p.machine.language
  have ok : ((List.finRange l.rewrites.length).mapM (atSorts l)).map List.flatten = .ok p.rows := p.sourceRows
  change p.rows.map Row.key = (List.finRange l.rewrites.length).flatMap (fun j => (ruleSorts l (l.rewrites.get j)).map (fun t => (j.val,t)))
  cases h : (List.finRange l.rewrites.length).mapM (atSorts l) with
  | error why => rw [h] at ok; cases ok
  | ok groups =>
    have flat : groups.flatten = p.rows := by simpa only [h,Except.map,Except.ok.injEq] using ok
    have word := projected (atSorts l) (List.map Row.key) _ (sort_word (l := l)) _ _ h
    rw [←flat,List.map_flatten,List.flatMap_def,word]

/-- Recover the exact prepared clause, with its dependent ordinal and sort,
from membership in a publicly built machine. -/
theorem Compiled.row_origin (p : Compiled) {row : Row (effective p.machine.language)} (inside : row ∈ p.rows) :
    prepare (effective p.machine.language) row.ordinal row.sort = .ok row.plan := by
  let l := effective p.machine.language
  have built : ((List.finRange l.rewrites.length).mapM (atSorts l)).map List.flatten = .ok p.rows := p.sourceRows
  cases groups : (List.finRange l.rewrites.length).mapM (atSorts l) with
  | error why => rw [groups] at built; cases built
  | ok lists =>
    have flat : lists.flatten = p.rows := by simpa only [groups,Except.map,Except.ok.injEq] using built
    obtain ⟨rows,atRow,mem⟩ := List.mem_flatten.mp (flat ▸ inside)
    obtain ⟨j,_,local_⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ groups rows atRow
    dsimp only [atSorts,EvaluationAuthoredScopedRule.scanSorts] at local_
    split at local_
    · contradiction
    · obtain ⟨t,_,entry⟩ := Mettapedia.Data.List.mapM_success_origin _ _ _ local_ row mem
      cases h : prepare l j t with
      | error e => simp [buildRow,h,Except.mapError,Except.map] at entry
      | ok c =>
        have same : (⟨j,t,c⟩ : Row l) = row := by simpa [buildRow,h,Except.mapError,Except.map] using entry
        cases same; exact h

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
