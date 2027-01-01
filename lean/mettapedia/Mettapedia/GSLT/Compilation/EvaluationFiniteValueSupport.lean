module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralConvergence
public import Mettapedia.Logic.Relation.BoundedReachability

public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralConvergence
import all Mettapedia.GSLT.Compilation.EvaluationStructuralConvergence
public meta import Mettapedia.Logic.Relation.BoundedReachability
import all Mettapedia.Logic.Relation.BoundedReachability
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public section

/-! # Validating all value-support queries at one closed input

The two finite state graphs are explored independently, using the original
source evaluator and the rules read back from the emitted module. A successful
check compares the complete sets of published values. Revisiting a state can
close a cyclic graph. An open frontier supplies no negative verdict. Target
reachability uses `ReferenceStep.Fixed.Step`, matching `EvaluationPremiseMachine.run_iff`
and `ModuleProgram.equationFree_reach_exact` on general admitted guest tables.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.FiniteSupport
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.StructuralValues (State Job Frame Runs Evaluates)
open EvaluationMachineLowering (load value)
open Mettapedia.Logic.Relation (saturate saturateStep mem_saturateStep subset_saturate)
open Relation (ReflTransGen)
variable {X A : Type} [DecidableEq X] [DecidableEq A]

private def closed (next : X → Finset X) (start : X) (rounds : Nat) : Option (Finset X) :=
  let states := saturate next rounds {start}
  if saturateStep next states ⊆ states then some states else none

private theorem from_seeds (next : X → Finset X) (n : Nat) (seeds : Finset X) {z} (mem : z ∈ saturate next n seeds) :
    ∃ x ∈ seeds, ReflTransGen (fun a b => b ∈ next a) x z := by
  induction n generalizing seeds with
  | zero => exact ⟨z,mem,.refl⟩
  | succ n ih =>
    rw [saturate] at mem
    split at mem
    · exact ⟨z,mem,.refl⟩
    · obtain ⟨y,prev,path⟩ := ih _ mem
      obtain inside | ⟨x,inside,edge⟩ := mem_saturateStep.mp prev
      · exact ⟨y,inside,path⟩
      · exact ⟨x,inside,path.head edge⟩

private theorem closed_iff {next : X → Finset X} {start rounds states} (found : closed next start rounds = some states) (z : X) :
    z ∈ states ↔ ReflTransGen (fun a b => b ∈ next a) start z := by
  unfold closed at found
  dsimp only at found
  split at found <;> try contradiction
  rename_i complete
  cases found
  constructor
  · intro mem
    obtain ⟨x,inside,path⟩ := from_seeds next rounds _ mem
    simpa [Finset.mem_singleton.mp inside] using path
  · intro path
    induction path with
    | refl => exact subset_saturate rounds _ (Finset.mem_singleton_self _)
    | tail _ edge ih => exact complete (mem_saturateStep.mpr (.inr ⟨_,ih,edge⟩))

private def observations (next : X → Finset X) (read : X → Option A) (start : X) (rounds : Nat) :=
  (closed next start rounds).map fun states => states.biUnion (fun x => (read x).toFinset)

private theorem observed_iff {next : X → Finset X} {read : X → Option A} {start rounds seen}
    (found : observations next read start rounds = some seen) (a : A) :
    a ∈ seen ↔ ∃ z, ReflTransGen (fun x y => y ∈ next x) start z ∧ read z = some a := by
  obtain ⟨states,finish,rfl⟩ := Option.map_eq_some_iff.mp found
  simp only [Finset.mem_biUnion,Option.mem_toFinset,Option.mem_def,closed_iff finish]

section Frames
variable {V : Control.TermView} [DecidableEq V.Term] [DecidableEq V.Con]
private instance : DecidableEq (Job V) := fun a b => by
  cases a <;> cases b <;> simp only [reduceCtorEq,Job.eval.injEq,Job.fields.injEq] <;> infer_instance
private instance : DecidableEq (Frame V) := fun a b => by
  cases a; cases b; simp only [Control.StructuralValues.Frame.mk.injEq]; infer_instance
private instance : DecidableEq (State V) := fun a b => by
  cases a <;> cases b <;> simp only [reduceCtorEq,State.run.injEq,State.ret.injEq] <;> infer_instance
end Frames

private abbrev SourceState := State Control.TermView.ofPattern

private def successors (p : Program) (q : SourceState) :=
  ((Control.StructuralValues.next (p.code.strategy p.language Engine.RelationEnv.empty) p.scan q).map Prod.snd).toFinset

private def result : SourceState → Option Pattern
  | .ret t [] => some t
  | _ => none

private theorem source_edge (p : Program) (q r : SourceState) :
    r ∈ successors p q ↔ ∃ w, Control.StructuralValues.Step (p.code.strategy p.language Engine.RelationEnv.empty) q w r := by
  simp only [successors,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨w,z⟩,used,rfl⟩; exact ⟨w,(Control.StructuralValues.next_iff (p.accurate _) ..).mp used⟩
  · rintro ⟨w,fired⟩; exact ⟨(w,r),(Control.StructuralValues.next_iff (p.accurate _) ..).mpr fired,rfl⟩

private theorem source_path (p : Program) (q r : SourceState) :
    ReflTransGen (fun x y => y ∈ successors p x) q r ↔
      ∃ w, Runs (p.code.strategy p.language Engine.RelationEnv.empty) q w r := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨[],.nil⟩
    | tail _ edge ih =>
      obtain ⟨w,previous⟩ := ih
      obtain ⟨c,fired⟩ := (source_edge p ..).mp edge
      exact ⟨_,previous.append (.cons fired .nil)⟩
  · rintro ⟨w,path⟩
    induction path with
    | nil => exact .refl
    | cons step _ ih => exact ih.head ((source_edge p ..).mpr ⟨_,step⟩)

def sourceAnswers (p : Program) (start : Pattern) (rounds : Nat) :=
  observations (successors p) result (.run (.eval start) []) rounds

theorem source_iff {p : Program} {t rounds answers} (closed_ : sourceAnswers p t rounds = some answers) (v : Pattern) :
    v ∈ answers ↔ ∃ w, Evaluates (p.code.strategy p.language Engine.RelationEnv.empty) (.eval t) w v := by
  rw [observed_iff closed_]
  constructor
  · rintro ⟨state,path,reported⟩
    have same : state = .ret v [] := by
      cases state with
      | run => contradiction
      | ret x stack => cases stack <;> cases reported; rfl
    subst state
    obtain ⟨w,run⟩ := (source_path p ..).mp path
    exact ⟨w,Control.StructuralValues.runs_iff.mp run⟩
  · rintro ⟨w,body⟩
    exact ⟨.ret v [],(source_path p ..).mpr ⟨w,Control.StructuralValues.runs_iff.mpr body⟩,rfl⟩

private def targetNext (l : LanguageDef.Source) (x : Pattern) :=
  ((EvaluationPremiseMachine.run (EvaluationPremiseMachine.table l) x).map Prod.snd).toFinset

private def published (name : String) : Pattern → Option Pattern
  | .apply h [v] => if h == name then some v else none
  | _ => none

private theorem published_iff (h : String) (x v : Pattern) :
    published h x = some v ↔ x = .apply h [v] := by
  constructor
  · intro seen
    unfold published at seen
    split at seen <;> try contradiction
    split at seen <;> try contradiction
    rename_i same
    cases seen; rw [beq_iff_eq.mp same]
  · rintro rfl; simp [published]

private theorem target_edge {l : LanguageDef.Source} (admitted : EvaluationPremiseMachine.Admitted l) (x y : Pattern) :
    y ∈ targetNext l x ↔ Fixed.Step Engine.RelationEnv.empty l x y := by
  simp only [targetNext,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨⟨w,z⟩,hit,rfl⟩; exact ⟨w,(EvaluationPremiseMachine.run_iff l _ admitted ..).mp hit⟩
  · rintro ⟨w,valid⟩; exact ⟨(w,y),(EvaluationPremiseMachine.run_iff l _ admitted ..).mpr valid,rfl⟩

private def targetAnswers (l : LanguageDef.Source) (n : EvaluationMachineLowering.Layout) (sort : String) (t : Pattern) (rounds : Nat) :=
  observations (targetNext l) (published (n.done_ sort)) (load n sort t) rounds

private theorem target_iff {l n sort t rounds answers} (admitted : EvaluationPremiseMachine.Admitted l)
    (closed_ : targetAnswers l n sort t rounds = some answers) (v : Pattern) :
    v ∈ answers ↔ ReflTransGen (Fixed.Step Engine.RelationEnv.empty l) (load n sort t) (value n sort v) := by
  rw [observed_iff closed_]
  simp only [target_edge admitted,published_iff,exists_eq_right]
  rfl

inductive Frontier where | source | target | both deriving Repr, DecidableEq

inductive Report where
  | agreement (answers : Finset Pattern)
  | disagreement (sourceOnly targetOnly : Finset Pattern)
  | pending (openFrontier : Frontier)
  | unsupported (rule : String)
  deriving DecidableEq

private def compare : Option (Finset Pattern) → Option (Finset Pattern) → Report
  | some a,some b => if a = b then .agreement a else .disagreement (a \ b) (b \ a)
  | none,none => .pending .both
  | none,some _ => .pending .source
  | some _,none => .pending .target

private def refused (l : LanguageDef.Source) := l.rewrites.find? fun r => (EvaluationPremiseMachine.requests? r).isNone

private theorem eligible {l : LanguageDef.Source} : refused l = none ↔ EvaluationPremiseMachine.Admitted l := by
  simp [refused,List.find?_eq_none,EvaluationPremiseMachine.Admitted,Option.isSome_iff_ne_none]

/-- Independently explore both machines on one input. A complete disagreement
retains every separating endpoint. An open region identifies the side still
requiring work. The first unqualified target rule retains its source name. -/
def validate (p : Program) (c : EvaluationMachineLowering.Code) (out : ModuleProgram.Output (.base c.sort))
    (sort : String) (t : Pattern) (sourceRounds targetRounds : Nat) : Report :=
  let l := out.entry.language.eraseBinderMetadata
  match refused l with
  | some rule => .unsupported rule.name
  | none => compare (sourceAnswers p t sourceRounds) (targetAnswers l c.layout sort t targetRounds)

theorem exact {p c out sort t n m answers} (ok : validate p c out sort t n m = .agreement answers) (v : Pattern) :
    ((∃ w, Evaluates (p.code.strategy p.language Engine.RelationEnv.empty) (.eval t) w v) ↔ v ∈ answers) ∧
    (ReflTransGen (Fixed.Step Engine.RelationEnv.empty out.entry.language.eraseBinderMetadata)
      (load c.layout sort t) (value c.layout sort v) ↔ v ∈ answers) := by
  unfold validate at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i checked
  unfold compare at ok
  split at ok <;> try contradiction
  rename_i src dst first second
  split at ok <;> try contradiction
  rename_i same
  cases ok
  exact ⟨(source_iff first v).symm,same ▸ (target_iff (eligible.mp checked) second v).symm⟩

/-- Each discrepancy is an independently justified witness on exactly one
side. Empty budgets and unsupported target rules cannot produce this report. -/
theorem separates {p c out sort t n m missing extra} (diff : validate p c out sort t n m = .disagreement missing extra)
    (v : Pattern) :
    let source := ∃ w, Evaluates (p.code.strategy p.language Engine.RelationEnv.empty) (.eval t) w v
    let target := ReflTransGen (Fixed.Step Engine.RelationEnv.empty out.entry.language.eraseBinderMetadata)
      (load c.layout sort t) (value c.layout sort v)
    (v ∈ missing ↔ source ∧ ¬target) ∧ (v ∈ extra ↔ target ∧ ¬source) := by
  unfold validate at diff
  dsimp only at diff
  split at diff <;> try contradiction
  rename_i checked
  unfold compare at diff
  split at diff <;> try contradiction
  rename_i src dst first second
  split at diff <;> try contradiction
  cases diff
  simp [Finset.mem_sdiff,source_iff first,target_iff (eligible.mp checked) second]

private theorem observed_in_carrier (next : X → Finset X) (read : X → Option A) (start : X)
    (bound : Finset X) (initial : start ∈ bound) (inside : ∀ x ∈ bound, next x ⊆ bound) (n)
    (enough : bound.card ≤ n+1) : ∃ answers, observations next read start n = some answers := by
  have fixed := Mettapedia.Logic.Relation.saturateStep_saturate_of_carrier next bound inside n {start}
    (Finset.singleton_subset_iff.mpr initial) (by simpa using enough)
  simp [observations,closed,fixed]

/-- On finite reachable carriers, the decision accepts exactly when every
source value has the same reachability at the target. Both carriers may
contain cycles. Their sizes bound the two sufficient search depths. -/
theorem finite_coverage (p : Program) (c : EvaluationMachineLowering.Code) (out : ModuleProgram.Output (.base c.sort))
    (sort : String) (t : Pattern) (src : Finset (State Control.TermView.ofPattern)) (dst : Finset Pattern)
    (sourceStart : State.run (Job.eval t) [] ∈ src)
    (sourceClosed : ∀ x ∈ src, ∀ w y, Control.StructuralValues.Step
      (p.code.strategy p.language Engine.RelationEnv.empty) x w y → y ∈ src)
    (targetStart : load c.layout sort t ∈ dst)
    (targetClosed : ∀ x ∈ dst, ∀ y, Fixed.Step Engine.RelationEnv.empty out.entry.language.eraseBinderMetadata x y → y ∈ dst)
    (admitted : EvaluationPremiseMachine.Admitted out.entry.language.eraseBinderMetadata)
    (n m : Nat) (sourceSize : src.card ≤ n+1) (targetSize : dst.card ≤ m+1) :
    (∃ answers, validate p c out sort t n m = .agreement answers) ↔ ∀ v,
      (∃ w, Evaluates (p.code.strategy p.language Engine.RelationEnv.empty) (.eval t) w v) ↔
      ReflTransGen (Fixed.Step Engine.RelationEnv.empty out.entry.language.eraseBinderMetadata) (load c.layout sort t) (value c.layout sort v) := by
  constructor
  · rintro ⟨answers,ok⟩ v
    exact (exact ok v).1.trans (exact ok v).2.symm
  · intro agree
    obtain ⟨a,first⟩ := observed_in_carrier (successors p) result _ src sourceStart
      (fun x mem y edge => by obtain ⟨w,step⟩ := (source_edge p x y).mp edge; exact sourceClosed x mem w y step) n sourceSize
    let l := out.entry.language.eraseBinderMetadata
    obtain ⟨b,wire⟩ := observed_in_carrier (targetNext l) (published (c.layout.done_ sort)) _ dst targetStart
      (fun x mem y edge => targetClosed x mem y ((target_edge admitted x y).mp edge)) m targetSize
    have second : targetAnswers l c.layout sort t m = some b := wire
    have same : a = b := by ext v; exact (source_iff first v).trans ((agree v).trans (target_iff admitted second v).symm)
    change sourceAnswers p t n = some a at first
    exact ⟨a,by simp [validate,eligible.mpr admitted,first,show targetAnswers out.entry.language.eraseBinderMetadata c.layout sort t m = some b from second,compare,same]⟩

open LanguageDef.WellSorted (FreeTypeContext checkOpenPatternWellSorted checkOpenPatternWellSorted_sound)
open LanguageDef.SortedRewriting (nil_mem_collectionFreeContexts_empty)

/-- Check the source term and both compiled endpoints at their declared sorts
for the public equation-free Transform reachability query. -/
def typedQuery (p : Program) (c : EvaluationMachineLowering.Code) (out : ModuleProgram.Output (.base c.sort))
    (sort : String) (t v : Pattern) :=
  let l := out.entry.language.eraseBinderMetadata
  let typed := checkOpenPatternWellSorted l FreeTypeContext.empty [] (.base c.sort)
  l.isEquationFree && checkOpenPatternWellSorted p.language FreeTypeContext.empty [] (.base sort) t &&
    typed (load c.layout sort t) && typed (value c.layout sort v)

theorem public_convergence {lib d key names which policy p c out sort t v n m answers}
    (selected : compileLocal lib d key which policy = .ok p)
    (compiled : lowerLocal lib d key names which policy = .ok ⟨c,out⟩)
    (cert : validate p c out sort t n m = .agreement answers) (endpoints : typedQuery p c out sort t v = true) :
    let source := ∃ w, Evaluates (p.code.strategy p.language Engine.RelationEnv.empty) (.eval t) w v
    ((∃ depth fuel, out.reach Engine.RelationEnv.empty [] (load c.layout sort t) (value c.layout sort v) fuel depth = .yes) ↔ source) ∧
    (∀ fuel depth, out.reach Engine.RelationEnv.empty [] (load c.layout sort t) (value c.layout sort v) fuel depth = .no → ¬source) ∧
    emit p = .ok c := by
  obtain ⟨⟨other,loaded,em⟩,built⟩ := lowerLocal_iff.mp compiled
  obtain rfl : other = p := Except.ok.inj (loaded.symm.trans selected)
  simp only [typedQuery,Bool.and_eq_true] at endpoints
  obtain ⟨⟨⟨free,_⟩,initial⟩,final_⟩ := endpoints
  have rows : out.entry.SortedRows Engine.RelationEnv.empty := by intro rel asked answer tys sig member; cases member
  have reach := ModuleProgram.equationFree_reach_exact built free Engine.RelationEnv.empty rows
    (Uniform.EquationRules.Controls.empty_dataRows _) [] nil_mem_collectionFreeContexts_empty
    ⟨_,checkOpenPatternWellSorted_sound initial⟩ ⟨_,checkOpenPatternWellSorted_sound final_⟩
  have agreement := exact cert v
  exact ⟨reach.1.trans (agreement.2.trans agreement.1.symm),fun fuel depth no src =>
    reach.2 fuel depth no (agreement.2.mpr (agreement.1.mp src)),em⟩

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.FiniteSupport

end
