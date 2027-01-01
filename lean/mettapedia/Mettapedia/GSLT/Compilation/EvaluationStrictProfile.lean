module

public import Mettapedia.GSLT.Compilation.EvaluationRootProfile

/-! # Checks on the real evaluator rules for strict single-sort contexts

The table is checked against every declared strict position in order.
Each inspected position is a simple operand of the evaluation sort. Each
completed resume stage goes to Reduce or to the actual next operand of
the same constructor. The guest contraction checks retain all candidates.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace StrictExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Administration
open RootExecution (alphabet ranked Ground)

def slotCheck (g : GrammarRule) (sort : String) (i : Nat) : Bool :=
  match g.params[i]? with
  | some (.simple _ (.base s)) => s == sort
  | _ => false

theorem slot_spec {g : GrammarRule} {sort : String} {i : Nat} (h : slotCheck g sort i = true) :
    i < g.params.length ∧ readSlot g i = .ok ⟨i,sort⟩ := by
  unfold slotCheck at h
  split at h
  · rename_i name ty found
    obtain rfl := eq_of_beq h
    exact ⟨(List.getElem?_eq_some_iff.mp found).1,by simp [readSlot,found]⟩
  · contradiction

def enterFor (hole : Nat → String) (spec : Mettapedia.GSLT.Control.AuthoredEvaluation.Spec) (n : Layout) (out : LanguageDef.Source)
    (g : GrammarRule) (sort : String) : Bool :=
  let enter := whole (n.eval sort) g n.forbidden
  if g.label ∈ spec.values then
    selectsLayout out (n.stem ++ "Value_" ++ g.label) enter (whole (n.ret sort) g n.forbidden)
  else match spec.order g.label with
    | [] => selectsLayout out (n.stem ++ "Ready_" ++ g.label) enter (whole (n.reduce sort) g n.forbidden)
    | i :: _ => if fits : i < g.params.length then
        selectsLayout out (n.stem ++ "Focus_" ++ g.label) enter (atSlot n (n.eval (hole i)) g 0 ⟨i,hole i⟩ fits)
      else false

def resumeFor (hole : Nat → String) (n : Layout) (out : LanguageDef.Source) (g : GrammarRule) (sort : String) (stage i : Nat)
    (next : Option Nat) : Bool :=
  if hi : i < g.params.length then
    let current := atSlot n (n.ret (hole i)) g stage ⟨i,hole i⟩ hi
    let name := n.stem ++ "Resume_" ++ g.label ++ "_" ++ toString stage
    match next with
    | none => selectsLayout out name current (whole (n.reduce sort) g n.forbidden)
    | some j => if hj : j < g.params.length then
        selectsLayout out name current (atSlot n (n.eval (hole j)) g (stage+1) ⟨j,hole j⟩ hj)
      else false
  else false

def traversalFor (hole : Nat → String) (m : Machine) (n : Layout) (out : LanguageDef.Source) (g : GrammarRule) (sort : String) : Bool :=
  let order := m.spec.order g.label
  enterFor hole m.spec n out g sort &&
    order.zipIdx.all (fun (i,stage) => slotCheck g (hole i) i && resumeFor hole n out g sort stage i order[stage+1]?)

abbrev enterCheck (spec : Mettapedia.GSLT.Control.AuthoredEvaluation.Spec) (n : Layout) (out : LanguageDef.Source)
    (g : GrammarRule) (sort : String) := enterFor (fun _ => sort) spec n out g sort

abbrev resumeCheck (n : Layout) (out : LanguageDef.Source) (g : GrammarRule) (sort : String) (stage i : Nat)
    (next : Option Nat) := resumeFor (fun _ => sort) n out g sort stage i next

abbrev traversalChecks (m : Machine) (n : Layout) (out : LanguageDef.Source) (g : GrammarRule) (sort : String) :=
  traversalFor (fun _ => sort) m n out g sort

theorem selected_slot_for {hole m n target sort g} (h : traversalFor hole m n target g sort = true) {stage i : Nat}
    (picked : (m.spec.order g.label)[stage]? = some i) :
    slotCheck g (hole i) i = true ∧ resumeFor hole n target g sort stage i (m.spec.order g.label)[stage+1]? = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (i,stage)
    (List.mk_mem_zipIdx_iff_getElem?.mpr picked))

def checksFor (m : Machine) (n : Layout) (out : LanguageDef.Source) (g : GrammarRule) (sort : String) : Bool :=
  traversalChecks m n out g sort &&
    (if g.label ∈ m.spec.values then true else
      contractionTable n m.language out sort g.label &&
      m.language.rewrites.all (fun r => if possibleHead g.label r.left then
        ranked (alphabet m.language sort) true r.right else true))

theorem selected_slot {m n target sort g} (h : traversalChecks m n target g sort = true) {stage i : Nat}
    (picked : (m.spec.order g.label)[stage]? = some i) :
    slotCheck g sort i = true ∧ resumeCheck n target g sort stage i (m.spec.order g.label)[stage+1]? = true :=
  selected_slot_for h picked

def check (m : Machine) (n : Layout) (out : LanguageDef.Source) (sort : String) : Bool :=
  m.language.terms.all (fun g => if g.category == sort then checksFor m n out g sort else true) &&
    RootExecution.haltChecked n out sort && RootExecution.finishedChecked n out sort

theorem boundary {m n target sort} (checked : check m n target sort = true) :
    RootExecution.haltChecked n target sort = true ∧ RootExecution.finishedChecked n target sort = true :=
  ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2,(Bool.and_eq_true_iff.mp checked).2⟩

theorem for_constructor {m n target sort} (checked : check m n target sort = true) {g : GrammarRule}
    (declared : g ∈ m.language.terms) (atSort : g.category = sort) : checksFor m n target g sort = true := by
  simpa only [atSort,beq_self_eq_true,↓reduceIte] using List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1 g declared

theorem enter_ok {m n target sort g} (h : checksFor m n target g sort = true) :
    enterCheck m.spec n target g sort = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem at_stage {m n target sort g} (h : checksFor m n target g sort = true) {stage i : Nat}
    (picked : (m.spec.order g.label)[stage]? = some i) :
    slotCheck g sort i = true ∧ resumeCheck n target g sort stage i (m.spec.order g.label)[stage+1]? = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    (i,stage) (List.mk_mem_zipIdx_iff_getElem?.mpr picked))

theorem contract_ok {m n target sort g} (h : checksFor m n target g sort = true) (nv : g.label ∉ m.spec.values) :
    contractionTable n m.language target sort g.label = true ∧
    ∀ r ∈ m.language.rewrites, possibleHead g.label r.left = true → ranked (alphabet m.language sort) true r.right = true := by
  have last := (Bool.and_eq_true_iff.mp h).2
  simp only [nv,↓reduceIte,Bool.and_eq_true,List.all_eq_true] at last
  exact ⟨last.1,fun r inside yes => by simpa only [yes,↓reduceIte] using last.2 r inside⟩

theorem find_head {m : Machine} {sort head : String} {arity : Nat} (mem : (head,arity) ∈ alphabet m.language sort) :
    ∃ g ∈ m.language.terms, g.category = sort ∧ g.label = head ∧ g.params.length = arity := by
  obtain ⟨g,inside,mapped⟩ := List.mem_filterMap.mp mem
  split at mapped
  · rename_i cat
    obtain ⟨l,len⟩ := Prod.mk.inj (Option.some.inj mapped)
    exact ⟨_,inside,cat,l,len⟩
  · contradiction

theorem root_preserves {m n target sort} (checked : check m n target sort = true) (env : RelationEnv)
    {s t : Pattern} (ground : Ground (alphabet m.language sort) s) (nonvalue : m.spec.declaration.isValue s = false)
    (step : Fixed.Step env m.language s t) : Ground (alphabet m.language sort) t := by
  obtain ⟨head,xs,rfl,decl⟩ := RootExecution.ground_root ground
  obtain ⟨g,inTerms,category,label,_⟩ := find_head decl
  subst head
  obtain ⟨table,closed⟩ := contract_ok (for_constructor checked inTerms category) (of_decide_eq_false nonvalue)
  obtain ⟨_,valid⟩ := step
  cases valid with
  | rule found matched passed reduced =>
    rename_i index r b final ws
    have inGuest := List.mem_iff_getElem?.mpr ⟨index,found⟩
    have possible := possibleHead_of_matchRule matched
    have flat := flat_at_head table inGuest possible
    rw [flat.plain] at passed; cases passed
    exact RootExecution.ranked_reduct ground flat (closed _ inGuest possible) ⟨flat.plain,b,matched,reduced⟩

end StrictExecution
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
