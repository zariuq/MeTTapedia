module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedAuthoredFrames
public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameTransitions

import all Mettapedia.GSLT.Compilation.EvaluationGuardedAuthoredFrames
import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrameTransitions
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
@[expose] public section

/-! # Exact source and target transitions at emitted frame sites

The focused child and saved siblings agree with the source visit. Resuming
uses the returned value and follows the next named visit, or reconstructs
the parent for its terminal instruction. Other rules at that control site
would invalidate the physical selector used in the proof.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open EvaluationStructuralValues
open Mettapedia.Data.List (option_mapM_forall₂ option_mapM_getElem?)
open Administration (OperandView transfer_step_iff whole)

abbrev native := NativeTable.layout

private theorem at_visit {p : Program} {mode : String} {g : GrammarRule} (plan : Plan p mode g.label)
    {ports : List (Physical.Port g)} (read : readPorts p mode g = some ports) {j : Nat} {port : Physical.Port g}
    (known : ports[j]? = some port) : ∃ field, plan.visits[j]? = some field := by
  have read' : plan.visits.mapM (readVisit g) = some ports := by simpa [readPorts,plan.read,Except.toOption] using read
  have here := option_mapM_getElem? (readVisit g) read' j
  rw [known] at here
  cases at_ : plan.visits[j]? with
  | none => simp [at_] at here
  | some field => exact ⟨field,rfl⟩

private theorem ended_visit {p : Program} {mode : String} {g : GrammarRule} (plan : Plan p mode g.label)
    {ports : List (Physical.Port g)} (read : readPorts p mode g = some ports) {j : Nat}
    (ended : ports[j]? = none) : plan.visits[j]? = none := by
  have read' : plan.visits.mapM (readVisit g) = some ports := by simpa [readPorts,plan.read,Except.toOption] using read
  have lengths := (option_mapM_forall₂ (readVisit g) plan.visits ports read').length_eq
  exact List.getElem?_eq_none_iff.mpr (lengths ▸ List.getElem?_eq_none_iff.mp ended)

private theorem selected_layout {p : Program} {mode : String} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    (plan : Plan p mode g.label) {ports : List (Physical.Port g)} (read : readPorts p mode g = some ports)
    {j : Nat} {name : String} (visit : plan.visits[j]? = some name) (source : Port p g.label name)
    {port : Physical.Port g} (placed : ports[j]? = some port)
    (args : Fin g.params.length → Pattern) {xs : List Pattern} (filled : List.ofFn args = xs)
    (root : String) (k : List Saved) :
    ∃ s, selected p plan j visit g.category xs k = .ok s ∧
      (State.eval s.sort s.child (s.saved :: k)).wire root =
        (Physical.child native g j port native.eval).render args (stackWire root k) := by
  obtain ⟨q,at_,slot,sort⟩ := source.visit_index member plan read visit
  have same : q = port := Option.some.inj (at_.symm.trans placed)
  subst q xs
  have child : (List.ofFn args)[source.index.val]? = some (args port.index) := by
    rw [←slot,List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  have supplied := Option.attach_eq_some (List.ofFn args)[source.index.val]? ⟨args port.index,child⟩
  simp only [selected,source.read,bind,Except.bind,supplied]
  refine ⟨_,rfl,?_⟩
  simp [State.wire,stackWire,Saved.wire,packFrame,Physical.child,OperandView.render,
    List.eraseIdx_eq_take_drop_succ,←slot,sort]

/-- At an active constructor, the complete target step takes the same
operand and saves the same frame as the source controller. -/
theorem entry_agreement {p : Program} {mode root : String} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    (source : LocalVisits p mode) (plan : Plan p mode g.label) {first : Physical.Port g} {rest : List (Physical.Port g)}
    (read : readPorts p mode g = some (first :: rest)) {l : LanguageDef.Source}
    (realized : Physical.entry native l g (first :: rest) = true) (env : Engine.RelationEnv)
    (args : Fin g.params.length → Pattern) (k : List Saved)
    {r : Route p mode (.eval g.category (.apply g.label (List.ofFn args)) k)}
    (derived : route p mode (.eval g.category (.apply g.label (List.ofFn args)) k) = .ok r) (out : Pattern) :
    Step env l ((State.eval g.category (.apply g.label (List.ofFn args)) k).wire root) out ↔
      out ∈ r.exits.nodes.map (State.wire root) := by
  obtain ⟨field,visit⟩ := at_visit plan read (by rfl : (first :: rest)[0]? = some first)
  obtain ⟨other,all⟩ := source.2 g member
  have same : other = plan := Except.ok.inj (other.read.symm.trans plan.read)
  rw [same] at all
  obtain ⟨port⟩ := all field (List.mem_iff_getElem?.mpr ⟨0,visit⟩)
  obtain ⟨s,writes,view⟩ := selected_layout member plan read visit port (by rfl) args rfl root k
  have exits : r.exits.nodes = [.eval s.sort s.child (s.saved :: k)] := by
    simp only [route,plan.read,bind,Except.bind] at derived
    split at derived
    · rename_i chosen exact_
      have same := Option.some.inj (exact_.symm.trans visit)
      subst chosen
      rw [writes] at derived
      cases derived
      rfl
    · rename_i ended
      rw [visit] at ended
      contradiction
  rw [exits,List.map_singleton,List.mem_singleton,view]
  exact transfer_step_iff realized env args (stackWire root k) out

private theorem resume_layout {g : GrammarRule} {port : Physical.Port g} {j : Nat} {left right : List Pattern}
    {v : Pattern} {args : Fin g.params.length → Pattern} (filled : List.ofFn args = left ++ v :: right)
    (slot : left.length = port.index.val) (k : Pattern) :
    (Physical.child native g j port native.ret).render args k =
      .apply (native.ret port.sort) [v,packFrame native g.label j (left ++ right) k] := by
  have observed : (List.ofFn args)[port.index.val]? = some v := by rw [filled,←slot]; simp
  have ready : args port.index = v := Option.some.inj (by simpa using observed)
  simp [Physical.child,OperandView.render,packFrame,ready,filled,←slot,List.eraseIdx_eq_take_drop_succ]

/-- Every target firing on this returning frame has the successor computed
by the authored controller. This covers either direction between operand
positions, as well as a last return to the parent. -/
theorem resume_agreement {p : Program} {mode root : String} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    (source : LocalVisits p mode) (plan : Plan p mode g.label) {ports : List (Physical.Port g)}
    (read : readPorts p mode g = some ports) {j : Nat} {field : String} (visit : plan.visits[j]? = some field)
    (port : Port p g.label field) {left right : List Pattern} {v : Pattern}
    (position : left.length = port.index.val) (k : List Saved) {args : Fin g.params.length → Pattern}
    (filled : List.ofFn args = left ++ v :: right) {l : LanguageDef.Source}
    (checked : Physical.resumes native l g 0 ports = true) (env : Engine.RelationEnv) :
    let f : Saved := ⟨g.label,j,port.sort,g.category,left,right,plan.suffix (j+1)⟩
    let state := State.ret port.sort v (f :: k)
    ∀ {r : Route p mode state}, route p mode state = .ok r → ∀ out,
      Step env l (state.wire root) out ↔ out ∈ r.exits.nodes.map (State.wire root) := by
  intro f state r derived out
  obtain ⟨current,at_,slot,sort⟩ := port.visit_index member plan read visit
  have transfer := (Physical.resumes_iff native l g 0 ports).mp checked j current at_
  simp only [Nat.zero_add] at transfer
  have same := transfer_step_iff transfer env args (stackWire root k) out
  rw [resume_layout filled (position.trans slot.symm),sort] at same
  have fromState : state.wire root = .apply (native.ret port.sort) [v,packFrame native g.label j (left ++ right) (stackWire root k)] := rfl
  rw [fromState,same]
  cases tail : ports[j+1]? with
  | none =>
    have last := ended_visit plan read tail
    have noMore := List.drop_of_length_le (List.getElem?_eq_none_iff.mp tail)
    have exits : r.exits.nodes = [.reduce g.category (.apply g.label (left ++ v :: right)) (plan.suffix (j+1)) k] := by
      simp only [state,f,route,plan.read,bind,Except.bind,dite_true,Saved.put,fill] at derived
      split at derived
      · rename_i fld here
        rw [last] at here
        contradiction
      · cases derived
        rfl
    simp [noMore,Physical.focus,whole,OperandView.render,exits,State.wire,filled]
  | some next =>
    obtain ⟨name,nextVisit⟩ := at_visit plan read tail
    obtain ⟨decl,all⟩ := source.2 g member
    have equal : decl = plan := Except.ok.inj (decl.read.symm.trans plan.read)
    rw [equal] at all
    obtain ⟨operand⟩ := all name (List.mem_iff_getElem?.mpr ⟨j+1,nextVisit⟩)
    obtain ⟨s,writes,view⟩ := selected_layout member plan read nextVisit operand tail args filled root k
    have exits : r.exits.nodes = [.eval s.sort s.child (s.saved :: k)] := by
      simp only [state,f,route,plan.read,bind,Except.bind,dite_true,Saved.put,fill] at derived
      split at derived
      · rename_i fld here
        have same := Option.some.inj (here.symm.trans nextVisit)
        subst fld
        rw [writes] at derived
        cases derived
        rfl
      · rename_i ended
        rw [nextVisit] at ended
        contradiction
    have more := List.drop_eq_getElem?_toList_append (l := ports) (i := j+1)
    rw [tail] at more
    rw [more,exits,List.map_singleton,List.mem_singleton,view]
    rfl

theorem halt_agreement {p : Program} {mode root : String} {l : LanguageDef.Source}
    (checked : Administration.publishes native l root = true) (env : Engine.RelationEnv) (v out : Pattern)
    {r : Route p mode (.ret root v [])} (derived : route p mode (.ret root v []) = .ok r) :
    Step env l ((State.ret root v []).wire root) out ↔ out ∈ r.exits.nodes.map (State.wire root) := by
  cases derived
  simp only [Exits.nodes,List.map_singleton,List.mem_singleton]
  exact Administration.publish_step_iff checked env v out

theorem done_agreement {p : Program} {mode root : String} {l : LanguageDef.Source}
    (checked : RootExecution.finishedChecked native l root = true) (env : Engine.RelationEnv) (v out : Pattern)
    {r : Route p mode (.done_ v)} (derived : route p mode (.done_ v) = .ok r) :
    Step env l ((State.done_ v).wire root) out ↔ out ∈ r.exits.nodes.map (State.wire root) := by
  cases derived
  exact iff_of_false (RootExecution.no_done checked env v out) List.not_mem_nil

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames

end
