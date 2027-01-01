module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage
public import Mettapedia.GSLT.Compilation.PrivateCalls.Instructions
public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrameEmission
public import Mettapedia.GSLT.Compilation.EvaluationStructuralCursors

import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrameCoverage
import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrames
import all Mettapedia.GSLT.Compilation.PrivateCalls.Instructions
import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrameEmission
import all Mettapedia.GSLT.Compilation.EvaluationStructuralCursors
@[expose] public section

/-! # Resolving the emitted frames from named strategy visits

The named source plan and the wire frame share a constructor, a visit
ordinal, and the same typed field at that ordinal. Source coverage
supplies those fields before a target rule or run is inspected.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationMachineLowering
open EvaluationStructuralValues
open Control.LocalStrategy (Item namedSlot Sequential sequence sequence_iff)
open Control.AuthoredEvaluation.Named (field parameters positions)
open Mettapedia.Data.List (option_mapM_exists option_mapM_forall₂ option_mapM_getElem?)
open ClosedPremises.Reference.Frames (parameters_of)

private abbrev Program := EvaluationLocalWords.Program

theorem Port.physical {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    {name : String} (port : Port p g.label name) :
    ∃ q, readVisit g name = some q ∧ q.index.val = port.index.val ∧ q.sort = port.sort := by
  obtain ⟨ps,decl,i,named,sort,label,plain⟩ := port
  obtain rfl : ps = g.params := Except.ok.inj (decl.symm.trans (parameters_of member))
  have ordinary : g.params[i.val]'i.isLt = .simple label (.base sort) := plain
  exact ⟨⟨i,sort⟩,by simp [readVisit,named,Physical.readPort,ordinary],rfl,rfl⟩

def readPorts (p : EvaluationLocalWords.Program) (mode : String) (g : GrammarRule) : Option (List (Physical.Port g)) := do
  let plan ← (readPlan p mode g.label).toOption
  plan.visits.mapM (readVisit g)

theorem LocalVisits.ports {p : EvaluationLocalWords.Program} {mode : String} (source : LocalVisits p mode)
    {g : GrammarRule} (member : g ∈ p.presentation.terms) (plan : Plan p mode g.label) :
    ∃ ports, plan.visits.mapM (readVisit g) = some ports ∧ readPorts p mode g = some ports := by
  obtain ⟨q,all⟩ := source.2 g member
  have equal : q = plan := Except.ok.inj (q.read.symm.trans plan.read)
  subst q
  obtain ⟨ports,got⟩ := option_mapM_exists (readVisit g) plan.visits (fun name here => by
    obtain ⟨port⟩ := all name here
    obtain ⟨pos,read,_,_⟩ := port.physical member
    exact ⟨pos,read⟩)
  exact ⟨ports,got,by simp [readPorts,plan.read,Except.toOption,got]⟩

theorem Port.visit_index {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    {mode : String} (plan : Plan p mode g.label) {ports : List (Physical.Port g)}
    (read : readPorts p mode g = some ports) {j : Nat} {name : String} (visit : plan.visits[j]? = some name)
    (port : Port p g.label name) :
    ∃ pos, ports[j]? = some pos ∧ pos.index.val = port.index.val ∧ pos.sort = port.sort := by
  have read' : plan.visits.mapM (readVisit g) = some ports := by simpa [readPorts,plan.read,Except.toOption] using read
  obtain ⟨pos,atName,index,sort⟩ := port.physical member
  have atVisit := option_mapM_getElem? (readVisit g) read' j
  rw [visit,Option.bind_some,atName] at atVisit
  exact ⟨pos,atVisit.symm,index,sort⟩

def emitAuthoredFrames (p : EvaluationLocalWords.Program) (mode : String) : Option (List RewriteRule) :=
  (p.presentation.terms.mapM (fun g => (readPorts p mode g).map (Physical.emitFrameRows NativeTable.layout g))).map List.flatten

theorem LocalVisits.emits_frames {p : EvaluationLocalWords.Program} {mode : String} (source : LocalVisits p mode) :
    ∃ rows, emitAuthoredFrames p mode = some rows := by
  obtain ⟨groups,emitted⟩ := option_mapM_exists
    (fun g => (readPorts p mode g).map (Physical.emitFrameRows NativeTable.layout g)) p.presentation.terms
    (fun g member => by
      obtain ⟨plan,_⟩ := source.2 g member
      obtain ⟨ports,_,read⟩ := source.ports member plan
      exact ⟨Physical.emitFrameRows NativeTable.layout g ports,by rw [read]; rfl⟩)
  exact ⟨groups.flatten,by rw [emitAuthoredFrames,emitted]; rfl⟩

private theorem emitted_index {g : GrammarRule} {name : String} {port : Physical.Port g}
    (read : readVisit g name = some port) : field g.label g.params name = .ok port.index := by
  cases atName : namedSlot g.params name with
  | none => simp [readVisit,atName] at read
  | some i =>
    have chosen : Physical.readPort g i.val = some port := by simpa [readVisit,atName] using read
    obtain ⟨index,x,plain⟩ := Physical.port_read chosen
    have same : port.index = i := Fin.ext index
    rw [same] at plain ⊢
    have unique : positions g.params name = [i] := by
      unfold namedSlot at atName
      generalize selected : (List.finRange g.params.length).filter (fun j => (g.params.get j).bodyName == name) = hits at atName
      change (positions g.params name) = _ at selected
      rw [selected]
      cases hits with
      | nil => contradiction
      | cons h t =>
        cases t with
        | nil => exact congrArg (fun x => [x]) (Option.some.inj atName)
        | cons => contradiction
    have typed : g.params[i.val]'i.isLt = .simple x (.base port.sort) :=
      Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans plain)
    simp [field,unique,typed]

private theorem index_traversal {g : GrammarRule} {words : List String} {ports : List (Physical.Port g)}
    (read : words.mapM (readVisit g) = some ports) :
    words.mapM (fun name => (field g.label g.params name).map Fin.val) = .ok (Physical.portIndices ports) := by
  have graph := option_mapM_forall₂ (readVisit g) words ports read
  clear read
  induction graph with
  | nil => rfl
  | cons head _ ih =>
    rw [List.mapM_cons,ih,emitted_index head]
    rfl

private theorem read_numeric {g : GrammarRule} {name : String} {port : Physical.Port g}
    (read : readVisit g name = some port) : Physical.readPort g port.index.val = some port := by
  cases hit : namedSlot g.params name with
  | none => simp [readVisit,hit] at read
  | some i =>
    have got : Physical.readPort g i.val = some port := by simpa [readVisit,hit] using read
    simpa only [(Physical.port_read got).1] using got

theorem readPorts_numeric {p mode g ports} (read : readPorts p mode g = some ports) :
    (Physical.portIndices ports).mapM (Physical.readPort g) = some ports := by
  unfold readPorts at read
  cases planRead : readPlan p mode g.label with
  | error msg => simp [planRead,Except.toOption] at read
  | ok plan =>
    have visited : plan.visits.mapM (readVisit g) = some ports := by simpa [planRead,Except.toOption] using read
    generalize plan.visits = names at visited
    have graph := option_mapM_forall₂ (readVisit g) names ports visited
    clear read visited
    induction graph with
    | nil => rfl
    | cons hd _ ih =>
      simp only [Physical.portIndices,List.map_cons,List.mapM_cons,read_numeric hd,bind,Option.bind]
      simp only [Physical.portIndices] at ih
      rw [ih]
      rfl

private theorem word_seq (xs : List String) :
    Sequential (xs.map (fun x => Item.field x none) ++ [.root]) xs := by
  induction xs with
  | nil => exact .root
  | cons h t ih => exact .field ih

/-- Source-declared root and visit information supplies the same site used
by the installed guard. The established source test supplies readiness once
all of those child positions contain returned values. -/
theorem authored_site {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) (plan : Plan p mode g.label) (ending : plan.ending = [.root])
    {r : EvaluationLocalWords.Resolved} (chosen : p.catalogue.lookup mode = some r)
    (word : r.rows.lookup g.label = some (wordAt p mode g.label))
    {code : EvaluationStructuralValues.Code} (values : r.values = some code)
    {required : List Nat} (marked : code.fields g.label = some required)
    {ports : List (Physical.Port g)} (read : readPorts p mode g = some ports)
    (agrees : (Physical.portIndices ports).Perm required) :
    ∃ site, NativeRootFallback.site p mode g.label = .ok site ∧ site.constructor = g ∧
      site.fields = Physical.portIndices ports := by
  have ordered : plan.visits.mapM (readVisit g) = some ports := by simpa [readPorts,plan.read,Except.toOption] using read
  have visits := index_traversal ordered
  have scan : sequence mode g.label (wordAt p mode g.label) = .ok plan.visits :=
    (sequence_iff ..).mpr (plan.authored.symm ▸ (ending.symm ▸ word_seq plan.visits))
  have gRead : p.presentation.terms.find? (fun row => row.label == g.label) = some g := by
    cases found : p.presentation.terms.find? (fun row => row.label == g.label) with
    | none =>
      have no := List.find?_eq_none.mp found g member
      simp at no
    | some row =>
      have same := p.presentation.constructorLabels_nodup_of_validate_eq_nil p.source.1
      have key := List.find?_some found
      change (row.label == g.label) = true at key
      exact congrArg some (List.inj_on_of_nodup_map same (List.mem_of_find?_eq_some found) member (eq_of_beq key))
  refine ⟨⟨g,Physical.portIndices ports,r,code,required,chosen,values,marked,agrees⟩,?_,rfl,rfl⟩
  unfold NativeRootFallback.site
  simp only [Option.attach_eq_some _ ⟨r,chosen⟩,Option.attach_eq_some _ ⟨code,values⟩,
    Option.attach_eq_some _ ⟨required,marked⟩,word,scan,parameters_of member,visits,gRead,bind,Except.bind,
    dite_eq_left agrees,pure,Except.pure]

/-- When a root is placed after its source-declared visits, the generated
entry and resume rules supply the physical frame check at that site. -/
theorem site_frames_of_inventory {p : EvaluationLocalWords.Program} {mode head : String} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) (site : NativeRootFallback.Site p mode head) (owner : site.constructor = g)
    (ports : (g : GrammarRule) → List (Physical.Port g)) (read : readPorts p mode g = some (ports g))
    (order : site.fields = Physical.portIndices (ports g))
    {l : LanguageDef.Source} {before after_ : List RewriteRule}
    (rows : l.rewrites = before ++ Physical.frameInventory NativeTable.layout p.presentation.terms ports ++ after_)
    (left : Physical.FrameDisjoint NativeTable.layout g (ports g) before)
    (right : Physical.FrameDisjoint NativeTable.layout g (ports g) after_) : site.frames l = true := by
  have unique := p.presentation.constructorLabels_nodup_of_validate_eq_nil p.source.1
  obtain ⟨entry,rest⟩ := Physical.frameInventory_checks ports unique member rows left right
  unfold NativeRootFallback.Site.frames
  rw [owner,order,readPorts_numeric read]
  by_cases empty : ports g = []
  · simp [empty,Physical.portIndices]
  · have active : (Physical.portIndices (ports g)).isEmpty = false := by
      simp [Physical.portIndices,empty]
    simp [active,entry empty,rest]

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames

end
