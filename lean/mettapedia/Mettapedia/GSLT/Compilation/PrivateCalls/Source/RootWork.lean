module

import Batteries.Tactic.OpenPrivate
public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootDerivations
public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallScheduleRefinement
public import Mettapedia.OSLF.NativeTypes.Generation.Occurrences
import all Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
import all Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

/-! # Work bounds for source root evaluation

Every demanded subject is a subterm of the initial subject in the ordinary fragment.
The resulting finite catalogue bounds publications and the work of each activation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep GeneralFirstOrderProjection
open Mettapedia.OSLF.NativeTypes.Generation.Occurrences (subterms subtermsList subterm_self)
open Substitution (freeVars)
open Hosting.Premises CallTableReplay
open PrivateCalls.Source.RootCalls (Answer Code program entries premises clauseBody closed_root_walk_iff mergeReply)
open EvaluationPremiseMachine (Request table run replies)
open private mergeReply_exact from Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
open private next_extends from Mettapedia.GSLT.Compilation.EvaluationPremiseDescent

def plan (language : LanguageDef.Source) : Hosting.Premises.SharedCalls.Effective
    (program (EvaluationPremiseMachine.table language)) where
  entries := PrivateCalls.Source.RootCalls.entries _
  entry_iff := Iff.rfl
  test := Empty.elim
  test_iff := fun {guard} => guard.elim

theorem root_empty_iff (p : EvaluationLocalWords.Program) (asked : Pattern)
    (source : ClosedPremises.Program p.presentation) (clean : asked.hasCanonicalBinderMetadata) :
    (¬ ∃ proof value, StepValid Engine.RelationEnv.empty p.presentation asked proof value) ↔
      p.interface.roots asked = [] := by
  constructor
  · intro missed
    cases found : p.interface.roots asked with
    | nil => rfl
    | cons answer more =>
      exfalso
      obtain ⟨proof,value⟩ := answer
      have member : (proof,value) ∈ p.interface.roots asked := found ▸ List.mem_cons_self
      exact missed ⟨proof,value,(source.transport .schematic clean
        ((EvaluationLocalWords.root_occurrences p .empty asked value proof).mp member)).2⟩
  · rintro empty ⟨proof,value,sourceStep⟩
    have member := (EvaluationLocalWords.root_occurrences p .empty asked value proof).mpr
      (source.transport .literal clean sourceStep).2
    simp [empty] at member

namespace WorkBound

private theorem list_covers_child {child focus : Pattern} {children : List Pattern}
    (present : child ∈ children) (located : focus ∈ subterms child) : focus ∈ subtermsList children := by
  induction children with
  | nil => cases present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact List.mem_append_left _ located
    · exact List.mem_append_right _ (ih later)

private theorem captured_subterm (bindings : Bindings) {schema : Pattern} (ordinary : FirstOrder schema)
    (name : String) (used : name ∈ freeVars schema) :
    applyBindings bindings (.fvar name) ∈ subterms (applyBindings bindings schema) := by
  induction schema using Pattern.inductionOn with
  | hfvar slotName =>
    obtain rfl : name = slotName := by simpa [freeVars] using used
    exact subterm_self _
  | happly head children ih =>
    have ordinaryChild : ∀ child ∈ children, FirstOrder child := by cases ordinary with
      | constructor _ _ valid => exact valid
    obtain ⟨child,present,mentioned⟩ := List.mem_flatMap.mp
      (show name ∈ children.flatMap freeVars from by simpa only [freeVars] using used)
    have rebuilt : applyBindings bindings (.apply head children) = .apply head (children.map (applyBindings bindings)) := by
      rw [applyBindings]
    rw [rebuilt,subterms]
    exact List.mem_cons_of_mem _ (list_covers_child (List.mem_map_of_mem present)
      (ih child present (ordinaryChild child present) mentioned))
  | hbvar | hlambda | hmultiLambda | hsubst | hcollection => cases ordinary

private theorem premises_demand_inside {known : Pattern → Answer → Prop} {input asked : Pattern}
    {initial current : Bindings} {qs : List Request} {finish : List Witness → Bindings → Code}
    (extends_ : BindingsExtends initial current) (ordinary : ∀ request ∈ qs, FirstOrder request.target)
    (captures : ∀ bindings, BindingsExtends initial bindings → ∀ request ∈ qs,
      applyBindings bindings (.fvar request.input) ∈ subterms input)
    (terminal : ∀ receipts bindings, ¬ Demands Empty.elim known asked (finish receipts bindings))
    (demanded : Demands Empty.elim known asked (premises qs current finish)) : asked ∈ subterms input := by
  induction qs generalizing current finish with
  | nil => exact False.elim (terminal [] current demanded)
  | cons request rest ih =>
    rcases demanded with rfl | ⟨reply,_,more⟩
    · exact captures current extends_ request List.mem_cons_self
    · cases decoded : mergeReply current request reply with
      | none => simp [decoded,Demands] at more
      | some found =>
        obtain ⟨receipt,bindings⟩ := found
        have merged : (receipt,bindings) ∈ replies (fun _ => [reply]) current request := by
          rw [← mergeReply_exact (ordinary request List.mem_cons_self),decoded]
          simp
        exact ih (fun name value present => next_extends merged name value (extends_ name value present))
          (fun q member => ordinary q (List.mem_cons_of_mem _ member))
          (fun b extended q member => captures b extended q (List.mem_cons_of_mem _ member))
          (fun receipts b => terminal (receipt :: receipts) b) (by simpa only [decoded] using more)

/-- Every request reached by a productive ordinary body is a captured
subterm of its input, even when a prior reply extended the bindings. -/
theorem ordinary_requests_in_subterms {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    (read : Pattern → List Answer) {input asked : Pattern}
    (demanded : asked ∈ (scan (plan language) read input).requests) : asked ∈ subterms input := by
  obtain ⟨site,body,entered,need⟩ := (scan_demand (plan language) read input asked).mp demanded
  change (site,body) ∈ entries (table language) input at entered
  simp only [entries,List.mem_flatMap] at entered
  obtain ⟨index,_,found⟩ := entered
  simp only [table,←source.inventory,List.getElem?_map] at found
  cases stored : source.arms[index]? with
  | none => simp [stored] at found
  | some arm =>
    simp only [stored,Option.map_some,Option.join_some,EvaluationPremiseMachine.row?,arm.requests] at found
    obtain ⟨initial,matched,shape⟩ := List.mem_map.mp found
    cases shape
    rw [matchRule_eq_matchPattern arm.capture] at matched
    exact premises_demand_inside (fun _ _ h => h) arm.targets
      (fun bindings extends_ q mentioned => by
        rw [← matchRel_correct_of_extends (matchPattern_sound matched) arm.firstOrder.isMatchCorrect extends_]
        exact captured_subterm bindings arm.firstOrder q.input (arm.moded q mentioned))
      (fun receipts bindings => by cases ruleReduct? arm.rule bindings <;> simp [Demands]) need

def answers (language : LanguageDef.Source) (asked : Pattern) : List Answer := run (table language) asked

def possiblePublications (language : LanguageDef.Source) (asked : Pattern) : List (Pattern × Answer) :=
  (subterms asked).flatMap fun input => (answers language input).map (fun reply => (input,reply))

def activationCap (language : LanguageDef.Source) (asked : Pattern) : Nat :=
  ((subterms asked).map (scanWork (plan language) (answers language))).max?.getD 0

def cap (language : LanguageDef.Source) (asked : Pattern) : Nat :=
  (subterms asked).length * ((possiblePublications language asked).length + 1) * activationCap language asked

theorem supported_answer {language : LanguageDef.Source} (source : ClosedPremises.Program language)
    {snapshot : Snapshot Pattern Answer} (supported : Supported (program (table language)) snapshot)
    {input : Pattern} {answer : Answer} (known : answer ∈ snapshot.read input) :
    answer ∈ answers language input := by
  obtain ⟨_,evaluated⟩ := supported input answer known
  exact (closed_root_walk_iff source input answer).mp ⟨_, evaluated.walk (program (table language)) []⟩

end WorkBound

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Root
