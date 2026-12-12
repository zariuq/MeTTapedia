module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.DeclarationExchange

/-!
# A guard and collect after exchanging symbolic declarations

Two live occurrences are constrained to distinct colours. The reader
opens a local unknown, reads the red occurrence, tests that its
pattern has exactly one match, and collects the selected identity.
Reordering the ledger and exchanging its two declaration blocks
does not change that future. A claim of the same size about the
other occurrence does not pass.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation.Controls

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Interface (Frames)
open Interface.Frames (Frame)
open Contextual (Terms extend weakenNames canonicalOpening declarations copair copair_weaken copair_opening)
open Contextual.DeclarationExtension (Map)
open FrameReindex (RuleFiring)

def sig : Signature := ⟨Unit,fun _ => Bool,fun _ => []⟩
abbrev X := Frames.contextual sig
abbrev World := State (Terms sig) Nat
def entryFrame : Frame sig := ⟨Empty,fun n => nomatch n⟩
def one : Frame sig := ⟨Unit,fun _ => ([],())⟩
abbrev two := Contextual.DeclarationExchange.both entryFrame one one

def colourTerm (F : Frame sig) (b : Bool) : Term (signature sig F.arity) [] () :=
  .op (.inl b) .nil

def colour (F : Frame sig) (b : Bool) : Terms sig F := observe (colourTerm F b)
def own : Terms sig one := observe (generator one.arity ())
def firstName : Terms sig two := observe (generator two.arity (.inl (.inr ())))
def secondName : Terms sig two := observe (generator two.arity (.inr ()))

private theorem colour_ne (F : Frame sig) : colour F true ≠ colour F false := by
  intro same
  have wrong := observe_injective same
  cases wrong

def entry : World :=
  ⟨two,[(firstName,colour two true),(secondName,colour two false)],{0,1},
    fun o => if o=0 then firstName else secondName⟩

private noncomputable def seed : Map two entryFrame
  | .inl (.inl e) => nomatch e
  | .inl (.inr ()) => colourTerm entryFrame true
  | .inr () => colourTerm entryFrame false

structure View (s : World) : Prop where
  live : s.present = {0,1}
  solved : X.Solvable s.knowledge
  seen : ∀ {F : Frame sig} (ρ : Map s.frame F), X.Models ρ s.knowledge →
    ∀ o ∈ s.present, X.act ρ (s.label o) = colour F (decide (o=0))

theorem entry_view : View entry where
  live := rfl
  solved := by
    refine ⟨entryFrame,seed,?_⟩
    intro e mem
    change e ∈ [(firstName,colour two true),(secondName,colour two false)] at mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl <;> rfl
  seen := by
    intro F ρ known o alive
    have ids : o=0 ∨ o=1 := by simpa [entry] using alive
    rcases ids with rfl | rfl
    · exact known (firstName,colour two true) List.mem_cons_self
    · exact known (secondName,colour two false) (List.mem_cons_of_mem _ List.mem_cons_self)

def reader : Rule (Terms sig) where
  locals := one
  body :=
    { take := [], read := [own], tell := [], produce := []
      checks := [.count own 1,.predicate .any own] }
  collect := [own]

def program : Program (Terms sig) := {reader}

abbrev probe (s : World) (claim : Finset Nat) : RuleFiring Nat program s.frame :=
  Contextual.canonical reader (Program.singletonOccurrence reader) ⟨[],[0],[]⟩ [claim]

private def pattern (s : World) : Terms sig (extend sig s.frame one) :=
  X.act (canonicalOpening sig s.frame one) own

private theorem reading_info (s : World) (claim : Finset Nat) :
    (probe s claim).information X s =
      List.append (X.applyStore (weakenNames sig s.frame one) s.knowledge)
        [(pattern s,X.act (weakenNames sig s.frame one) (s.label 0))] := by
  let old := X.applyStore (weakenNames sig s.frame one) s.knowledge
  let read := (pattern s,X.act (weakenNames sig s.frame one) (s.label 0))
  change List.append (List.append (List.append old []) [read]) [] = List.append old [read]
  exact (congrArg (fun k => List.append (List.append k [read]) []) (List.append_nil old)).trans
    (List.append_nil _)

private theorem row_value {s : World} (v : View s) {F : Frame sig} (σ : Map (extend sig s.frame one) F)
    {claim : Finset Nat} (known : X.Models σ ((probe s claim).information X s)) (o : Nat) (live : o ∈ s.present) :
    X.act σ ((probe s claim).row X s o) = colour F (decide (o=0)) := by
  have old := (probe s claim).knowledge_solved known
  have expected := v.seen (X.comp σ (weakenNames sig s.frame one)) old o live
  rw [X.act_comp] at expected
  exact expected

private theorem actual_set {s : World} (v : View s) {F : Frame sig} (σ : Map (extend sig s.frame one) F)
    {claim : Finset Nat} (known : X.Models σ ((probe s claim).information X s)) :
    matchesAt X σ ((probe s claim).row X s) s.present (pattern s) = {0} := by
  have liveZero : 0 ∈ s.present := by rw [v.live]; decide
  have chosen : X.act σ (pattern s) = colour F true :=
    (Firing.read_solved (probe s claim) known (show (pattern s,0) ∈ [(pattern s,0)] from List.mem_cons_self)).trans
      (row_value v σ known 0 liveZero)
  ext o
  rw [mem_matchesAt,Finset.mem_singleton]
  constructor
  · rintro ⟨present,eq⟩
    by_contra notZero
    have open_ : X.act σ (pattern s) = X.act σ ((probe s claim).row X s o) := eq
    rw [chosen,row_value v σ known o present,decide_eq_false notZero] at open_
    exact colour_ne F open_
  · rintro rfl
    exact ⟨liveZero,chosen.trans (row_value v σ known 0 liveZero).symm⟩

private theorem model_info {s : World} (v : View s) (claim : Finset Nat) :
    X.Solvable ((probe s claim).information X s) := by
  obtain ⟨F,ρ,prior⟩ := v.solved
  let next := copair sig (N := one) (B := F) ρ (fun _ => colourTerm F true)
  refine ⟨F,next,?_⟩
  intro e mem
  change Equation (Terms sig (extend sig s.frame one)) at e
  rw [reading_info] at mem
  rcases List.mem_append.mp mem with carried | read
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp carried
    change instantiateObservation next (instantiateObservation (weakenNames sig s.frame one) p.1) =
      instantiateObservation next (instantiateObservation (weakenNames sig s.frame one) p.2)
    rw [copair_weaken,copair_weaken]
    exact prior p hp
  · obtain rfl := List.mem_singleton.mp read
    change instantiateObservation next (instantiateObservation (canonicalOpening sig s.frame one) own) =
      instantiateObservation next (instantiateObservation (weakenNames sig s.frame one) (s.label 0))
    rw [copair_weaken,copair_opening]
    exact (v.seen ρ prior 0 (by rw [v.live]; decide)).symm

theorem read_admitted {s : World} (v : View s) : (probe s {0}).Admits X s := by
  refine ⟨?_,?_,model_info v _,?_⟩
  · exact ⟨Contextual.canonical_fresh s reader (Program.singletonOccurrence reader) _ _,List.nodup_nil,
      List.nodup_nil,rfl,rfl,rfl,rfl⟩
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [probe,Contextual.canonical,Selection.commit,v.live]
  · intro F σ solved
    have matching := actual_set v σ solved
    constructor
    · intro c member
      change c ∈ [Check.count (pattern s) 1,Check.predicate .any (pattern s)] at member
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl | rfl
      · change (matchesAt X σ ((probe s {0}).row X s) s.present (pattern s)).card = 1
        rw [matching]
        rfl
      · rw [checkHolds_predicate_iff,matching]
        exact ⟨0,Finset.mem_singleton_self _⟩
    · intro q member
      change q ∈ [(pattern s,({0} : Finset Nat))] at member
      obtain rfl := List.mem_singleton.mp member
      exact matching

theorem View.after {s : World} (v : View s) : View ((probe s {0}).result X s) where
  live := by simpa [Firing.result,probe,Contextual.canonical,Selection.commit,fire] using v.live
  solved := model_info v _
  seen := by
    intro F σ solved o present
    have live : o ∈ s.present := by simpa [Firing.result,probe,Contextual.canonical,Selection.commit,fire] using present
    exact row_value v σ solved o live

def swap :=
  Contextual.DeclarationExchange.iso entryFrame one one

abbrev renamed := FrameReindex.state X entry swap.hom

def other : World := {renamed with knowledge := renamed.knowledge.reverse}

def compare : LiveIso X entry other where
  frame := swap
  present_eq := rfl
  equations := (List.reverse_perm _).symm
  labels := fun _ _ => rfl

abbrev MachineHere := Machine X Nat program

def chosen : MachineHere.Run entry :=
  .cons (probe entry {0}) (read_admitted entry_view)
    (.cons (probe ((probe entry {0}).result X entry) {0}) (read_admitted entry_view.after) (.nil _))

private def carried : Playback chosen other := follow (fun _ _ => rfl) chosen compare

/-- Two actual guarded reads, both with their original collective
selection and their own new declaration, replay across the exchange. -/
theorem carries_two_guarded_reads :
    ∃ r : MachineHere.Run other, r.word.length = 2 ∧ selectionWord r = selectionWord chosen ∧
      Nonempty (LiveIso X chosen.last r.last) := by
  refine ⟨carried.run,?_,carried.selected,⟨carried.ending⟩⟩
  exact congrArg List.length carried.selected

private theorem wrong_claim {s : World} (v : View s) : ¬ (probe s {1}).Admits X s := by
  intro allowed
  obtain ⟨F,σ,solved⟩ := model_info v {1}
  have collected := (allowed.2.2.2 F σ solved).2 (pattern s,({1} : Finset Nat))
    (show (pattern s,({1} : Finset Nat)) ∈ [(pattern s,({1} : Finset Nat))] from List.mem_cons_self)
  change matchesAt X σ ((probe s {1}).row X s) s.present (pattern s) = {1} at collected
  rw [actual_set v σ solved] at collected
  exact (by decide : ({0} : Finset Nat) ≠ {1}) collected

/-- An equal-cardinality collect claim cannot introduce a new admission
on either side, even after the first actual read. -/
theorem rejects_the_other_identity :
    ¬ (probe ((probe entry {0}).result X entry) {1}).Admits X ((probe entry {0}).result X entry) :=
  wrong_claim entry_view.after

def once := compare.after (fun _ _ => rfl) (probe entry {0}) (read_admitted entry_view)

theorem rejects_the_transported_other_identity :
    ¬ (once.firing (probe ((probe entry {0}).result X entry) {1})).Admits X
      ((compare.firing (probe entry {0})).result X other) :=
  fun allowed => rejects_the_other_identity ((once.admits_iff (fun _ _ => rfl) _).mp allowed)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation.Controls
