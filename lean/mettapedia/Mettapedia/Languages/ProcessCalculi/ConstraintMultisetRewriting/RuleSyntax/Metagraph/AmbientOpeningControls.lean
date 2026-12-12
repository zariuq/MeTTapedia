module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening
public import Mettapedia.GSLT.Compilation.Hosting.Nested.Readiness
import all Mathlib.Data.List.Sort

@[expose] public section

/-!
# A released compartment is ready in the very next state

The authored readiness example opens two boundaries, then moves
the released compartment. The compiled trace consumes the actual
result of each firing. In particular it does not sort the second
result into the source's presentation before the entry.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same)
open Mettapedia.GSLT.Compilation.Hosting
open Mettapedia.GSLT.Compilation.Hosting.Nested.Readiness (zero openCap kWorld mWorld bWorld aWorld)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (AmbientRule toProcess ambientOf)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open AmbientMobility (bag)
open RuleDomains RulePositions Publication
open RuleDomains.Interchange (state)
open RuleDomains.ClosedValues (ground)

def permit (_ _ _ : Pattern) := true
def enterPermit (_ _ _ _ : Pattern) := true
def crossing : AmbientMobility.Crossing :=
  ⟨.fvar "k",.fvar "m",[],zero,[],[],[],[]⟩

def first := rule permit 0 1
def second := rule permit 1 2
def third (t : Pattern) :=
  (AmbientMobility.arrivals crossing enterPermit 1 3 t).map ContainedCollectionMovement.Entry.next

def source0 := toProcess Nested.Readiness.start
def output1 := toProcess Nested.Readiness.afterA
def output2 := bag [zero,ambientOf kWorld,zero,ambientOf mWorld]
def output3 := toProcess Nested.Readiness.entered

theorem next_state_needs_no_administrative_movement :
    first source0 = [output1] ∧ second output1 = [output2] ∧ third output2 = [output3] ∧
      third source0 = [] ∧ third output1 = [] ∧
      output2 ≠ toProcess Nested.Readiness.afterB ∧ Same output2 (toProcess Nested.Readiness.afterB) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (try unfold Same) <;> decide_cbv

/-- The boundary can precede its capability in a physical
representative. Only the chosen copies leave; their equals stay. -/
theorem duplicate_capability_and_boundary_survive :
    release permit 2 0 (bag [ambientOf aWorld,openCap "a",openCap "a",ambientOf aWorld,ambientOf mWorld]) =
      some (bag [zero,openCap "b",ambientOf bWorld,openCap "a",ambientOf aWorld,ambientOf mWorld]) := by
  decide_cbv

def onlyOriginal (parent opener box : Pattern) : Bool :=
  decide (parent = source0 ∧ opener = openCap "a" ∧ box = ambientOf aWorld)

theorem grant_sees_the_actual_entry :
    release onlyOriginal 0 1 source0 = some output1 ∧
      onlyOriginal (bag [ambientOf aWorld,ambientOf mWorld]) (openCap "a") (ambientOf aWorld) = false := by
  decide_cbv

/-- Simply discarding the opened world loses the next opener.
A wrong boundary and a reused occurrence also cannot stand for
the selected pair. -/
theorem discard_and_open_have_different_futures :
    second (bag [zero,ambientOf mWorld]) = [] ∧ second output1 = [output2] ∧
      release permit 0 2 source0 = none ∧ release permit 0 0 source0 = none := by
  decide_cbv

def rules (t : Pattern) := first t ++ second t ++ third t
def store (t : Pattern) : Store Nat := ⟨{0}, fun k => if k = 0 then wire t else wire zero⟩
def learned (prefix_ : List Pattern) : EquationStore Tree :=
  prefix_.map (fun p => (wire p,wire p))

private theorem consistent (prefix_ : List Pattern) : ground.Models (a := ()) (b := ()) () (learned prefix_) := by
  intro eq hit
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hit
  rfl

def program := CollectionPublication.program rules

private theorem commit (prefix_ : List Pattern) (a b : Pattern) (selected : b ∈ rules a) :
    RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere program) ground
      (state () (learned prefix_) (store a)) (state () (learned (prefix_++[a])) (store b)) (fun _ => true) := by
  have root : (store a).label 0 = wire a := rfl
  have edit : Edit ((store a).label 0) [] (wire b) (wire b) := .root ..
  have fired := CollectionPublication.put (store a) (learned prefix_) (fun _ => true) rules a b selected
    (0,[]) (wire b) (consistent prefix_) (Finset.mem_singleton_self _) (congrArg some root) edit rfl
  have preserve : Function.update (store a).label 0 (wire b) = (store b).label := by
    funext k
    by_cases atRoot : k = 0 <;> simp [store,atRoot,Function.update]
  have live : (store b).live = (store a).live := rfl
  simpa only [state,program,learned,List.map_append,List.map_cons,List.map_nil,preserve,live] using fired

theorem two_opens_and_enter_publish_three_real_firings :
    Nested.Fires (AmbientRule ∅) (∅ : Set String) Nested.Readiness.start Nested.Readiness.afterA [] ∧
    Nested.Fires (AmbientRule ∅) (∅ : Set String) Nested.Readiness.afterA Nested.Readiness.afterB [] ∧
    Nested.Fires (AmbientRule ∅) (∅ : Set String) Nested.Readiness.afterB Nested.Readiness.entered [] ∧
    RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere program) ground
      (state () (learned []) (store source0)) (state () (learned [source0]) (store output1)) (fun _ => true) ∧
    RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere program) ground
      (state () (learned [source0]) (store output1)) (state () (learned [source0,output1]) (store output2))
      (fun _ => true) ∧
    RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere program) ground
      (state () (learned [source0,output1]) (store output2)) (state () (learned [source0,output1,output2]) (store output3))
      (fun _ => true) ∧ Same output2 (toProcess Nested.Readiness.afterB) := by
  obtain ⟨openA,openB,enter⟩ := Nested.Readiness.worlds_open_open_enter ∅ ∅
  obtain ⟨first_,second_,third_,_,_,_,readback_⟩ := next_state_needs_no_administrative_movement
  refine ⟨openA,openB,enter,commit [] _ _ ?_,commit [source0] _ _ ?_,commit [source0,output1] _ _ ?_,readback_⟩
  · simp [rules,first_]
  · simp [rules,second_]
  · simp [rules,third_]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpening.Controls

end
