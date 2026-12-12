module

public import Mettapedia.GSLT.Compilation.DispatchRunRefinement

/-! # Recognizing an explicitly suspended dispatch

A guard can request suspension at a particular arm and store. The dispatch
presentation publishes this outcome as `Waiting(arm,world)` inside the
machine's Done state. An inconclusive search supplies no such witness.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchRunRefinement
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open AuthoredDispatchMachine (Derived)
open DerivedEvaluator (Output)
open DispatchSourceResolution (Result Resolves)

def readSuspension (out : Output) (d : Derived) : Pattern → Option (String × Pattern)
  | .apply op [.apply waiting [.apply arm [],world]] =>
    if op = out.code.layout.done_ d.sort ∧ waiting = d.wait then some (arm,world) else none
  | _ => none

theorem readSuspension_iff (out : Output) (d : Derived) (row : Pattern) (arm : String) (world : Pattern) :
    readSuspension out d row = some (arm,world) ↔ row = publish out d (.pending arm,world) := by
  constructor
  · intro read
    unfold readSuspension at read
    split at read <;> try contradiction
    split at read <;> try contradiction
    rename_i visible
    obtain ⟨rfl,rfl⟩ := visible
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
    rfl
  · rintro rfl
    simp [readSuspension,publish,decision,EvaluationMachineLowering.value]

/-- On a certified dispatch invocation, reading a suspended terminal is
exactly the source resolution that returns that arm with that world. -/
theorem suspended_terminal_iff (out : Output) (env : RelationEnv) (limits : Budget) (start : Pattern) (d : Derived)
    (boundary : out.boundary = .dispatch d) {r : Result} (accepted : check out env limits start = some r)
    (arm : String) (world : Pattern) :
    (∃ row, Relation.ReflTransGen (Step env out.entry.language.eraseBinderMetadata) (checkpoint out d (.scan 0 start)) row ∧
      (∀ next, ¬ Step env out.entry.language.eraseBinderMetadata row next) ∧ readSuspension out d row = some (arm,world)) ↔
    Resolves (guest d env) d.declaration.arms start (.pending arm,world) := by
  have reach := reference_iff out env limits start d boundary accepted (.pending arm,world)
  obtain ⟨source,_,terminal⟩ := checked out env limits start d boundary r accepted
  constructor
  · rintro ⟨row,path,_,read⟩
    exact reach.mp ((readSuspension_iff ..).mp read ▸ path)
  · intro wait
    have outcome := (source _).mp wait
    exact ⟨_,reach.mpr wait,outcome ▸ terminal,(readSuspension_iff ..).mpr rfl⟩

theorem other_outcomes (out : Output) (d : Derived) (arm : String) (answer world : Pattern) :
    readSuspension out d (publish out d (.commit arm answer,world)) = none ∧
    readSuspension out d (publish out d (.exhausted,world)) = none := by
  constructor
  · rfl
  · cases h : readSuspension out d (publish out d (.exhausted,world)) with
    | none => rfl
    | some result =>
      obtain ⟨a,v⟩ := result
      have impossible := publish_injective out d ((readSuspension_iff out d _ a v).mp h)
      cases impossible

end Mettapedia.GSLT.Compilation.DispatchRunRefinement
