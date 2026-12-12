module

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphScheduling
public import Mettapedia.GSLT.Control.EvaluationObservationControls

/-! # Two live roots sharing the Start node of the authored search fork

The selected root must reach Spin or Answer on its own first firing. Its peer
can instead choose Spin and keep firing Forever. The two roots initially
refer to the same heap node. The selected root remains enabled at every tick.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation.SchedulingControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation
open Control.AuthoredEvaluation.Examples
open EvaluationMetagraphValues (tree)
open InevitableObservation (Inevitable)
open Mettapedia.GSLT.Control.AuthoredEvaluation (spin spinSelected)

protected abbrev env := RelationEnv.empty
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SchedulingControls (env)
protected abbrev start := node "Start"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SchedulingControls (start)
protected abbrev spinTerm := node "Spin"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SchedulingControls (spinTerm)
protected abbrev answer := node "Answer"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SchedulingControls (answer)
protected def advanced (p : Pattern) := p = spinTerm ∨ p = answer
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SchedulingControls (advanced)

private theorem next_of_mem (s v : Pattern) :
    SourceStep env spin.language spin.spec s v ↔ v ∈ sourceNext env spin.language spin.spec s := by
  rw [← listing_eq spin env s]
  exact (machine_source_step spin env s v).symm

private theorem start_inventory : sourceNext env spin.language spin.spec start = [spinTerm,answer,answer] := by decide +kernel
private theorem spin_inventory : sourceNext env spin.language spin.spec spinTerm = [spinTerm] := by decide +kernel

private theorem fork_must : Inevitable (SourceStep env spin.language spin.spec) advanced start := by
  have move : SourceStep env spin.language spin.spec start spinTerm := (next_of_mem ..).mpr (by simp [start_inventory])
  refine .progress ⟨_,move⟩ fun t event => .hit ?_
  simpa [start_inventory,advanced] using (next_of_mem ..).mp event

private theorem shared_start :
    ∃ w : World Bool, w.roots.target false = w.roots.target true ∧
      w.sees false = some (tree start) ∧ w.sees true = some (tree start) := by
  obtain ⟨h,vs,i,layout,atI⟩ := allocate_value (tree start) Layout.empty
  have lay : Layout h vs := by simpa using layout
  have entry : vs[i]? = some (tree start) := by simpa using atI
  let roots : Roots Bool Nat := ⟨Finset.univ,fun _ => i⟩
  let w : World Bool := ⟨h,vs,lay,roots,fun _ _ => (List.getElem?_eq_some_iff.mp entry).choose⟩
  exact ⟨w,rfl,by simpa [w,World.sees,Roots.read,roots] using entry,
    by simpa [w,World.sees,Roots.read,roots] using entry⟩

private theorem infinite_foreign {w : World Bool} (observed : w.sees true = some (tree start))
    (peer : w.sees false = some (tree start)) :
    ∃ path : Nat → World Bool, path 0 = w ∧
      ∀ n, rootStep spin env false (path n) (path (n+1)) ∧ (path n).sees true = some (tree start) := by
  classical
  have first : SourceStep env spin.language spin.spec start spinTerm := (next_of_mem ..).mpr (by simp [start_inventory])
  have loop : SourceStep env spin.language spin.spec spinTerm spinTerm := (next_of_mem ..).mpr (by simp [spin_inventory])
  let Live := { v : World Bool // v.sees true = some (tree start) ∧ v.sees false = some (tree spinTerm) }
  have keep {a b : World Bool} (fired : rootStep spin env false a b) : b.sees true = a.sees true :=
    foreign_read spin env ⟨false,Bool.false_ne_true,fired⟩
  obtain ⟨afterFirst,fired,get⟩ := realize spin env peer first
  let initial : Live := ⟨afterFirst,(keep fired).trans observed,get⟩
  have each (a : Live) : ∃ b : Live, rootStep spin env false a.val b.val := by
    obtain ⟨out,h,valid⟩ := realize spin env a.property.2 loop
    exact ⟨⟨out,(keep h).trans a.property.1,valid⟩,h⟩
  let advance := fun a : Live => Classical.choose (each a)
  let tail : Nat → Live := fun n => Nat.rec initial (fun _ x => advance x) n
  let path : Nat → World Bool | 0 => w | n+1 => (tail n).val
  refine ⟨path,rfl,?_⟩
  intro n
  cases n with
  | zero => exact ⟨fired,observed⟩
  | succ n => exact ⟨Classical.choose_spec (each (tail n)),(tail n).property.1⟩

/-- From the same initial world, scheduling the peer's Answer branch
once leaves the selected root as the only possible next firing. Every
unrestricted execution from that resulting world then observes progress. -/
theorem answering_peer {w : World Bool} (selected : w.sees true = some (tree start))
    (peer : w.sees false = some (tree start)) :
    ∃ (m : Machine) (v : World Bool), (deriveModule [] FairAlternatives.module "(evaluation (values \"Answer\"))").toOption = some m ∧
      rootStep m env false w v ∧ v.sees false = some (tree answer) ∧ v.sees true = some (tree start) ∧
      Inevitable (worldStep m env) (atRoot true advanced) v := by
  have move : SourceStep env spin.language spin.spec start answer := (next_of_mem ..).mpr (by simp [start_inventory])
  obtain ⟨v,fired,hit⟩ := realize spin env peer move
  have still := (foreign_read spin env (o := true) ⟨false,Bool.false_ne_true,fired⟩).trans selected
  obtain ⟨dest,can,_⟩ := realize spin env still move
  refine ⟨spin,v,spinSelected,fired,hit,still,.progress ⟨dest,true,can⟩ ?_⟩
  rintro t ⟨q,fire⟩
  cases q with
  | false =>
    obtain ⟨v,e,_⟩ := read_step spin env hit fire
    have none : sourceNext env spin.language spin.spec answer = [] := by decide +kernel
    exact False.elim (by simpa [none] using (next_of_mem ..).mp e)
  | true =>
    obtain ⟨v,e,view⟩ := read_step spin env still fire
    exact .hit ⟨v,view,by simpa [advanced,start_inventory] using (next_of_mem ..).mp e⟩

/-- The selected root has a genuine local eventuality and remains able to take
the answer branch at every physical time. The exhibited infinite run fires
only its peer, so the global unrestricted must observation fails. -/
theorem shared_fork_starvation :
    ∃ (m : Machine) (w : World Bool) (path : Nat → World Bool),
      (deriveModule [] FairAlternatives.module "(evaluation (values \"Answer\"))").toOption = some m ∧
      w.roots.target false = w.roots.target true ∧ path 0 = w ∧
      Inevitable (rootStep m env true) (atRoot true advanced) w ∧
      (∀ n, rootStep m env false (path n) (path (n+1)) ∧
        (path n).sees true = some (tree start) ∧ ∃ v, rootStep m env true (path n) v ∧ v.sees true = some (tree answer)) ∧
      ¬ Inevitable (worldStep m env) (atRoot true advanced) w := by
  obtain ⟨w,shared,peer,observed⟩ := shared_start
  obtain ⟨path,init,edges⟩ := infinite_foreign observed peer
  have reaches : SourceStep env spin.language spin.spec start answer := (next_of_mem ..).mpr (by simp [start_inventory])
  refine ⟨spin,w,path,spinSelected,shared,init,(root_must spin env observed advanced).mpr fork_must,
    fun n => ⟨(edges n).1,(edges n).2,realize spin env (edges n).2 reaches⟩,?_⟩
  intro must
  have noDelay := ((world_must_iff spin env observed advanced).mp must).2
  have beforeStart : ¬atRoot true advanced w := by
    rintro ⟨s,get,hit⟩
    obtain rfl := EvaluationMetagraphValues.tree_injective (Option.some.inj (get.symm.trans observed))
    exact (by decide : ¬(start = spinTerm ∨ start = answer)) hit
  exact noDelay w .refl beforeStart ⟨path,init,fun n => ⟨false,Bool.false_ne_true,(edges n).1⟩⟩

end Mettapedia.GSLT.Compilation.PositionedEvaluation.SchedulingControls
