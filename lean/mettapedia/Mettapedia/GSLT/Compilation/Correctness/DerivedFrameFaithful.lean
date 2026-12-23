module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameExecute

/-!
# Every receiving commitment has a checked source occurrence

Read the selected copy and phase at a position in the schedule. The
issuing rule must have the same proof at the corresponding phase of
the original block. The recovered position is a descendant under the
actual syntax action.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

open Prefixes Independent
open Online (Output)
open SyntaxAction.Occurrences (From)

variable (input : Stage.Guide A) (target : Stage.Guide B) (proofs : Evidence B)
    (m : Menu f) (e : Firing A)

theorem placed_at {ns : List (List String)} {es : List (Firing B)}
    {k : Step} {z : Event} (step : Placed target ns es proofs k z) :
    ∃ b ss, es[k.2]? = some b ∧ address ss = k.1 ∧ openings ss = ns ∧
      eligible proofs ss b.val ∧ z = frame ss b.val ∧ z.focus.proof = b.val.focus.proof := by
  obtain ⟨b,ss,hit,locatedHere,active,rfl⟩ := step
  obtain ⟨atPos,names⟩ := located _ locatedHere
  exact ⟨_,_,hit,atPos,names,active,rfl,(labels ..).2⟩

/-- Position by position, replaying the receipt includes exactly the
phase list for each true descendant. This holds for arbitrary template
actions, not just for a named table of particular operations. -/
theorem faithful (law : SyntaxAction f) (k : Request) (q : Output f e) :
    (k,q) ∈ issue input target proofs m e ↔
      ∃ ss b, source input e.val = some ss ∧ Menu.atIndex m (inner e) k.choice = some b ∧
        (∀ p, From f (shape ss) (address ss) p →
          phases (phasesOf k.order) p = List.range (word b.val).length) ∧
        (∀ p, ¬From f (shape ss) (address ss) p → phases (phasesOf k.order) p = []) ∧
        List.Forall₂ (Placed target (openings ss) (authentic b.val) proofs)
          (phasesOf k.order) (word q.val) := by
  rw [issues,execute_iff,Correct]
  refine exists_congr fun ss => exists_congr fun b => ?_
  have valid : k.order.Perm (demanded e ss b) ↔ _ :=
    (permutations _ _).symm.trans (lineage f law ss (word b.val).length k.order)
  rw [valid,and_assoc]

theorem reads {k : Request} {q : Output f e} (law : SyntaxAction f)
    (yes : (k,q) ∈ issue input target proofs m e) :
    ∃ ss b, source input e.val = some ss ∧ Menu.atIndex m (inner e) k.choice = some b ∧
      ∀ (i : ℕ) (j : Step) (z : Event), (phasesOf k.order)[i]? = some j → (word q.val)[i]? = some z →
        From f (shape ss) (address ss) j.1 ∧
        ∃ (v : Event) (ctx : Context B), (word b.val)[j.2]? = some v ∧ address ctx = j.1 ∧
          openings ctx = e.val.focus.openings ∧ z = frame ctx v ∧ z.focus.proof = v.focus.proof := by
  obtain ⟨ss,b,src,hit,perm,trace⟩ := (execute_iff ..).mp ((issues ..).mp yes)
  refine ⟨_,_,src,hit,?_⟩
  intro i j z a c
  obtain ⟨le,first⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨less,second⟩ := List.getElem?_eq_some_iff.mp c
  have one := trace.get le less
  rw [List.get_eq_getElem,List.get_eq_getElem,first,second] at one
  obtain ⟨v,ctx,atV,atPlace,used,_,step,preserved⟩ := placed_at _ _ one
  have on_schedule : j.1 ∈ k.order := by
    have mem : j.1 ∈ (phasesOf k.order).map Prod.fst := List.mem_map_of_mem (List.mem_of_getElem? a)
    rwa [phasesOf,read_order] at mem
  have copy := perm.mem_iff.mp on_schedule
  obtain ⟨r,active,given⟩ := List.mem_flatMap.mp copy
  have same := (List.mem_replicate.mp given).2
  have old := (located input ((precise ..).mp src).1).2
  have exact_copy : j.1 ∈ copies f ss := same.symm ▸ active
  refine ⟨(seen law ..).mp exact_copy,_,_,?_,atPlace,used.trans old,step,preserved⟩
  change ((authentic b.val).map Subtype.val)[j.2]? = some v.val
  rw [List.getElem?_map,atV];rfl

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
