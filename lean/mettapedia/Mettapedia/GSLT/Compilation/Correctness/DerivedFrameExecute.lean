module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameCandidates

/-!
# A local interpretation through a changing higher-order context

The menu at the selected rule supplies its proof blocks. The marked
source context determines exactly which copies must execute. Replaying
a chosen schedule reads each surrounding term at its current value.
Every successful output is a checked nonempty path.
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

variable (input : Stage.Guide A) (target : Stage.Guide B) (proofs : Evidence B)
    (m : Menu f) (e : Firing A)

/-- A receipt can be replayed without generating any alternative
schedule. The comparison uses the full multiset of required visits. -/
def execute (k : Request) : Option (Output f e) := do
  let ss ← source input e.val
  let b ← Menu.atIndex m (inner e) k.choice
  if k.order.Perm (demanded e ss b) then
    run target (openings ss) (authentic b.val) proofs
      (f e.val.start) (f e.val.finish) (phasesOf k.order)
  else none

def Correct (k : Request) (q : Output f e) : Prop :=
  ∃ ss b, source input e.val = some ss ∧ Menu.atIndex m (inner e) k.choice = some b ∧
    k.order.Perm (demanded e ss b) ∧
    List.Forall₂ (Placed target (openings ss) (authentic b.val) proofs)
      (phasesOf k.order) (word q.val)

theorem execute_iff (k : Request) (q : Output f e) :
    execute input target proofs m e k = some q ↔ Correct input target proofs m e k q := by
  constructor
  · intro step
    obtain ⟨ss,src,rest⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨b,hit,ans⟩ := Option.bind_eq_some_iff.mp rest
    refine ⟨ss,b,src,hit,?_⟩
    split at ans
    · exact ⟨by assumption,(run_iff ..).mp ans⟩
    contradiction
  · rintro ⟨ss,b,src,hit,shape,places⟩
    simp only [execute,bind,src,Option.bind_some,hit,ite_eq_left shape]
    exact (run_iff ..).mpr places

theorem candidate {k : Request} {q : Output f e}
    (ok : Correct input target proofs m e k q) : k ∈ candidates input m e := by
  obtain ⟨ss,b,src,found,same,_⟩ := ok
  exact (member ..).mpr ⟨ss,b,src,found,same⟩

def issue : List (Request × Output f e) :=
  (candidates input m e).filterMap fun k =>
    (execute input target proofs m e k).map (fun q => (k,q))

theorem issues (k : Request) (q : Output f e) :
    (k,q) ∈ issue input target proofs m e ↔ execute input target proofs m e k = some q := by
  rw [issue,List.mem_filterMap]
  constructor
  · rintro ⟨t,_,ok⟩
    obtain ⟨y,hit,same⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact hit
  · intro yes
    exact ⟨k,candidate _ _ _ _ _ ((execute_iff ..).mp yes),by rw [yes];rfl⟩

theorem count {k : Request} {q : Output f e}
    (got : (k,q) ∈ issue input target proofs m e) :
    ∃ ss b, source input e.val = some ss ∧ Menu.atIndex m (inner e) k.choice = some b ∧
      q.val.pathLength _ = (copies f ss).length * b.val.pathLength _ := by
  obtain ⟨ss,b,src,hit,shape,edges⟩ := (execute_iff ..).mp ((issues ..).mp got)
  have size := edges.length_eq
  rw [word,List.length_map,sites_length] at size
  exact ⟨_,_,src,hit,size.symm.trans (exact_length _ shape)⟩

def lifted : Menu f := fun u => (candidates input m u).map (execute input target proofs m u)

theorem local_iff (q : Output f e) :
    Menu.permits (lifted input target proofs m) ⟨e,q⟩ ↔
      ∃ k, (k,q) ∈ issue input target proofs m e := by
  change some q ∈ (candidates input m e).map _ ↔ _
  rw [List.mem_map]
  simp only [issues]
  exact ⟨fun ⟨k,_,hit⟩ => ⟨k,hit⟩,fun ⟨k,hit⟩ =>
    ⟨k,candidate _ _ _ _ _ ((execute_iff ..).mp hit),hit⟩⟩

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
