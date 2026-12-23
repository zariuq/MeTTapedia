module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameReplay

/-!
# Requests for a translated firing

A request names a local interpretation and an order of its copies.
Candidate generation depends on the selected source occurrence and
the template action. No receiving endpoint proof is enumerated.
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

structure Request where
  choice : ℕ
  order : Order
  deriving DecidableEq

variable (guide : Stage.Guide A) (m : Menu f) (e : Firing A)

abbrev Phases := Output f (inner e)

def demanded (ss : Context A) (b : Phases (f := f) e) :=
  tickets (copies f ss) (word b.val).length

def routes (ss : Context A) (i : ℕ) : List Request :=
  match Menu.atIndex m (inner e) i with
  | none => []
  | some b => (orders (copies f ss) (word b.val).length).map (Request.mk i)

def candidates : List Request :=
  match source guide e.val with
  | none => []
  | some ss => (Menu.indices m (inner e)).flatMap (routes m e ss)

theorem choices (ss : Context A) (i : ℕ) (k : Request) :
    k ∈ routes m e ss i ↔ ∃ b, Menu.atIndex m (inner e) i = some b ∧
      k.choice = i ∧ k.order.Perm (demanded e ss b) := by
  rw [routes]
  cases h : Menu.atIndex m (inner e) i with
  | none => simp
  | some b =>
    simp only [orders,List.mem_map,permutations,Option.some.injEq]
    cases k
    simp [demanded,eq_comm,and_comm]

theorem member (k : Request) :
    k ∈ candidates guide m e ↔
      ∃ ss b, source guide e.val = some ss ∧ Menu.atIndex m (inner e) k.choice = some b ∧
        k.order.Perm (demanded e ss b) := by
  rw [candidates]
  cases h : source guide e.val with
  | none => simp
  | some ss =>
    simp only [List.mem_flatMap,choices,Option.some.injEq]
    constructor
    · rintro ⟨i,_,b,hit,eq,perm⟩
      exact ⟨ss,b,rfl,by rw [eq];exact hit,perm⟩
    · rintro ⟨_,b,rfl,hit,perm⟩
      exact ⟨_,(Menu.index_iff ..).mpr ⟨_,hit⟩,_,hit,rfl,perm⟩

theorem once_each : (candidates guide m e).Nodup := by
  rw [candidates]
  split
  · exact .nil
  · rename_i ss _
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      unfold routes
      split
      · exact .nil
      · exact (once ..).map (by intro a b eq;exact (Request.mk.inj eq).2)
    · apply (Menu.distinct ..).imp
      intro i j ne k l r
      obtain ⟨_,_,a,_⟩ := (choices ..).mp l
      obtain ⟨_,_,b,_⟩ := (choices ..).mp r
      exact ne (a.symm.trans b)

theorem exact_length {k : Request} {ss : Context A} {b : Phases (f := f) e}
    (order : k.order.Perm (demanded e ss b)) :
    (phasesOf k.order).length = (copies f ss).length * b.val.pathLength _ := by
  rw [length,order.length_eq,demanded,work]
  rw [word,List.length_map,sites_length]

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
