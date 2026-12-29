module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameTrial
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Which observation tells these receipts apart?

One endpoint pair, six event histories and twelve receipts. Each
successful history has four commitments. Changing the allocation
of two interchangeable guards keeps the event history intact.
Changing the order of the two readers changes it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Panel

open Ordered.Split (earlier later)
open Prefixes Independent
open Online (Output)
open Editors (sourceGuide targetGuide)
open Origin (Position Request)

abbrev Result := Output (A := earlier) (B := later) translate job

def observe (b : Result) := (word b.val).map fun e => e.place.flatMap Origin.indices

theorem observed {k : Request} {b : Result} (y : (k,b) ∈ output) :
    observe b = k.order := by
  have seen : (k,observe b) ∈ tracks := List.mem_map.mpr ⟨_,y,rfl⟩
  rw [schedule_test] at seen
  obtain ⟨r,_,same⟩ := List.mem_map.mp seen
  obtain ⟨rfl,h⟩ := Prod.mk.inj same
  exact h.symm

theorem answers (k : Request) :
    (∃ b, (k,b) ∈ output) ↔ (k.choice = 0 ∨ k.choice = 2) ∧ k.order ∈ schedules := by
  have h : (∃ b, (k,b) ∈ output) ↔ k ∈ output.map Prod.fst := by
    refine ⟨fun ⟨b,hit⟩ => List.mem_map.mpr ⟨_,hit,rfl⟩,?_⟩
    rintro hit
    obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp hit
    change a = k at eq
    exact ⟨b,eq ▸ mem⟩
  rw [h,reached]
  cases k
  simp [expected,eq_comm,and_comm,and_or_left]

theorem four {k : Request} {b : Result} (y : (k,b) ∈ output) :
    b.val.pathLength _ = 4 := by
  have h : k.order ∈ schedules := ((answers k).mp ⟨b,y⟩).2
  have count : ∀ s ∈ schedules, s.length = 4 := by decide
  have eq := congrArg List.length (observed y)
  erw [observe,List.length_map,word,List.length_map,sites_length] at eq
  exact eq.trans (count _ h)

theorem allocated :
    Menu.atIndex options (Origin.inner job) 0 = Menu.atIndex options (Origin.inner job) 2 := by
  kernel_reflexivity

theorem identical {s t : Request} {b c : Result}
    (l : (s,b) ∈ output) (r : (t,c) ∈ output) : b = c ↔ s.order = t.order := by
  constructor
  · rintro rfl
    exact (observed l).symm.trans (observed r)
  · intro order
    have heads :
        Menu.atIndex options (Origin.inner job) s.choice =
        Menu.atIndex options (Origin.inner job) t.choice := by
      rcases ((answers _).mp ⟨_,l⟩).1 with a|a <;>
        rcases ((answers _).mp ⟨_,r⟩).1 with d|d <;> rw [a,d] <;> simp only [allocated]
    have first := (Origin.issues ..).mp l
    have last := (Origin.issues ..).mp r
    erw [Origin.execute,heads,order] at first
    exact Option.some.inj (first.symm.trans last)

theorem controls :
    (¬∃ b, (⟨1,[lead,lead,alternate,alternate]⟩,b) ∈ output) ∧
    (¬∃ b, (⟨0,[lead,lead]⟩,b) ∈ output) ∧
    (¬∃ b, (⟨0,[lead,lead,lead,alternate]⟩,b) ∈ output) ∧
    (¬∃ b, (⟨0,[lead,alternate,[0,0,1],alternate]⟩,b) ∈ output) := by
  simp only [answers]
  decide

end Panel

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
