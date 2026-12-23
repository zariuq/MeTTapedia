module

public import Mettapedia.GSLT.Control.OpeningSamples

/-!
# Finite opening tests at a selected binder

A step under the selected names is checked separately. For an
ordinary fresh opening it discharges the whole cofinite premise.
If the names meet the support, the remaining shapes are tested.
This handles mixed tuples without changing any recorded name.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control

open Mettapedia.OSLF.MeTTaIL Syntax
open Substitution (freeVars)
open Mettapedia.GSLT.LanguageDef.NamedFreeContext (openNames)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address Selector Take Cut Segment partOf restOf)

namespace OpeningOrbits

variable {F : FrameSet} {root : Pattern → Pattern → Prop}
    {literals : Names} {x y : Pattern} {a : Address}

def hasStep (F : FrameSet) (root : Pattern → Pattern → Prop)
    (x : Pattern) (a : Address) (y : Pattern) (xs : Names) :=
  FramedAt F root (openNames 0 xs x) a (openNames 0 xs y)

open Mettapedia.GSLT.LanguageDef.Pattern (renameFVars)
open SelectedOpening (outside)

theorem stable (places : F.Equivariant) (steps : SupportedBy literals root) :
    Stable (outside literals x y) (hasStep F root x a y) := by
  intro u v left right names ok
  simp only [outside,List.mem_append,not_or] at left right
  have move := framedAt_swap_of places (steps u v left.1 right.1) ok
  rw [renameFVars_openNames,renameFVars_openNames] at move
  have before : renameFVars (swapName u v) x = x :=
    renameFVars_fresh _ _ fun _ mem =>
      swapName_of_ne (fun h => left.2.1 (h ▸ mem)) (fun h => right.2.1 (h ▸ mem))
  have after : renameFVars (swapName u v) y = y :=
    renameFVars_fresh _ _ fun _ mem =>
      swapName_of_ne (fun h => left.2.2 (h ▸ mem)) (fun h => right.2.2 (h ▸ mem))
  rw [before,after] at move
  exact move

def needed (fixed names : Names) :=
  if ∀ s ∈ names, s ∉ fixed then [] else samples fixed names

theorem none_needed {fixed names : Names} (ok : ∀ s ∈ names, s ∉ fixed) :
    needed fixed names = [] := by rw [needed,ite_eq_left ok]

theorem exact_at (places : F.Equivariant) (steps : SupportedBy literals root)
    {names : Names} (distinct : names.Nodup) (seen : hasStep F root x a y names) :
    Cofinite names (hasStep F root x a y) ↔
      ∀ xs ∈ needed (outside literals x y) names, hasStep F root x a y xs := by
  have closed := stable (x := x) (y := y) (a := a) places steps
  rw [needed]
  split
  · rename_i clear
    constructor
    · simp
    · intro _
      refine ⟨outside literals x y,clear,fun ys len dy apart => ?_⟩
      exact SelectedOpening.reopen places steps len.symm distinct dy clear apart seen
  exact finite_test closed

structure Task where
  start : Pattern
  place : Address
  finish : Pattern
  deriving DecidableEq

def make (literals names : Names) (x : Pattern) (a : Address) (y : Pattern) :=
  (needed (outside literals x y) names).map fun xs =>
    Task.mk (openNames 0 xs x) a (openNames 0 xs y)

def Ready (F : FrameSet) (root : Pattern → Pattern → Prop) (ts : List Task) :=
  ∀ t ∈ ts, FramedAt F root t.start t.place t.finish

theorem tasks (places : F.Equivariant) (steps : SupportedBy literals root)
    {names : Names} (distinct : names.Nodup) (seen : hasStep F root x a y names) :
    Cofinite names (hasStep F root x a y) ↔ Ready F root (make literals names x a y) := by
  rw [Ready,make,List.forall_mem_map]
  exact exact_at places steps distinct seen

theorem no_tasks {names : Names}
    (clear : ∀ s ∈ names, s ∉ outside literals x y) : make literals names x a y = [] := by
  rw [make,none_needed clear,List.map_nil]

end OpeningOrbits

end Mettapedia.GSLT.Control
