module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFilteredSearch
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredStageExamples
public meta import Mettapedia.GSLT.Compilation.Correctness.AuthoredFilteredSearch
public meta import Mettapedia.GSLT.Compilation.Correctness.AuthoredStageExamples

/-!
# Changing a language along two parallel interpretations

The receiver may identify terms or add transitions. The two routes
act on all syntax by the same interpretation. Equal action on syntax
alone cannot supply a missing equation of the index category.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Examples

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory
open WalkingParallelPair
open Mettapedia.OSLF.MeTTaIL.Syntax
open IndexedOperational.OperationalColimits (Test)

def support := [zero,one]

theorem full (i : WalkingParallelPair) : i ∈ support.toFinset := by
  cases i <;> simp [support]

theorem supported : (parallel true).Inside support.toFinset [0,1] := by
  intro n hn
  simp at hn
  rcases hn with rfl | rfl <;> exact ⟨_,rfl,full _,full _⟩

/- The diagonal at eight assigns the first leg the word [0], the
second leg the empty word and one equation edit to the second square. -/
#guard ((parallel true).visit support (by decide) [0,1] 8).isSome
#guard ((parallel false).visit support (by decide) [0,1] 8).isNone
#guard ((parallel true).visit support (by decide) [0,2] 8).isNone
#guard ((parallel true).visit [zero] (by decide) [0] 8).isNone

theorem no_cone (rank : Nat) :
    (parallel false).visit support (by decide) [0,1] rank = none := by
  cases found : (parallel false).visit support (by decide) [0,1] rank with
  | none => rfl
  | some p =>
    obtain ⟨k,r⟩ := p
    obtain ⟨_,w,ready,commutes⟩ := ((parallel false).visit_iff _ _ _ _ _).mp ⟨_,found⟩
    apply False.elim
    apply apart
    intro _ _ _
    refine ⟨k,w,fun i _ => ⟨r i (full i),ready i (full i)⟩,?_⟩
    intro n _ e h
    have mem : n ∈ [0,1] := by
      rcases n with _ | _ | n
      · simp
      · simp
      · contradiction
    exact commutes n mem e h

variable {A B : Language} (f : A ⟶ B) (plans : ∀ i, (data ((parallelPair f f).obj i)).Guide)
  {V : Type} {m : Nat} (origin : V → WalkingParallelPair)
  (terms : V → Pattern) (before after : Fin m → V) (query : Fin m → Test)

def receive : WalkingParallelPair → Pattern → Pattern
  | .zero => f.hom.mapTerm
  | .one => id

theorem action (i : WalkingParallelPair) (r : i ⟶ one) (x : Pattern) :
    ((parallelPair f f).map r).hom.mapTerm x = receive f i x := by
  cases r <;> rfl

/-- Source and receiver endpoints may be mixed freely. Every one of
the five tests is interpreted on the images in the actual receiver. -/
theorem parallel_search :
    (∃ n, Network.search (parallel true) (parallelPair f f) plans support (by decide) [0,1]
      origin (fun v => full (origin v)) terms before after query n = true) ↔
    ∀ e, (query e).holds (data B).source
      (receive f (origin (before e)) (terms (before e)))
      (receive f (origin (after e)) (terms (after e))) := by
  rw [Network.search_iff]
  constructor
  · rintro ⟨_,k,w,r,_,run⟩
    have tip : k = one := by
      have edge := r one (full one)
      cases edge
      rfl
    subst k
    have holds := ((data B).one_program _ _ _).mpr run
    simpa only [action] using holds
  · intro holds
    obtain ⟨k,w,reach,commutes⟩ := joined _ _ supported
    have tip : k = one := by
      obtain ⟨edge,_⟩ := reach one (full one)
      cases edge
      rfl
    subst k
    choose legs ready using reach
    refine ⟨supported,one,w,legs,⟨ready,commutes⟩,?_⟩
    apply ((data B).one_program _ _ _).mp
    simpa only [action] using holds

/-- Ordinary name equality may arise for the first time in the receiver. -/
theorem identify_iff (x y : Pattern) :
    (∃ n, Network.search (parallel true) (parallelPair f f) plans support (by decide) [0,1]
      (fun _ : Bool => zero) (fun _ => full zero) (fun b => if b then y else x)
      (fun _ : Fin 1 => false) (fun _ => true) (fun _ => .same) n = true) ↔
    f.hom.mapTerm x = f.hom.mapTerm y := by
  rw [parallel_search]
  exact ⟨fun h => h 0,fun h _ => h⟩

#print axioms no_cone
#print axioms parallel_search
#print axioms identify_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Examples
