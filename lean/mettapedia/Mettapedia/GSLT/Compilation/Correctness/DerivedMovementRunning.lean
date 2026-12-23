module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementRuns

/-!
# Which runs are interpretations of one another?

Each receiving cut is the image of the corresponding sending cut.
When the final word contains arbitrarily many commitments, every
intermediate word in a factorization does too. No fairness assumption
or lower bound on the number emitted by any single cut is needed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Map

variable {X Y Z : Object} (r : Map X Y) (s : Map Y Z)

def runs (x : Run X) (y : Run Y) :=
  (∀ i, y.state i = r.term (x.state i)) ∧ ∀ i, r.along (x.part i) (y.part i)

theorem piece {x : Run X} {y : Run Y} (ok : r.runs x y) (i n : ℕ) :
    r.carries (x.take i n) (y.take i n) := by
  refine ⟨ok.1 _,ok.1 _,?_⟩
  change r.along (x.segment i n) (y.segment i n)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Run.segment,Run.segment]
    exact (r.cut ..).mpr ⟨_,_,ih,ok.2 _,rfl⟩

theorem each {x : Run X} {y : Run Y} :
    r.runs x y ↔ ∀ i n, r.carries (x.take i n) (y.take i n) := by
  refine ⟨r.piece,fun ok => ⟨fun i => (ok i 0).1,fun i => ?_⟩⟩
  have move := (ok i 1).2.2
  exact move

theorem reflects {x : Run X} {y : Run Y} (ok : r.runs x y) (alive : y.Active) : x.Active := by
  intro n
  obtain ⟨i,ge,found⟩ := alive n
  exact ⟨i,ge,fun silent => found (r.silent (ok.2 i) silent)⟩

theorem same_run (x y : Run X) :
    (identity X).runs x y ↔ x = y := by
  constructor
  · intro yes
    have terms : x.state = y.state := funext fun i => (yes.1 i).symm
    have parts : x.part = y.part := funext fun i => ((same ..).mp (yes.2 i)).2.symm
    cases x
    cases y
    cases terms
    cases parts
    rfl
  rintro rfl
  exact ⟨fun _ => rfl,fun i => (same ..).mpr ⟨(x.checked i).2,rfl⟩⟩

theorem compound (x : Run X) (z : Run Z) :
    (r.comp s).runs x z ↔ ∃ y, r.runs x y ∧ s.runs y z := by
  constructor
  · rintro ⟨h,ok⟩
    choose parts left right using fun i => (r.composition s ..).mp (ok i)
    let y : Run Y := ⟨_,parts,fun i => r.run (x.checked i) (left i)⟩
    exact ⟨y,⟨fun _ => rfl,left⟩,h,right⟩
  rintro ⟨y,⟨l,u⟩,⟨m,v⟩⟩
  exact ⟨fun i => (m i).trans (congrArg s.term (l i)),
    fun i => (r.composition s ..).mpr ⟨_,u i,v i⟩⟩

/-- All productive choices are included. A finite experiment can still
stop before it has seen a second firing. -/
def PreservesProgress := ∀ x y, r.runs x y → x.Active → y.Active

theorem progress_comp (first : r.PreservesProgress) (second : s.PreservesProgress) :
    (r.comp s).PreservesProgress := by
  intro x z both alive
  obtain ⟨y,l,m⟩ := (r.compound s ..).mp both
  exact second _ _ m (first _ _ l alive)

theorem progress_identity (X : Object) : (identity X).PreservesProgress := by
  intro x y h alive
  rwa [← (same_run ..).mp h]

end Map

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
