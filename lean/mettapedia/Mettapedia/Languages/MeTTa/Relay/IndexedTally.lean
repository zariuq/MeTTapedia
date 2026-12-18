module

public import Mettapedia.TypeTheory.IndexedPolynomialReconstruction

/-!
# Sensor tallies with one or several starting labels

Use a natural number at each sensor index. A tally has one starting
constructor and the dial has two. Both translations can produce typed
answers at every input. Only the first respects all constructor methods.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.IndexedTally

open Mettapedia.TypeTheory IndexedPolynomial Algebra

universe u v w

inductive Shape (Label : Type v)
  | start (tag : Label)
  | tick

def Position {Label : Type v} : Shape Label → Type
  | .start _ => Empty
  | .tick => Unit

def signature (Label : Type v) : IndexedPolynomial (Type u) (fun A => A) where
  Shape _ _ := Shape Label
  Position := Position
  next {_} {i} _ _ := i

variable {Label : Type v}

def counter (Label : Type v) : Algebra (signature.{u,v} Label) (fun _ _ => Nat) where
  act _ _ layer := match layer with
    | ⟨.start _,_⟩ => 0
    | ⟨.tick,children⟩ => Nat.succ (children ())

def start (A : Type u) (i : A) (tag : Label) : Fix (signature Label) A i :=
  .roll (.start tag) (fun p => nomatch p)

def tick {A : Type u} {i : A} (before : Fix (signature Label) A i) :
    Fix (signature Label) A i :=
  .roll .tick (fun _ => before)

variable {M : ∀ A : Type u, A → Nat → Sort w}
    (tag : Label) (D : Displayed (counter.{u,v} Label) M)

def emptyInputs : Empty → Nat := Empty.elim

/-- Pick one starting method. Its type is the same at every other
start, so this procedure always returns a typed result. -/
def run (A : Type u) (i : A) : (n : Nat) → M A i n
  | 0 => D.act A i (.start tag) emptyInputs (fun p => nomatch p)
  | n+1 => D.act A i .tick (fun _ => n) (fun _ => run A i n)

/-- A state counts the ticks, not the starting label. -/
theorem covers (tag : Label) (A : Type u) (i : A) :
    Function.Surjective (Fix.fold (signature Label) (counter Label).act A i) := by
  intro n
  induction n with
  | zero => exact ⟨start A i tag,rfl⟩
  | succ n ih =>
    obtain ⟨previous,h⟩ := ih
    exact ⟨tick previous,congrArg Nat.succ h⟩

/-- Exactly the equations at zero can obstruct this implementation.
The equation at every successor holds for arbitrary methods. -/
theorem lawful_iff :
    (∃ h : D.Section, h.toFun = run tag D) ↔
      ∀ (A : Type u) (i : A) (other : Label),
        run tag D A i 0 = run other D A i 0 := by
  constructor
  · rintro ⟨h,eq⟩ A i other
    have rule := h.commutes A i (.start other) emptyInputs
    rw [eq] at rule
    refine rule.trans ?_
    apply congrArg (D.act A i (.start other) emptyInputs)
    funext p; nomatch p
  intro common
  refine ⟨⟨run tag D,?_⟩,rfl⟩
  intro A i shape children
  cases shape with
  | start other =>
    refine (common A i other).trans ?_
    have h : children = emptyInputs := by funext p; nomatch p
    subst children
    apply congrArg (D.act A i (.start other) emptyInputs)
    funext p; nomatch p
  | tick => rfl

/-- No other algorithm on the collapsed state can rescue a method
whose starting answers differ. This is a property of the question,
not of the particular choice made by run. -/
theorem answerable_iff (tag : Label) :
    Nonempty D.Section ↔ ∀ (A : Type u) (i : A) (other : Label),
      run tag D A i 0 = run other D A i 0 := by
  constructor
  · rintro ⟨h⟩ A i other
    have computes (k : Label) : h.toFun A i 0 = run k D A i 0 := by
      refine (h.commutes A i (.start k) emptyInputs).trans ?_
      apply congrArg (D.act A i (.start k) emptyInputs)
      funext p; nomatch p
    exact (computes tag).symm.trans (computes other)
  intro exactAtStart
  obtain ⟨s,_⟩ := (lawful_iff tag D).mpr exactAtStart
  exact ⟨s⟩

/-- All labels are forgotten. The represented family supports every
method with its equations precisely if there is only one possible
starting label. -/
theorem faithful_iff (tag : Label) :
    Nonempty (counter.{u,v} Label).reconstruction.Section ↔ Subsingleton Label := by
  constructor
  · intro ok
    constructor
    intro x y
    let A := ULift.{u} Nat
    let i : A := ⟨0⟩
    have h : start A i x = start A i y :=
      (((counter Label).reconstructs_iff_bijective.mp ok A i).1 rfl)
    have same := congrArg (fun t => (Fix.out (signature Label) t).1) h
    change Shape.start x = Shape.start y at same
    exact Shape.start.inj same
  intro single
  apply (answerable_iff (counter Label).reconstruction tag).mpr
  intro A i other
  rw [single.allEq tag other]

/-- Return the measured sensor, count and a path to the requested
sensor. The recursive step uses the previous reading and its path. -/
def reading (Label : Type v) :
    Displayed (counter.{u,v} Label)
      (fun A i _ => Σ actual : A, Nat × PLift (actual = i)) where
  act _ i shape _ ih := match shape with
    | .start _ => ⟨i,0,⟨rfl⟩⟩
    | .tick => ⟨(ih ()).1,(ih ()).2.1 + 1,(ih ()).2.2⟩

theorem reading_exact (A : Type u) (i : A) (n : Nat) :
    run tag (reading Label) A i n = ⟨i,n,⟨rfl⟩⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run]
    change (⟨(run tag (reading Label) A i n).1,_,_⟩ : Σ actual : A, Nat × PLift (actual = i)) = _
    rw [ih]

theorem reading_supported (tag : Label) : Nonempty (reading.{u,v} Label).Section :=
  (answerable_iff _ tag).mpr (by intro A i other; rfl)

def origin : Displayed (counter.{u,v} Label) (fun _ _ _ => Label) where
  act _ _ shape _ ih := match shape with
    | .start id => id
    | .tick => ih ()

theorem dial_cannot_report_start : ¬ Nonempty (origin.{0,0} (Label := Bool)).Section := by
  intro h
  have wrong : false = true := (answerable_iff _ false).mp h Nat 0 true
  contradiction

end Mettapedia.Languages.MeTTa.Relay.IndexedTally
