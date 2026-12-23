module

public import Mettapedia.SetTheory.Hyperuniverse.FiniteParameters

/-!
# Deciding membership between positive symbolic classes

Read the second predicate at the extension of the first. The only
missing bit is whether that extension contains itself. When it has
a finite cover the bit can be read from the candidates. Otherwise
equality to a parameter and membership in a parameter are impossible.
A successful test with the bit provisionally set then gives an actual
member: the unique solution of y = x ∪ {y}. It follows that y = x.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveTests

open AdjoinSelf

def applyFlag (x : Class) (flag : Bool) : Class → Bool
  | .all => true
  | .self => flag
  | .equal p => matchesPoint x p
  | .inside p => inPoint x p
  | .contains p => decideAt p x
  | .both p q => applyFlag x flag p && applyFlag x flag q
  | .either p q => applyFlag x flag p || applyFlag x flag q

theorem flag_exact (x : Class) (flag : Bool)
    (diag : flag = true ↔ member (extension x) (extension x)) (q : Class) :
    applyFlag x flag q = true ↔ member (extension x) (extension q) := by
  induction q with
  | all => simp [applyFlag,mem_extension,formula,realize]
  | self => rw [applyFlag,mem_extension]; exact diag
  | equal a => rw [applyFlag,mem_extension]; exact matchesPoint_iff _ _
  | inside a => rw [applyFlag,mem_extension]; exact inPoint_iff _ _
  | contains a => rw [applyFlag,mem_extension]; exact decideAt_iff _ _
  | both _ _ a b => rw [applyFlag,Bool.and_eq_true,a,b,mem_both]
  | either _ _ a b => rw [applyFlag,Bool.or_eq_true,a,b,mem_either]

theorem supplies (x : Class) (big : member univSet (extension x)) (q : Class)
    (yes : applyFlag x true q = true) :
    member (add (extension x)) (extension q) := by
  induction q with
  | all => exact (mem_extension ..).mpr rfl
  | self => exact (mem_extension ..).mpr (AdjoinSelf.self _)
  | equal a => exact (broad_ne big a ((matchesPoint_iff _ _).mp yes)).elim
  | inside a => exact (broad_outside big a ((inPoint_iff _ _).mp yes)).elim
  | contains a =>
    exact (mem_extension ..).mpr (includes ((decideAt_iff _ _).mp yes))
  | both _ _ a b =>
    rw [applyFlag,Bool.and_eq_true] at yes
    exact (mem_both ..).mpr ⟨a yes.1,b yes.2⟩
  | either _ _ a b =>
    rw [applyFlag,Bool.or_eq_true] at yes
    exact (mem_either ..).mpr (yes.imp a b)

def diagonalTest (x : Class) :=
  match cover x with
  | none => applyFlag x true x
  | some xs => xs.any fun p => decideAt p x && matchesPoint x p

theorem diagonal_exact (x : Class) :
    diagonalTest x = true ↔ member (extension x) (extension x) := by
  unfold diagonalTest
  cases h : cover x with
  | none =>
    constructor
    · intro yes
      have inside := supplies x (uncovered _ h) x yes
      have e := cancel inside
      rwa [e] at inside
    · intro yes
      exact (flag_exact x true (iff_of_true rfl yes) x).mpr yes
  | some xs =>
    simp only [List.any_eq_true,Bool.and_eq_true,decideAt_iff,matchesPoint_iff]
    constructor
    · rintro ⟨p,_,inside,eq⟩
      rw [← eq] at inside
      exact inside
    · intro self
      obtain ⟨p,hp,e⟩ := covered x h _ self
      exact ⟨p,hp,by rw [e]; exact self,e.symm⟩

def decideClass (x q : Class) : Bool := applyFlag x (diagonalTest x) q

theorem decideClass_iff (x q : Class) :
    decideClass x q = true ↔ member (extension x) (extension q) :=
  flag_exact x _ (diagonal_exact x) q

open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations.Controls

/-- Setting the bit unconditionally gives the wrong answer for the
self-members of the singleton of the empty set. -/
theorem finite_flag_counterexample :
    let q : Class := .both .self (.equal empty)
    applyFlag q true q = true ∧ diagonalTest q = false := by
  decide +kernel

theorem symbolic_controls :
    decideClass .self .self = true ∧ decideClass .all .self = true ∧
    decideClass (.equal loop) .self = true ∧ decideClass (.equal empty) .self = false ∧
    decideClass (.contains loop) .self = true ∧ decideClass (.contains empty) .self = false ∧
    decideClass (.both .self (.contains empty)) .self = false := by
  decide +kernel

end Mettapedia.SetTheory.Hyperuniverse.PositiveTests
