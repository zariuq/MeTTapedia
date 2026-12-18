module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureInterpretations

/-!
# Search over the syntax of one selected stage

Test the outgoing endpoint of each contraction against the declaration
list before extending the path. This permits any intermediate state
over the current signature. Conversion uses exactly the chosen
presentation, including its recursive equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (Alphabet OperationSupport)
open IndexedOperational (OperationalTheory OperationalTranslation)
open PresentedRoutes (ArrowEquality DiagramReader)

open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open IndexedOperational.OperationalColimits (Test)


variable (A : Object)

def select (p : Pattern) : Option (Expression A) :=
  if h : Alphabet.admits (vocabulary A) p then some ⟨p,h⟩ else none

theorem select_iff (p : Pattern) (x : Expression A) : select A p = some x ↔ p = x.val := by
  obtain ⟨x,yes⟩ := x
  constructor
  · intro h
    unfold select at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · contradiction
  · intro h
    subst p
    rw [select,dite_eq_left yes]

private theorem filtering {answers : Nat → List Pattern} {P : Pattern → Prop}
    (exactly : Enumerates answers P) :
    Enumerates (fun n => (answers n).filterMap (select A)) (fun p => P p.val) := by
  have act := exactly.filterMap (select A)
  simpa only [select_iff,exists_eq_right] using act

def convert (x : Expression A) (n : Nat) : List (Expression A) :=
  ((Endpoint.guide (raw A)).convert n x.val).filterMap (select A)

def steps (n : Nat) (x : Expression A) : List (Expression A) :=
  ((Endpoint.guide (raw A)).steps n x.val).filterMap (select A)

def paths (n : Nat) (x : Expression A) := boundedEndpoints (steps A) n x

theorem conversions (x : Expression A) :
    Enumerates (convert A x) ((sourceView A).theory.Equiv x) :=
  filtering A ((Endpoint.guide (raw A)).convert_exact x.val)

theorem contractions (x : Expression A) :
    Enumerates (fun n => steps A n x) ((sourceView A).theory.Step x) :=
  filtering A ((Endpoint.guide (raw A)).steps_exact x.val)

theorem histories (x : Expression A) :
    Enumerates (fun n => paths A n x) ((sourceView A).theory.MultiStep x) := by
  have found := endpoints_enumerate (next := steps A) (step := (sourceView A).theory.Step)
    (contractions A) x
  constructor
  · intro n y mem
    have path := found.sound n y mem
    clear mem
    induction path with
    | refl => exact .refl _
    | tail _ edge ih => exact PathsModulo.snoc ih edge
  · intro y path
    apply found.complete
    exact GSLT.MultiStep.rec (S := (sourceView A).theory)
      (motive := fun s t _ => Relation.ReflTransGen (sourceView A).theory.Step s t)
      (fun _ => .refl) (fun edge _ ih => .head edge ih) path

def answers (n : Nat) (x : Expression A) : Test → List (Expression A)
  | .same => [x]
  | .equivalent => convert A x n
  | .contraction => steps A n x
  | .reach => paths A n x
  | .modulo => (paths A n x).flatMap (fun y => convert A y n)

theorem found (x : Expression A) (test : Test) :
    Enumerates (fun n => answers A n x test) (fun y => test.holds (sourceView A).theory x y) := by
  cases test with
  | same =>
    exact ⟨fun _ _ h => (List.mem_singleton.mp h).symm,
      fun _ h => ⟨0,fun _ _ => List.mem_singleton.mpr (Eq.symm h)⟩⟩
  | equivalent => exact conversions A x
  | contraction => exact contractions A x
  | reach => exact histories A x
  | modulo =>
    exact (histories A x).bind (k := convert A) (post := (sourceView A).theory.Equiv)
      (fun y _ => conversions A y)

variable {m : Nat} (src dst : Fin m → Expression A) (q : Fin m → Test)

def batch (n : Nat) : Bool :=
  (List.finRange m).all fun i => decide (dst i ∈ answers A n (src i) (q i))

theorem atDepth (n : Nat) :
    batch A src dst q n ↔ ∀ i, dst i ∈ answers A n (src i) (q i) := by
  simp [batch]

theorem batch_iff :
    (∃ n, batch A src dst q n) ↔ ∀ i, (q i).holds (sourceView A).theory (src i) (dst i) := by
  constructor
  · rintro ⟨n,h⟩ i
    exact (found A _ _).sound n _ ((atDepth _ _ _ _ n).mp h i)
  · intro yes
    choose bounds enough using fun i => (found A _ _).complete _ (yes i)
    refine ⟨Finset.univ.sup bounds,(atDepth _ _ _ _ _).mpr ?_⟩
    exact fun i => enough i _ (Finset.le_sup (f := bounds) (Finset.mem_univ _))

theorem compiled :
    (∃ n, batch A src dst q n) ↔ ∀ i, (q i).holds (targetView A).theory (src i) (dst i) := by
  refine (batch_iff A src dst q).trans ?_
  exact forall_congr' fun i =>
    ⟨(q i).carry (agreement A).hom,(q i).carry (agreement A).inv⟩

#print axioms found
#print axioms compiled

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
