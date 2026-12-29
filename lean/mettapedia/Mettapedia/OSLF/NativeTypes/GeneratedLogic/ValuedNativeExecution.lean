module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ValuedNative
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ThresholdMachine

/-!
# Comparing native finite evaluation with the compiled threshold machine

The model is the original finite native structure. Rows for a graded
modality enumerate lists of mutually distinct targets according to its
own equality. The generic Boolean machine then decides the translated
question. At any nonbottom threshold this agrees with the existing
native finite evaluator on the entire indicated fragment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued

universe u v w z a b

namespace Native

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Coordination

variable {X : Type z} {V : Type a} {n : ℕ}

variable (F : FiniteStructure X)

def targets : Region → X → X → Bool
  | .along d l,x,y => F.stepIn d x l y
  | .single k,x,y => F.single x k y
  | .body,x,y => F.body x y
  | .multi m,x,y => F.multiBody x m y
  | .sort t,_,y => F.typed y t

theorem targets_iff (r : Region) (x y : X) :
    targets F r x y = true ↔ y ∈ r.targets F.native x := by
  cases r with
  | along d => cases d <;> rfl
  | _ => rfl

def groups : Label → X → List (List X)
  | .region r,x => [F.elements.filter (targets F r x)]
  | .graded k d l,x =>
    (Listed.lists F.elements k).filter (fun row =>
      decide (row.Pairwise fun y z => F.same y z = false) && row.all (F.stepIn d x l))

theorem groups_exact : family (groups F) = frame F.native := by
  funext l x
  ext c
  change (∃ row ∈ groups F l x, c = {y | y ∈ row}) ↔ c ∈ frame F.native l x
  cases l with
  | region r =>
    have eq : {y | y ∈ F.elements.filter (targets F r x)} = r.targets F.native x := by
      ext y
      simp [F.complete,targets_iff]
    simp only [groups,List.mem_singleton,exists_eq_left,eq,frame,Set.mem_singleton_iff]
  | graded k d l =>
    simp only [groups,List.mem_filter,Listed.mem_lists F.elements F.complete,Bool.and_eq_true,
      decide_eq_true_eq,List.all_eq_true,F.stepIn_iff,frame,Set.mem_ofPred_eq]
    apply exists_congr
    intro row
    simp [FiniteStructure.native,and_assoc]

def tests [LE V] [BoundedOrder V] (a : Bool × Test) (x : X) : V :=
  if F.check (a.2.read a.1) x then ⊤ else ⊥

theorem tests_eq [CompleteLattice V] :
    tests (V := V) F = observations F.native := by
  funext a x
  unfold tests observations crisp
  have eq := (F.check_iff (a.2.read a.1) x).trans (test_iff _ _ _ _)
  by_cases yes : F.check (a.2.read a.1) x = true
  · rw [ite_eq_left yes,ite_eq_left (eq.mp yes)]
  · rw [ite_eq_right yes,ite_eq_right (mt eq.mpr yes)]

variable [DecidableEq X] [DecidableEq V]

def run [Lattice V] [BoundedOrder V] [DecidableLE V] (values : List V) (q : Query 0) (x : X) (t : V) :
    Bool :=
  (load F.elements values (groups F) (tests F)).run
    (translate (table values) q.program) Fin.elim0 x t

variable [CompleteLattice V] [DecidableLE V] {values : List V} {t : V}

theorem run_iff (cover : ∀ v, v ∈ values) (positive : t ≠ ⊥) (q : Query 0) (x : X) :
    run F values q x t = true ↔ F.native.sat Env.closed q.formula x := by
  have eq := execute F.complete cover (groups F) (tests F) q.program (encode Env.closed) x t
  have empty : inputBits (encode (V := V) (X := X) Env.closed) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [empty,groups_exact,tests_eq] at eq
  unfold run
  rw [tests_eq]
  exact eq.trans (at_nonbottom F.native _ positive q x)

theorem run_eq_check (cover : ∀ v, v ∈ values) (positive : t ≠ ⊥) (q : Query 0) (x : X) :
    run F values q x t = F.check q.formula x :=
  Bool.eq_iff_iff.mpr ((run_iff F cover positive q x).trans (F.check_iff _ _).symm)

end Native
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Valued
