module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofListings
public import Mettapedia.CategoryTheory.EffectiveComparison

/-!
# Maps out of a growing family of finite proof tables

At stage n there are n distinct positions for one checked proof.
The target always has two. A map selects one of the two targets
independently at each source position. The maps of ind-objects
are therefore in bijection with binary sequences.

Each finite leg has an explicit specification checked by the
ordinary reader. Even for a family whose bits are primitive
recursive, equality on the entire source need not be recursively
enumerable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedProofSequences

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.DelayedDiagram (signal signal_iff signal_effective)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
open Roots (Record Interpretation)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Table
  (Object value Support spelling read read_iff)

variable {A : Stage} (r : Record A)

def copies (n : Nat) : Object := ⟨A,n,fun _ => r⟩

def assign {n m : Nat} (slots : Fin n → Fin m) : copies r n ⟶ copies r m :=
  InducedCategory.homMk {
    pick := fun x => (copies r m).position (slots x.val)
    valid := ⟨Interpretation.identity,fun _ => Interpretation.ident r.valid⟩ }

theorem submitted {n m : Nat} (slots : Fin n → Fin m) :
    ∃ h : Support (assign r slots),
      read (copies r n) (copies r m) (spelling (assign r slots) Interpretation.identity) 0 =
        some ⟨assign r slots,h⟩ :=
  (read_iff ..).mpr (fun _ => Interpretation.ident r.valid)

abbrev source : IndDiagram Object where
  I := ℕ
  F := {
    obj := copies r
    map := fun f => assign r (Fin.castLE (leOfHom f))
    map_id := fun _ => InducedCategory.hom_ext
      (Roots.Arrow.ext rfl)
    map_comp := fun _ _ => InducedCategory.hom_ext
      (Roots.Arrow.ext rfl) }

abbrev target : IndDiagram Object where
  I := ℕ
  F := (Functor.const ℕ).obj (copies r 2)

def digit (b : Bool) : Fin 2 := if b then 1 else 0
def bit (p : Fin 2) := decide (p.val = 1)

theorem left (b : Bool) : bit (digit b) = b := by cases b <;> rfl
theorem right (p : Fin 2) : digit (bit p) = p := by
  apply Fin.ext
  by_cases h : p.val = 1
  · simp [digit,bit,h]
  · have zero : p.val = 0 := by omega
    simp [digit,bit,zero]

def send (x : Nat → Bool) : IndDiagram.Family (source r) (target r) where
  stage _ := 0
  leg n := assign r (fun i : Fin n => digit (x i.val))
  commutes _ := ⟨0,𝟙 _,𝟙 _,InducedCategory.hom_ext
    (Roots.Arrow.ext rfl)⟩

noncomputable section

abbrev Map (r : Record A) := (source r).value ⟶ (target r).value

def prefixAt (f : Map r) (n : Nat) : copies r n ⟶ copies r 2 :=
  (IndDiagram.Family.ofHom f).leg n

theorem prefix_iff (f : Map r) (n t : Nat) (a : copies r n ⟶ copies r 2) :
    IndDiagram.Represents f n t a ↔ a = prefixAt r f n := by
  refine ((IndDiagram.Family.ofHom_rep f n).iff a).trans ?_
  constructor
  · rintro ⟨_,_,_,same⟩
    exact same
  · rintro rfl
    exact ⟨_,homOfLE (le_max_left t ((IndDiagram.Family.ofHom f).stage n)),
      homOfLE (le_max_right ..),rfl⟩

def bits (f : Map r) (i : Nat) :=
  bit (value (prefixAt r f (i+1)) (Fin.last i))

theorem bits_send (x : Nat → Bool) : bits r (send r x).hom = x := by
  funext i
  have eq := (prefix_iff r _ _ _ _).mp ((send r x).rep (i+1))
  unfold bits
  erw [← eq]
  exact left _

theorem value_at (f : Map r) (n : Nat) (i : Fin n) :
    value (prefixAt r f n) i = digit (bits r f i.val) := by
  let route : i.val + 1 ⟶ n := homOfLE i.isLt
  obtain ⟨_,_,_,same⟩ := (IndDiagram.Family.ofHom f).commutes route
  have eq := congrArg (fun g : copies r (i.val+1) ⟶ copies r 2 => value g (Fin.last i.val)) same
  exact eq.trans (right _).symm

theorem send_bits (f : Map r) : (send r (bits r f)).hom = f := by
  apply (IndDiagram.Family.hom_eq_iff _ _).mpr
  intro n
  apply (prefix_iff r _ _ _ _).mpr
  apply InducedCategory.hom_ext
  apply Roots.Arrow.ext
  funext i
  exact Subtype.ext (value_at r f n i.val).symm

def sequences : (Nat → Bool) ≃ Map r where
  toFun x := (send r x).hom
  invFun := bits r
  left_inv := bits_send r
  right_inv := send_bits r

theorem omitted (list : Nat → Option (Map r)) :
    ∃ f : Map r, ∀ k, list k ≠ some f := by
  let x := fun k => !((list k).any fun f => bits r f k)
  refine ⟨(send r x).hom,fun k h => ?_⟩
  have bad : x k = !(x k) := by
    conv_lhs => unfold x
    rw [h,Option.any_some,bits_send]
  cases eq : x k <;> rw [eq] at bad <;> contradiction

theorem finite_comparison (S : Finset Nat) :
    ∃ x y : Nat → Bool, (∀ n ∈ S, (send r x).leg n = (send r y).leg n) ∧
      (send r x).hom ≠ (send r y).hom := by
  let bound := S.sup id
  let late := fun k : Nat => decide (k = bound)
  refine ⟨late,fun _ => false,?_,(sequences r).injective.ne ?_⟩
  · intro n here
    apply InducedCategory.hom_ext
    apply Roots.Arrow.ext
    funext p
    have small : (p.val : Fin n).val < bound :=
      lt_of_lt_of_le p.val.isLt (Finset.le_sup (f := id) here)
    exact Subtype.ext (congrArg digit (decide_eq_false (Nat.ne_of_lt small)))
  · intro same
    have impossible := congrFun same bound
    simp [late] at impossible

theorem finite_query :
    Primrec fun p : Nat.Partrec.Code × Nat =>
      bit (value ((send r (signal p.1)).leg (p.2+1)) (Fin.last p.2)) :=
  signal_effective.of_eq (fun _ => (left _).symm)

def agrees (c : Nat.Partrec.Code) :=
  (send r (signal c)).hom = (send r (fun _ => false)).hom

theorem agrees_iff (c : Nat.Partrec.Code) : agrees r c ↔ ¬ (c.eval 0).Dom := by
  have same : agrees r c ↔ signal c = fun _ => false := (sequences r).injective.eq_iff
  rw [same,← signal_iff]
  exact ⟨fun h ⟨k,yes⟩ => Bool.false_ne_true ((congrFun h k).symm.trans yes),
    fun no => funext fun k => Bool.eq_false_iff.mpr (fun yes => no ⟨k,yes⟩)⟩

theorem boundary :
    REPred (fun c => ¬ agrees r c) ∧ ¬ REPred (agrees r) :=
  ⟨(ComputablePred.halting_problem_re 0).of_eq (fun c => by rw [agrees_iff];exact not_not.symm),
    fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq (agrees_iff r))⟩

#print axioms submitted
#print axioms sequences
#print axioms omitted
#print axioms finite_comparison
#print axioms finite_query
#print axioms boundary

end
end Mettapedia.Validation.GSLT.TypedProofSequences
