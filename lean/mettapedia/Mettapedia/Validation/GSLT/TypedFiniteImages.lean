module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIdentification
public import Mettapedia.Validation.GSLT.TypedProofDistinction

/-!
# Infinite stages and infinitely many surviving proof occurrences

Each stage has a copy of one actual checked proof at each natural
number. Moving beyond stage n keeps names through n and sends every
larger name to n. No stage is finite and the colimit still has
infinitely many distinct occurrences. Yet each stage has finite
image, so all formal maps are recovered.

The constant diagram on the very same family has no presentation
by finite proof tables, even up to isomorphism of ind-objects.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedFiniteImages

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages (Stage)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
open Fragments (FiniteImages RepresentableByTables)
open TypedProofDistinction (before copies label renumber display)

variable {A : Stage} (r : Record A)

def cap (i j n : Nat) := if i = j then n else min i n

theorem compose {i j k : Nat} (left : i ≤ j) (right : j ≤ k) (p : Nat) :
    cap i k p = cap j k (cap i j p) := by
  unfold cap
  split_ifs <;> omega

abbrev growth : IndDiagram Family where
  I := ℕ
  F := {
    obj := fun _ => copies r
    map := fun {i j} _ => renumber r (cap i j)
    map_id := fun _ => Arrow.ext (funext fun _ => Subtype.ext (ite_eq_left rfl))
    map_comp := fun a b => Arrow.ext (funext fun p =>
      Subtype.ext (compose (leOfHom a) (leOfHom b) p.val)) }

def tables : Fragments (growth r) := ⟨fun _ => display r⟩

theorem infinite_stage (i : (growth r).I) : Infinite ((growth r).F.obj i).Original :=
  Infinite.of_injective (label r) (fun _ _ h => congrArg Subtype.val h)

theorem finite_images : FiniteImages (growth r) := by
  intro i
  have within : (Set.range (cap i (i+1))).Finite := by
    refine (Set.finite_Iic i).subset ?_
    rintro _ ⟨p,rfl⟩
    exact show cap i (i+1) p ≤ i from by simp [cap]
  refine ⟨i+1,homOfLE (Nat.le_succ i),(within.image (label r)).subset ?_⟩
  rintro _ ⟨p,rfl⟩
  exact ⟨_,⟨p.val,rfl⟩,rfl⟩

noncomputable section

def enter (i : Nat) :=
  (tables r).recovers.proofs.symm (replay.atStage (growth r) i ((copies r).issued (label r i)))

theorem independent : Function.Injective (enter r) := by
  intro i j eq
  have same := (tables r).recovers.proofs.symm.injective eq
  obtain ⟨k,_,_,coincide⟩ := (replay.equal_iff (growth r) _ _).mp same
  have agreed := congrArg (fun p : (copies r).Replay => p.val) coincide
  change cap i k i = cap j k j at agreed
  simpa [cap] using agreed

theorem infinite_result : Infinite (Table.events.Event (tables r).diagram) :=
  Infinite.of_injective _ (independent r)

theorem all_maps {Y : IndDiagram Family} (E : Fragments Y) :
    Function.Bijective ((tables r).compile E) :=
  (tables r).compile_bijective E (finite_images r)

theorem cannot_present : ¬ RepresentableByTables (before r) := by
  intro representation
  have finite := (TypedProofDistinction.source r).finite_iff_representable.mpr representation
  exact TypedProofDistinction.distinct r
    ((TypedProofDistinction.source r).compile_bijective
      (TypedProofDistinction.target r) finite |>.injective (TypedProofDistinction.indistinguishable r))

#print axioms infinite_stage
#print axioms finite_images
#print axioms infinite_result
#print axioms all_maps
#print axioms cannot_present

end
end Mettapedia.Validation.GSLT.TypedFiniteImages
