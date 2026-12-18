module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIndObservations
public import Mettapedia.Validation.GSLT.IndDistinction

/-!
# A distinction that no finite set of typed proofs can preserve

Take countably many named occurrences of any one accepted proof.
At stage n the first n names have been identified. Sending all the
names to zero and retaining all the names give distinct ind-morphisms
of the original families. After restriction to finite proof tables
they coincide. Every fixed selection can be identified at a later
stage, even though no stage identifies all the original names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedProofDistinction

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages (Stage)
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots
open IndDistinction (forgetBefore)

variable {A : Stage} (p : Record A)

def copies : Family := ⟨A,ℕ,fun _ => p.data⟩

def display : Display (copies p) := ⟨fun _ => p.context,fun _ => p.states⟩

def label (i : ℕ) : (copies p).Original := ⟨i,p.valid⟩

def renumber (f : ℕ → ℕ) : copies p ⟶ copies p where
  pick x := label p (f x.val)
  valid := ⟨Interpretation.identity,fun _ => Interpretation.ident p.valid⟩

def chain : ℕ ⥤ Family where
  obj _ := copies p
  map {i j} _ := renumber p (forgetBefore i j)
  map_id i := by
    refine Arrow.ext (funext fun x => Subtype.ext ?_)
    exact show forgetBefore i i x.val = x.val from ite_eq_left (Or.inl rfl)
  map_comp u v := Arrow.ext (funext fun x =>
    Subtype.ext (IndDistinction.comp (leOfHom u) (leOfHom v) x.val))

abbrev before : IndDiagram Family where
  I := ℕ
  F := (Functor.const ℕ).obj (copies p)

abbrev after : IndDiagram Family where
  I := ℕ
  F := chain p

def send (f : ℕ → ℕ) : IndDiagram.Family (before p) (after p) where
  stage _ := 0
  leg _ := renumber p f
  commutes _ := ⟨0,𝟙 _,𝟙 _,Arrow.ext rfl⟩

def keep := send p id
def reset := send p (fun _ => 0)

def source : Fragments (before p) := ⟨fun _ => display p⟩
def target : Fragments (after p) := ⟨fun _ => display p⟩

theorem distinct : (keep p).hom ≠ (reset p).hom := by
  intro same
  obtain ⟨k,s,t,h⟩ := (IndDiagram.Family.hom_eq (keep p) (reset p)).mp same 0
  have wrong := congrArg (fun f : copies p ⟶ copies p => (f.pick (label p (k+1))).val) h
  change forgetBefore 0 k (k+1) = forgetBefore 0 k 0 at wrong
  unfold forgetBefore at wrong
  split_ifs at wrong <;> omega

theorem indistinguishable :
    (source p).compile (target p) (keep p).hom =
      (source p).compile (target p) (reset p).hom := by
  apply ((source p).maps_iff (target p) _ _).mpr
  funext e
  obtain ⟨i,x,rfl⟩ := replay.representative (before p) e
  rw [replay.carry_at ((keep p).rep i),replay.carry_at ((reset p).rep i)]
  let n : ℕ := x.val
  let u : (0 : ℕ) ⟶ n+1 := homOfLE (Nat.zero_le _)
  apply (replay.equal_iff _ _ _).mpr
  refine ⟨n+1,u,u,Subtype.ext ?_⟩
  change forgetBefore 0 (n+1) n = forgetBefore 0 (n+1) 0
  simp [forgetBefore]

theorem still_distinct_at_source (i j : Nat) (different : i ≠ j) :
    (display p).issue (label p i) ≠ (display p).issue (label p j) :=
  fun same => different (congrArg Subtype.val ((display p).issue_bijective.injective same))

#print axioms distinct
#print axioms indistinguishable
#print axioms still_distinct_at_source

end Mettapedia.Validation.GSLT.TypedProofDistinction
