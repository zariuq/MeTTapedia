module

public import Mettapedia.GSLT.Core.IndOperational
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Realization can lose a distinction between maps

A process carries an identifier and a counter. It may add either one
or two to the counter at each step. The stage maps identify larger
and larger finite initial segments of the identifiers. All maps lift
every outgoing step.

Keeping the identifier and resetting it to zero are different maps of
ind-objects. Their actions on the realized operational systems agree:
each individual identifier is eventually reset, though there is no
single stage where all identifiers have been reset.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndDistinction

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.IndexedOperational
open OperationalColimits (inject transport transport_inject term_from_stage inject_along)

def step (x y : ℕ × ℕ) := y.1 = x.1 ∧ (y.2 = x.2+1 ∨ y.2 = x.2+2)
def counter : CoveredTheory := ⟨equalityGSLT (ℕ × ℕ) step⟩

def change (f : ℕ → ℕ) : counter ⟶ counter where
  mapTerm x := (f x.1,x.2)
  mapEquiv h := congrArg (fun x : ℕ × ℕ => (f x.1,x.2)) h
  cover := {
    mapStep := by
      intro x y h
      exact ⟨congrArg f h.1,h.2⟩
    liftStep := by
      intro x y h
      exact ⟨(x.1,y.2),⟨rfl,h.2⟩,Prod.ext h.1.symm rfl⟩ }

def forgetBefore (i j value : ℕ) := if i = j ∨ j ≤ value then value else 0

theorem comp {i j k : ℕ} (a : i ≤ j) (b : j ≤ k) (v : ℕ) :
    forgetBefore i k v = forgetBefore j k (forgetBefore i j v) := by
  unfold forgetBefore
  split_ifs <;> omega

def chain : ℕ ⥤ CoveredTheory where
  obj _ := counter
  map {i j} _ := change (forgetBefore i j)
  map_id i := by
    refine CoveredTranslation.ext (funext fun x => ?_)
    exact Prod.ext (show forgetBefore i i x.1 = x.1 from by simp [forgetBefore]) rfl
  map_comp f g := CoveredTranslation.ext (funext fun x => Prod.ext (comp (leOfHom f) (leOfHom g) x.1) rfl)

abbrev X : IndDiagram CoveredTheory where
  I := ℕ
  F := (Functor.const ℕ).obj counter

abbrev Y : IndDiagram CoveredTheory where
  I := ℕ
  F := chain

def initial (h : ℕ → ℕ) : IndDiagram.Family X Y where
  stage _ := 0
  leg _ := change h
  commutes _ := ⟨0,𝟙 _,𝟙 _,CoveredTranslation.ext rfl⟩

def keep := initial id
def reset := initial (fun _ => 0)

noncomputable section

theorem each_finite_batch (xs : Finset (ℕ × ℕ)) :
    ∃ n, ∃ route : (0 : ℕ) ⟶ n, ∀ x ∈ xs,
      (change id ≫ chain.map route).mapTerm x =
        (change (fun _ => 0) ≫ chain.map route).mapTerm x := by
  let k := xs.sup Prod.fst
  refine ⟨k+1,homOfLE (Nat.zero_le _),fun x inside => ?_⟩
  have within : x.1 < k+1 := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) inside)
  change (forgetBefore 0 (k+1) x.1,x.2) = (forgetBefore 0 (k+1) 0,x.2)
  simp [forgetBefore,not_le_of_gt within]

theorem different : keep.hom ≠ reset.hom := by
  intro same
  obtain ⟨k,s,t,h⟩ := (IndDiagram.Family.hom_eq keep reset).mp same 0
  change change id ≫ change (forgetBefore 0 k) =
    change (fun _ => 0) ≫ change (forgetBefore 0 k) at h
  have wrong := congrArg (fun f : counter ⟶ counter => (f.mapTerm (k+1,0)).1) h
  change forgetBefore 0 k (k+1) = forgetBefore 0 k 0 at wrong
  unfold forgetBefore at wrong
  split_ifs at wrong <;> omega

theorem same_realization :
    transport forgetCoverage keep.hom = transport forgetCoverage reset.hom := by
  refine OperationalTranslation.ext (funext fun x => ?_)
  obtain ⟨i,p,rfl⟩ := term_from_stage (X.F ⋙ forgetCoverage) x
  rw [transport_inject forgetCoverage (keep.rep i),transport_inject forgetCoverage (reset.rep i)]
  let v : ℕ × ℕ := p
  let leg : (0 : ℕ) ⟶ v.1+1 := homOfLE (Nat.zero_le _)
  let D := Y.F ⋙ forgetCoverage
  change inject D 0 v = inject D 0 (0,v.2)
  rw [inject_along D leg v,inject_along D leg (0,v.2)]
  apply congrArg (inject D (v.1+1))
  change (forgetBefore 0 (v.1+1) v.1,v.2) = (forgetBefore 0 (v.1+1) 0,v.2)
  simp [forgetBefore]

#print axioms each_finite_batch
#print axioms different
#print axioms same_realization

end
end Mettapedia.Validation.GSLT.IndDistinction
