module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentFiltered

/-!
# Unbounded iteration of one interpretation

Both the stages and the changing proofs can be read explicitly. Moving
the index forward without changing the displayed proof and expanding
the proof at the same index are two natural maps of the tower.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

namespace Series
variable {L : Language} (r : Program L L)

def iterate : ℕ → Program L L
  | 0 => Program.identity L
  | n+1 => (iterate n).comp r

def atDepth (n : ℕ) := (iterate r n).view

theorem zero : atDepth r 0 = 𝟙 L := Program.view_identity _

theorem succ (n : ℕ) : atDepth r (n+1) = atDepth r n ≫ r.view :=
  Program.view_comp _ _

theorem add (m n : ℕ) : atDepth r (m+n) = atDepth r m ≫ atDepth r n := by
  induction n with
  | zero => rw [Nat.add_zero,zero,Category.comp_id]
  | succ n ih => rw [← Nat.add_assoc,succ,succ,ih,Category.assoc]

theorem commute (m n : ℕ) : atDepth r m ≫ atDepth r n = atDepth r n ≫ atDepth r m := by
  rw [← add,← add,Nat.add_comm]

/-- At each transition run one more round of the reader. A transition
of any finite length can be executed by the iterated program. -/
abbrev tower : IndDiagram Language where
  I := ℕ
  F :=
    { obj := fun _ => L
      map := fun {i j} _ => atDepth r (j-i)
      map_id := fun i => by rw [Nat.sub_self,zero]
      map_comp := by
        intro i j k u v
        have left := leOfHom u
        have right := leOfHom v
        rw [← add,show j-i+(k-j) = k-i by omega] }

theorem local_growth : Local (tower r) :=
  fun {_ _} _ => Program.factors _

def offset (n : ℕ) : Plans (tower r) (tower r) where
  stage i := (i : ℕ) + n
  reader _ := Program.identity L

def expand (n : ℕ) : Plans (tower r) (tower r) where
  stage i := i
  reader _ := iterate r n

theorem expansion (n : ℕ) : (expand r n).Consistent := by
  intro i j u
  refine ⟨j,𝟙 _,u,?_⟩
  have eq : ((tower r).F.map u ≫ (iterate r n).view) ≫ (tower r).F.map (𝟙 j) =
      (iterate r n).view ≫ (tower r).F.map u := by
    rw [(tower r).F.map_id,Category.comp_id]
    exact commute r ((j : ℕ)-i) n
  exact ⟨congrArg Arrow.term eq,fun e q => (congrArg (fun w : L ⟶ L =>
    w.carries (Exchange.unit e) q) eq).to_iff⟩

theorem advance (n : ℕ) : (offset r n).Consistent := by
  intro i j u
  let v : ((i : ℕ)+n) ⟶ (j : ℕ)+n := homOfLE (Nat.add_le_add_right (leOfHom u) _)
  refine ⟨(j : ℕ)+n,𝟙 _,v,?_⟩
  have eq : (atDepth r ((j : ℕ)-i) ≫ (Program.identity L).view) ≫
      atDepth r ((j+n)-(j+n)) =
      (Program.identity L).view ≫ atDepth r ((j+n)-(i+n)) := by
    rw [Nat.sub_self,zero,Nat.add_sub_add_right,Program.view_identity,Category.id_comp,
      Category.comp_id,Category.comp_id]
  exact ⟨congrArg Arrow.term eq,fun e q => (congrArg (fun w : L ⟶ L =>
    w.carries (Exchange.unit e) q) eq).to_iff⟩

end Series

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
