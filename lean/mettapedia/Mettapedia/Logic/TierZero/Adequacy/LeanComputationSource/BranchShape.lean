module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchNames

/-!
# Recursive occurrences in the branching declarations

The function domain of a child sees the label and every earlier
child. Its body sees one more label, passed as the child's index.
The underlying constructor type and recursive occurrence use the
same representation, even at repeated targets of the same vertex.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision.ConstructorTelescopes (canonical domains)
open ConstructorFormation (Direct Pattern)
open FamilyReading (Format)
open Lean4Lean (VLevel)

namespace MutualBranches

variable {g : Graph} {i j : Nat} {js : List Nat}

theorem domain_at (levels : Levels) (i k : Nat) (inside : j < g.size) :
    canonical (group g levels) k (child g.key levels i k j) = domain g.key k j := by
  change Expr.forallTel [.bvar k] ((group g levels).typeApp j (k+1) [.bvar 0]) = _
  rw [InductDecl.typeApp,(formers levels inside).2.1,(formers levels inside).1]
  rfl

theorem direct (levels : Levels) (i k : Nat) (inside : ∀ j ∈ js, j < g.size) :
    Direct (group g levels) k (children g.key levels i k js) := by
  induction js generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp inside
    obtain ⟨types,doms⟩ := ih (k+1) rest
    rw [children,Direct,List.map_cons,List.map_cons,domains,domain_at levels i k first,types,doms]
    exact ⟨rfl,rfl⟩

theorem patterns (g : Graph) (levels : Levels) :
    ∀ p ∈ (group g levels).ctors, Pattern (group g levels) p.2 := by
  rintro ⟨i,c⟩ present
  obtain ⟨bound,rfl | rfl⟩ := row_iff.mp present
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · have fit := direct levels i 1 (g.bounded i bound)
    exact ⟨rfl,rfl,congrArg (List.cons _) fit.1,congrArg (List.cons _) fit.2⟩

theorem stated (g : Graph) (levels : Levels) : PublicFormation.Stated (group g levels) := by
  intro ty inBlock
  obtain ⟨i,_,rfl⟩ := member (List.mem_of_mem_take inBlock)
  rfl

theorem features (g : Graph) (levels : Levels) :
    FeatureShape.Header (group g levels) options (group g levels).types
      (options :: List.replicate (g.size-1) options) := by
  have large (ty : InductiveType) : Features.Large (group g levels) ty options := by
    refine ⟨rfl,.inl ?_⟩
    rw [result_level]
    exact (levelNeverZero_iff v).mp rfl
  have all (ts : List InductiveType) :
      FeatureShape.Header (group g levels) options ts (List.replicate ts.length options) := by
    induction ts with
    | nil => exact .nil
    | cons t ts ih =>
      rw [List.length_cons,List.replicate_succ]
      exact .cons ⟨rfl,⟨by nofun,by nofun,by nofun,by nofun,fun _ => large t⟩⟩ ih
  rw [← List.replicate_succ,Nat.sub_add_cancel g.positive,← count g levels]
  exact all _

theorem format (g : Graph) (levels : Levels) :
    Format (request g levels) options (List.replicate (g.size-1) options) :=
  ⟨records g levels,features g levels,stated g levels,patterns g levels⟩

theorem child_scope (levels : Levels) (i k : Nat) (inside : j < g.size) :
    (group g levels).FieldScoped (1+k) (child g.key levels i k j) := by
  constructor
  · change (domain g.key k j).ClosedN (1+k)
    simp only [domain,Expr.ClosedN]
    exact ⟨by omega,⟨trivial,by omega⟩,by omega⟩
  · intro xs n is shape
    cases shape
    refine ⟨by rwa [count],⟨?_,by trivial⟩,?_⟩
    · change k < 1+k
      omega
    · intro a m
      obtain rfl := List.mem_singleton.mp m
      exact Nat.zero_lt_succ _

theorem children_scope (levels : Levels) (i k : Nat) (inside : ∀ j ∈ js, j < g.size) :
    (group g levels).FieldsScoped (1+k) (children g.key levels i k js) := by
  induction js generalizing k with
  | nil => trivial
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp inside
    exact ⟨child_scope levels i k first,ih (k+1) rest⟩

theorem scope (g : Graph) (levels : Levels) : (group g levels).Scoped := by
  have introField (i) : (group g levels).FieldScoped 1 (label levels i) := ⟨Nat.zero_lt_one,by nofun⟩
  refine (format g levels).scoped (public_only g levels) ⟨trivial,trivial⟩ ?_ ?_
  · intro ty mem
    obtain ⟨_,_,rfl⟩ := member mem
    exact ⟨Nat.zero_lt_one,by trivial⟩
  · rintro ⟨i,c⟩ member
    obtain ⟨bound,rfl | rfl⟩ := row_iff.mp member
    · refine ⟨⟨introField i,by trivial⟩,?_⟩
      intro x m
      obtain rfl := List.mem_singleton.mp m
      exact Nat.zero_lt_succ _
    · refine ⟨⟨introField i,children_scope levels i 1 (g.bounded i bound)⟩,?_⟩
      intro x m
      obtain rfl := List.mem_singleton.mp m
      change (g.edges i).length < 1 + (label levels i :: children g.key levels i 1 (g.edges i)).length
      rw [List.length_cons,child_count]
      omega

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
