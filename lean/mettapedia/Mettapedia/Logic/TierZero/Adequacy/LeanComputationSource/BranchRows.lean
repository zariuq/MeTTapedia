module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchHeader

/-!
# Typing every constructor of a branching family

An arbitrary list of earlier child types can precede a child field.
The recursive use is at the newest label, while the result uses
the original label beneath every child. This proves all of the local
formation comparisons at any old signature and infers the levels
without consulting the proposed field annotations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory familyJ)
open FamilyReading (binders localCall localField Row)
open Lean4Lean (VLevel)

namespace MutualBranches

variable {g : Graph} {i j : Nat} {js : List Nat}

abbrev height := VLevel.imax u v

theorem child_type (t : Theory) (levels : Levels) (i : Nat) (before : List Expr)
    (target : j < g.size) :
    (familyJ t .safe).HasType 1 (before ++ (binders (group g levels)).reverse)
      (localField (group g levels) before.length (child g.key levels i before.length j)) (.sort height) := by
  let d := group g levels
  let k := before.length
  have shift : (Expr.bvar k).liftN d.ntypes k = .bvar (k + g.size) := by
    rw [Expr.liftN_bvar,ite_eq_right (Nat.lt_irrefl _),count]
  change (familyJ t .safe).HasType 1 (before ++ (binders d).reverse)
    (.forallE ((Expr.bvar k).liftN d.ntypes k) (localCall d j (k+1) [.bvar 0])) (.sort height)
  rw [shift]
  refine Revision.Derives.forallEDF (u := u) (v := v) (.bvar (carrier g levels before)) ?_
  apply call (before := .bvar (k+g.size) :: before) t target (Nat.zero_lt_succ _)
  have read := label_at [] (k+g.size) (before ++ (binders d).reverse)
  rw [List.length_nil,show 0 + 1 + (k+g.size) = k+1+g.size by omega] at read
  exact read

theorem children_typed (t : Theory) (levels : Levels) (inside : i < g.size)
    (before : List Expr) (valid : ∀ j ∈ js, j < g.size) :
    Row t 1 .safe (group g levels) options i [.bvar (before.length + js.length)] (before.length+1)
      ((before ++ [.bvar g.size]) ++ (binders (group g levels)).reverse)
      (children g.key levels i (before.length+1) js) (List.replicate js.length height) := by
  induction js generalizing before with
  | nil =>
    refine .result ?_
    have found := label_at before g.size (binders (group g levels)).reverse
    rw [← List.singleton_append,← List.append_assoc] at found
    have result := call (before := before ++ [.bvar g.size]) (i := before.length) (levels := levels)
      t inside (by simp) (by rwa [List.length_append,List.length_singleton])
    rw [List.length_append,List.length_singleton] at result
    rw [result_level]
    exact result
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp valid
    have entered := child_type t levels i (before ++ [.bvar g.size]) first
    rw [List.length_append,List.length_singleton] at entered
    rw [children,List.length_cons,List.replicate_succ]
    refine .field ⟨param0_wf,param0_wf⟩ entered (.inl ?_) ?_
    · rw [result_level]; decide
    · have more := ih (localField (group g levels) (before.length+1)
        (child g.key levels i (before.length+1) j) :: before) rest
      rw [List.length_cons,Nat.add_right_comm before.length 1 js.length,Nat.add_assoc] at more
      exact more

theorem row (t : Theory) (levels : Levels) (inside : i < g.size) (valid : ∀ j ∈ js, j < g.size) :
    Row t 1 .safe (group g levels) options i [.bvar js.length] 0 (binders (group g levels)).reverse
      (label levels i :: children g.key levels i 1 js) (u :: List.replicate js.length height) := by
  have start : localField (group g levels) 0 (label levels i) = .bvar g.size := by
    change (Expr.bvar 0).liftN (group g levels).ntypes 0 = _
    rw [Expr.liftN_bvar,ite_eq_right (Nat.lt_irrefl _),Nat.zero_add,count]
  refine .field param0_wf ?_ (.inl ?_) ?_
  · rw [start]
    have atLabel := carrier g levels []
    rw [List.length_nil,Nat.zero_add] at atLabel
    exact .bvar atLabel
  · rw [result_level]; decide
  · rw [start]
    have rest := children_typed t levels inside [] valid
    rw [List.length_nil,Nat.zero_add] at rest
    exact rest

theorem uniform (g : Graph) (levels : Levels) :
    FamilyDomains.Uniform 1 (group g levels).resultLevel (group g levels).types := by
  intro ty mem
  obtain ⟨_,_,rfl⟩ := member mem
  change v.WF 1 ∧ v ≈ (group g levels).resultLevel
  rw [result_level]
  exact ⟨param0_wf,rfl⟩

theorem questions (g : Graph) (levels : Levels) (t : Theory) :
    ∀ q ∈ PublicArticle.family (request g levels) options, q.holds t := by
  rw [PublicArticle.family,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,List.forall_mem_map]
  refine ⟨header g levels t,fun _ _ _ => rfl,?_,?_⟩
  · exact uniform g levels
  · rintro ⟨i,c⟩ mem
    obtain ⟨inside,rfl | rfl⟩ := row_iff.mp mem
    · exact ⟨_,row (js := []) t levels inside (by nofun)⟩
    · exact ⟨_,row t levels inside (g.bounded i inside)⟩

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
