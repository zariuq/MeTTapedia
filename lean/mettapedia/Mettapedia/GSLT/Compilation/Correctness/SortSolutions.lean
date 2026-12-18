module

public import Mettapedia.GSLT.Compilation.Correctness.SortEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
meta import Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

/-!
# Enumerating solutions of a system of sort equations

A closed component of a most general unifier determines its argument
at every solution. An open component can be specialized by adding one
equation and solving the smaller choice problem. The specialization
is shared by all later uses. A contradiction has no successors.

Every tuple returned by the procedure solves the original constraints.
Conversely a stock containing all the components of a solution suffices
to reach it. This allows different witnesses at different stages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SortEnumeration

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open FamilyFormation (Solved)
open Unification (Assignment System Solves solve close? rigid)

variable {H : Sorts} {V : Type}

/-- Specialize an unknown at a chosen argument sort. Declared
parameters remain rigid throughout the search. -/
def assign (eqs : System H V) (i : Nat) (t : Ty H V) : System H V :=
  (.param (.inr i),rigid t) :: eqs

theorem assign_iff (eqs : System H V) (i : Nat) (t : Ty H V) (σ : Assignment H V) :
    Solves σ (assign eqs i t) ↔ σ i = rigid t ∧ Solves σ eqs := by
  simp only [Solves,assign,List.forall_mem_cons,Unification.apply_rigid]
  rfl

theorem rigid_injective : Function.Injective (rigid (H := H) (V := V)) := by
  intro u v eq
  have a := (Unification.close?_iff (rigid u) u).mpr rfl
  have b := (Unification.close?_iff (rigid u) v).mpr eq
  exact Option.some.inj (a.symm.trans b)

variable [DecidableEq V] (stock : List (Ty H V))

/-- The solver result is kept across determined arguments. Further
unification occurs only after extending the system. -/
def project (eqs : System H V) (solution : Option (Assignment H V)) :
    List Nat → List (List (Ty H V))
  | [] => if solution.isSome then [[]] else []
  | i :: is =>
    match solution with
    | none => []
    | some σ =>
      match close? (σ i) with
      | some t => (project eqs solution is).map (t :: ·)
      | none => stock.flatMap fun t =>
          let next := assign eqs i t
          (project next (solve next) is).map (t :: ·)

def Projects (σ : Assignment H V) (is : List Nat) (ts : List (Ty H V)) : Prop :=
  List.Forall₂ (fun i t => σ i = rigid t) is ts

omit [DecidableEq V] in
theorem projects_iff (σ : Assignment H V) (n : Nat) (ts : List (Ty H V)) :
    Projects σ (List.range n) ts ↔
      ts.length = n ∧ ∀ i : Fin ts.length, σ i.val = rigid (ts.get i) := by
  rw [Projects,List.forall₂_iff_get]
  constructor
  · rintro ⟨len,atIndex⟩
    refine ⟨by simpa using len.symm,fun i => ?_⟩
    simpa using atIndex i.val (by rw [len]; exact i.isLt) i.isLt
  · rintro ⟨len,values⟩
    exact ⟨by simpa using len.symm,fun i _ h => by simpa using values ⟨i,h⟩⟩

theorem project_sound {eqs : System H V} {is : List Nat} {ts : List (Ty H V)}
    (found : ts ∈ project stock eqs (solve eqs) is) :
    ∃ σ, Solves σ eqs ∧ Projects σ is ts := by
  induction is generalizing eqs ts with
  | nil =>
    rw [project] at found
    split at found
    · rename_i valid
      obtain ⟨σ,solved⟩ := (Unification.solve_iff eqs).mp valid
      exact ⟨σ,solved,(List.mem_singleton.mp found).symm ▸ List.Forall₂.nil⟩
    · contradiction
  | cons i is ih =>
    rw [project.eq_def] at found
    cases unifier : solve eqs with
    | none => rw [unifier] at found; contradiction
    | some σ =>
      rw [unifier] at found
      dsimp only at found
      cases fixed : close? (σ i) with
      | some t =>
        rw [fixed] at found
        obtain ⟨us,used,rfl⟩ := List.mem_map.mp found
        rw [← unifier] at used
        obtain ⟨τ,solved,kept⟩ := ih used
        exact ⟨τ,solved,.cons (Unification.determined unifier fixed solved) kept⟩
      | none =>
        rw [fixed] at found
        obtain ⟨t,_,used⟩ := List.mem_flatMap.mp found
        obtain ⟨us,issued,rfl⟩ := List.mem_map.mp used
        obtain ⟨τ,solved,kept⟩ := ih issued
        obtain ⟨here,rest⟩ := (assign_iff ..).mp solved
        exact ⟨τ,rest,.cons here kept⟩

theorem project_complete {eqs : System H V} {σ : Assignment H V} {is : List Nat} {ts : List (Ty H V)}
    (projected : Projects σ is ts) (valid : Solves σ eqs)
    (available : ∀ t ∈ ts, t ∈ stock) : ts ∈ project stock eqs (solve eqs) is := by
  induction projected generalizing eqs with
  | nil => simp [project,(Unification.solve_iff eqs).mpr ⟨σ,valid⟩]
  | @cons i t is ts same _ ih =>
    obtain ⟨θ,found⟩ := Option.isSome_iff_exists.mp ((Unification.solve_iff eqs).mpr ⟨σ,valid⟩)
    have later : ∀ x ∈ ts, x ∈ stock := fun x h => available x (List.mem_cons_of_mem _ h)
    rw [project.eq_def,found]
    dsimp only
    cases known : close? (θ i) with
    | some u =>
      have equal : u = t := rigid_injective ((Unification.determined found known valid).symm.trans same)
      subst u
      rw [← found]
      exact List.mem_map.mpr ⟨ts,ih valid later,rfl⟩
    | none =>
      exact List.mem_flatMap.mpr ⟨t,available t List.mem_cons_self,
        List.mem_map.mpr ⟨ts,ih ((assign_iff eqs i t σ).mpr ⟨same,valid⟩) later,rfl⟩⟩

def choices (p : SortInference.Problem H V) (stock : List (Ty H V)) :=
  if SortEvidence.bounded p then project stock p.constraints (solve p.constraints) (List.range p.next)
  else []

theorem solves {p : SortInference.Problem H V} {ts : List (Ty H V)}
    (seen : ts ∈ choices p stock) : Solved p ts := by
  unfold choices at seen
  split at seen
  · rename_i checked
    obtain ⟨σ,valid,listed⟩ := project_sound stock seen
    obtain ⟨length,chosen⟩ := (projects_iff ..).mp listed
    exact ⟨length,checked,σ,valid,chosen⟩
  · contradiction

theorem mem_choices {p : SortInference.Problem H V} {ts : List (Ty H V)}
    (solved : Solved p ts) (stock : List (Ty H V))
    (available : ∀ t ∈ ts, t ∈ stock) : ts ∈ choices p stock := by
  obtain ⟨length,bounded,σ,valid,chosen⟩ := solved
  rw [choices,ite_eq_left bounded]
  exact project_complete stock ((projects_iff ..).mpr ⟨length,chosen⟩) valid available

theorem inconsistent {p : SortInference.Problem H V} (failed : solve p.constraints = none) :
    choices p stock = [] := by
  by_contra h
  obtain ⟨x,yes⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨_,_,σ,valid,_⟩ := solves stock yes
  have someValue := (Unification.solve_iff _).mpr ⟨σ,valid⟩
  rw [failed] at someValue
  contradiction

section Examples

private def parameters : Sorts := fun _ => none
private def a : Ty parameters String := .param "A"
private def b : Ty parameters String := .param "B"
private def unknown (i : Nat) : Unification.Open parameters String := .param (.inr i)

/-- The first choice fixes the next two, while the last position
is forced by a declared parameter. -/
private def coupled : SortInference.Problem parameters String :=
  { next := 4
    constraints := [(unknown 0,unknown 1),(unknown 1,unknown 2),(unknown 3,rigid b)] }

#guard choices coupled [a,b] == [[a,a,a,b],[b,b,b,b]]
#guard choices coupled [a] == [[a,a,a,b]]
#guard choices {coupled with constraints := (unknown 3,rigid a) :: coupled.constraints} [a,b] == []
#guard choices {coupled with constraints := [(unknown 0,.arrow (unknown 0) (rigid a))]} [a,b] == []

end Examples

end Mettapedia.GSLT.Compilation.Correctness.SortEnumeration

#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEnumeration.solves
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEnumeration.mem_choices
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEnumeration.inconsistent
