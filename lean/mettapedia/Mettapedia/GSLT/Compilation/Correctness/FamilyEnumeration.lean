module

public import Mettapedia.GSLT.Compilation.Correctness.SortSolutions

/-!
# Enumerating the typed instances of a judgment family

The scope of sort parameters belongs to a declaration. Each use in
its body has its own sort arguments. Solve their common constraints
first. Every remaining choice can be checked over a finite signature
stage. Each formation, including a different solution at an earlier
declaration position, occurs at all sufficiently large stages.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SortEnumeration

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations heads Family)
open FamilyFormation (Arguments Formed Body Site Position Admissible Solved)

variable {H : Sorts} {V : Type}

theorem choices_eventually (fs : List Family) (vars : List String)
    {p : SortInference.Problem (heads fs) (Parameter vars)} {ts}
    (solved : Solved p ts) : ∃ n, ∀ m ≥ n, ts ∈ choices p (sorts fs vars m) := by
  obtain ⟨n,h⟩ := together (P := fun t m => t ∈ sorts fs vars m) (xs := ts)
    (fun t _ => sorts_eventually fs vars t)
  exact ⟨n,fun m le => mem_choices solved _ (h m le)⟩

/-- A common finite stage suffices for one witness at each position. -/
theorem covers {I S : Type} (indices : List I) (atIndex : S → I)
    (level : I → Nat → List S)
    (eventually : ∀ s, ∃ n, ∀ m ≥ n, s ∈ level (atIndex s) m)
    (all : ∀ i, i ∈ indices) [DecidableEq I] :
    Function.Surjective atIndex ↔
      ∃ n, (indices.all fun i => (level i n).any fun s => decide (atIndex s = i)) := by
  constructor
  · intro onto
    have one : ∀ i ∈ indices, ∃ n, ∀ m ≥ n,
        ∃ s ∈ level i m, atIndex s = i := by
      intro i _
      obtain ⟨s,rfl⟩ := onto i
      obtain ⟨n,seen⟩ := eventually s
      exact ⟨n,fun m le => ⟨s,seen m le,rfl⟩⟩
    obtain ⟨n,together'⟩ := together (P := fun i m => ∃ s ∈ level i m, atIndex s = i) one
    exact ⟨n,by simpa only [List.all_eq_true,List.any_eq_true,decide_eq_true_eq] using together' n (Nat.le_refl _)⟩
  · rintro ⟨n,seen⟩ i
    obtain ⟨s,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp seen i (all i))
    exact ⟨s,of_decide_eq_true h⟩

variable (fs : List Family) (d : Declarations (heads fs))

def accept (i : Position d) (ts : Arguments d i) : Option (Site d) :=
  match h : FamilyFormation.validate d i ts with
  | .ok body => some ⟨i,ts,body,h⟩
  | .error _ => none

def sites (i : Position d) (n : Nat) : List (Site d) :=
  match SortInference.constraints d (d.rules.get i).body with
  | .error _ => []
  | .ok p => (choices p (sorts fs (d.rules.get i).names n)).filterMap (accept fs d i)

theorem issued (s : Site d) : ∃ n, ∀ m ≥ n, s ∈ sites fs d s.position m := by
  obtain ⟨i,ts,b,check⟩ := s
  obtain ⟨p,hp,solved⟩ := ((FamilyFormation.validate_iff d i ts b).mp check).sorts
  obtain ⟨n,seen⟩ := choices_eventually fs _ solved
  refine ⟨n,fun m le => ?_⟩
  simp only [sites,hp]
  refine List.mem_filterMap.mpr ⟨ts,seen m le,?_⟩
  unfold accept
  split <;> rename_i eq
  · obtain rfl := Except.ok.inj (check.symm.trans eq)
    rfl
  · rw [check] at eq
    contradiction

def atPosition (i : Position d) (s : Site d) : Option (Σ ts, Body d i ts) :=
  if h : s.position = i then
    some (h ▸ (⟨s.arguments,s.body⟩ : Σ ts, Body d s.position ts))
  else none

/-- At each positive observation, the sort choices and the
reconstructed inference are the actual source judgments. -/
theorem formed_iff (i : Position d) (ts : Arguments d i) (b : Body d i ts) :
    Formed d i ts b ↔ ∃ n, (⟨ts,b⟩ : Σ ts, Body d i ts) ∈ (sites fs d i n).filterMap (atPosition fs d i) := by
  constructor
  · intro formed
    have good := (FamilyFormation.validate_iff d i ts b).mpr formed
    obtain ⟨n,seen⟩ := issued fs d ⟨i,ts,b,good⟩
    exact ⟨n,List.mem_filterMap.mpr ⟨⟨i,ts,b,good⟩,seen n (Nat.le_refl _),by simp [atPosition]⟩⟩
  · rintro ⟨n,member⟩
    obtain ⟨⟨j,us,result,checked⟩,_,eq⟩ := List.mem_filterMap.mp member
    unfold atPosition at eq
    split at eq <;> rename_i h
    · change j = i at h
      subst j
      cases Option.some.inj eq
      exact (FamilyFormation.validate_iff _ _ _ _).mp checked
    · contradiction

def complete (n : Nat) :=
  (List.finRange d.rules.length).all fun i => (sites fs d i n).any fun s => decide (s.position = i)

theorem admissible_iff : Admissible d ↔ ∃ n, complete fs d n := by
  rw [FamilyFormation.admissible_iff]
  exact covers _ Site.position (sites fs d) (issued fs d) (fun _ => List.mem_finRange _)

end Mettapedia.GSLT.Compilation.Correctness.SortEnumeration

#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEnumeration.issued
#print axioms Mettapedia.GSLT.Compilation.Correctness.SortEnumeration.admissible_iff
