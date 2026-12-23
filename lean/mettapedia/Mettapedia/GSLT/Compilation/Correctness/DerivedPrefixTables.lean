module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixInterior

/-!
# Synthesis from a finite table of allowed proof pairs

A table is a relation on entire checked words. It need not already
describe an interpreter. The test decides whether it does. The output
is a finite list of controllers which together realize precisely the
largest admissible subrelation. A failed test therefore supplies a
specific pair for which no controller family can fulfill the table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

local instance : DecidableEq Event := eventEq

abbrev Table (A B : Stage) := List (History A × History B)

def same (p q : History A) : Bool := decide (word p.block.val = word q.block.val)

theorem same_iff (p q : History A) : same p q = true ↔ p = q :=
  ⟨fun h => same_history p q (of_decide_eq_true h),by rintro rfl; simp [same]⟩

def lookup (t : Table A B) (p : History A) (q : History B) : Bool :=
  t.any fun z => same p z.1 && same q z.2

theorem lookup_iff (t : Table A B) (p : History A) (q : History B) :
    lookup t p q = true ↔ (p,q) ∈ t := by
  simp only [lookup,List.any_eq_true,Prod.exists,Bool.and_eq_true,same_iff]
  constructor
  · rintro ⟨_,_,h,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨p,q,h,rfl,rfl⟩

variable (f : State A → State B) (t : Table A B)

def compile : List (Controller A B f) :=
  t.flatMap fun z => (accepted (lookup t) f z.1 z.2).map player

theorem reflects (p : History A) (q : History B) :
    (∃ u ∈ compile f t, u.image p = some q) ↔
      (interior (fun x y => lookup t x y = true) f).carries p q := by
  constructor
  · rintro ⟨u,i,hit⟩
    obtain ⟨⟨x,y⟩,_,inList⟩ := List.mem_flatMap.mp i
    obtain ⟨rs,ok,rfl⟩ := List.mem_map.mp inList
    exact ⟨player rs,⟨rs,((accepted_iff ..).mp ok).2,rfl⟩,hit⟩
  · intro h
    have mem : (p,q) ∈ t := (lookup_iff ..).mp (included _ h)
    obtain ⟨rs,ok⟩ := (effective ..).mp h
    refine ⟨player rs,List.mem_flatMap.mpr ⟨(p,q),mem,List.mem_map_of_mem ok⟩,?_⟩
    exact (plays ..).mpr ⟨rs,⟨[],List.append_nil _⟩,((accepted_iff ..).mp ok).1⟩

def uncovered : Table A B :=
  t.filter fun z => (accepted (lookup t) f z.1 z.2).isEmpty

theorem obstruction (p : History A) (q : History B) :
    (p,q) ∈ uncovered f t ↔ (p,q) ∈ t ∧
      ∀ a : Arrow ⟨A⟩ ⟨B⟩, a.term = f → (∀ x y, a.carries x y → (x,y) ∈ t) →
        ¬ a.carries p q := by
  rw [uncovered,List.mem_filter]
  refine and_congr_right fun _ => ?_
  have empty : (accepted (lookup t) f p q).isEmpty = true ↔
      ¬ (interior (fun x y => lookup t x y = true) f).carries p q := by
    rw [effective]
    cases accepted (lookup t) f p q <;> simp
  rw [empty]
  constructor
  · intro bad a eq lies hit
    subst f
    exact bad (greatest _ a (fun x y h => (lookup_iff ..).mpr (lies x y h)) hit)
  · intro absent
    exact absent (interior _ f) rfl (fun x y h => (lookup_iff ..).mp (included _ h))

theorem decides :
    (uncovered f t).isEmpty = true ↔
      ∃ U : Set (Controller A B f), ∀ p q, (p,q) ∈ t ↔ ∃ u ∈ U, u.image p = some q := by
  have empty (l : Table A B) : l.isEmpty = true ↔ ∀ p q, (p,q) ∉ l := by
    cases l with
    | nil => simp
    | cons h t =>
      obtain ⟨a,b⟩ := h
      constructor
      · intro h;contradiction
      · intro absent; exact (absent _ _ List.mem_cons_self).elim
  rw [empty]
  refine Iff.trans ?_ ((synthesis (lookup t) f).symm.trans ?_)
  · simp [uncovered,lookup_iff]
  · simp [lookup_iff]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
