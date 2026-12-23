module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineLimits
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixGrowth

/-!
# Response through a directed presentation

At fixed languages and fixed term map both questions and permitted
answers can grow. Full preservation at every stage suffices for full
preservation at the union. For a single selection criterion, the
answers that occur arbitrarily late play a special role.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Directed

open Prefixes.Growth (Together limit)
universe v
variable {I : Type v} (D : I → RelationAt A B)

/-- The comparison is inclusion of permissions. Distinct indices may
present the same table. -/
def Below (i j : I) := ∀ p q, D i p q → D j p q

def Often (P : I → Prop) := ∀ i, ∃ j, Below D i j ∧ P j

variable {D} (joint : Together D)

theorem Below.trans {i j k : I} (ij : Below D i j) (jk : Below D j k) : Below D i k :=
  fun p q x => jk p q (ij p q x)

include joint in
theorem meet {P : I → Prop} (along : Often D P) (i k : I) :
    ∃ j, Below D i j ∧ Below D k j ∧ P j := by
  obtain ⟨l,a,b⟩ := joint i k
  obtain ⟨j,h,ok⟩ := along l
  exact ⟨j,Below.trans a h,Below.trans b h,ok⟩

include joint in
/-- If a reply from a finite list occurs above every index, then
one particular reply occurs above every index. -/
theorem one_recurs {α : Type} (l : List α) (P : I → α → Prop)
    (repeated : Often D (fun i => ∃ a ∈ l, P i a)) [Nonempty I] :
    ∃ a ∈ l, Often D (fun i => P i a) := by
  induction l with
  | nil =>
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨_,_,_,m,_⟩ := repeated i
    cases m
  | cons a xs ih =>
    by_cases h : Often D (fun i => P i a)
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨k,excluded⟩ := not_forall.mp h
    have tail : Often D (fun i => ∃ b ∈ xs, P i b) := by
      intro i
      obtain ⟨j,ij,kj,b,mem,ok⟩ := meet joint repeated i k
      rcases List.mem_cons.mp mem with rfl | m
      · exact False.elim (excluded ⟨j,kj,ok⟩)
      exact ⟨j,ij,b,m,ok⟩
    obtain ⟨b,mem,yes⟩ := ih tail
    exact ⟨b,List.mem_cons_of_mem _ mem,yes⟩

include joint in
/-- Keeping every choice at each stage implies the same property at
the union, even if a single input admits infinitely many answers. -/
theorem all_choices (h : ∀ i, admitted (D i) f = D i) :
    admitted (limit D) f = limit D := by
  apply (exact_past_future ..).mpr
  have good (i : I) := (exact_past_future ..).mp (h i)
  constructor
  · rintro p q ⟨i,ok⟩
    obtain ⟨plan,licensed,full⟩ := (good i).1 p q ok
    exact ⟨plan,fun rs pre x y cuts => ⟨i,licensed rs pre x y cuts⟩,full⟩
  · refine ⟨fun _ _ => id,?_⟩
    rintro p q ⟨i,ok⟩ e ⟨x,y,⟨j,allowed⟩,pre⟩
    obtain ⟨k,left,right⟩ := joint i j
    obtain ⟨b,r,s,yes,u,v⟩ :=
      (good k).2.forward p q (left p q ok) e ⟨x,y,right x y allowed,pre⟩
    exact ⟨b,r,s,⟨k,yes⟩,u,v⟩

variable (D) (f : State A → State B)

/-- Pairs that remain available arbitrarily far along the presentation. -/
def recurring (p : History A) (q : History B) :=
  Often D (fun i => admitted (D i) f p q)

theorem recurring_allowed [Nonempty I] {p q} (h : recurring D f p q) : limit D p q := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j,_,yes⟩ := h i
  exact ⟨j,(future _ _).allowed _ _ yes⟩

end Directed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
