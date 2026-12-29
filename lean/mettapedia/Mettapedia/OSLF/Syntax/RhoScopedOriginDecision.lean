module

public import Mettapedia.OSLF.Syntax.RhoScopedScopeDecision
public import Mettapedia.OSLF.Syntax.RhoScopedNameSeparatedDecomposition

/-!
# Parallel decomposition at all origins of a rho name

With separated component inventories each process has at most one
admitted split. A name can still have two origins. It has two admitted
splits precisely when both an exposed composite and the suspension of
its quote are composites of the same two scopes.

A classifier for components makes full search unnecessary. Partition
each of at most two inventories and check the two predicates on the
results. This retains the suspension even when the exposed body is
absent or fails one of the scope tests.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedOriginDecision

open RhoSchema RhoQuotationClassFibres RhoScopedParallelInventory
open RhoScopedScopeDecomposition RhoScopedScopeDecision
open RhoFiniteQuotationOrigins RhoIntrinsicReadback

variable {Γ : Ctx sig} {left right : Process Γ → Prop} {name : Name Γ}

def Factors (left right : Process Γ → Prop) (p : Process Γ) : Prop :=
  ∃ x y, left x ∧ right y ∧ join x y = p

def Admitted (left right : Process Γ → Prop) (name : Name Γ)
    (pair : Process Γ × Process Γ) : Prop :=
  left pair.1 ∧ right pair.2 ∧ quote (join pair.1 pair.2) = name

theorem suspended_of_hidden (p : Process Γ) (hidden : ¬ Exposed p) :
    p = drop (quote p) := by
  rw [exposed_iff_not_drop] at hidden
  obtain ⟨n,rfl⟩ := not_not.mp hidden
  rw [quote_drop]

/-- Distinct origins of the same name have only two possible orientations. -/
theorem alternatives {p q : Process Γ} (same : quote p = quote q) (ne : p ≠ q) :
    (Exposed p ∧ q = drop (quote p)) ∨ (Exposed q ∧ p = drop (quote q)) := by
  by_cases ep : Exposed p
  · have hidden : ¬ Exposed q := fun eq => ne (quote_injective_on_exposed ep eq same)
    exact Or.inl ⟨ep, (suspended_of_hidden q hidden).trans (congrArg drop same.symm)⟩
  · have pEq := (suspended_of_hidden p ep).trans (congrArg drop same)
    refine Or.inr ⟨?_,pEq⟩
    by_contra hidden
    exact ne (pEq.trans (suspended_of_hidden q hidden).symm)

/-- Neither an arbitrary representative nor a preferred name origin
enters the criterion. It applies to predicates on equation classes. -/
theorem uniqueness_iff (sep : ComponentSeparated left right) :
    (∀ n, Composite left right n → ∃! pair, Admitted left right n pair) ↔
      ∀ p, Exposed p → Factors left right p → ¬ Factors left right (drop (quote p)) := by
  constructor
  · rintro unique p exposed ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,joined⟩
    let n := quote (join a b)
    have one := unique n ⟨a,b,ha,hb,rfl⟩
    have same : (a,b) = (c,d) :=
      one.unique ⟨ha,hb,rfl⟩ ⟨hc,hd,(congrArg quote joined).trans (quote_drop n)⟩
    apply (exposed_iff_not_drop _).mp exposed
    exact ⟨n,(congrArg (fun pair => join pair.1 pair.2) same).trans joined⟩
  · rintro noBoth n ⟨a,b,ha,hb,h⟩
    refine ⟨(a,b),⟨ha,hb,h⟩,?_⟩
    rintro ⟨c,d⟩ ⟨hc,hd,k⟩
    change quote (join c d) = n at k
    have equal : join c d = join a b := by
      by_contra ne
      rcases alternatives (k.trans h.symm) ne with ⟨exposed,eq⟩ | ⟨exposed,eq⟩
      · exact noBoth _ exposed ⟨c,d,hc,hd,rfl⟩ ⟨a,b,ha,hb,eq⟩
      · exact noBoth _ exposed ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,eq⟩
    exact Prod.ext (process_split_unique sep hc hd ha hb equal).1
      (process_split_unique sep hc hd ha hb equal).2

local instance processClassDecision (context : Ctx sig) : DecidableEq (Process context) :=
  equationClassDecision context Srt.pr

variable [DecidablePred left] [DecidablePred right]

/-- No given colouring is needed for the cardinality bound. -/
theorem at_most_two (sep : ComponentSeparated left right) (n : Name Γ) :
    (admittedCatalogue left right n).card ≤ 2 := by
  apply le_trans _ (origins_card_le_two n)
  apply Finset.card_le_card_of_injOn (fun p => join p.1 p.2)
  · intro p hp
    exact (quotation_fibre_iff n _).mp ((mem_admittedCatalogue n p).mp hp).2.2
  · intro p hp q hq same
    obtain ⟨a,b,_⟩ := (mem_admittedCatalogue n p).mp hp
    obtain ⟨c,d,_⟩ := (mem_admittedCatalogue n q).mp hq
    exact Prod.ext (process_split_unique sep a b c d same).1
      (process_split_unique sep a b c d same).2

/-- At most two candidate pairs, including for bound names. -/
def classified (classify : Prime Γ → Bool) (left right : Process Γ → Prop)
    [DecidablePred left] [DecidablePred right] (n : Name Γ) :
    Finset (Process Γ × Process Γ) :=
  ((origins n).image (fun p => (leftPart classify p, rightPart classify p))).filter
    (fun p => left p.1 ∧ right p.2)

variable {classify : Prime Γ → Bool}

theorem classified_sound {p : Process Γ × Process Γ}
    (member : p ∈ classified classify left right name) :
    Admitted left right name p := by
  obtain ⟨fromOrigin,a,b⟩ := Finset.mem_filter.mp member
  obtain ⟨whole,inside,rfl⟩ := Finset.mem_image.mp fromOrigin
  refine ⟨a,b,?_⟩
  exact (congrArg quote (parts_join classify whole)).trans
    ((quotation_fibre_iff name whole).mpr inside)

/-- Agreement with the independent search over every origin and every
submultiset. No assumption of exposed bodies or unique pairs is needed. -/
theorem classified_eq_catalogue (first : LeftSupported classify left)
    (second : RightSupported classify right) (n : Name Γ) :
    classified classify left right n = admittedCatalogue left right n := by
  ext p
  rw [mem_admittedCatalogue]
  constructor
  · exact classified_sound
  · rintro ⟨a,b,eq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨join p.1 p.2,(quotation_fibre_iff n _).mp eq,
        Prod.ext (leftPart_join first second a b) (rightPart_join first second a b)⟩,a,b⟩

theorem membership_iff (first : LeftSupported classify left)
    (second : RightSupported classify right) (n : Name Γ) :
    Composite left right n ↔ (classified classify left right n).Nonempty := by
  rw [classified_eq_catalogue first second]
  exact composite_iff_catalogue_nonempty n

end Mettapedia.OSLF.Binding.RhoScopedOriginDecision
