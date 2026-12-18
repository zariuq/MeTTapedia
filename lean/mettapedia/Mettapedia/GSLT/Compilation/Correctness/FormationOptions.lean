module

public import Mettapedia.GSLT.Compilation.Correctness.OpenTypingSearch

/-!
# Finite positive approximations to formation choices

The possible index of a hole can itself depend on successful typing.
These lists accumulate all positive answers without requiring equality
of contexts or of functions on fresh names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open OpenTypingSearch (Test)

structure FormationOptions {α : Type} (P : α → Prop) where
  run : Nat → List α
  sound : ∀ n, ∀ {a}, a ∈ run n → P a
  complete : ∀ {a}, P a → ∃ n, ∀ m ≥ n, a ∈ run m

namespace FormationOptions

variable {α β γ : Type} {P Q : α → Prop} {R : β → Prop}

theorem exact_at (m : FormationOptions P) (a : α) : (∃ n, a ∈ m.run n) ↔ P a := by
  refine ⟨fun ⟨n,h⟩ => m.sound n h,fun h => ?_⟩
  obtain ⟨n,ok⟩ := m.complete h
  exact ⟨n,ok n le_rfl⟩

def via (m : FormationOptions P) (h : ∀ a, P a ↔ Q a) : FormationOptions Q where
  run := m.run
  sound n a inside := (h a).mp (m.sound n inside)
  complete {a} ok := m.complete ((h a).mpr ok)

def listed (xs : List α) : FormationOptions (fun a => a ∈ xs) where
  run _ := xs
  sound _ _ h := h
  complete h := ⟨0,fun _ _ => h⟩

def select (m : FormationOptions P) (check : ∀ a, Test (Q a)) :
    FormationOptions (fun a => P a ∧ Q a) where
  run n := (m.run n).filter fun a => (check a).run n
  sound n a h :=
    let ok := List.mem_filter.mp h
    And.intro (m.sound n ok.1) ((check a).sound n ok.2)
  complete {a} h := by
    obtain ⟨i,seen⟩ := m.complete h.1
    obtain ⟨j,ok⟩ := (check a).complete h.2
    exact ⟨max i j,fun n le => List.mem_filter.mpr
      ⟨seen n (le_trans (le_max_left ..) le),ok n (le_trans (le_max_right ..) le)⟩⟩

def filterMap (m : FormationOptions P) (f : α → Option β) :
    FormationOptions (fun b => ∃ a, P a ∧ f a = some b) where
  run n := (m.run n).filterMap f
  sound n b h := by
    obtain ⟨a,seen,eq⟩ := List.mem_filterMap.mp h
    exact ⟨a,m.sound n seen,eq⟩
  complete {b} h := by
    obtain ⟨a,seen,eq⟩ := h
    obtain ⟨i,ok⟩ := m.complete seen
    exact ⟨i,fun n le => List.mem_filterMap.mpr ⟨a,ok n le,eq⟩⟩

def pair (m : FormationOptions P) (t : FormationOptions R) :
    FormationOptions (fun ab : α × β => P ab.1 ∧ R ab.2) where
  run n := (m.run n).product (t.run n)
  sound n ab h :=
    let ok := List.mem_product.mp h
    And.intro (m.sound n ok.1) (t.sound n ok.2)
  complete {ab} h := by
    obtain ⟨i,a⟩ := m.complete h.1
    obtain ⟨j,b⟩ := t.complete h.2
    exact ⟨max i j,fun n le => List.mem_product.mpr
      ⟨a n (le_trans (le_max_left ..) le),b n (le_trans (le_max_right ..) le)⟩⟩

def permit {p : Prop} (yes : Test p) (m : FormationOptions P) :
    FormationOptions (fun a => p ∧ P a) where
  run n := if yes.run n then m.run n else []
  sound n a h := by
    split at h
    · exact ⟨yes.sound _ (by assumption),m.sound _ h⟩
    · contradiction
  complete {a} h := by
    obtain ⟨i,v⟩ := yes.complete h.1
    obtain ⟨j,w⟩ := m.complete h.2
    refine ⟨max i j,fun n le => ?_⟩
    simp only [v n (le_trans (le_max_left ..) le),ite_true]
    exact w n (le_trans (le_max_right ..) le)

#print axioms exact_at

end FormationOptions
end Mettapedia.GSLT.Compilation.Correctness
