module

public import Mettapedia.Computability.PrefixEnumeration

/-!
# Choices, dependent tuples and filtered searches

A tuple specifies the type of the component at each index, including
an empty family of choices. Combining one selection of that tuple
with a list of steps never identifies two different choices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.PrefixEnumeration.Enumeration

variable {α β : Type}

def finite : ∀ {n : Nat} {B : Fin n → Type},
    (∀ i, Enumeration (B i)) → Enumeration (∀ i, B i)
  | 0,_,_ => singleton (fun i => Fin.elim0 i) (fun _ => funext (fun i => Fin.elim0 i))
  | n+1,B,choices =>
    let tail := finite (B := fun i : Fin n => B i.succ) (fun i => choices i.succ)
    ((choices 0).product tail).image (fun p i => Fin.cases (motive := B) p.1 p.2 i) (by
      intro x
      exact ⟨(x 0,fun j => x j.succ),funext fun i => by cases i using Fin.cases <;> rfl⟩)

def options (a : Enumeration α) : Enumeration (Option α) where
  read
    | 0 => empty
    | n+1 => branch [value none,value some ⋆ a.read n]
  complete x := by
    let atDepth : Family (Option α) := fun
      | 0 => empty
      | n+1 => branch [value none,value some ⋆ a.read n]
    have split (n) : atDepth (n+1) = branch [value none,value some ⋆ a.read n] := rfl
    change offers atDepth x
    cases x with
    | none => exact offers.select split 0 (offers.single _)
    | some x => exact offers.select split 1 ((offers.single _).app (a.complete x))

def sum (a : Enumeration α) (b : Enumeration β) : Enumeration (α ⊕ β) where
  read
    | 0 => empty
    | n+1 => branch [value Sum.inl ⋆ a.read n,value Sum.inr ⋆ b.read n]
  complete x := by
    let atDepth : Family (α ⊕ β) := fun
      | 0 => empty
      | n+1 => branch [value Sum.inl ⋆ a.read n,value Sum.inr ⋆ b.read n]
    have split (n) : atDepth (n+1) = branch [value Sum.inl ⋆ a.read n,value Sum.inr ⋆ b.read n] := rfl
    change offers atDepth x
    cases x with
    | inl x => exact offers.select split 0 ((offers.single _).app (a.complete x))
    | inr y => exact offers.select split 1 ((offers.single _).app (b.complete y))

def results (a : Enumeration α) (accept : α → Bool) (bound : Nat) : List α :=
  ((List.range (bound+1)).filterMap a.atRank).filter accept

theorem results_iff (a : Enumeration α) (accept : α → Bool) (x : α) :
    (∃ start, ∀ n ≥ start, x ∈ a.results accept n) ↔ accept x = true := by
  constructor
  · rintro ⟨k,ready⟩
    exact (List.mem_filter.mp (ready k le_rfl)).2
  · intro yes
    obtain ⟨k,h⟩ := a.reaches x
    exact ⟨k,fun n le => List.mem_filter.mpr
      ⟨List.mem_filterMap.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le le),h⟩,yes⟩⟩

#print axioms finite
#print axioms results_iff

end Mettapedia.Computability.PrefixEnumeration.Enumeration
