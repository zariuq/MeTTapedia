module

public import Mettapedia.GSLT.Scope.Holonomy
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Additive translations on possibly disconnected view graphs

A common scale can be chosen in each component exactly when closed
walks have zero displacement. No connectedness, local finiteness or
global distinguished root is required. Parallel edges are not merged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Scope.AdditiveViewTransport

variable {V : Type*}

def component (S : ViewSystem V) : Setoid V where
  r i j := Nonempty (S.Walk i j)
  iseqv := ⟨fun i => ⟨.nil i⟩,fun ⟨p⟩ => ⟨p.reverse⟩,fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩⟩

/-- Choose a base in each component and a path to each vertex.
    Path independence makes the transported values unambiguous. -/
theorem section_of_trivial (S : ViewSystem V) (flat : S.TrivialHolonomy)
    (start : ∀ i, S.View i) : Nonempty S.Sections := by
  let root (i : V) := Quotient.out (Quotient.mk (component S) i)
  have path (i : V) : Nonempty (S.Walk (root i) i) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (component S) i))
  let p (i : V) := Classical.choice (path i)
  have unique : S.PathIndependent := S.trivialHolonomy_iff_pathIndependent.mp flat
  refine ⟨⟨fun i => S.transport (p i) (start (root i)),?_⟩⟩
  intro i j e
  have eq : root i = root j := congrArg Quotient.out
    (Quotient.sound (s := component S) (a := i) (b := j) ⟨.forward e (.nil _)⟩)
  have shift : ∀ r (w : S.Walk r i), r = root j →
      S.translate e (S.transport w (start r)) = S.transport (p j) (start (root j)) := by
    rintro r w rfl
    have same := unique (w.append (.forward e (.nil j))) (p j) (start (root j))
    rw [ViewSystem.transport_append] at same
    exact same
  exact shift _ (p i) eq

variable {E : V → V → Type*} {A : Type*} [AddCommGroup A]
    (weight : ∀ {i j : V}, E i j → A)

abbrev system : ViewSystem V where
  View _ := A
  Edge := E
  translate e := Equiv.addRight (weight e)

def potential := ∃ f : V → A, ∀ ⦃i j⦄ (e : E i j), weight e = f j - f i

theorem exact_iff : (system (E := E) weight).TrivialHolonomy ↔ potential (E := E) weight := by
  constructor
  · intro flat
    obtain ⟨⟨f,ok⟩⟩ := section_of_trivial (system (E := E) weight) flat (fun _ => (0 : A))
    refine ⟨f,?_⟩
    intro i j e
    have link : f i + weight e = f j := ok e
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans link)
  rintro ⟨f,ok⟩
  let charts : (system (E := E) weight).Gluing :=
    { Global := A
      chart := fun i => Equiv.addRight (f i)
      compatible := by
        intro i j e x
        change x + f i + weight e = x + f j
        have eq : weight e = f j - f i := ok e
        exact (add_assoc _ _ _).trans (congrArg (x + ·)
          ((add_comm _ _).trans (eq_sub_iff_add_eq.mp eq))) }
  intro i loop x
  exact charts.trivialHolonomy loop x

namespace Controls

inductive Route : Bool → Bool → Type where
  | via (line : Bool) : Route false true

def cost (extra : ℤ) : {i j : Bool} → Route i j → ℤ
  | _, _, .via urgent => if urgent then 3 + extra else 3

theorem two_routes (extra : ℤ) :
    (system (E := Route) (cost extra)).TrivialHolonomy ↔ extra = 0 := by
  rw [exact_iff]
  constructor
  · rintro ⟨f,ok⟩
    have same : 3 + extra = 3 := (ok (.via true)).trans (ok (.via false)).symm
    omega
  rintro rfl
  refine ⟨fun i => if i then 3 else 0,?_⟩
  intro i j e
  cases e with
  | via flag => cases flag <;> decide

end Controls

end Mettapedia.GSLT.Scope.AdditiveViewTransport
