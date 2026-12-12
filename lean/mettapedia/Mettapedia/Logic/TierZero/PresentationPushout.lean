module

public import Mettapedia.Logic.TierZero.PresentationAmalgamation

/-!
# Gluing tier-zero consequence presentations along an explicit interface

The two copies of each interface judgment are identified. The installed rules
are the translated original rules. Maps out correspond exactly to compatible
pairs of consequence-preserving maps. Extending an interface conservatively
remains conservative after attaching it to any other presentation along a
consequence-preserving map. The proof glues expansions of closed theories along
their common restriction, and does not require injectivity of the signature maps.

Consequences here are open judgments. Paths, rule witnesses, models of a
particular object logic, and proof costs carry additional structure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.PresentationTransport
namespace Pushout

universe u

variable {B P Q D : Presentation.{u}}

abbrev Translation (P Q : Presentation.{u}) := {f : P.J → Q.J // Preserves P Q f}

/-- A generator of the identifications on the disjoint sum of judgment types. -/
inductive Shared (f : B.J → P.J) (g : B.J → Q.J) : P.J ⊕ Q.J → P.J ⊕ Q.J → Prop
  | via (b : B.J) : Shared f g (.inl (f b)) (.inr (g b))

variable (f : Translation B P) (g : Translation B Q)

abbrev Judgments := Quot (Shared (B := B) (P := P) (Q := Q) f.1 g.1)

def left (p : P.J) : Judgments f g := Quot.mk _ (.inl p)
def right (q : Q.J) : Judgments f g := Quot.mk _ (.inr q)

theorem agree (b : B.J) : left f g (f.1 b) = right f g (g.1 b) :=
  Quot.sound (.via b)

def presentation := combine P Q (left f g) (right f g)

theorem inclusions :
    Preserves P (presentation f g) (left f g) ∧ Preserves Q (presentation f g) (right f g) := by
  have both (T : Set (Judgments f g)) (closed : Closed (presentation f g) T) :=
    (combine_closed_iff (left f g) (right f g) T).mp closed
  exact ⟨(preserves_iff_closed_preimage (P := P) (Q := presentation f g) _).mpr (fun T h => (both T h).1),
    (preserves_iff_closed_preimage (P := Q) (Q := presentation f g) _).mpr (fun T h => (both T h).2)⟩

/-- Eliminate a glued judgment by giving compatible readings on the two alphabets. -/
def descend {X : Sort*} (l : P.J → X) (r : Q.J → X) (same : ∀ b, l (f.1 b) = r (g.1 b)) :
    Judgments f g → X :=
  Quot.lift (Sum.elim l r) (by intro a b h; cases h with | via x => exact same x)

@[simp] theorem descend_left {X : Sort*} (l : P.J → X) (r : Q.J → X)
    (same : ∀ b, l (f.1 b) = r (g.1 b)) (p : P.J) :
    descend f g l r same (left f g p) = l p := rfl

@[simp] theorem descend_right {X : Sort*} (l : P.J → X) (r : Q.J → X)
    (same : ∀ b, l (f.1 b) = r (g.1 b)) (q : Q.J) :
    descend f g l r same (right f g q) = r q := rfl

/-- The cocone mapping property on consequence-preserving translations. -/
def universal (D : Presentation.{u}) :
    Translation (presentation f g) D ≃
      { lr : Translation P D × Translation Q D //
        ∀ b, lr.1.1 (f.1 b) = lr.2.1 (g.1 b) } where
  toFun t := by
    obtain ⟨hl,hr⟩ := (combine_preserves_iff (D := D) (left f g) (right f g) t.1).mp t.2
    exact ⟨(⟨t.1 ∘ left f g, hl⟩, ⟨t.1 ∘ right f g, hr⟩), fun b => congrArg t.1 (agree f g b)⟩
  invFun lr := by
    let h := descend f g lr.1.1.1 lr.1.2.1 lr.2
    exact ⟨h, (combine_preserves_iff (D := D) (left f g) (right f g) h).mpr
      ⟨lr.1.1.2, lr.1.2.2⟩⟩
  left_inv t := by
    apply Subtype.ext
    funext j
    refine Quot.inductionOn j ?_
    intro z
    cases z <;> rfl
  right_inv lr := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- A conservative interface extension can be attached to a different host without
creating host theorems, provided only the specified interface is identified. -/
theorem left_reflects_of_right_reflects (conservative : Reflects B Q g.1) :
    Reflects P (presentation f g) (left f g) := by
  apply (reflects_iff_theory_expansion (P := P) (Q := presentation f g) _).mpr
  intro S hs
  have baseClosed := (preserves_iff_closed_preimage (P := B) (Q := P) _).mp f.2 S hs
  obtain ⟨T, ht, same⟩ :=
    (reflects_iff_theory_expansion (P := B) (Q := Q) _).mp conservative _ baseClosed
  have coherent (b : B.J) : (f.1 b ∈ S) = (g.1 b ∈ T) :=
    propext (Set.ext_iff.mp same b).symm
  let U : Set (Judgments f g) := { j | descend f g (fun p => p ∈ S) (fun q => q ∈ T) coherent j }
  exact ⟨U, (combine_closed_iff (left f g) (right f g) U).mpr ⟨hs,ht⟩,
    Set.ext fun _ => Iff.rfl⟩

theorem right_reflects_of_left_reflects (conservative : Reflects B P f.1) :
    Reflects Q (presentation f g) (right f g) := by
  apply (reflects_iff_theory_expansion (P := Q) (Q := presentation f g) _).mpr
  intro T ht
  have baseClosed := (preserves_iff_closed_preimage (P := B) (Q := Q) _).mp g.2 T ht
  obtain ⟨S, hs, same⟩ :=
    (reflects_iff_theory_expansion (P := B) (Q := P) _).mp conservative _ baseClosed
  have coherent (b : B.J) : (f.1 b ∈ S) = (g.1 b ∈ T) :=
    propext (Set.ext_iff.mp same b)
  let U : Set (Judgments f g) := { j | descend f g (fun p => p ∈ S) (fun q => q ∈ T) coherent j }
  exact ⟨U, (combine_closed_iff (left f g) (right f g) U).mpr ⟨hs,ht⟩,
    Set.ext fun _ => Iff.rfl⟩

end Pushout
end Mettapedia.Logic.TierZero.PresentationTransport
