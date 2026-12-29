module

public import Mettapedia.GSLT.Logic.HigherOrderModalJoin

/-!
# Preservation and reflection of each component's modal tests

Labels remain tagged, so adding a new vocabulary cannot invent answers
to old questions. Conversely a restricted vocabulary can be interpreted
by translating its atoms into observations at the wider interfaces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HigherOrderModal.Joined

open HigherOrderBisimulation

universe u v a

variable {I J : Type u} {X : I → Type v} {V : Vocabulary.{u,u} I} {W : Vocabulary.{u,u} J}
  {F : J → I} {i j : I} {p q : J} {A : I → Type a}

def outerAt (k : V.Skeleton i j) :
    (port : Port k) → Formula (vocabulary V W F) A (atPort k port) →
      Formula (vocabulary V W F) A (atPort (outer W F k) port)
  | none, f => f
  | some _, f => f

def innerAt (k : W.Skeleton p q) :
    (port : Port k) → Formula (vocabulary V W F) A (F (atPort k port)) →
      Formula (vocabulary V W F) A (atPort (inner V F k) port)
  | none, f => f
  | some _, f => f

def fromOuter (W : Vocabulary.{u,u} J) (F : J → I) :
    {i : I} → Formula V A i → Formula (vocabulary V W F) A i
  | _, .top => .top
  | _, .atom a => .atom a
  | _, .neg f => .neg (fromOuter W F f)
  | _, .conj f g => .conj (fromOuter W F f) (fromOuter W F g)
  | _, .event k position test =>
    .event (outer W F k) position fun n => outerAt k (position n) (fromOuter W F (test n))

def fromInner (V : Vocabulary.{u,u} I) (F : J → I) {B : J → Type a}
    (atom : ∀ p, B p → A (F p)) :
    {p : J} → Formula W B p → Formula (vocabulary V W F) A (F p)
  | _, .top => .top
  | p, .atom a => .atom (atom p a)
  | _, .neg f => .neg (fromInner V F atom f)
  | _, .conj f g => .conj (fromInner V F atom f) (fromInner V F atom g)
  | _, .event k position test =>
    .event (inner V F k) position fun n => innerAt k (position n) (fromInner V F atom (test n))

variable (L : System.{u,v,u,a} V X) (R : System.{u,v,u,a} W (X ∘ F))

theorem outerAt_iff (k : V.Skeleton i j) (port : Port k)
    (test : Formula (vocabulary V W F) L.Atom (atPort k port)) (z : Reply X k) :
    Holds (system L R) (outerAt k port test) (outerReply W F k z port) ↔
      Holds (system L R) test (z port) := by
  cases port <;> rfl

theorem innerAt_iff (k : W.Skeleton p q) (port : Port k)
    (test : Formula (vocabulary V W F) L.Atom (F (atPort k port))) (z : Reply (X ∘ F) k) :
    Holds (system L R) (innerAt k port test) (innerReply V F k z port) ↔
      Holds (system L R) test (z port) := by
  cases port <;> rfl

theorem outer_iff (f : Formula V L.Atom i) (x : X i) :
    Holds (system L R) (fromOuter W F f) x ↔ Holds L f x := by
  induction f with
  | top => rfl
  | atom => rfl
  | neg _ ih => exact not_congr (ih x)
  | conj _ _ ih jh => exact and_congr (ih x) (jh x)
  | event k position test ih =>
    constructor
    · rintro ⟨z, fires, h⟩
      obtain ⟨z, rfl⟩ := (outerReply (X := X) W F k).surjective z
      exact ⟨z, fires, fun n => (ih n _).mp ((outerAt_iff L R k _ _ z).mp (h n))⟩
    · rintro ⟨z, fires, h⟩
      exact ⟨outerReply W F k z, fires, fun n =>
        (outerAt_iff L R k _ _ z).mpr ((ih n _).mpr (h n))⟩

theorem inner_iff (atom : ∀ p, R.Atom p → L.Atom (F p))
    (atoms : ∀ p a x, L.observes (atom p a) x ↔ R.observes a x)
    (f : Formula W R.Atom p) (x : X (F p)) :
    Holds (system L R) (fromInner V F atom f) x ↔ Holds R f x := by
  induction f with
  | top => rfl
  | atom => exact atoms _ _ _
  | neg _ ih => exact not_congr (ih x)
  | conj _ _ ih jh => exact and_congr (ih x) (jh x)
  | event k position test ih =>
    constructor
    · rintro ⟨z, fires, h⟩
      obtain ⟨z, rfl⟩ := (innerReply (X := X) V F k).surjective z
      exact ⟨z, fires, fun n => (ih n _).mp ((innerAt_iff L R k _ _ z).mp (h n))⟩
    · rintro ⟨z, fires, h⟩
      exact ⟨innerReply V F k z, fires, fun n =>
        (innerAt_iff L R k _ _ z).mpr ((ih n _).mpr (h n))⟩

end Mettapedia.GSLT.HigherOrderModal.Joined

