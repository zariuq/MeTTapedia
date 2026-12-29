module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.QuantifiedLaws
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ExactMorphism

/-!
# Transporting graded dependent quantification

Changing the carrier can duplicate representations. What must be
preserved in both directions is the answer to an equality test. A
typed binder needs a representative of every eligible value, on each
side. There is no coverage obligation on values outside its sort.

An ordinary bounded morphism can lift an outgoing transition to some
preimage. A law can name its endpoint *before* asking for that step.
This stronger question needs a lift to that specified endpoint. A
saturated relation supplies it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w} {n : ℕ}

structure Fragment where
  test : Formula 0 → Prop
  edge : StepLabel → Prop

def unrestricted : Fragment where
  test _ := True
  edge _ := True

def direct : Fragment where
  test f := f.contextFree = true
  edge l := l.isContext = false

def Uses (F : Fragment) : {n : ℕ} → Law n → Prop
  | _,.test _ f => F.test f
  | _,.equal .. => True
  | _,.edge _ l _ => F.edge l
  | _,.both f g => Uses F f ∧ Uses F g
  | _,.neg f | _,.count _ _ f => Uses F f

theorem uses_all (q : Law n) : Uses unrestricted q := by
  induction q <;> simp_all [Uses,unrestricted]

/-- Relation-valued interpretations allow many spellings of a single
value on either side. Each observed edge retains both of its arguments. -/
structure Interpretation (S : Reading X) (T : Reading Y) (F : Fragment) (R : X → Y → Prop) : Prop where
  test : ∀ {x y}, R x y → ∀ f, F.test f → (S.test f x ↔ T.test f y)
  edge : ∀ {x y a b}, R x y → R a b → ∀ l, F.edge l → (S.step x l a ↔ T.step y l b)
  same : ∀ {x y a b}, R x y → R a b → (S.same x a ↔ T.same y b)
  forward : ∀ t x, S.eligible t x → ∃ y, R x y ∧ T.eligible t y
  backward : ∀ t y, T.eligible t y → ∃ x, R x y ∧ S.eligible t x

variable {S : Reading X} {T : Reading Y} {U : Reading Z} {F : Fragment}
    {R : X → Y → Prop} {R' : Y → Z → Prop}

theorem Interpretation.identity (S : Reading X) (F : Fragment) :
    Interpretation S S F Eq where
  test := fun h _ _ => by cases h; rfl
  edge := fun h k _ _ => by cases h; cases k; rfl
  same := fun h k => by cases h; cases k; rfl
  forward := fun _ x h => ⟨x,rfl,h⟩
  backward := fun _ x h => ⟨x,rfl,h⟩

theorem Interpretation.flip (h : Interpretation S T F R) :
    Interpretation T S F (fun y x => R x y) where
  test := fun r f p => (h.test r f p).symm
  edge := fun r s l p => (h.edge r s l p).symm
  same := fun r s => (h.same r s).symm
  forward := h.backward
  backward := h.forward

theorem Interpretation.comp (h : Interpretation S T F R) (k : Interpretation T U F R') :
    Interpretation S U F (fun x z => ∃ y, R x y ∧ R' y z) where
  test := by
    rintro _ _ ⟨y,a,b⟩ f p
    exact (h.test a f p).trans (k.test b f p)
  edge := by
    rintro _ _ _ _ ⟨y,a,b⟩ ⟨z,c,d⟩ l p
    exact (h.edge a c l p).trans (k.edge b d l p)
  same := by
    rintro _ _ _ _ ⟨y,a,b⟩ ⟨z,c,d⟩
    exact (h.same a c).trans (k.same b d)
  forward := by
    intro t x ok
    obtain ⟨y,xy,good⟩ := h.forward t x ok
    obtain ⟨z,yz,inside⟩ := k.forward t y good
    exact ⟨z,⟨y,xy,yz⟩,inside⟩
  backward := by
    intro t z ok
    obtain ⟨y,yz,good⟩ := k.backward t z ok
    obtain ⟨x,xy,inside⟩ := h.backward t y good
    exact ⟨x,⟨y,xy,yz⟩,inside⟩

/-- Distinction reflection suffices for one direction of a lower count
bound. No globally chosen section is needed. -/
theorem many_map {p : X → Prop} {q : Y → Prop} {k : ℕ}
    (lift : ∀ x, p x → ∃ y, R x y ∧ q y)
    (separate : ∀ {x y a b}, R x y → R a b → T.same y b → S.same x a) :
    S.many k p → T.many k q := by
  induction k generalizing p q with
  | zero => exact fun _ => True.intro
  | succ k ih =>
    rintro ⟨x,hx,more⟩
    obtain ⟨y,xy,hy⟩ := lift x hx
    refine ⟨y,hy,ih ?_ more⟩
    rintro a ⟨yes,no⟩
    obtain ⟨b,ab,good⟩ := lift a yes
    exact ⟨b,ab,good,fun eq => no (separate xy ab eq)⟩

def Related (R : X → Y → Prop) (a : Tuple X n) (b : Tuple Y n) : Prop :=
  ∀ i, R (a i) (b i)

theorem Related.extend {a : Tuple X n} {b : Tuple Y n} (same : Related R a b) {x y} (eq : R x y) :
    Related R (Quantified.extend a x) (Quantified.extend b y) := by
  intro i
  cases i using Fin.cases with
  | zero => exact eq
  | succ i => simpa using same i

theorem Interpretation.holds (h : Interpretation S T F R) {q : Law n} (uses : Uses F q)
    {a : Tuple X n} {b : Tuple Y n} (same : Related R a b) : S.holds q a ↔ T.holds q b := by
  induction q with
  | test i f => exact h.test (same i) f uses
  | equal i j => exact h.same (same i) (same j)
  | edge i l j => exact h.edge (same i) (same j) l uses
  | both f g ih jh => exact and_congr (ih uses.1 same) (jh uses.2 same)
  | neg f ih => exact not_congr (ih uses same)
  | count k t f ih =>
    constructor
    · refine many_map (R := R) ?_ (fun r s => (h.same r s).mpr)
      rintro x ⟨typed,body⟩
      obtain ⟨y,xy,good⟩ := h.forward t x typed
      exact ⟨y,xy,good,(ih uses (same.extend xy)).mp body⟩
    · refine many_map (R := fun y x => R x y) ?_ (fun r s => (h.same r s).mp)
      rintro y ⟨typed,body⟩
      obtain ⟨x,xy,good⟩ := h.backward t y typed
      exact ⟨x,xy,good,(ih uses (same.extend xy)).mpr body⟩

theorem Interpretation.valid (h : Interpretation S T F R) {q : Law 0} (uses : Uses F q) :
    S.valid q ↔ T.valid q := h.holds uses (fun i => i.elim0)

variable {A : NativeStructure X} {B : NativeStructure Y}

/-- Relative to a map, closing the target slot of an edge under its
fibres is exactly the missing reflection condition. -/
theorem specified_target_iff (m : BoundedMorphism A B) :
    (∀ x y l, l.isContext = false → B.step (m.map x) l (m.map y) → A.step x l y) ↔
    (∀ x u v l, l.isContext = false → m.map u = m.map v → A.step x l u → A.step x l v) := by
  constructor
  · intro reflect x u v label own eq step
    exact reflect x v label own (eq ▸ m.step own step)
  · intro closed x y label own step
    obtain ⟨u,seen,eq⟩ := m.stepBack own step
    exact closed x u y label own eq seen

theorem of_exact (m : ExactMorphism A B)
    (closed : ∀ x u v l, l.isContext = false → m.map u = m.map v → A.step x l u → A.step x l v) :
    Interpretation (native A) (native B) direct (fun x y => m.map x = y) where
  test := by
    rintro x _ rfl f ok
    exact m.sat_iff f ok m.toBoundedMorphism.envPreimage_closed _
  edge := by
    rintro x _ y _ rfl rfl l ok
    exact ⟨m.step ok,(specified_target_iff m.toBoundedMorphism).mpr closed x y l ok⟩
  same := by rintro x _ y _ rfl rfl; exact m.sameIff x y
  forward := fun _ x typed => ⟨_,rfl,m.typed typed⟩
  backward := by
    intro t y typed
    obtain ⟨x,rfl⟩ := m.surjective y
    exact ⟨x,rfl,m.typedBack typed⟩

theorem of_saturated (m : ExactMorphism A B) (saturates : A.Saturated A.same) :
    Interpretation (native A) (native B) direct (fun x y => m.map x = y) := by
  apply of_exact m
  intro x u v l _ eq step
  have identified := (m.sameIff u v).mpr (by
    rw [← eq]
    exact (m.sameIff u u).mp (saturates.equivalence.refl u))
  exact saturates.stepTarget identified step

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified
