module

public import Mathlib.Data.Set.Function
public import Mathlib.Data.Set.Prod

/-!
# Remembering a choice across interventions

A first observation is made of an occurrence. An intervention is
then chosen, and a second observation is made. What memory suffices
to choose *any* replacement with the same key? Only support is
observed. Neither the order nor the frequency of outcomes is tested.

This is the rectangle-cover problem for one intervention. For a family
of interventions the key of each occurrence must work for all of them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.CorrelationMemory

universe u v w z

variable {I : Type u} {A : Type v} {T : Type w} {B : T → Type z}
    (a : I → A) (b : (t : T) → I → B t)

/-- Witnesses of the two observations must be the same occurrence. -/
def joint (t : T) : Set (A × B t) := Set.range fun i => (a i,b t i)

/-- A replacement need only agree on its retained key. -/
def reconstructed {K : Type*} (k : I → K) (t : T) : Set (A × B t) :=
  {p | ∃ i j, k i = k j ∧ (a i,b t j) = p}

def Exact {K : Type*} (k : I → K) := ∀ t, reconstructed a b k t = joint a b t

def Cross (i j : I) := ∀ t, (a i,b t j) ∈ joint a b t

def Compatible (i j : I) := Cross a b i j ∧ Cross a b j i

variable {a b}

theorem exact_iff {K : Type*} {k : I → K} :
    Exact a b k ↔ ∀ i j, k i = k j → Compatible a b i j := by
  constructor
  · intro h
    have cross (i j : I) (same : k i = k j) : Cross a b i j := by
      intro t
      rw [← h t]
      exact ⟨i,j,same,rfl⟩
    exact fun i j s => ⟨cross i j s,cross j i s.symm⟩
  intro h t
  apply Set.Subset.antisymm
  · rintro _ ⟨i,j,s,rfl⟩
    exact (h i j s).1 t
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,i,rfl,rfl⟩

theorem exact_of_injective {K : Type*} {k : I → K} (inj : Function.Injective k) : Exact a b k :=
  exact_iff.mpr fun i _ h => by
    obtain rfl := inj h
    exact ⟨fun _ => ⟨i,rfl⟩,fun _ => ⟨i,rfl⟩⟩

theorem refl (i : I) : Compatible a b i i :=
  ⟨fun _ => ⟨i,rfl⟩,fun _ => ⟨i,rfl⟩⟩

theorem same_first {i j : I} (h : a i = a j) : Compatible a b i j :=
  ⟨fun _ => ⟨j, Prod.ext h.symm rfl⟩,fun _ => ⟨i,Prod.ext h rfl⟩⟩

theorem same_later {i j : I} (h : ∀ t, b t i = b t j) : Compatible a b i j :=
  ⟨fun t => ⟨i,Prod.ext rfl (h t)⟩,fun t => ⟨j,Prod.ext rfl (h t).symm⟩⟩

theorem keep_first : Exact a b a := exact_iff.mpr fun _ _ => same_first
theorem keep_later : Exact a b (fun i t => b t i) :=
  exact_iff.mpr fun _ _ h => same_later (congrFun h)

theorem may_merge {i j : I} :
    (∃ k : I → I, Exact a b k ∧ k i = k j) ↔ Compatible a b i j := by
  classical
  constructor
  · rintro ⟨_,ok,eq⟩
    exact exact_iff.mp ok i j eq
  intro allowed
  let k := fun x => if x = j then i else x
  refine ⟨k,exact_iff.mpr ?_,by by_cases h : i = j <;> simp [k,h]⟩
  intro x y h
  by_cases left : x = j <;> by_cases right : y = j
  · rw [left,right]; exact refl _
  · simp only [k, ite_eq_left left, ite_eq_right right] at h
    rw [left,← h]
    exact allowed.symm
  · simp only [k, ite_eq_right left, ite_eq_left right] at h
    rw [h,right]
    exact allowed
  · simp only [k, ite_eq_right left, ite_eq_right right] at h
    rw [h]
    exact refl _

/-- Even testing keys valued in the occurrence type suffices to
characterize a coarsest kernel for keys of arbitrary size. -/
def Coarsest (a : I → A) (b : (t : T) → I → B t) {K : Type*} (k : I → K) :=
  Exact a b k ∧ ∀ q : I → I, Exact a b q → ∀ i j, q i = q j → k i = k j

theorem coarsest_iff {K : Type*} {k : I → K} :
    Coarsest a b k ↔ ∀ i j, k i = k j ↔ Compatible a b i j := by
  constructor
  · intro h i j
    refine ⟨exact_iff.mp h.1 i j,fun compatible => ?_⟩
    obtain ⟨q,ok,eq⟩ := may_merge.mpr compatible
    exact h.2 q ok i j eq
  intro h
  exact ⟨exact_iff.mpr fun i j => (h i j).mp,
    fun _ e i j eq => (h i j).mpr (exact_iff.mp e i j eq)⟩

theorem Coarsest.forget {K L : Type*} {k : I → K} {q : I → L}
    (h : Coarsest a b k) (s : Exact a b q) {i j : I} (eq : q i = q j) : k i = k j :=
  (coarsest_iff.mp h i j).mpr (exact_iff.mp s i j eq)

theorem Coarsest.transitive {K : Type*} {k : I → K} (h : Coarsest a b k) :
    (∀ ⦃i j l⦄, Compatible a b i j → Compatible a b j l → Compatible a b i l) := by
  intro i j l e f
  simp only [← coarsest_iff.mp h] at e f ⊢
  exact e.trans f

theorem exists_coarsest :
    (∃ k : I → I → Prop, Coarsest a b k) ↔ (∀ ⦃i j l⦄, Compatible a b i j → Compatible a b j l → Compatible a b i l) := by
  refine ⟨fun ⟨_,h⟩ => h.transitive,fun tr => ⟨Compatible a b,coarsest_iff.mpr ?_⟩⟩
  intro i j
  constructor
  · intro h
    change Compatible a b i = Compatible a b j at h
    exact (congrFun h j).mpr (refl _)
  · intro c
    funext l
    exact propext ⟨tr c.symm,tr c⟩

/-- Each state describes a rectangle in every observation table.
An occurrence must be covered by the *same* state after any intervention. -/
structure Cover (a : I → A) (b : (t : T) → I → B t) (K : Type*) where
  left : K → Set A
  right : K → (t : T) → Set (B t)
  safe : ∀ k t, (left k ×ˢ right k t) ⊆ joint a b t
  total : ∀ i, ∃ k, a i ∈ left k ∧ ∀ t, b t i ∈ right k t

def Exact.cover {K : Type*} {k : I → K} (h : Exact a b k) : Cover a b K where
  left s := {x | ∃ i, k i = s ∧ a i = x}
  right s t := {y | ∃ j, k j = s ∧ b t j = y}
  safe s t := by
    rintro ⟨x,y⟩ ⟨⟨i,u,rfl⟩,j,v,rfl⟩
    exact (exact_iff.mp h i j (u.trans v.symm)).1 t
  total i := ⟨k i,⟨i,rfl,rfl⟩,fun _ => ⟨i,rfl,rfl⟩⟩

theorem cover_iff {K : Type*} :
    (∃ k : I → K, Exact a b k) ↔ Nonempty (Cover a b K) := by
  refine ⟨fun ⟨_,h⟩ => ⟨h.cover⟩,?_⟩
  rintro ⟨c⟩
  choose k h u using c.total
  have cross (i j : I) (same : k i = k j) : Cross a b i j := by
    intro t
    exact c.safe (k i) t ⟨h i,same.symm ▸ u j t⟩
  exact ⟨k,exact_iff.mpr fun i j s => ⟨cross i j s, cross j i s.symm⟩⟩

theorem blind_iff :
    Exact a b (fun _ => ()) ↔ ∀ t, joint a b t = Set.range a ×ˢ Set.range (b t) := by
  constructor
  · intro h t
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact ⟨⟨i,rfl⟩,⟨i,rfl⟩⟩
    · rintro ⟨x,y⟩ ⟨⟨i,rfl⟩,j,rfl⟩
      exact (exact_iff.mp h i j rfl).1 t
  intro h
  have cross (i j : I) : Cross a b i j := by
    intro t
    rw [h t]
    exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  exact exact_iff.mpr fun i j _ => ⟨cross i j,cross j i⟩

theorem visible_first (inj : Function.Injective a) :
    Coarsest a b (fun i t => b t i) := by
  apply coarsest_iff.mpr
  intro i j
  refine ⟨fun h => same_later (congrFun h),fun pair => funext fun t => ?_⟩
  obtain ⟨l,e⟩ := pair.1 t
  obtain rfl := inj (Prod.mk.inj e).1
  exact (Prod.mk.inj e).2

section Binary

variable {a : Bool → A} {b : (t : T) → Bool → B t}

theorem binary_iff :
    Exact a b (fun _ => ()) ↔ a false = a true ∨ ∀ t, b t false = b t true := by
  constructor
  · intro h
    by_cases same : a false = a true
    · exact .inl same
    right
    intro t
    obtain ⟨k,e⟩ := (exact_iff.mp h false true rfl).1 t
    cases k with
    | false => exact (Prod.mk.inj e).2
    | true => exact (same (Prod.mk.inj e).1.symm).elim
  intro h
  apply exact_iff.mpr
  intro i j _
  rcases h with left|right
  · apply same_first
    cases i <;> cases j <;> simp [left]
  · apply same_later
    intro t
    cases i <;> cases j <;> simp [right]

end Binary

section Single

variable {C : Type*} (a : I → A) (c : I → C)

def once (_ : Unit) := c

def ClosedCorners (r : Set (A × C)) :=
  ∀ x y u v, (x,u) ∈ r → (x,v) ∈ r → (y,v) ∈ r → (y,u) ∈ r

/-- For one fixed experiment, the system of possible pairs is
difunctional exactly when memory has a greatest admissible kernel. -/
theorem corners_iff :
    (∃ k : I → I → Prop, Coarsest a (once c) k) ↔
      ClosedCorners (joint a (once c) ()) := by
  rw [exists_coarsest]
  constructor
  · intro trans x y u v xu xv yv
    obtain ⟨i,ei⟩ := xu
    obtain ⟨j,ej⟩ := xv
    obtain ⟨l,el⟩ := yv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ei
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj el
    have ij : Compatible a (once c) i j := same_first (Prod.mk.inj ej).1.symm
    have jl : Compatible a (once c) j l := same_later fun _ => (Prod.mk.inj ej).2
    exact (trans ij jl).2 ()
  intro h i j l ij jl
  have move {i j l : I} (ij : Cross a (once c) i j) (jl : Cross a (once c) j l) :
      Cross a (once c) i l :=
    fun _ => h _ _ _ _ (jl ()) ⟨j,rfl⟩ (ij ())
  exact ⟨move ij.1 jl.1,move jl.2 ij.2⟩

end Single

namespace Controls

inductive Slip where
  | low | bridge | high

def early : Slip → Bool
  | .low | .bridge => false
  | .high => true

def later : Slip → Bool
  | .low => false
  | .bridge | .high => true

theorem two_repairs :
    Exact early (once later) early ∧ Exact early (once later) later :=
  ⟨keep_first,exact_iff.mpr fun _ _ h => same_later (fun _ => h)⟩

theorem missing_corner : (true,false) ∉ joint early (once later) () := by
  rintro ⟨i,h⟩
  cases i <;> cases h

theorem no_coarsest {K : Type*} (k : Slip → K) : ¬ Coarsest early (once later) k := by
  intro h
  have e : Compatible early (once later) .low .high :=
    h.transitive (j := .bridge) (same_first rfl) (same_later (fun _ => rfl))
  exact missing_corner (e.2 ())

theorem both_vary :
    Exact (Prod.fst : Bool × Bool → Bool) (once Prod.snd) (fun _ => ()) := by
  apply exact_iff.mpr
  exact fun i j _ => ⟨fun _ => ⟨(i.1,j.2),rfl⟩,fun _ => ⟨(j.1,i.2),rfl⟩⟩

def probe (side : Bool) (p : Bool × Bool) := if side then p.1 else p.2

theorem before_choice {K : Type*} (k : Bool × Bool → K) :
    Exact id probe k ↔ Function.Injective k := by
  refine ⟨fun h i j e => ?_,exact_of_injective⟩
  have both := (visible_first (b := probe) Function.injective_id).forget h e
  exact Prod.ext (congrFun both true) (congrFun both false)

end Controls

end Mettapedia.GSLT.Dynamics.CorrelationMemory
