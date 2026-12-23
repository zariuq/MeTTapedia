module

public import Mathlib.Data.Set.Function

/-!
# The least item distinctions needed to revalidate sets of answers

Each old row offers items. A question compares their images as sets.
The receiving side can use an arbitrary test of the reported *new*
images. Which item labels let it decide preservation of every row
under every possible replacement, including simultaneous deletions?

Removing the entire class of an old answer at one row and offering
one candidate in its place tests membership in precisely that class.
Items in classes absent from all old rows share one outside marker.
An unused item in an old class must still retain that class.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data.SupportRevision

open Set

universe u v w z

variable {X : Type u} {A : Type v} {B : Type w} {C : Type z}

abbrev Relation (X : Type u) (A : Type v) := X → A → Prop

def view (c : A → B) (r : Relation X A) (x : X) : Set B :=
  c '' {a | r x a}

def Keeps (r : Relation X A) (c : A → B) (s : Relation X A) :=
  ∀ x, view c r x = view c s x

variable (r : Relation X A) (c : A → B) (d : A → C)

def Seen (b : B) : Prop := ∃ x, b ∈ view c r x

open scoped Classical in
noncomputable def tag (a : A) : Option B :=
  if Seen r c (c a) then some (c a) else none

open scoped Classical in
/-- Replace all occurrences of the selected class in one row. -/
noncomputable def probe (x : X) (b : B) (a : A) : Relation X A :=
  fun y t => if y = x then (r y t ∧ c t ≠ b) ∨ t = a else r y t

theorem probe_iff {x : X} {b : B} (hit : b ∈ view c r x) (a : A) :
    Keeps r c (probe r c x b a) ↔ c a = b := by
  constructor
  · intro ok
    rw [ok] at hit
    obtain ⟨z,hz,e⟩ := hit
    change probe r c x b a x z at hz
    rw [probe,ite_eq_left rfl] at hz
    rcases hz with ⟨_,bad⟩ | rfl
    · exact (bad e).elim
    · exact e
  · intro supplied y
    by_cases h : y = x
    · subst y
      ext k
      simp only [view,mem_image,mem_ofPred_eq,probe]
      constructor
      · rintro ⟨z,hz,rfl⟩
        by_cases same : c z = b
        · exact ⟨a,Or.inr rfl,supplied.trans same.symm⟩
        · exact ⟨z,Or.inl ⟨hz,same⟩,rfl⟩
      · rintro ⟨z,⟨hz,_⟩|rfl,rfl⟩
        · exact ⟨z,hz,rfl⟩
        · rwa [supplied]
    · simp [view,probe,h]

theorem probe_view {a t : A} (same : d a = d t) (x : X) (b : B) :
    view d (probe r c x b a) = view d (probe r c x b t) := by
  funext y
  by_cases e : y = x
  · subst y
    have form (v : A) :
        view d (probe r c x b v) x = insert (d v) (d '' {z | r x z ∧ c z ≠ b}) := by
      unfold view
      have setEq : {z | probe r c x b v x z} = insert v {z | r x z ∧ c z ≠ b} := by
        ext z
        simp [probe,or_comm]
      rw [setEq, image_insert_eq]
    rw [form,form,same]
  · simp [view,probe,e]

/-- This arity of observer reads only sets of labels of proposed
items, but can otherwise perform any decision procedure. -/
def Sufficient : Prop :=
  ∃ q : (X → Set C) → Prop, ∀ s, q (view d s) ↔ Keeps r c s

theorem preserves_hit (h : Sufficient r c d) {a t : A}
    (seen : Seen r c (c a)) (eq : d a = d t) : c a = c t := by
  obtain ⟨x,hit⟩ := seen
  obtain ⟨q,law⟩ := h
  have yes := (law _).mpr ((probe_iff r c hit a).mpr rfl)
  rw [probe_view r c d eq,law,probe_iff r c hit] at yes
  exact yes.symm

theorem necessary (h : Sufficient r c d) {a t : A} (eq : d a = d t) :
    tag r c a = tag r c t := by
  by_cases ha : Seen r c (c a)
  · unfold tag; rw [preserves_hit r c d h ha eq]
  by_cases ht : Seen r c (c t)
  · unfold tag; rw [preserves_hit r c d h ht eq.symm]
  simp [tag,ha,ht]

theorem recover {a t : A} (seen : Seen r c (c a)) (eq : tag r c a = tag r c t) :
    c a = c t := by
  by_cases other : Seen r c (c t)
  · simpa only [tag,ite_eq_left seen,ite_eq_left other,Option.some.injEq] using eq
  · simp [tag,seen,other] at eq

theorem sufficient (labels : ∀ a t, d a = d t → tag r c a = tag r c t) :
    Sufficient r c d := by
  refine ⟨fun msg => ∀ x, (∀ a, d a ∈ msg x → c a ∈ view c r x) ∧
                         (∀ b ∈ view c r x, ∃ a, d a ∈ msg x ∧ c a = b), ?_⟩
  intro s
  constructor
  · intro test x
    ext b
    constructor
    · intro old
      obtain ⟨a,⟨t,ht,eq⟩,rfl⟩ := (test x).2 b old
      exact ⟨t,ht,(recover r c ⟨x,old⟩ (labels a t eq.symm)).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact (test x).1 a ⟨a,ha,rfl⟩
  · intro ok x
    constructor
    · rintro a ⟨t,ht,eq⟩
      have old : c t ∈ view c r x := (ok x).symm ▸
        (show c t ∈ view c s x from ⟨t,ht,rfl⟩)
      exact recover r c ⟨x,old⟩ (labels t a eq) ▸ old
    · intro b hb
      rw [ok] at hb
      obtain ⟨a,ha,rfl⟩ := hb
      exact ⟨a,⟨a,ha,rfl⟩,rfl⟩

theorem sufficient_iff :
    Sufficient r c d ↔ ∀ a t, d a = d t → tag r c a = tag r c t :=
  ⟨fun h _ _ => necessary r c d h, sufficient r c d⟩

/-- No search through a space of explanations is needed to use the
coarsest labels. Direct equality of the two new tables suffices. -/
theorem tag_keeps (s : Relation X A) :
    Keeps r (tag r c) s ↔ Keeps r c s := by
  constructor
  · intro equality
    obtain ⟨q,h⟩ := sufficient r c (tag r c) (fun _ _ h => h)
    exact (h s).mp ((funext equality) ▸ (h r).mpr (fun _ => rfl))
  · intro equality x
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      have inside : c a ∈ view c s x := (equality x) ▸
        (show c a ∈ view c r x from ⟨a,ha,rfl⟩)
      obtain ⟨b,hb,eq⟩ := inside
      exact ⟨b,hb,by unfold tag; rw [eq]⟩
    · rintro ⟨a,ha,rfl⟩
      have inside : c a ∈ view c r x := (equality x).symm ▸
        (show c a ∈ view c s x from ⟨a,ha,rfl⟩)
      obtain ⟨b,hb,eq⟩ := inside
      exact ⟨b,hb,by unfold tag; rw [eq]⟩

end Mettapedia.Data.SupportRevision
