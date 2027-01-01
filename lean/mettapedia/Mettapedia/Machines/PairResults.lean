module

public import Mettapedia.Machines.ReferenceWidth

/-!
# Sharing answers under exchange of two arguments

A cached result is stored once with its original orientation. A reader
uses it unchanged in that orientation, applying the reversal operation
only on crossing to the other one. Correctness is stated for a relation
of admissible answers. It therefore includes directed proofs, several
possible witnesses and a distinction between a completed negative answer
and no stored answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PairResults

variable {C R : Type}

structure Request (C : Type) where
  context : C
  left : Nat
  right : Nat
  deriving DecidableEq

namespace Request

def reverse (q : Request C) : Request C := ⟨q.context,q.right,q.left⟩

theorem twice (q : Request C) : q.reverse.reverse = q := rfl

def key (q : Request C) := (q.context, min q.left q.right, max q.left q.right)
def direction (q : Request C) := decide (q.right < q.left)

theorem exchange (q : Request C) : q.reverse.key = q.key := by
  simp [key,reverse,min_comm,max_comm]

theorem same {p q : Request C} :
    p.key = q.key ↔ p = q ∨ p = q.reverse := by
  constructor
  · obtain ⟨c,x,y⟩ := p
    obtain ⟨d,a,b⟩ := q
    simp only [key,Prod.mk.injEq,reverse,Request.mk.injEq]
    rintro ⟨rfl,h,k⟩
    simp only [true_and]
    omega
  · rintro (rfl|rfl)
    · rfl
    · exact exchange q

theorem diagonal {q : Request C} (same : q.left = q.right) : q.reverse = q := by
  obtain ⟨c,x,y⟩ := q
  change x = y at same
  subst y
  rfl

theorem flips {q : Request C} (ne : q.left ≠ q.right) :
    q.reverse.direction ≠ q.direction := by
  unfold direction reverse
  simp only [ne_eq,decide_eq_decide]
  omega

end Request

structure Entry (C R : Type) where
  origin : Request C
  answer : R

variable (valid : Request C → R → Prop) (flip : R → R)

/-- An entry used in reverse need only supply an admissible answer.
For diagonal pairs the change of orientation never happens. -/
def Reversible :=
  ∀ q : Request C, q.left ≠ q.right → ∀ r, valid q r → valid q.reverse (flip r)

def fetch [DecidableEq C] (e : Entry C R) (q : Request C) : Option R :=
  if e.origin.key = q.key then
    some (if e.origin.direction = q.direction then e.answer else flip e.answer)
  else none

theorem direct [DecidableEq C] (e : Entry C R) :
    fetch flip e e.origin = some e.answer := by simp [fetch]

theorem backward [DecidableEq C] (e : Entry C R) (ne : e.origin.left ≠ e.origin.right) :
    fetch flip e e.origin.reverse = some (flip e.answer) := by
  simp only [fetch,Request.exchange,↓reduceIte]
  rw [ite_eq_right (Ne.symm (Request.flips ne))]

theorem precise [DecidableEq C] :
    (∀ e : Entry C R, valid e.origin e.answer → ∀ q r,
      fetch flip e q = some r → valid q r) ↔ Reversible valid flip := by
  constructor
  · exact fun usable p ne a ok =>
      usable ⟨p,a⟩ ok p.reverse _ (backward flip ⟨p,a⟩ ne)
  · rintro stable e auth q r hit
    by_cases same : q = e.origin
    · subst q; rw [direct] at hit; cases hit; exact auth
    have swapped : q = e.origin.reverse := by
      by_cases good : e.origin.key = q.key
      · exact Request.same.mp good.symm |>.resolve_left same
      simp only [fetch,good,↓reduceIte] at hit
      contradiction
    subst q
    have ne : e.origin.left ≠ e.origin.right := by
      intro eq
      apply same
      exact Request.diagonal eq
    rw [backward flip e ne] at hit
    cases hit
    exact stable _ ne _ auth

theorem bool_iff (test : Request C → Bool) :
    Reversible (fun q b => b = test q) id ↔ ∀ q, test q = test q.reverse := by
  constructor
  · intro stable q
    by_cases same : q.left = q.right
    · have eq : q.reverse = q := Request.diagonal same
      rw [eq]
    exact stable q same _ rfl
  · exact fun h q _ _ ok => ok.trans (h q)

theorem uniform [DecidableEq C] (x y : Request C) :
    (∀ observe : Request C → Bool, (∀ q, observe q = observe q.reverse) →
      observe x = observe y) ↔ x.key = y.key := by
  constructor
  · intro all
    have test := all (fun q => decide (q.key = y.key)) (by simp [Request.exchange])
    simpa using test
  · intro keys observe sym
    rcases Request.same.mp keys with rfl|rfl
    · rfl
    · exact (sym _).symm

/-- Among keys supporting *all* symmetric observations, no encoding
can identify any additional pairs. -/
theorem least [DecidableEq C] {K : Type} [DecidableEq K] (qs : Finset (Request C))
    (other : Request C → K)
    (protects : ∀ x ∈ qs, ∀ y ∈ qs, other x = other y →
      ∀ f : Request C → Bool, (∀ q, f q = f q.reverse) → f x = f y) :
    (qs.image Request.key).card ≤ (qs.image other).card := by
  classical
  by_cases populated : Nonempty (Request C)
  · let fallback := Classical.choice populated
    let choose := fun k : K => if h : ∃ q ∈ qs, other q = k then
      Classical.choose h else fallback
    have good (q : Request C) (h : q ∈ qs) :
        choose (other q) ∈ qs ∧ other (choose (other q)) = other q := by
      have hit : ∃ p ∈ qs, other p = other q := ⟨q,h,rfl⟩
      dsimp only [choose]
      rw [dite_eq_left hit]
      exact Classical.choose_spec hit
    have sub : qs.image Request.key ⊆ (qs.image other).image (Request.key ∘ choose) := by
      intro k live
      obtain ⟨q,inList,rfl⟩ := Finset.mem_image.mp live
      obtain ⟨present,eq⟩ := good q inList
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem other inList,
        (uniform ..).mp (protects _ present q inList eq)⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  · have empty : qs = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun x _ => populated ⟨x⟩
    simp [empty]

theorem one_way :
    ¬ Reversible (fun q : Request Unit => fun b => b = decide (q.left < q.right)) id := by
  intro valid
  have wrong := valid ⟨(),0,1⟩ (by decide) true rfl
  cases wrong

end Mettapedia.Machines.PairResults
