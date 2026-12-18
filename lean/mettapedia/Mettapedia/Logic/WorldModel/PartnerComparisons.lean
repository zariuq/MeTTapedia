module

public import Mettapedia.Logic.WorldModel.TrialCorrespondence
public import Mathlib.Logic.Relation

/-!
# Consensus from a restricted set of comparisons

A comparison may carry constraints shared by both replies. The
question is whether there is *any* disagreement, not how many pairs
disagree. For this observer the comparison graph need only connect
the eligible replies. The bound counts comparisons of a fixed plan,
not the work needed to discover a partner or validate an alignment.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.PartnerComparisons

open Relation ReferenceAlignment

variable {X E H : Type*} (p q : E → X)

def Edge (x y : X) := ∃ i, p i = x ∧ q i = y

def Enough := ∀ x y, EqvGen (Edge p q) x y

theorem agreed (ok : Enough p q) (f : X → H) :
    (∀ i, f (p i) = f (q i)) ↔ ∀ x y, f x = f y := by
  constructor
  · intro test x y
    have path := ok x y
    induction path with
    | rel _ _ link => obtain ⟨i,rfl,rfl⟩ := link; exact test i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first last => exact first.trans last
  · exact fun all i => all _ _

/-- Boolean counterexamples already detect every missing component. -/
theorem cuts :
    (∀ color : X → Bool, (∀ i, color (p i) = color (q i)) → ∀ x y, color x = color y) ↔
      Enough p q := by
  classical
  constructor
  · intro test a b
    let color := fun x => decide (EqvGen (Edge p q) a x)
    have same := test color (fun i => by
      have e : EqvGen (Edge p q) (p i) (q i) := .rel _ _ ⟨i,rfl,rfl⟩
      exact decide_eq_decide.mpr ⟨fun h => .trans _ _ _ h e, fun h =>
        .trans _ _ _ h (.symm _ _ e)⟩) a b
    apply of_decide_eq_true
    exact same.symm.trans (show color a = true from decide_eq_true (.refl _))
  · exact fun ok color => (agreed p q ok color).mp

theorem lower [Fintype X] [Fintype E] (ok : Enough p q) (x : X) :
    Fintype.card X ≤ 1 + Fintype.card E := by
  let panel : Plan X Bool E := ⟨p,q,fun _ => false⟩
  have connected : panel.connected false true := fun c h =>
    (cuts p q).mpr ok c fun i => h i (.inl rfl)
  exact (panel.lower x connected).trans (Nat.add_le_add_left (Fintype.card_subtype_le _) 1)

theorem star (x : X) :
    Enough (fun _ : {y // y ≠ x} => x) Subtype.val := by
  apply (cuts _ _).mp
  intro color test a b
  have anchored (y : X) : color x = color y := by
    by_cases h : y = x
    · exact congrArg color h.symm
    · exact test ⟨y,h⟩
  exact (anchored a).symm.trans (anchored b)

theorem star_size [Fintype X] (x : X) [Fintype {y // y ≠ x}] :
    Fintype.card {y // y ≠ x} = Fintype.card X - 1 := by
  classical
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun y => y = x)

/-- If both sides must share an exact key, all comparisons stay in
one key class. The test is complete for arbitrary decisions iff
there is only one occupied key. -/
theorem shared_key {K : Type*} (key : X → K) :
    Enough (fun pair : {z : X × X // key z.1 = key z.2} => pair.val.1)
      (fun pair => pair.val.2) ↔ ∀ x y, key x = key y := by
  constructor
  · intro ok
    exact (agreed _ _ ok key).mp (fun pair => pair.property)
  · intro same x y
    exact .rel _ _ ⟨⟨(x,y),same x y⟩,rfl,rfl⟩

open TrialCorrespondence

section Trial

variable {A B P V : Type*}
  (left : A → P → V) (right : B → P → V) (fields : Set P) (x : A)

abbrev Candidates := {y // signatureOf fields (left x) = signatureOf fields (right y)}

/-- Once the block has been validated globally, a connected schedule
within it decides agreement across all complete dictionaries. -/
theorem all_predictions (ok : (feasible left right fields).Nonempty)
    (l r : E → Candidates left right fields x) (cover : Enough l r) (read : B → H) :
    (∀ i, read (l i).val = read (r i).val) ↔
      ∃ h, ∀ e ∈ feasible left right fields, read (e x) = h := by
  rw [agreed l r cover (fun y => read y.val)]
  obtain ⟨e,he⟩ := ok
  have mem (f : A ≃ B) (hf : f ∈ feasible left right fields) :
      signatureOf fields (left x) = signatureOf fields (right (f x)) :=
    (feasible_iff ..).mp hf x
  constructor
  · intro all
    exact ⟨read (e x),fun f hf => all ⟨f x,mem f hf⟩ ⟨e x,mem e he⟩⟩
  · rintro ⟨h,fixed⟩ a b
    have same := (forced_iff left right fields ⟨e,he⟩ x read h).mp fixed
    exact (same a a.property).trans (same b b.property).symm

end Trial
end Mettapedia.Logic.WorldModel.PartnerComparisons
