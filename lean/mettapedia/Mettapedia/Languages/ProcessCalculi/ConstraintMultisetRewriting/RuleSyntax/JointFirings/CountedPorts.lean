module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Locality
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ResourceOccupationCounting

/-! # Counted observation of labelled occurrences

The rows of one label form a fibre. Takes are injections into the fibre; reads
may alias other reads but not a take. The product counts concrete assignments,
not distinct projected values. Grouping by labels never decides guards about
unsolved variables or allocates fresh output identities. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CountedPorts
open ResourceOccupationCounting
open Interface (Frames)

def fibre {O A : Type*} [DecidableEq A] (present : Finset O) (label : O → A) (a : A) :=
  present.filter fun o => label o = a

private def flatten {O A : Type*} [DecidableEq A] (w : Finset O) (lab : O → A) (a : A) :
    {x : w // lab x.val = a} ≃ ↥(fibre w lab a) where
  toFun x := ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2,x.2⟩⟩
  invFun x := ⟨⟨x.1,(Finset.mem_filter.mp x.2).1⟩,(Finset.mem_filter.mp x.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Counts lose exactly the names of live copies. The same bijection
transports *all* ports and seen witnesses; it is not chosen afresh per read. -/
theorem counts_eq_iff {O O' A : Type*} [DecidableEq A]
    (w : Finset O) (v : Finset O') (l : O → A) (r : O' → A) :
    (∀ a, (fibre w l a).card = (fibre v r a).card) ↔
      ∃ e : w ≃ v, ∀ o : w, r (e o).val = l o.val := by
  classical
  constructor
  · intro same
    let f (a : A) : {x : w // l x.val = a} ≃ {x : v // r x.val = a} :=
      ((flatten w l a).trans ((Fintype.card_eq.mp (by simpa using same a) :
        Nonempty (↥(fibre w l a) ≃ ↥(fibre v r a))).some)).trans (flatten v r a).symm
    exact ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩
  · rintro ⟨e,same⟩ a
    let f : {x : w // l x.val = a} ≃ {x : v // r x.val = a} :=
      e.subtypeEquiv (fun o => by rw [same])
    simpa using Fintype.card_congr (((flatten w l a).symm.trans f).trans (flatten v r a))

/-- For an observation on finite presentations, factoring through counts is
equivalent to being insensitive to the labelling of the live copies. -/
theorem observable_iff {O A B : Type*} [DecidableEq A] (obs : Finset O → (O → A) → B) :
    (∀ w v l r, (∀ a, (fibre w l a).card = (fibre v r a).card) → obs w l = obs v r) ↔
      ∀ (w v : Finset O) (l r : O → A) (e : w ≃ v), (∀ o : w, r (e o).val = l o.val) → obs w l = obs v r := by
  constructor
  · intro h w v l r e same
    exact h _ _ _ _ ((counts_eq_iff ..).2 ⟨e,same⟩)
  · intro h w v l r counts
    obtain ⟨e,same⟩ := (counts_eq_iff ..).1 counts
    exact h _ _ _ _ e same

theorem take_iff {O A : Type*} [DecidableEq A] (present : Finset O) (label : O → A)
    (a : A) (k : Nat) :
    Nonempty (Fin k ↪ ↥(fibre present label a)) ↔ k ≤ (fibre present label a).card := by
  classical
  simpa using (Function.Embedding.nonempty_iff_card_le (α := Fin k) (β := ↥(fibre present label a)))

theorem assignments {O A : Type*} [Fintype A] [DecidableEq A] [DecidableEq O]
    (w : Finset O) (label : O → A) (takes reads : A → Nat) :
    Fintype.card ((a : A) → MixedSelection (fibre w label a) (takes a) (reads a)) =
      ∏ a, (fibre w label a).card.descFactorial (takes a) *
        ((fibre w label a).card - takes a) ^ reads a := by
  classical
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun a _ => card_mixed_selections _ _ _

/-- Counts of distinct labels matching the test are added *after* applying
the solution. Different labels may then satisfy the very same query. -/
theorem sum_matching {O A : Type*} [DecidableEq A] (w : Finset O) (label : O → A)
    (test : A → Prop) [DecidablePred test] :
    (w.filter fun o => test (label o)).card =
      ∑ a ∈ (w.image label).filter test, (fibre w label a).card := by
  classical
  let selected := w.filter fun o => test (label o)
  have joined : selected.image label = (w.image label).filter test := by
    ext a
    simp [selected]
    grind
  rw [← joined]
  have count := Finset.card_eq_sum_card_fiberwise (s := selected) (t := selected.image label)
    (f := label) (fun x hx => Finset.mem_image_of_mem _ hx)
  refine count.trans (Finset.sum_congr rfl fun a ha => ?_)
  congr 1
  ext o
  have ta : test a := (Finset.mem_filter.mp (joined ▸ ha)).2
  simp [selected, fibre]
  grind

/-- Replacing all assignments of the grouped ports by a single weighted
answer is exact iff every assignment contributes that answer. Empty fibres
contribute zero, not one guessed representative. -/
theorem weighted_publication {O A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq O]
    (w : Finset O) (label : O → A) (takes reads : A → Nat)
    (out : ((a : A) → MixedSelection (fibre w label a) (takes a) (reads a)) → B) (v : B) :
    Finset.univ.val.map out = Multiset.replicate
        (∏ a, (fibre w label a).card.descFactorial (takes a) * ((fibre w label a).card - takes a) ^ reads a) v ↔
      ∀ asgn, out asgn = v := by
  classical
  rw [← assignments w label takes reads]
  constructor
  · intro eq a
    have mem : out a ∈ Finset.univ.val.map out :=
      Multiset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩
    rw [eq] at mem
    exact Multiset.eq_of_mem_replicate mem
  · intro constant
    rw [show out = fun _ => v from funext constant, Multiset.map_const']
    rfl

theorem checks_at_solution {Obj : Type*} {Tm Hom} (X : Frames (Obj := Obj) Tm Hom)
    {a b : Obj} (σ : Hom a b) {O : Type*} (w : Finset O) (label : O → Tm a) (p : Tm a) :
    let test := fun t => X.E (X.act σ p) (X.act σ t)
    let n := (matchesAt X σ label w p).card
    (checkHolds X σ label w (.predicate .any p) ↔ 0 < n) ∧
    (checkHolds X σ label w (.predicate .none p) ↔ n = 0) ∧
    (∀ k, checkHolds X σ label w (.count p k) ↔ n = k) ∧
    (by classical exact n = ∑ t ∈ (w.image label).filter test, (fibre w label t).card) := by
  classical
  refine ⟨?_, ?_, fun _ => Iff.rfl, ?_⟩
  · rw [checkHolds_predicate_iff, Finset.card_pos]
    rfl
  · rw [checkHolds_predicate_iff, Finset.card_eq_zero]
    rfl
  · exact sum_matching w label (fun t => X.E (X.act σ p) (X.act σ t))

/-- A walk of two read positions may use one copy twice or use both copies.
Both project to the same pair of labels, but no renaming changes aliasing. -/
theorem aliasing_is_not_a_renaming :
    (∀ π : Equiv.Perm Bool, [false,false].map π ≠ [false,true]) ∧
    Fintype.card (MixedSelection (Finset.univ : Finset Bool) 0 2) = 4 := by
  constructor
  · intro π; simp
  · rw [card_mixed_selections]; decide

#print axioms assignments
#print axioms weighted_publication
#print axioms observable_iff
#print axioms checks_at_solution
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.CountedPorts
