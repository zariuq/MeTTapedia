module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SetMemberEdits

/-! # Editing a known occurrence before the rest of a collection is known
The producer of a residual supplies a list of members later. The collection
kind specifies which presentation differences can be observed. Keeping an
ordered occurrence is not the same operation as replacing a whole set class.
No rule is allowed to take an unknown tail for an empty one. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenMemberEdits
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CanonicalBags
open SetMemberEdits (has edit)

def value (kind : CollType) (xs : List Pattern) := canon (.collection kind xs none)

theorem same_set (xs ys : List Pattern) :
    value .hashSet xs = value .hashSet ys ↔ ∀ q, has xs q ↔ has ys q := by
  constructor
  · intro eq
    simp only [value,canon_collection,Pattern.collection.injEq,true_and,and_true] at eq
    exact fun q => (presents_of_arrange_eq (kind := .hashSet) eq).mem (canon q)
  · intro h
    apply canon_collection_of_presents
    intro v; constructor
    · intro seen; obtain ⟨q,_,rfl⟩ := List.mem_map.mp seen; exact (h q).mp seen
    · intro seen; obtain ⟨q,_,rfl⟩ := List.mem_map.mp seen; exact (h q).mpr seen

/-- At a selected *occurrence*, replacement commutes with any member
interpretation and any supplied suffix. Equal siblings (even newly equal
ones) keep their own positions. This gives the bag and sequence case;
it isn't a licence to apply a one-position edit as a logical set edit. -/
theorem occurrence (f : Pattern → Pattern) (l r tail : List Pattern) (a b : Pattern) :
    let source := ((l++a::r).map f)++tail
    source[l.length]? = some (f a) ∧
      source.set l.length (f b) = ((l++b::r).map f)++tail := by
  intro source
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => exact ⟨ih.1,congrArg (f x :: ·) ih.2⟩

/-- Compare success and the resulting extensional set. The late path
edits the materialized set directly, including any aliases introduced by
interpretation or present in the tail. -/
def early (f : Pattern → Pattern) (xs tail : List Pattern) (a b : Pattern) :=
  (edit xs a b).map (fun ys => value .hashSet (ys.map f ++ tail))
def late (f : Pattern → Pattern) (xs tail : List Pattern) (a b : Pattern) :=
  (edit (xs.map f ++ tail) (f a) (f b)).map (value .hashSet)

private theorem image_member (f : Pattern → Pattern) (xs tail : List Pattern) (q : Pattern) :
    has (xs.map f ++ tail) q ↔ (∃ x ∈ xs, canon (f x) = canon q) ∨ has tail q := by
  simp [has,List.mem_map,Function.comp_def]

/-- Only members in the removed class need to respect its interpretation. -/
def Respects (f : Pattern → Pattern) (xs : List Pattern) (a : Pattern) : Prop :=
  ∀ x ∈ xs, canon x = canon a → canon (f x) = canon (f a)

def Isolated (f : Pattern → Pattern) (xs tail : List Pattern) (a : Pattern) : Prop :=
  (∀ x ∈ xs, canon (f x) = canon (f a) → canon x = canon a) ∧ ¬has tail (f a)

private theorem survivors (f : Pattern → Pattern) (xs tail : List Pattern) (a b q : Pattern) :
    has ((b :: xs.filter (fun x => decide (canon x ≠ canon a))).map f ++ tail) q ↔
      canon q = canon (f b) ∨ (∃ x ∈ xs, canon x ≠ canon a ∧ canon (f x) = canon q) ∨ has tail q := by
  rw [image_member]
  simp only [List.mem_cons,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨x,(rfl|⟨h,ne⟩),eq⟩|h)
    · exact .inl eq.symm
    · exact .inr (.inl ⟨x,h,ne,eq⟩)
    · exact .inr (.inr h)
  · rintro (eq|⟨x,h,ne,eq⟩|h)
    · exact .inl ⟨b,.inl rfl,eq.symm⟩
    · exact .inl ⟨x,.inr ⟨h,ne⟩,eq⟩
    · exact .inr h

/-- A known successful class edit can run before instantiation *exactly*
when the changed class is unchanged in value, or no other known member
nor any tail member becomes an alias. There is no global injectivity
hypothesis on substitution. -/
theorem set_exact (f : Pattern → Pattern) (xs tail : List Pattern) (a b : Pattern)
    (present : has xs a) (respects : Respects f xs a) :
    early f xs tail a b = late f xs tail a b ↔ canon (f a) = canon (f b) ∨ Isolated f xs tail a := by
  obtain ⟨original,member,same⟩ := List.mem_map.mp present
  have there : has (xs.map f ++ tail) (f a) := (image_member ..).mpr (.inl ⟨original,member,respects _ member same⟩)
  obtain ⟨after,hit⟩ := Option.isSome_iff_exists.mp ((SetMemberEdits.present_iff (xs.map f ++ tail) (f a) (f b)).mpr there)
  have old : edit xs a b = some (b :: xs.filter (fun x => decide (canon x ≠ canon a))) := ite_eq_left present
  simp only [early,late,old,hit,Option.map_some,Option.some.injEq,same_set]
  have atQ (q) := SetMemberEdits.membership hit q
  constructor
  · intro eq
    by_cases identical : canon (f a) = canon (f b)
    · exact .inl identical
    · right
      have gone : ¬has after (f a) := by rw [atQ]; simp [identical]
      have miss := mt (eq (f a)).mp gone
      rw [survivors] at miss
      refine ⟨?_,fun h => miss (.inr (.inr h))⟩
      intro x hx sameImage
      by_contra diff; exact miss (.inr (.inl ⟨x,hx,diff,sameImage⟩))
  · intro safe q
    rw [atQ,survivors,image_member]
    constructor
    · rintro (new_|other|extra)
      · exact .inl new_
      · obtain ⟨x,hx,diff,eq⟩ := other
        by_cases alias_ : canon q = canon (f a)
        · rcases safe with h|h
          · exact .inl (alias_.trans h)
          · exact (diff (h.1 x hx (eq.trans alias_))).elim
        · exact .inr ⟨.inl ⟨x,hx,eq⟩,alias_⟩
      · by_cases alias_ : canon q = canon (f a)
        · rcases safe with h|h
          · exact .inl (alias_.trans h)
          · exact (h.2 (show canon (f a) ∈ tail.map canon from alias_ ▸ (show canon q ∈ tail.map canon from extra))).elim
        · exact .inr ⟨.inr extra,alias_⟩
    · rintro (new_|⟨(⟨x,hx,im⟩|extra),diff⟩)
      · exact .inl new_
      · exact .inr (.inl ⟨x,hx,fun was => diff (im.symm.trans (respects _ hx was)),im⟩)
      · exact .inr (.inr extra)

theorem missing_exact (f : Pattern → Pattern) (xs tail : List Pattern) (a b : Pattern) (absent : ¬has xs a) :
    early f xs tail a b = late f xs tail a b ↔ ¬has (xs.map f ++ tail) (f a) := by
  have no : edit xs a b = none := ite_eq_right absent
  simp only [early,late,no,Option.map_none]
  cases h : edit (xs.map f ++ tail) (f a) (f b) with
  | none => have hit := SetMemberEdits.present_iff (xs.map f ++ tail) (f a) (f b); simp_all
  | some out => have hit := (SetMemberEdits.present_iff ..).mp (Option.isSome_iff_exists.mpr ⟨out,h⟩); simp [hit]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OpenMemberEdits
