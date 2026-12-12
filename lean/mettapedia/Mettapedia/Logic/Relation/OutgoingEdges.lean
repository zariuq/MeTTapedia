module

public import Mathlib.Logic.Relation

/-! # Reachability after changing outgoing edges at a single vertex

A finite walk may use the new edges repeatedly. Its endpoint can already be
reached by keeping the prefix before the first use and the suffix after the
last. Both pieces use only the retained relation.
-/

@[expose] public section

namespace Mettapedia.Logic.Relation

open _root_.Relation (ReflTransGen)

theorem reachable_with_outgoing_iff {α : Type*} (retained : α → α → Prop)
    (owner : α) (added : α → Prop) (source target : α) :
    ReflTransGen (fun a b => retained a b ∨ a = owner ∧ added b) source target ↔
      ReflTransGen retained source target ∨
        ReflTransGen retained source owner ∧ ∃ b, added b ∧ ReflTransGen retained b target := by
  constructor
  · intro walk
    induction walk with
    | refl => exact Or.inl .refl
    | tail _ step ih =>
      rcases step with kept | ⟨rfl, new⟩
      · rcases ih with prior | ⟨before, b, first, after⟩
        · exact Or.inl (prior.tail kept)
        · exact Or.inr ⟨before, b, first, after.tail kept⟩
      · exact Or.inr ⟨ih.elim id And.left, _, new, .refl⟩
  · have lift : ∀ {a b}, ReflTransGen retained a b →
        ReflTransGen (fun a b => retained a b ∨ a = owner ∧ added b) a b :=
      fun path => _root_.Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ path
    rintro (kept | ⟨before, b, new, after⟩)
    · exact lift kept
    · exact ((lift before).tail (Or.inr ⟨rfl, new⟩)).trans (lift after)

end Mettapedia.Logic.Relation
