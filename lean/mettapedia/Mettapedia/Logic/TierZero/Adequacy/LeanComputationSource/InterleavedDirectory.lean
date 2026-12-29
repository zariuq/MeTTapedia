module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleTrials

/-!
# A single vocabulary for all prefixes

A directory may reserve addresses for declarations still to come.
Each table update either retains a given field or writes it
independently of the previous directory. Thus registering any
prefix a second time preserves the complete table, even when the
whole input would be rejected.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

namespace Interleaving

variable {N : Type} [DecidableEq N] {D E : Index N} {f : Key → N} {large : Bool}
    {all xs : List Command} {i : N} {n : Name} {e : Entry} {c : Command}

private theorem repeated {α : Type} (get : Index N → α)
    (update : ∀ e, (∀ D, get (put f large e D) = get D) ∨
      ∃ x, ∀ D, get (put f large e D) = x) (es : List Entry) :
    get (table f large es (table f large es D)) = get (table f large es D) := by
  have cumulative : (∀ E, get (table f large es E) = get E) ∨
      ∃ x, ∀ E, get (table f large es E) = x := by
    induction es with
    | nil => exact .inl fun _ => rfl
    | cons e es ih =>
      rcases update e with pass | ⟨x,write⟩
      · rcases ih with keep | ⟨x,set⟩
        · exact .inl fun E => (pass (table f large es E)).trans (keep E)
        · exact .inr ⟨x,fun E => (pass (table f large es E)).trans (set E)⟩
      exact .inr ⟨x,fun E => write (table f large es E)⟩
  rcases cumulative with keep | ⟨_,set⟩
  · exact keep _
  exact (set _).trans (set _).symm

omit [DecidableEq N] in
private theorem same (cards : ∀ i, D.cards i = E.cards i)
    (raw : ∀ n, D.route.raw n = E.route.raw n)
    (locate : ∀ n, D.route.locate n = E.route.locate n)
    (numbers : D.route.numbers = E.route.numbers) (texts : D.route.texts = E.route.texts) :
    D = E := by
  have c := funext cards
  have r := funext raw
  have l := funext locate
  obtain ⟨_,⟨_,_,_,_⟩⟩ := D
  obtain ⟨_,⟨_,_,_,_⟩⟩ := E
  congr

theorem twice (f : Key → N) (large : Bool) (es : List Entry) (D : Index N) :
    table f large es (table f large es D) = table f large es D := by
  apply same
  · intro i
    apply repeated (fun E => E.cards i) _ es
    intro e
    by_cases h : i = f (key e)
    · exact .inr ⟨_,fun _ => ite_eq_left h⟩
    exact .inl fun _ => ite_eq_right h
  · intro n
    apply repeated (fun E => E.route.raw n) _ es
    intro e
    by_cases h : n = owner (key e)
    · exact .inr ⟨_,fun _ => ite_eq_left h⟩
    exact .inl fun _ => ite_eq_right h
  · intro n
    apply repeated (fun E => E.route.locate n) _ es
    intro e
    by_cases h : n ∈ exports e
    · exact .inr ⟨_,fun _ => ite_eq_left h⟩
    exact .inl fun _ => ite_eq_right h
  · apply repeated (fun E => E.route.numbers) _ es
    intro e
    by_cases h : key e = .inl .natural
    · exact .inr ⟨_,fun _ => ite_eq_left h⟩
    exact .inl fun _ => ite_eq_right h
  · exact repeated (fun E => E.route.texts) (fun _ => .inl fun _ => rfl) es

structure Prepared (D : Index N) (f : Key → N) (large : Bool) (all : List Command) : Prop where
  assigned : Labels D f all
  fixed : ∀ xs, List.IsPrefix xs all → directory f large xs D = D

theorem prepare (labels : Labels D f all) (large : Bool) :
    Prepared (directory f large all D) f large all := by
  constructor
  · have assigned : ∀ e ∈ published all, D.refer (f (key e)) = owner (key e) :=
      fun e h => labels.1 _ (List.mem_append_left _ (List.mem_map_of_mem h))
    rw [Labels,directory,same_names large assigned]
    exact ⟨labels.1,fun _ h => same_raw large assigned (labels.2 _ h)⟩
  · rintro xs ⟨rest,rfl⟩
    rw [directory,directory,published_append,table,table,List.foldr_append]
    exact twice f large (published xs) (directory f large rest D)

theorem Prepared.prefix_labels (h : Prepared D f large all) (cut : List.IsPrefix xs all) : Labels D f xs := by
  obtain ⟨_,rfl⟩ := cut
  exact h.assigned.restrict

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
