module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.SharedKnowledge

/-!
# At most one match learns a fact about the entry state

A match leaves an entry open when each solution of the entry knowledge
can still be used with an appropriate assignment of its private names.
It suffices to check a substitution that solves the match without
changing the inherited terms.

With no learning matches, take the public values of the member whose
checks we are examining. With one learning match, use its public values.
In the latter case the others must have no observations of varying rows.
In both cases a local counterexample survives combination.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation

open Interface (Frames)
open MeTTaCalculus.OccurrenceCommits (Enabled)

universe u v w z k

variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
    {O : Type z} {E : Extensions.{u,w,k} Hom} {P : Program Tm}
    {X : Frames Tm Hom} {s : State Tm O} {x : E.Ext s.frame}
    {m : Member O E P x} {l : List (Member O E P x)} {b c : Obj}

variable {p : Phase}

def Neutral (p : Phase) (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (m : Member O E P y) : Prop :=
  ∀ b, ∀ u v : Hom (E.target y) b, X.Models u (p.information X s m) →
    X.Models v (X.applyStore (E.weaken y) s.knowledge) →
      ∃ w, X.Models w (p.information X s m) ∧ Entry X s (E.weaken y) v w

/-- A local substitution can be committed inside any ambient assignment
if it has solved the new equations and leaves the public terms fixed. -/
theorem neutral_of_solution {ρ : Hom (E.target x) (E.target x)}
    (solved : X.Models ρ (p.added X s m))
    (same : Entry X s (E.weaken x) (X.id _) ρ) : Neutral p X s m := by
  intro b _ v _ initial
  have kept : Entry X s (E.weaken x) v (X.comp v ρ) := by
    intro t ht
    have old := same t ht
    rw [X.act_id] at old
    rw [X.act_comp]
    exact X.preserves v old
  refine ⟨_,?_,kept⟩
  exact (Frames.models_append _ _ _).mpr ⟨kept.symm.models initial,Frames.models_comp solved v⟩

theorem neutral_of_fixed
    (fixed : ∀ t, s.Mentions t → Fixed X (X.act (E.weaken x) t)) :
    Neutral p X s m :=
  fun _ _ _ known _ => ⟨_,known,fun t ht => fixed t ht _ _ _⟩

/-- The exception may be outside the chosen sublist. -/
inductive Independent (p : Phase) (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (rows : List (Member O E P y)) : Prop where
  | none (all : ∀ i ∈ rows, Neutral p X s i)
  | one (lead : Member O E P y) (apart : ∀ i ∈ rows, i ≠ lead → Insensitive X s i)

theorem Independent.restrict {rows : List (Member O E P x)}
    (ind : Independent p X s l) (sub : rows ⊆ l) : Independent p X s rows := by
  cases ind with
  | none all => exact .none fun i mem => all i (sub mem)
  | one lead apart => exact .one lead fun i mem => apart i (sub mem)

abbrev Has (p : Phase) (X : Frames Tm Hom) (s : State Tm O) {y : E.Ext s.frame}
    (i : Member O E P y) (b : Obj) :=
  ∃ u : Hom (E.target y) b, X.Models u (p.information X s i)

theorem Common.solutions (room : Common X)
    (each : ∀ i ∈ l, X.Solvable (p.information X s i)) :
    ∃ b, ∀ i ∈ l, Has p X s i b := by
  induction l with
  | nil => exact ⟨s.frame,by simp⟩
  | cons i l ih =>
    obtain ⟨a,u,sol⟩ := each i List.mem_cons_self
    obtain ⟨b,rest⟩ := ih (fun m h => each m (List.mem_cons_of_mem _ h))
    obtain ⟨c,left,_,⟨right⟩⟩ := room a b
    refine ⟨c,fun m h => ?_⟩
    rcases List.mem_cons.mp h with rfl|later
    · exact ⟨_,Frames.models_comp sol left⟩
    obtain ⟨v,fits⟩ := rest m later
    exact ⟨_,Frames.models_comp fits right⟩

variable [DecidableEq O]

/-- Every solution of a chosen member can be imitated by a solution
of all the members in the same frame, with exactly the same observations
of the chosen member. -/
theorem Independent.project (ind : Independent p X s l)
    (fresh : (Bag.mk x l).Fresh X s)
    (ready : ∀ i ∈ l, Enabled (fun _ : O => ()) s.present (i.selection.commit (T := Unit)))
    (others : ∀ i ∈ l, Has p X s i b)
    (inside : m ∈ l) {σ : Hom (E.target x) b}
    (sol : X.Models σ (p.information X s m)) :
    ∃ joint : Hom (E.target x) b, X.Models joint (p.joint X s l) ∧ Observes X s m joint σ := by
  classical
  have start : ∃ base : Hom (E.target x) b,
      X.Models base (X.applyStore (E.weaken x) s.knowledge) ∧
      Compatible X s m base σ ∧
      ∀ i ∈ l, ∃ v, X.Models v (p.information X s i) ∧ Compatible X s i base v := by
    cases ind with
    | none all =>
      refine ⟨σ,inherited sol,.inl Entry.refl,fun i hi => ?_⟩
      obtain ⟨u,ok⟩ := others i hi
      obtain ⟨v,good,kept⟩ := all i hi b u σ ok (inherited sol)
      exact ⟨v,good,.inl kept⟩
    | one lead apart =>
      by_cases active : lead ∈ l ∧ lead ≠ m
      · obtain ⟨u,ok⟩ := others _ active.1
        refine ⟨u,inherited ok,.inr (apart _ inside (Ne.symm active.2)),fun i hi => ?_⟩
        by_cases leader : i = lead
        · subst i; exact ⟨u,ok,.inl Entry.refl⟩
        obtain ⟨v,good⟩ := others i hi
        exact ⟨v,good,.inr (apart i hi leader)⟩
      · refine ⟨σ,inherited sol,.inl Entry.refl,fun i hi => ?_⟩
        by_cases same : i = m
        · subst i; exact ⟨σ,sol,.inl Entry.refl⟩
        obtain ⟨v,good⟩ := others i hi
        exact ⟨v,good,.inr (apart i hi (by rintro rfl; exact active ⟨hi,same⟩))⟩
  obtain ⟨base,initial,preserves,candidates⟩ := start
  let pick (i : Member O E P x) : Hom (E.target x) b :=
    if i = m then σ else if g : i ∈ l then (candidates i g).choose else base
  have valid (i : Member O E P x) (mem : i ∈ l) :
      X.Models (pick i) (p.information X s i) ∧ Compatible X s i base (pick i) := by
    by_cases same : i = m
    · subst i
      simpa only [pick,ite_eq_left rfl] using And.intro sol preserves
    simpa only [pick,ite_eq_right same,dite_eq_left mem] using (candidates i mem).choose_spec
  obtain ⟨joint,models,view⟩ := combine base pick fresh initial ready
    (fun i hi => (valid i hi).1) (fun i hi => (valid i hi).2)
  exact ⟨joint,models,by simpa only [pick,ite_eq_left rfl] using view m inside⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Separation
