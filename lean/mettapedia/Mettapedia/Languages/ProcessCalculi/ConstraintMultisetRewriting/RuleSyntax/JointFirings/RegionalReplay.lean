module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.OneAfterAnother
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Locality

/-! # Reusing a selected firing across another commit
The receipt covers actual changed occurrences under the joint solutions, not
just the previously returned matches. Fresh openings and compatible knowledge
are independent obligations. This one-frame result is for guards after tells.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.RegionalReplay
open OneFrame (Terms frames ext)
open MeTTaCalculus.OccurrenceCommits (mem_fire)
variable {T S O : Type*} [DecidableEq O] (A : SubstitutionAction T S)
  {P : Program (Terms T)}
variable (s : State (Terms T) O) (g : Firing O (ext A) P PUnit.unit) (r : OneMember A O P)

abbrev after := g.result (frames A) s

/-- Only written slots need checking. For a removed slot inspect its old
label; for a made slot inspect its new label. -/
structure Apart : Prop where
  slots : ∀ o, (o ∈ r.selection.taken ∨ o ∈ r.selection.read ∨ o ∈ r.selection.made) →
    o ∉ g.selection.taken ∧ o ∉ g.selection.made
  removed : ∀ (b : PUnit) (σ : S), (frames A).Models (a := PUnit.unit) (b := b) σ
    (g.information (frames A) s ++ r.own (frames A) s) →
    ∀ p ∈ r.firing.queryPatterns (frames A), ∀ o ∈ g.selection.taken,
      ¬ A.E (A.apply σ p) (A.apply σ (s.label o))
  produced : ∀ (b : PUnit) (σ : S), (frames A).Models (a := PUnit.unit) (b := b) σ
    (g.information (frames A) s ++ r.own (frames A) s) →
    ∀ p ∈ r.firing.queryPatterns (frames A), ∀ o ∈ g.selection.made,
      ¬ A.E (A.apply σ p) (A.apply σ ((after A s g).label o))

theorem replay (ag : g.Admits (frames A) s) (ar : r.firing.Admits (frames A) s)
    (apart : Apart A s g r) (fresh : r.firing.Fresh (frames A) (after A s g))
    (joint : (frames A).Solvable (a := PUnit.unit) (g.information (frames A) s ++ r.own (frames A) s)) :
    r.firing.Admits (frames A) (after A s g) ∧
    (r.firing.result (frames A) (after A s g)).knowledge =
      g.information (frames A) s ++ r.own (frames A) s := by
  have info := information_after_member A s g r
    (fun o ho => (apart.slots o (.inl ho)).2) (fun o ho => (apart.slots o (.inr (.inl ho))).2)
  have present (o : O) (selected : o ∈ r.selection.taken ∨ o ∈ r.selection.read ∨ o ∈ r.selection.made) :
      o ∈ (after A s g).present ↔ o ∈ s.present := by
    obtain ⟨nt,nm⟩ := apart.slots o selected
    simp [after, Firing.result, mem_fire, Selection.commit, nt, nm]
  refine ⟨⟨⟨fresh,ar.1.2⟩, ⟨?_,?_,ar.2.1.apart,?_,?_⟩, info ▸ joint, ?_⟩, info⟩
  · intro o ho
    exact (present o (.inl (List.mem_toFinset.mp ho))).2 (ar.2.1.taken_subset ho)
  · intro o ho
    exact (present o (.inr (.inl (List.mem_toFinset.mp ho)))).2 (ar.2.1.kept_subset ho)
  · apply Finset.disjoint_left.mpr
    intro o ho hp
    exact Finset.disjoint_left.mp ar.2.1.fresh ho ((present o (.inr (.inr (List.mem_toFinset.mp ho)))).1 hp)
  · intro q hq; cases hq
  · intro b σ solved
    have model := info ▸ solved
    obtain ⟨gm,own⟩ := (Interface.Frames.models_append (X := frames A) (a := PUnit.unit) (b := b) σ _ _).mp model
    have previous : (frames A).Models (a := PUnit.unit) (b := b) σ (r.firing.information (frames A) s) := by
      rw [Member.information_eq (frames A) s r]
      apply (Interface.Frames.models_append (X := frames A) (a := PUnit.unit) (b := b) σ _ _).mpr
      exact ⟨fun e he => gm e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))), own⟩
    obtain ⟨guards,collects⟩ := ar.2.2.2 b σ previous
    have queries (p : T) (hp : p ∈ r.firing.queryPatterns (frames A)) :
        matchesAt (frames A) (a := PUnit.unit) (b := b) σ (r.firing.row (frames A) (after A s g)) (after A s g).present p =
        matchesAt (frames A) (a := PUnit.unit) (b := b) σ (r.firing.row (frames A) s) s.present p := by
      ext o
      rw [mem_matchesAt, mem_matchesAt, row_one, row_one]
      by_cases made : o ∈ g.selection.made
      · have absent : o ∉ s.present := Finset.disjoint_left.mp ag.2.1.fresh (List.mem_toFinset.mpr made)
        exact ⟨fun h => False.elim (apart.produced b σ model p hp o made h.2),
          fun h => False.elim (absent h.1)⟩
      · have label : (after A s g).label o = s.label o :=
          (g.result_label_other (s := s) made).trans (row_one A s g o)
        rw [label]
        by_cases take : o ∈ g.selection.taken
        · exact ⟨fun h => False.elim (apart.removed b σ model p hp o take h.2),
            fun h => False.elim (apart.removed b σ model p hp o take h.2)⟩
        · simp [after, Firing.result, mem_fire, Selection.commit, made,take]
    constructor
    · intro c hc
      have old := guards c hc
      cases c with
      | equal => exact old
      | predicate q p =>
        rw [checkHolds_predicate_iff] at old ⊢
        rw [queries p (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hc,rfl⟩))]
        exact old
      | count p k =>
        change (matchesAt _ _ _ _ _).card = k
        rw [queries p (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hc,rfl⟩))]
        exact old
    · intro q hq
      rw [queries q.1 (List.mem_append_right _ (List.of_mem_zip hq).1)]
      exact collects q hq

#print axioms replay

/-- In the independent-unknown case, compatibility is derived from the two
old admissions; a new joint solver call is not a mathematical premise. -/
theorem compatible_of_private (ag : g.Admits (frames A) s) (ar : r.firing.Admits (frames A) s)
    (independent : Scope.Independent A (Scope.StoreTerms (g.information (frames A) s))
      (Scope.StoreTerms (r.own (frames A) s))) :
    (frames A).Solvable (a := PUnit.unit) (g.information (frames A) s ++ r.own (frames A) s) := by
  apply (Interface.Frames.ofSubstitution_solvable_iff A _).mpr
  apply Scope.consistent_append independent (fun _ h => h) (fun _ h => h)
  · exact (Interface.Frames.ofSubstitution_solvable_iff A _).mp ag.2.2.1
  · obtain ⟨b, σ, model⟩ := ar.2.2.1
    rw [Member.information_eq (frames A) s r] at model
    exact ⟨σ, fun eq mem => model eq (List.mem_append_right _ mem)⟩

#print axioms compatible_of_private

private theorem partner {α β : Type*} (as : List α) (bs : List β) (len : as.length = bs.length)
    {a : α} (ha : a ∈ as) : ∃ b, (a,b) ∈ as.zip bs := by
  induction as generalizing bs with
  | nil => cases ha
  | cons x xs ih =>
    cases bs with
    | nil => simp at len
    | cons y ys =>
      rcases List.mem_cons.mp ha with rfl | later
      · exact ⟨y,List.mem_cons_self⟩
      · obtain ⟨b,hb⟩ := ih ys (Nat.succ.inj len) later
        exact ⟨b,List.mem_cons_of_mem _ hb⟩

/-- In both licensed orders the row identities and their actual produced
labels agree. The accumulated equations are a permutation, not necessarily
the same ordered list. No equality of chronological effect traces follows. -/
theorem diamond (u v : OneMember A O P)
    (au : u.firing.Admits (frames A) s) (av : v.firing.Admits (frames A) s)
    (uv : Apart A s u.firing v) (vu : Apart A s v.firing u)
    (fv : v.firing.Fresh (frames A) (after A s u.firing)) (fu : u.firing.Fresh (frames A) (after A s v.firing))
    (jv : (frames A).Solvable (a := PUnit.unit) (u.firing.information (frames A) s ++ v.own (frames A) s))
    (ju : (frames A).Solvable (a := PUnit.unit) (v.firing.information (frames A) s ++ u.own (frames A) s)) :
    let l := v.firing.result (frames A) (after A s u.firing)
    let r := u.firing.result (frames A) (after A s v.firing)
    l.present = r.present ∧ l.label = r.label ∧ l.knowledge.Perm r.knowledge := by
  obtain ⟨vReady,lk⟩ := replay A s u.firing v au av uv fv jv
  obtain ⟨uReady,rk⟩ := replay A s v.firing u av au vu fu ju
  dsimp only
  refine ⟨?_,?_,?_⟩
  · ext o
    simp only [after, Firing.result, mem_fire, Selection.commit, List.mem_toFinset]
    have x := uv.slots o
    have y := vu.slots o
    tauto
  · funext o
    have paired (m : OneMember A O P) (ready : m.firing.Admits (frames A) s)
        (made : o ∈ m.selection.made) : ∃ t, (o,t) ∈ m.selection.made.zip (m.firing.opened (frames A)).produce :=
      partner _ _ (by simpa [Firing.opened,RuleInstance.map] using ready.1.2.2.2.2.2.1.symm) made
    by_cases x : o ∈ u.selection.made
    · have y := (vu.slots o (.inr (.inr x))).2
      obtain ⟨t,mt⟩ := paired u au x
      rw [v.firing.result_label_other (s := after A s u.firing) y, row_one,
        u.firing.result_label_made uReady.1 mt]
      exact u.firing.result_label_made au.1 mt
    · rw [u.firing.result_label_other (s := after A s v.firing) x, row_one]
      by_cases y : o ∈ v.selection.made
      · obtain ⟨t,mt⟩ := paired v av y
        exact (v.firing.result_label_made vReady.1 mt).trans (v.firing.result_label_made av.1 mt).symm
      · rw [v.firing.result_label_other (s := after A s u.firing) y, row_one]
        exact ((u.firing.result_label_other (s := s) x).trans (row_one A s u.firing o)).trans
          ((v.firing.result_label_other (s := s) y).trans (row_one A s v.firing o)).symm
  · rw [lk,rk,Member.information_eq (frames A) s u,Member.information_eq (frames A) s v]
    simp only [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

#print axioms diamond
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.RegionalReplay
