module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ContextualNames
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ProtectedRegions
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Equivalence.LivePermutation

/-!
# Syntactic support of a contextual firing

The full knowledge store counts, including the equations made by taking
a row. A declaration extension can be used without a further check on
names when the rule's text is safe and the opening introduces no new
rigid atoms. Canonical openings satisfy this condition for every rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open RuleSyntax
open Interface.Frames (Frame contextual)
open RuleSyntax.Contextual (Terms declarations canonicalOpening weakenNames)

namespace RigidNames

variable {S : Signature} {sort : S.Srt} {N : Type}


open RuleSyntax.Equivalence (resultTerms mem_information mem_matching)
open MeTTaCalculus.OccurrenceCommits (mem_fire)

variable {a b : Frame (withAtoms sort N)} {O : Type} {P : Program (Terms (withAtoms sort N))} {s : State (Terms (withAtoms sort N)) O}

def live (s : State (Terms (withAtoms sort N)) O) : Set N :=
  {n | ∃ t, s.Mentions t ∧ n ∈ names t}

def written (f : Firing O (declarations (withAtoms sort N)) P a) : Set N :=
  {n | ∃ t ∈ resultTerms (contextual (withAtoms sort N)) f, n ∈ names t}

def text (r : Rule (Terms (withAtoms sort N))) : Set N :=
  {n | ∃ t ∈ r.terms, n ∈ names t}

variable [DecidableEq O]

/-- Every name in the information or live output rows was already
present or came from a pattern, tell, or produced term of the firing. -/
theorem live_result (f : Firing O (declarations (withAtoms sort N)) P s.frame) (ok : f.Admits (contextual (withAtoms sort N)) s) :
    live (f.result (contextual (withAtoms sort N)) s) ⊆ live s ∪ written f := by
  rintro n ⟨t, mentioned, named⟩
  have old : ∀ t, s.Mentions t → n ∈ names ((contextual (withAtoms sort N)).act ((declarations (withAtoms sort N)).weaken f.ext) t) → n ∈ live s ∪ written f := by
    intro w used h
    exact Or.inl ⟨w, used, (congrArg (n ∈ ·) (names_weaken_eq (b := f.ext) w)).mp h⟩
  have new : ∀ t ∈ resultTerms (contextual (withAtoms sort N)) f, n ∈ names t → n ∈ live s ∪ written f :=
    fun w used h => Or.inr ⟨w, used, h⟩
  simp only [resultTerms, List.mem_append] at new
  rcases mentioned with first | second | ⟨o, present, rfl⟩
  · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp first
    rcases (mem_information f).mp inside with prior | take | read | told
    · obtain ⟨e, hit, rfl⟩ := List.mem_map.mp prior
      exact old _ (Or.inl (List.mem_map_of_mem hit)) named
    · obtain ⟨p, o, h, rfl⟩ := (mem_matching f).mp take
      exact new p (Or.inl (Or.inl (Or.inl (Or.inl (List.of_mem_zip h).1)))) named
    · obtain ⟨p, o, h, rfl⟩ := (mem_matching f).mp read
      exact new p (Or.inl (Or.inl (Or.inl (Or.inr (List.of_mem_zip h).1)))) named
    · exact new e.1 (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem told)))) named
  · obtain ⟨e, inside, rfl⟩ := List.mem_map.mp second
    rcases (mem_information f).mp inside with prior | take | read | told
    · obtain ⟨e, hit, rfl⟩ := List.mem_map.mp prior
      exact old _ (Or.inr (Or.inl (List.mem_map_of_mem hit))) named
    · obtain ⟨p, o, h, rfl⟩ := (mem_matching f).mp take
      have here : o ∈ s.present := ok.2.1.taken_subset (List.mem_toFinset.mpr (List.of_mem_zip h).2)
      exact old _ (Or.inr (Or.inr ⟨o, here, rfl⟩)) named
    · obtain ⟨p, o, h, rfl⟩ := (mem_matching f).mp read
      have here : o ∈ s.present := ok.2.1.kept_subset (List.mem_toFinset.mpr (List.of_mem_zip h).2)
      exact old _ (Or.inr (Or.inr ⟨o, here, rfl⟩)) named
    · exact new e.2 (Or.inl (Or.inr (List.mem_map_of_mem told))) named
  · by_cases made : o ∈ f.selection.made
    · have length : f.selection.made.length = (f.opened (contextual (withAtoms sort N))).produce.length := by
        simpa [Firing.opened,RuleInstance.map] using ok.1.2.2.2.2.2.1.symm
      obtain ⟨t, zipped⟩ := RuleSyntax.Equivalence.exists_zip_left _ _ length o made
      rw [f.result_label_made ok.1 zipped] at named
      exact new t (Or.inr (List.of_mem_zip zipped).2) named
    · have here : o ∈ s.present := by
        rcases mem_fire.mp present with kept | added
        · exact kept.1
        · exact (made (List.mem_toFinset.mp added)).elim
      rw [f.result_label_other made] at named
      exact old _ (Or.inr (Or.inr ⟨o, here, rfl⟩)) named

/-- Syntactic naming of the actual contextual rule step. -/
def naming (O : Type) [DecidableEq O] (P : Program (Terms (withAtoms sort N))) :
    Mentions (step (contextual (withAtoms sort N)) O (declarations (withAtoms sort N)) P).toStep N where
  state := live
  firing f := written f
  result_subset f ok := live_result f ok

/-- Removing the last data row carrying an atom need not kill the
atom. Its label occurs in the matching equation of the result. -/
theorem taken_still_live (f : Firing O (declarations (withAtoms sort N)) P s.frame) (ok : f.Admits (contextual (withAtoms sort N)) s)
    (o : O) (consumed : o ∈ f.selection.taken) :
    o ∉ (f.result (contextual (withAtoms sort N)) s).present ∧ names (s.label o) ⊆ live (f.result (contextual (withAtoms sort N)) s) := by
  have took : o ∈ (f.selection.commit (T := Unit)).taken := List.mem_toFinset.mpr consumed
  constructor
  · intro h
    rcases mem_fire.mp h with old | made
    · exact old.2 took
    · exact Finset.disjoint_left.mp ok.2.1.fresh made (ok.2.1.taken_subset took)
  · have length : (f.opened (contextual (withAtoms sort N))).take.length = f.selection.taken.length := by
      simpa [Firing.opened,RuleInstance.map] using ok.1.2.2.2.1
    obtain ⟨p, paired⟩ := RuleSyntax.Equivalence.exists_zip_right _ _ length o consumed
    have equation := (mem_information f).mpr (Or.inr (Or.inl (f.matching_mem paired)))
    intro n h
    exact ⟨f.row (contextual (withAtoms sort N)) s o, Or.inr (Or.inl (List.mem_map_of_mem equation)),
      (congrArg (n ∈ ·) (names_weaken_eq (b := f.ext) (s.label o))).mpr h⟩

omit [DecidableEq O] in
theorem written_source (f : Firing O (declarations (withAtoms sort N)) P a) {t : Terms (withAtoms sort N) ((declarations (withAtoms sort N)).target f.ext)}
    (occurs : t ∈ resultTerms (contextual (withAtoms sort N)) f) :
    ∃ u ∈ f.rule.terms, instantiateObservation f.opening u = t := by
  have subset : t ∈ f.rule.terms.map ((contextual (withAtoms sort N)).act f.opening) := by
    simp only [resultTerms, Firing.opened, RuleInstance.map, Rule.terms,
      List.map_append, List.mem_append, List.map_map, Function.comp_def] at occurs ⊢
    tauto
  exact List.mem_map.mp subset

/-- A service needs to specify the support of replies to used slots.
There is no constraint on a reply that never enters any term. -/
def Supplies (f : Firing O (declarations (withAtoms sort N)) P a) (allowed : Set N) : Prop :=
  ∀ t ∈ f.rule.terms, ∀ i ∈ support t.2.2, ∀ n ∈ atoms (f.opening i), n ∈ allowed

omit [DecidableEq O] in
theorem written_bound [Nontrivial N] (f : Firing O (declarations (withAtoms sort N)) P a) {allowed : Set N}
    (given : Supplies f allowed) : written f ⊆ text f.rule ∪ allowed := by
  rintro n ⟨t, used, hn⟩
  obtain ⟨u, member, rfl⟩ := written_source f used
  rcases names_apply f.opening u hn with old | ⟨i, hit, provided⟩
  · exact Or.inl ⟨u, member, old⟩
  · exact Or.inr (given u member i hit n provided)

omit [DecidableEq O] in
theorem canonical_bound [Nontrivial N] (r : Rule (Terms (withAtoms sort N))) (atSite : P.Occurrences r)
    (selection : Selection O) (seen : List (Finset O)) :
    written (Contextual.canonical (F := a) r atSite selection seen) ⊆ text r := by
  rintro n ⟨t, used, hn⟩
  obtain ⟨u, member, rfl⟩ := written_source _ used
  exact ⟨u, member, names_opening (a := a) u hn⟩

/-- A syntactic certificate discharges the use check. Ordinary
admission, distinct ports and freshness still have to be checked. -/
theorem admitted_iff [Nontrivial N] (f : Firing O (declarations (withAtoms sort N)) P s.frame)
    (keep L : Set N) (xs : List N)
    (literal : text f.rule ⊆ live s ∪ keep ∪ {n | n ∈ xs})
    (service : Supplies f (live s ∪ keep ∪ {n | n ∈ xs})) :
    (withLedger (step (contextual (withAtoms sort N)) O (declarations (withAtoms sort N)) P).toStep (WritesHeld (naming O P) keep)).Admits
      (s := (s,L)) (f,xs) ↔
      f.Admits (contextual (withAtoms sort N)) s ∧ xs.Nodup ∧ ∀ n ∈ xs, n ∉ L := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
  rintro ⟨ok, distinct, new⟩
  exact ⟨ok, distinct, new, fun _ h => (written_bound f service h).elim (fun k => literal k) id⟩

theorem canonical_admitted_iff [Nontrivial N] (r : Rule (Terms (withAtoms sort N)))
    (atSite : P.Occurrences r) (selection : Selection O) (seen : List (Finset O))
    (keep L : Set N) (xs : List N) (literal : text r ⊆ live s ∪ keep ∪ {n | n ∈ xs}) :
    let f := Contextual.canonical (F := s.frame) r atSite selection seen
    (withLedger (step (contextual (withAtoms sort N)) O (declarations (withAtoms sort N)) P).toStep (WritesHeld (naming O P) keep)).Admits
      (s := (s,L)) (f,xs) ↔
      f.Admits (contextual (withAtoms sort N)) s ∧ xs.Nodup ∧ ∀ n ∈ xs, n ∉ L := by
  intro f
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
  rintro ⟨ok, distinct, new⟩
  exact ⟨ok, distinct, new, fun _ h =>
    literal (canonical_bound (a := s.frame) r atSite selection seen h)⟩

#print axioms live_result
#print axioms taken_still_live
#print axioms written_bound
#print axioms canonical_admitted_iff

end RigidNames

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep

