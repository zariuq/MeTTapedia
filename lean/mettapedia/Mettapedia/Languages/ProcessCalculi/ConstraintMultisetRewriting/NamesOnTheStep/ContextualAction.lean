module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.ContextualSupport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep.FreshChoice

/-!
# Rigid atom permutations act on contextual rule syntax

Renaming commutes with the declaration extension, contextual opening
and every solution. In particular every count, negative query and
collection is preserved at every solution, including under binders.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open RuleSyntax
open Interface.Frames (Frame contextual)
open RuleSyntax.Contextual (Terms declarations canonicalOpening weakenNames)

namespace RigidNames

variable {S : Signature} {sort : S.Srt} {N : Type}

open RuleSyntax.Equivalence.NameRenaming (renameStore checkTerms_map)

variable {a b : Frame (withAtoms sort N)} {O : Type} {P : Program (Terms (withAtoms sort N))} {s : State (Terms (withAtoms sort N)) O}


abbrev onRule (p : N → N) (r : Rule (Terms (withAtoms sort N))) : Rule (Terms (withAtoms sort N)) :=
  ⟨r.locals, r.body.map (act p), r.collect.map (act p)⟩

abbrev onState (p : N → N) (s : State (Terms (withAtoms sort N)) O) : State (Terms (withAtoms sort N)) O :=
  ⟨s.frame, renameStore (act p) s.knowledge, s.present, fun o => act p (s.label o)⟩

abbrev onFiring (p : N → N) (f : Firing O (declarations (withAtoms sort N)) P a) (site : P.Occurrences (onRule p f.rule)) :
    Firing O (declarations (withAtoms sort N)) P a :=
  ⟨onRule p f.rule, site, f.ext, onAssignment p f.opening, f.selection, f.seen⟩

theorem onRule_terms (p : N → N) (r : Rule (Terms (withAtoms sort N))) :
    (onRule p r).terms = r.terms.map (act p) := by
  simp only [Rule.terms, onRule, RuleInstance.map, List.map_append, List.map_map,
    Function.comp_def, List.flatMap_map, List.map_flatMap, checkTerms_map]

theorem text_onRule (p : N → N) (r : Rule (Terms (withAtoms sort N))) : text (onRule p r) = p '' text r := by
  ext n
  constructor
  · rintro ⟨t, inside, named⟩
    rw [onRule_terms] at inside
    obtain ⟨u, member, rfl⟩ := List.mem_map.mp inside
    rw [names_act] at named
    obtain ⟨m, hm, rfl⟩ := named
    exact ⟨m, ⟨u, member, hm⟩, rfl⟩
  · rintro ⟨m, ⟨t, member, named⟩, rfl⟩
    exact ⟨act p t, by rw [onRule_terms]; exact List.mem_map_of_mem member,
      by rw [names_act]; exact Set.mem_image_of_mem p named⟩

theorem mentions_onState (p : N → N) (t : Terms (withAtoms sort N) s.frame) :
    (onState p s).Mentions t ↔ ∃ u, s.Mentions u ∧ act p u = t := by
  simp only [State.Mentions, onState, renameStore, List.map_map, Function.comp_def,
    List.mem_map]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨o, ho, rfl⟩)
    · exact ⟨_, Or.inl ⟨e,he,rfl⟩,rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨e,he,rfl⟩),rfl⟩
    · exact ⟨_, Or.inr (Or.inr ⟨o,ho,rfl⟩),rfl⟩
  · rintro ⟨u, (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨o, ho, rfl⟩), rfl⟩
    · exact Or.inl ⟨e,he,rfl⟩
    · exact Or.inr (Or.inl ⟨e,he,rfl⟩)
    · exact Or.inr (Or.inr ⟨o,ho,rfl⟩)

theorem live_onState (p : N → N) (s : State (Terms (withAtoms sort N)) O) : live (onState p s) = p '' live s := by
  ext n
  constructor
  · rintro ⟨t, member, named⟩
    obtain ⟨u, occurs, rfl⟩ := (mentions_onState (s := s) p t).mp member
    rw [names_act] at named
    obtain ⟨m, hm, rfl⟩ := named
    exact ⟨m, ⟨u, occurs, hm⟩, rfl⟩
  · rintro ⟨m, ⟨t, occurs, named⟩, rfl⟩
    exact ⟨act p t, (mentions_onState _ _).mpr ⟨t, occurs, rfl⟩,
      by rw [names_act]; exact Set.mem_image_of_mem p named⟩

theorem apply_weaken (p : N → N) (t : Terms (withAtoms sort N) a) :
    instantiateObservation (weakenNames (withAtoms sort N) a b) (act p t) =
      act p (instantiateObservation (weakenNames (withAtoms sort N) a b) t) := by
  have eq := act_apply p (weakenNames (withAtoms sort N) a b) t
  rwa [on_weaken] at eq

theorem models_onAssignment (p : N → N) (σ : Assignment a.arity b.arity)
    (k : EquationStore (Terms (withAtoms sort N) a)) (solved : (contextual (withAtoms sort N)).Models σ k) :
    (contextual (withAtoms sort N)).Models (onAssignment p σ) (renameStore (act p) k) := by
  intro e member
  obtain ⟨x, hit, rfl⟩ := List.mem_map.mp member
  exact (act_apply p σ x.1).trans
    ((congrArg (act (a := b) p) (solved x hit)).trans (act_apply p σ x.2).symm)

theorem apply_iff (π : Equiv.Perm N) (σ : Assignment a.arity b.arity)
    (x y : Terms (withAtoms sort N) a) :
    (contextual (withAtoms sort N)).E ((contextual (withAtoms sort N)).act (onAssignment π σ) (act π x)) ((contextual (withAtoms sort N)).act (onAssignment π σ) (act π y)) ↔
      (contextual (withAtoms sort N)).E ((contextual (withAtoms sort N)).act σ x) ((contextual (withAtoms sort N)).act σ y) := by
  change instantiateObservation (onAssignment π σ) (act π x) =
      instantiateObservation (onAssignment π σ) (act π y) ↔
    instantiateObservation σ x = instantiateObservation σ y
  rw [act_apply, act_apply]
  exact (Function.LeftInverse.injective (act_inverse π)).eq_iff

theorem models_iff (π : Equiv.Perm N) (σ : Assignment a.arity b.arity)
    (k : EquationStore (Terms (withAtoms sort N) a)) :
    (contextual (withAtoms sort N)).Models (onAssignment π σ) (renameStore (act π) k) ↔ (contextual (withAtoms sort N)).Models σ k := by
  refine ⟨?_, models_onAssignment _ _ _⟩
  intro h e member
  exact (apply_iff π σ e.1 e.2).mp (h _ (List.mem_map_of_mem member))

variable (π : Equiv.Perm N) (f : Firing O (declarations (withAtoms sort N)) P s.frame) (i : P.Occurrences (onRule π f.rule))

theorem assignment_right (σ : Assignment a.arity b.arity) :
    onAssignment π (onAssignment π.symm σ) = σ := assignment_inverse π.symm σ

theorem fresh_onFiring (ok : f.Fresh (contextual (withAtoms sort N)) s) :
    (onFiring π f i).Fresh (contextual (withAtoms sort N)) (onState π s) := by
  intro b g h
  obtain ⟨u, known, localTerms⟩ :=
    ok b (onAssignment π.symm g) (onAssignment π.symm h)
  refine ⟨onAssignment π u, ?_, ?_⟩
  · intro t occurs
    obtain ⟨v, hv, rfl⟩ := (mentions_onState (s := s) π t).mp occurs
    change instantiateObservation (onAssignment π u)
        (instantiateObservation (weakenNames (withAtoms sort N) s.frame f.ext) (act π v)) =
      instantiateObservation g (act π v)
    rw [apply_weaken, act_apply]
    have eq := act_apply π (onAssignment π.symm g) v
    rw [assignment_right π] at eq
    exact (congrArg (act (a := b) π) (known v hv)).trans eq.symm
  · intro t inside
    change t ∈ (onRule π f.rule).terms at inside
    rw [onRule_terms] at inside
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp inside
    change instantiateObservation (onAssignment π u)
        (instantiateObservation (onAssignment π f.opening) (act π v)) =
      instantiateObservation h (act π v)
    rw [act_apply, act_apply]
    have eq := act_apply π (onAssignment π.symm h) v
    rw [assignment_right π] at eq
    exact (congrArg (act (a := b) π) (localTerms v hv)).trans eq.symm

private theorem map_map {A B C : Type} (p : A → B) (q : B → C) (r : RuleInstance A) :
    (r.map p).map q = r.map (q ∘ p) := by
  have checks (c : Check A) : (c.map p).map q = c.map (q ∘ p) := by cases c <;> rfl
  cases r
  simp only [RuleInstance.map, List.map_map, Function.comp_def, checks]

theorem opened_onFiring :
    (onFiring π f i).opened (contextual (withAtoms sort N)) = (f.opened (contextual (withAtoms sort N))).map (act π) := by
  change (f.rule.body.map (act π)).map (instantiateObservation (onAssignment π f.opening)) =
    (f.rule.body.map (instantiateObservation f.opening)).map (act π)
  rw [map_map, map_map]
  exact congrArg (fun m => f.rule.body.map m) (funext fun t => act_apply π f.opening t)

theorem collect_onFiring :
    (onFiring π f i).collectOpened (contextual (withAtoms sort N)) = (f.collectOpened (contextual (withAtoms sort N))).map (act π) := by
  change (f.rule.collect.map (act π)).map (instantiateObservation (onAssignment π f.opening)) =
    (f.rule.collect.map (instantiateObservation f.opening)).map (act π)
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun t _ => act_apply π f.opening t

theorem row_onFiring :
    (onFiring π f i).row (contextual (withAtoms sort N)) (onState π s) = fun o => act π (f.row (contextual (withAtoms sort N)) s o) :=
  funext fun o => apply_weaken (b := f.ext) π (s.label o)

theorem information_onFiring :
    (onFiring π f i).information (contextual (withAtoms sort N)) (onState π s) = renameStore (act π) (f.information (contextual (withAtoms sort N)) s) := by
  unfold Firing.information Firing.matching
  rw [opened_onFiring, row_onFiring]
  simp only [Interface.Frames.applyStore, onState, onFiring, renameStore, RuleInstance.map,
    List.map_append, List.map_map, List.map_zipWith, List.zipWith_map_left, Function.comp_def]
  have entry (t : Terms (withAtoms sort N) s.frame) : (contextual (withAtoms sort N)).act ((declarations (withAtoms sort N)).weaken f.ext) (act π t) =
      act π ((contextual (withAtoms sort N)).act ((declarations (withAtoms sort N)).weaken f.ext) t) := apply_weaken (b := f.ext) π t
  simp only [entry]

theorem written_onFiring : written (onFiring π f i) ⊆ π '' written f := by
  have same : RuleSyntax.Equivalence.resultTerms (contextual (withAtoms sort N)) (onFiring π f i) =
      (RuleSyntax.Equivalence.resultTerms (contextual (withAtoms sort N)) f).map (act π) := by
    unfold RuleSyntax.Equivalence.resultTerms
    rw [opened_onFiring]
    simp only [RuleInstance.map, List.map_map, List.map_append, Function.comp_def]
  rintro n ⟨t, inside, named⟩
  rw [same] at inside
  obtain ⟨u, member, rfl⟩ := List.mem_map.mp inside
  rw [names_act] at named
  obtain ⟨m, hm, rfl⟩ := named
  exact ⟨m, ⟨u, member, hm⟩, rfl⟩


theorem matches_onFiring (σ : Assignment a.arity b.arity) (row : O → Terms (withAtoms sort N) a)
    (present : Finset O) (t : Terms (withAtoms sort N) a) :
    matchesAt (contextual (withAtoms sort N)) (onAssignment π σ) (fun o => act π (row o)) present (act π t) =
      matchesAt (contextual (withAtoms sort N)) σ row present t := by
  ext o
  rw [mem_matchesAt, mem_matchesAt]
  exact and_congr_right fun _ => apply_iff π σ t (row o)

theorem check_onFiring (σ : Assignment a.arity b.arity) (row : O → Terms (withAtoms sort N) a)
    (present : Finset O) (c : Check (Terms (withAtoms sort N) a)) :
    checkHolds (contextual (withAtoms sort N)) (onAssignment π σ) (fun o => act π (row o)) present (c.map (act π)) ↔
      checkHolds (contextual (withAtoms sort N)) σ row present c := by
  cases c with
  | equal x y => exact apply_iff π σ x y
  | predicate q t => exact q.holds_congr fun o _ => apply_iff π σ t (row o)
  | count t n =>
    simp only [Check.map, checkHolds, matches_onFiring]

theorem holds_onFiring (σ : Assignment ((declarations (withAtoms sort N)).target f.ext).arity b.arity) :
    (onFiring π f i).Holds (contextual (withAtoms sort N)) (onState π s) (onAssignment π σ) ↔ f.Holds (contextual (withAtoms sort N)) s σ := by
  unfold Firing.Holds
  rw [opened_onFiring, row_onFiring, collect_onFiring, List.zip_map_left]
  simp only [RuleInstance.map, List.forall_mem_map]
  apply and_congr
  · exact forall₂_congr fun c _ => check_onFiring π σ _ _ c
  · exact forall₂_congr fun q _ =>
      iff_of_eq (congrArg (· = q.2) (matches_onFiring π σ (f.row (contextual (withAtoms sort N)) s) s.present q.1))

variable [DecidableEq O]

/-- Admission is transported, including the universal quantifier over
solutions and the exact claimed sets of collected occurrences. -/
theorem admits_onFiring (ok : f.Admits (contextual (withAtoms sort N)) s) :
    (onFiring π f i).Admits (contextual (withAtoms sort N)) (onState π s) := by
  refine ⟨⟨fresh_onFiring π f i ok.1.1, ?_⟩, ok.2.1, ?_, ?_⟩
  · simpa only [onFiring, onRule, RuleInstance.map, List.length_map] using ok.1.2
  · obtain ⟨b, σ, solves⟩ := ok.2.2.1
    rw [information_onFiring]
    exact ⟨b, onAssignment π σ, models_onAssignment _ _ _ solves⟩
  · intro b σ solves
    rw [information_onFiring, ← assignment_right π σ] at solves
    have old := (models_iff π _ _).mp solves
    have h := (holds_onFiring π f i _).mpr (ok.2.2.2 b _ old)
    rwa [assignment_right] at h

private theorem relabel_act (old : O → Terms (withAtoms sort N) a) :
    ∀ (made : List O) (rows : List (Terms (withAtoms sort N) a)) (o : O),
      relabel (Tm := Terms (withAtoms sort N)) (a := a) (fun o => act π (old o)) made (rows.map (act π)) o =
        act π (relabel (Tm := Terms (withAtoms sort N)) (a := a) old made rows o)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | m :: rest, t :: ts, o => by
    simp only [List.map_cons, relabel]
    split
    · rfl
    · exact relabel_act old rest ts o

theorem result_onFiring :
    (onFiring π f i).result (contextual (withAtoms sort N)) (onState π s) = onState π (f.result (contextual (withAtoms sort N)) s) := by
  unfold Firing.result
  rw [information_onFiring, row_onFiring, opened_onFiring]
  exact congrArg (State.mk _ _ _) (funext fun o =>
    relabel_act π (f.row (contextual (withAtoms sort N)) s) f.selection.made (f.opened (contextual (withAtoms sort N))).produce o)

#print axioms fresh_onFiring
#print axioms holds_onFiring
#print axioms admits_onFiring
#print axioms result_onFiring

end RigidNames

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep
