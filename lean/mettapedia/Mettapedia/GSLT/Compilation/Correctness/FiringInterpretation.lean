module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Core
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.TranslationFrames

/-!
# Interpreting rules over the same contexts

When an interpretation of terms commutes with substitution and preserves
and reflects equality, the same openings, selections and solutions witness
a firing on either side. Even tests quantified over all solutions and
counts of matching occurrences are invariant. No injectivity of terms,
closedness of the store, or uniqueness of a solution is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax

universe u v w h e o i

variable {Obj : Type u} {A : Obj → Type v} {B : Obj → Type w} {Hom : Obj → Obj → Type h}

/-- A strict action on terms over a fixed category of contexts. -/
structure Interpretation (X : Frames A Hom) (Y : Frames B Hom) where
  term : {a : Obj} → A a → B a
  natural : ∀ {a b} (σ : Hom a b) (t : A a), term (X.act σ t) = Y.act σ (term t)
  faithful : ∀ {a} (s t : A a), Y.E (term s) (term t) ↔ X.E s t

namespace Interpretation

variable {X : Frames A Hom} {Y : Frames B Hom} (T : Interpretation X Y)
  {O : Type o} {E : Extensions.{u,h,e} Hom} {P : Program.{u,v,i} A} {a b : Obj}

abbrev asMap : Interface.Translation.FrameMap X Y where
  obj := id
  tm := T.term
  hom σ := σ
  act σ t := (T.natural σ t).symm ▸ (Y.equivalence _).refl _
  preserves h := (T.faithful _ _).mpr h

theorem reflects : T.asMap.Reflects := fun h => (T.faithful _ _).mp h

abbrev rule (r : Rule A) : Rule B :=
  ⟨r.locals, r.body.map T.term, r.collect.map T.term⟩

abbrev program (p : Program.{u,v,i} A) : Program.{u,w,i} B := ⟨p.Site, fun j => T.rule (p.rule j)⟩

abbrev state (s : State A O) : State B O :=
  ⟨s.frame, T.asMap.store s.knowledge, s.present, fun x => T.term (s.label x)⟩

abbrev firing (f : Firing O E P a) : Firing O E (T.program P) a :=
  ⟨T.rule f.rule, ⟨f.site, congrArg T.rule f.rule_site⟩, f.ext, f.opening, f.selection, f.seen⟩

/-- Keeping sites distinguishes equal clauses even when the interpretation
identifies two different patterns. -/
theorem lift_firing (g : Firing O E (T.program P) a) : ∃ f : Firing O E P a, T.firing f = g := by
  rcases g with ⟨r, ⟨j, rfl⟩, ext, opening, selection, seen⟩
  exact ⟨⟨P.rule j, P.occurrence j, ext, opening, selection, seen⟩, rfl⟩

theorem terms (r : Rule A) : (T.rule r).terms = r.terms.map T.term := by
  have check (c : Check (A r.locals)) :
      checkTerms (c.map T.term) = (checkTerms c).map T.term := by cases c <;> rfl
  simp only [rule, Rule.terms, RuleInstance.map, List.map_append, List.map_map,
    List.flatMap_map, List.map_flatMap, Function.comp_def, check]

theorem mentions (s : State A O) (t : B s.frame) :
    (T.state s).Mentions t ↔ ∃ z, s.Mentions z ∧ T.term z = t := by
  have fst : (T.state s).knowledge.map Prod.fst = (s.knowledge.map Prod.fst).map T.term := by
    simp only [state, asMap, Interface.Translation.FrameMap.store, List.map_map]
    rfl
  have snd : (T.state s).knowledge.map Prod.snd = (s.knowledge.map Prod.snd).map T.term := by
    simp only [state, asMap, Interface.Translation.FrameMap.store, List.map_map]
    rfl
  unfold State.Mentions
  rw [fst, snd, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨z, m, eq⟩ | ⟨z, m, eq⟩ | ⟨x, m, eq⟩)
    · exact ⟨z, .inl m, eq⟩
    · exact ⟨z, .inr (.inl m), eq⟩
    · exact ⟨s.label x, .inr (.inr ⟨x, m, rfl⟩), eq⟩
  · rintro ⟨z, (m | m | ⟨x, m, rfl⟩), rfl⟩
    · exact .inl ⟨_, m, rfl⟩
    · exact .inr (.inl ⟨_, m, rfl⟩)
    · exact .inr (.inr ⟨x, m, rfl⟩)

theorem fresh (s : State A O) (f : Firing O E P s.frame) :
    (T.firing f).Fresh Y (T.state s) ↔ f.Fresh X s := by
  unfold Firing.Fresh
  change (∀ c (g : Hom s.frame c) (k : Hom f.rule.locals c), ∃ σ : Hom (E.target f.ext) c,
      (∀ t, (T.state s).Mentions t → Y.E (Y.act σ (Y.act (E.weaken f.ext) t)) (Y.act g t)) ∧
        ∀ t ∈ (T.rule f.rule).terms, Y.E (Y.act σ (Y.act f.opening t)) (Y.act k t)) ↔ _
  rw [T.terms]
  refine forall_congr' fun c => forall_congr' fun g => forall_congr' fun k =>
    exists_congr fun σ => and_congr ?_ ?_
  · constructor
    · intro all z m
      have h := all _ ((T.mentions s _).mpr ⟨z, m, rfl⟩)
      rwa [← T.natural, ← T.natural, ← T.natural, T.faithful] at h
    · intro all t m
      obtain ⟨z, member, rfl⟩ := (T.mentions s t).mp m
      simpa only [← T.natural, T.faithful] using (all z member)
  · rw [List.forall_mem_map]
    simp only [← T.natural, T.faithful]

theorem shapes (s : State A O) (f : Firing O E P s.frame) :
    (T.firing f).Shapes Y (T.state s) ↔ f.Shapes X s := by
  unfold Firing.Shapes
  rw [T.fresh]
  simp only [firing, rule, RuleInstance.map, List.length_map]

theorem check_map (σ : Hom a b) (c : Check (A a)) :
    (c.map T.term).map (Y.act σ) = (c.map (X.act σ)).map T.term := by
  cases c <;> simp only [Check.map, T.natural]

theorem opened (f : Firing O E P a) :
    (T.firing f).opened Y = (f.opened X).map T.term := by
  simp only [Firing.opened, firing, rule, RuleInstance.map, List.map_map, Function.comp_def,
    T.natural, T.check_map]

theorem collected (f : Firing O E P a) :
    (T.firing f).collectOpened Y = (f.collectOpened X).map T.term := by
  simp only [Firing.collectOpened, firing, rule, List.map_map, Function.comp_def, T.natural]

theorem at_occurrence (s : State A O) (f : Firing O E P s.frame) (x : O) :
    (T.firing f).row Y (T.state s) x = T.term (f.row X s x) :=
  (T.natural _ _).symm

theorem matching (s : State A O) (f : Firing O E P s.frame)
    (ps : List (A (E.target f.ext))) (chosen : List O) :
    (T.firing f).matching Y (T.state s) (ps.map T.term) chosen =
      T.asMap.store (f.matching X s ps chosen) := by
  induction ps generalizing chosen with
  | nil => rfl
  | cons p ps ih =>
    cases chosen with
    | nil => rfl
    | cons o tail =>
      exact congrArg₂ List.cons (congrArg (Prod.mk (T.term p)) (T.at_occurrence s f o)) (ih tail)

theorem information (s : State A O) (f : Firing O E P s.frame) :
    (T.firing f).information Y (T.state s) = T.asMap.store (f.information X s) := by
  unfold Firing.information
  simp only [T.opened, RuleInstance.map, T.matching]
  simp only [asMap, Interface.Translation.FrameMap.store, Frames.applyStore,
    List.map_append, List.map_map, Function.comp_def, T.natural]

theorem solved (s : State A O) (f : Firing O E P s.frame) (σ : Hom (E.target f.ext) b) :
    Y.Models σ ((T.firing f).information Y (T.state s)) ↔ X.Models σ (f.information X s) := by
  rw [T.information]
  exact T.asMap.models_iff T.reflects _ _

theorem same_occurrences (s : State A O) (f : Firing O E P s.frame) (σ : Hom (E.target f.ext) b)
    (p : A (E.target f.ext)) :
    matchesAt Y σ ((T.firing f).row Y (T.state s)) (T.state s).present (T.term p) =
      matchesAt X σ (f.row X s) s.present p := by
  ext o
  simp only [mem_matchesAt, T.at_occurrence, ← T.natural, T.faithful]

theorem check (s : State A O) (f : Firing O E P s.frame) (σ : Hom (E.target f.ext) b)
    (c : Check (A (E.target f.ext))) :
    checkHolds Y σ ((T.firing f).row Y (T.state s)) (T.state s).present (c.map T.term) ↔
      checkHolds X σ (f.row X s) s.present c := by
  cases c <;> simp only [Check.map, checkHolds, T.at_occurrence, ← T.natural, T.faithful, T.same_occurrences]

theorem same_collection (s : State A O) (f : Firing O E P s.frame) (σ : Hom (E.target f.ext) b)
    (ps : List (A (E.target f.ext))) (seen : List (Finset O)) :
    (∀ q ∈ (ps.map T.term).zip seen,
      matchesAt Y σ ((T.firing f).row Y (T.state s)) (T.state s).present q.1 = q.2) ↔
    ∀ q ∈ ps.zip seen, matchesAt X σ (f.row X s) s.present q.1 = q.2 := by
  induction ps generalizing seen with
  | nil => simp
  | cons p ps ih =>
    cases seen with
    | nil => simp
    | cons o rest =>
      simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, T.same_occurrences, ih]

theorem holds (s : State A O) (f : Firing O E P s.frame) (σ : Hom (E.target f.ext) b) :
    (T.firing f).Holds Y (T.state s) σ ↔ f.Holds X s σ := by
  unfold Firing.Holds
  rw [T.opened, T.collected]
  refine and_congr ?_ (T.same_collection s f σ _ _)
  simp only [RuleInstance.map, List.forall_mem_map, T.check]

variable [DecidableEq O]

/-- Admission is equivalent for every opening and selection, with all
guards checked over the same solutions. -/
theorem admits_iff (s : State A O) (f : Firing O E P s.frame) :
    (step Y O E (T.program P)).Admits (s := T.state s) (T.firing f) ↔
      (step X O E P).Admits (s := s) f := by
  change (T.firing f).Admits Y (T.state s) ↔ f.Admits X s
  unfold Firing.Admits
  rw [T.shapes]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · exact exists_congr fun _ => exists_congr fun σ => T.solved s f σ
  · exact forall_congr' fun _ => forall_congr' fun σ => imp_congr (T.solved s f σ) (T.holds s f σ)

theorem labels (s : State A O) (f : Firing O E P s.frame) (os : List O)
    (ts : List (A (E.target f.ext))) (o : O) :
    relabel ((T.firing f).row Y (T.state s)) os (ts.map T.term) o =
      T.term (relabel (f.row X s) os ts o) := by
  induction os generalizing ts with
  | nil => simpa [relabel] using T.at_occurrence s f o
  | cons x os ih =>
    cases ts with
    | nil => exact T.at_occurrence s f o
    | cons t ts => by_cases h : o = x <;> simp [relabel, h, ih]

theorem result (s : State A O) (f : Firing O E P s.frame) :
    (T.firing f).result Y (T.state s) = T.state (f.result X s) := by
  unfold Firing.result
  rw [T.information, T.opened]
  exact congrArg (State.mk _ _ _) (funext (T.labels s f f.selection.made (f.opened X).produce))

#print axioms admits_iff
#print axioms result

/-- Exact image of the successors of an arbitrary open store. A converse
at a *prescribed* syntactic destination would require injectivity. -/
theorem successors (E : Extensions.{u,h,e} Hom) (P : Program.{u,v,i} A)
    (s : State A O) (target : State B O) :
    Transition Y O E (T.program P) (T.state s) target ↔
      ∃ s', Transition X O E P s s' ∧ T.state s' = target := by
  constructor
  · rintro ⟨g, admitted, rfl⟩
    obtain ⟨f, rfl⟩ := T.lift_firing g
    exact ⟨f.result X s, ⟨f, (T.admits_iff s f).mp admitted, rfl⟩, (T.result s f).symm⟩
  · rintro ⟨s', ⟨f, admitted, rfl⟩, rfl⟩
    exact ⟨T.firing f, (T.admits_iff s f).mpr admitted, T.result s f⟩

theorem reachability (E : Extensions.{u,h,e} Hom) (P : Program.{u,v,i} A)
    (s : State A O) (target : State B O) :
    Relation.ReflTransGen (Transition Y O E (T.program P)) (T.state s) target ↔
      ∃ s', Relation.ReflTransGen (Transition X O E P) s s' ∧ T.state s' = target := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨s, .refl, rfl⟩
    | tail _ step ih =>
      obtain ⟨u, prefixRun, rfl⟩ := ih
      obtain ⟨v, last, rfl⟩ := (T.successors E P u _).mp step
      exact ⟨v, prefixRun.tail last, rfl⟩
  · rintro ⟨s', run, rfl⟩
    induction run with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail ((T.successors E P _ _).mpr ⟨_, step, rfl⟩)

#print axioms reachability

end Interpretation

end Mettapedia.GSLT.Compilation.Correctness
