module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Firing
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.LogicOverTheStep.StepSpan
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# The compiled program hosts the soup semantics, for every admissible presentation

The source is the soup semantics of a presentation (`soupSource`). The target is the step of its compiled program
(`soupTarget`: the states of `stepOf P`, a transition being an admitted firing).

* **The class** (`Presentation.Admissible`): every sort has a closed term; similar terms have the same members and
  the same weight; the members heating makes are determined, up to similarity, by the bag it takes; every instance
  of a member a reaction takes is a member; the members a reaction makes are determined, up to similarity, by the
  members it takes.
* **The hosting** (`soupHosting`): a `WeakCorrespondence`, for every admissible presentation. A state hosts a source
  state when it holds its soup (`Presentation.Holds`): the state is read, and the members of the values of its
  occurrences are the soup. Heating and clearing are silent and lower the potential, the total weight of the values
  (`Presentation.Admissible.administration_silent`). The firing of a reaction is observed
  (`Presentation.Admissible.reaction_observed`). Every source step is answered by silent firings and then the firing
  of a reaction (`Presentation.Admissible.step_answered`). A state hosts at most one source state
  (`Presentation.Admissible.holds_unique`).
* **Every source state is hosted** (`hosts_every_state`), at the initial state of each of its terms
  (`soupHosting_initial`), and the compiled program adds no divergence (`soupHosting_terminates`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Interface.Frames (Frame)

variable {S : Signature}

/-! ## The target -/

/-- **The target**: the states of the step of the compiled program, a transition being an admitted firing. -/
abbrev soupTarget (P : Presentation S) : GSLT :=
  equalityGSLT (SoupState S) (LogicOverTheStep.StepSpan.Succ (stepOf P).toStep)

theorem soupTarget_step (P : Presentation S) {s s' : SoupState S} :
    (soupTarget P).Step s s' ↔ ∃ f : SoupFiring (compile P) s,
      f.Admits (knowledgeOf P.similarity) s ∧ f.result (knowledgeOf P.similarity) s = s' :=
  ⟨fun ⟨f, admitted, reached⟩ => ⟨f, admitted, reached⟩, fun ⟨f, admitted, reached⟩ => ⟨f, admitted, reached⟩⟩

/-- **The initial state of a closed term**: one occurrence, labelled by the term, and no knowledge. -/
def initialState (B : BagFormer S) (v : ClosedTerm S B.proc) : SoupState S :=
  ⟨groundFrame S, [], {0}, fun _ => B.obs v⟩

namespace Presentation

variable (P : Presentation S)

/-! ## The class -/

/-- **Admissible presentations.**

* Every sort has a closed term.
* Similar terms have the same members and the same weight.
* The members heating makes are determined, up to similarity, by the bag it takes.
* Every instance of a member a reaction takes is a member.
* The members a reaction makes are determined, up to similarity, by the members it takes. -/
structure Admissible : Prop where
  inhabited : ∀ s : S.Srt, Nonempty (ClosedTerm S s)
  members_alike : ∀ {u v : ClosedTerm S P.former.proc}, P.Similar u v → P.soup u = P.soup v
  weight_alike : ∀ {u v : ClosedTerm S P.former.proc}, P.Similar u v → P.former.weight u = P.former.weight v
  heat_determined : P.Determines P.former.heat
  takes_members : ∀ x ∈ P.reactions, ∀ (h : Grounding S x.frame), ∀ t ∈ x.take,
    P.former.IsMember (instantiate h t)
  determined : ∀ x ∈ P.reactions, P.Determines x

/-! ## The rules of the compiled program -/

theorem reaction_mem {x : Reaction S P.former.proc} (member : x ∈ P.reactions) :
    P.former.reactionRule x ∈ compile P :=
  (mem_compile P _).mpr (.inl ⟨x, member, rfl⟩)

theorem heat_mem : P.former.reactionRule P.former.heat ∈ compile P :=
  (mem_compile P _).mpr (.inr (.inl rfl))

theorem clearBag_mem : P.former.reactionRule P.former.clearBag ∈ compile P :=
  (mem_compile P _).mpr (.inr (.inr (.inl rfl)))

theorem clearUnit_mem : P.former.reactionRule P.former.clearUnit ∈ compile P :=
  (mem_compile P _).mpr (.inr (.inr (.inr rfl)))

/-- **The site of the `i`-th listed reaction** in the compiled program. -/
def reactionSite {i : ℕ} {x : Reaction S P.former.proc} (get : P.reactions[i]? = some x) :
    (compile P).Occurrences (P.former.reactionRule x) :=
  ⟨listedSite P.former P.reactions _ ⟨i, (List.getElem?_eq_some_iff.mp get).1⟩,
    (rule_listedSite P.former P.reactions _ _).trans
      (congrArg P.former.reactionRule (List.getElem?_eq_some_iff.mp get).2)⟩

/-- The structural rules, after the listed reactions. -/
abbrev structural : RuleSyntax.Program (RuleSyntax.Contextual.Terms S) :=
  {P.former.heatRule, P.former.clearBagRule, P.former.clearUnitRule}

/-- **The site of heating** in the compiled program. -/
def heatSite : (compile P).Occurrences (P.former.reactionRule P.former.heat) :=
  ⟨restSite P.former P.reactions P.structural none, rule_restSite P.former P.reactions P.structural none⟩

/-- **The site of clearing a bag** in the compiled program. -/
def clearBagSite : (compile P).Occurrences (P.former.reactionRule P.former.clearBag) :=
  ⟨restSite P.former P.reactions P.structural (some none),
    rule_restSite P.former P.reactions P.structural (some none)⟩

/-- **The site of clearing the unit** in the compiled program. -/
def clearUnitSite : (compile P).Occurrences (P.former.reactionRule P.former.clearUnit) :=
  ⟨restSite P.former P.reactions P.structural (some (some PUnit.unit)),
    rule_restSite P.former P.reactions P.structural (some (some PUnit.unit))⟩

/-- Every listed reaction has a site in the compiled program. -/
theorem reaction_site_nonempty {x : Reaction S P.former.proc} (member : x ∈ P.reactions) :
    Nonempty ((compile P).Occurrences (P.former.reactionRule x)) := by
  obtain ⟨index, listed⟩ := List.mem_iff_getElem?.mp member
  exact ⟨P.reactionSite listed⟩

/-! ## Structural reactions -/

/-- **A reaction is structural**: its made members are determined by its taken members, and every instance makes
the members of what it takes, at less weight. -/
structure Structural (x : Reaction S P.former.proc) : Prop where
  determined : P.Determines x
  members : ∀ h : Grounding S x.frame,
    ((x.make.map (instantiate h)).map P.soup).sum = ((x.take.map (instantiate h)).map P.soup).sum
  lighter : ∀ h : Grounding S x.frame,
    ((x.make.map (instantiate h)).map P.former.weight).sum <
      ((x.take.map (instantiate h)).map P.former.weight).sum

/-- **Heating is structural**, when its made members are determined. -/
theorem heat_structural (determined : P.Determines P.former.heat) : P.Structural P.former.heat where
  determined := determined
  members h := by
    obtain ⟨a, l, take, make⟩ : ∃ (a : ClosedTerm S P.former.proc) (l : ClosedTerm S P.former.list),
        P.former.heat.take.map (instantiate h) = [P.former.bagT (P.former.consT a l)] ∧
          P.former.heat.make.map (instantiate h) = [a, P.former.bagT l] := P.former.heat_instance h
    rw [make, take]
    simp [P.soup_bagT_consT]
  lighter h := by
    obtain ⟨a, l, take, make⟩ : ∃ (a : ClosedTerm S P.former.proc) (l : ClosedTerm S P.former.list),
        P.former.heat.take.map (instantiate h) = [P.former.bagT (P.former.consT a l)] ∧
          P.former.heat.make.map (instantiate h) = [a, P.former.bagT l] := P.former.heat_instance h
    rw [make, take]
    simp [P.former.weight_bagT_consT]

/-- **Clearing the empty bag is structural.** -/
theorem clearBag_structural : P.Structural P.former.clearBag where
  determined _ _ _ _ inside := absurd inside List.not_mem_nil
  members h := by
    have take : P.former.clearBag.take.map (instantiate h) = [P.former.bagT P.former.nilT] :=
      congrArg (fun t => [t]) ((P.former.instantiate_bagT h _).trans
        (congrArg P.former.bagT (P.former.instantiate_nilT h)))
    have make : P.former.clearBag.make.map (instantiate h) = [] := rfl
    rw [take, make]
    simp [P.soup_bagT_nilT]
  lighter h := by
    have take : P.former.clearBag.take.map (instantiate h) = [P.former.bagT P.former.nilT] :=
      congrArg (fun t => [t]) ((P.former.instantiate_bagT h _).trans
        (congrArg P.former.bagT (P.former.instantiate_nilT h)))
    have make : P.former.clearBag.make.map (instantiate h) = [] := rfl
    rw [take, make]
    simp [P.former.weight_bagT_nilT]

/-- **Clearing the unit is structural.** -/
theorem clearUnit_structural : P.Structural P.former.clearUnit where
  determined _ _ _ _ inside := absurd inside List.not_mem_nil
  members h := by
    have take : P.former.clearUnit.take.map (instantiate h) = [P.former.unitT] :=
      congrArg (fun t => [t]) (P.former.instantiate_unitT h)
    have make : P.former.clearUnit.make.map (instantiate h) = [] := rfl
    rw [take, make]
    simp [P.soup_unitT]
  lighter h := by
    have take : P.former.clearUnit.take.map (instantiate h) = [P.former.unitT] :=
      congrArg (fun t => [t]) (P.former.instantiate_unitT h)
    have make : P.former.clearUnit.make.map (instantiate h) = [] := rfl
    rw [take, make]
    simp [P.former.weight_unitT]

/-- **A term that is not a member is taken by a structural rule of the compiled program.** -/
theorem exists_structural (determined : P.Determines P.former.heat) (v : ClosedTerm S P.former.proc)
    (notMember : ¬ P.former.IsMember v) :
    ∃ (x : Reaction S P.former.proc) (h : Grounding S x.frame), P.Structural x ∧
      P.former.reactionRule x ∈ compile P ∧ x.take.map (instantiate h) = [v] := by
  rcases P.former.shape v with rfl | rfl | ⟨p, l, rfl⟩ | isMember
  · exact ⟨P.former.clearUnit, generator (noUnknowns S), P.clearUnit_structural, P.clearUnit_mem,
      congrArg (fun t => [t]) (P.former.instantiate_unitT _)⟩
  · exact ⟨P.former.clearBag, generator (noUnknowns S), P.clearBag_structural, P.clearBag_mem,
      congrArg (fun t => [t]) ((P.former.instantiate_bagT _ _).trans
        (congrArg P.former.bagT (P.former.instantiate_nilT _)))⟩
  · exact ⟨P.former.heat, P.former.heatGrounding p l, P.heat_structural determined, P.heat_mem,
      congrArg (fun t => [t]) (P.former.instantiate_heatTake _)⟩
  · exact absurd isMember notMember

/-! ## Holding a soup -/

/-- **A state holds a soup**: it is read, and the members of the values of its occurrences are the soup. -/
def Holds (s : SoupState S) (m : Multiset P.MemberClass) : Prop :=
  ∃ value : ℕ → ClosedTerm S P.former.proc, P.Reads s value ∧ ∑ o ∈ s.present, P.soup (value o) = m

/-- **The potential of a state**: the total weight of the values of its occurrences, at a reading. -/
noncomputable def potential (s : SoupState S) : ℕ :=
  sInf {n | ∃ value : ℕ → ClosedTerm S P.former.proc, P.Reads s value ∧
    ∑ o ∈ s.present, P.former.weight (value o) = n}

/-- **A silent transition at a held soup**: a transition to a state that holds the soup at less potential. -/
def Silent (m : Multiset P.MemberClass) (t t' : SoupState S) : Prop :=
  (soupTarget P).Step t t' ∧ P.Holds t' m ∧ P.potential t' < P.potential t

/-- **A state hosts a source state**: it holds the soup of its terms. -/
def Hosts (a : (soupSource P).Term) (s : SoupState S) : Prop :=
  ∃ u : ClosedTerm S P.former.proc, P.stateOf u = a ∧ P.Holds s (P.soup u)

/-- **The initial state of a term is read**, the value of its occurrence being the term. -/
theorem initial_reads (v : ClosedTerm S P.former.proc) : P.Reads (initialState P.former v) (fun _ => v) where
  solvable := ⟨generator (noUnknowns S), fun _ inside => nomatch inside⟩
  determined g _ _ _ := by
    have same : instantiateObservation g (P.former.obs v) = P.former.obs v :=
      instantiateObservation_closed g (P.former.obs v)
    show P.similarity.similar (instantiateObservation g (P.former.obs v)) (P.former.obs v)
    rw [same]
    exact P.similarity.equivalence.refl _

/-- **The initial state of a term holds its soup.** -/
theorem initial_holds (v : ClosedTerm S P.former.proc) : P.Holds (initialState P.former v) (P.soup v) :=
  ⟨fun _ => v, P.initial_reads v, Finset.sum_singleton _ _⟩

/-- **Every held soup is the soup of a term**: the bag of the values. -/
theorem Holds.exists_term {P : Presentation S} {s : SoupState S} {m : Multiset P.MemberClass}
    (holds : P.Holds s m) : ∃ w : ClosedTerm S P.former.proc, P.soup w = m := by
  obtain ⟨value, -, rfl⟩ := holds
  refine ⟨P.former.bagOf (s.present.toList.map value), ?_⟩
  rw [P.soup_bagOf, List.map_map]
  exact Finset.sum_map_toList s.present (P.soup ∘ value)

theorem made_soup (x : Reaction S P.former.proc) (h : Grounding S x.frame) :
    ((x.make.map (instantiate h)).map P.soup).sum = P.madeSoup x h := by
  rw [List.map_map]
  rfl

/-- **Accounting for a firing**, for a quantity that similar terms share: before, the quantity of the kept
occurrences and of the instance of the taken members; after, that of the kept occurrences and of the instance of
the made members. -/
theorem sums_of_fires {present present' : Finset ℕ} {taken made : List ℕ}
    {value value' : ℕ → ClosedTerm S P.former.proc} {x : Reaction S P.former.proc} {h : Grounding S x.frame}
    (outcome : Outcome present present' taken made value value')
    (takes : List.Forall₂ (fun t o => P.Similar (instantiate h t) (value o)) x.take taken)
    (makes : made.map value' = x.make.map (instantiate h))
    {M : Type*} [AddCommMonoid M] (F : ClosedTerm S P.former.proc → M)
    (alike : ∀ u v, P.Similar u v → F u = F v) :
    (∑ o ∈ present, F (value o) =
      ∑ o ∈ present \ taken.toFinset, F (value o) + ((x.take.map (instantiate h)).map F).sum) ∧
    (∑ o ∈ present', F (value' o) =
      ∑ o ∈ present \ taken.toFinset, F (value o) + ((x.make.map (instantiate h)).map F).sum) := by
  obtain ⟨before, after⟩ := outcome.sums F
  rw [makes] at after
  refine ⟨?_, after⟩
  rw [before, List.map_map, List.map_map,
    map_eq_of_forall₂ (F := F ∘ instantiate h) (G := F ∘ value) (fun _ _ similar => alike _ _ similar) takes]

/-- A run of silent transitions at the soup of a term is a run of silent steps at its source state. -/
theorem silent_run {u : ClosedTerm S P.former.proc} {s s₁ : SoupState S}
    (run : Relation.ReflTransGen (P.Silent (P.soup u)) s s₁) :
    Relation.ReflTransGen (SilentStep (soupTarget P) P.Hosts (fun _ => P.potential) (P.stateOf u)) s s₁ := by
  induction run with
  | refl => exact .refl
  | tail _ last ih => exact ih.tail ⟨last.1, ⟨u, rfl, last.2.1⟩, last.2.2⟩

namespace Admissible

variable {P}
variable (admissible : P.Admissible)

include admissible

/-- **A state holds at most one soup.** -/
theorem holds_unique {s : SoupState S} {m m' : Multiset P.MemberClass} (first : P.Holds s m)
    (second : P.Holds s m') : m = m' := by
  obtain ⟨value, reads, rfl⟩ := first
  obtain ⟨value', reads', rfl⟩ := second
  exact Finset.sum_congr rfl fun o present =>
    admissible.members_alike (Presentation.Reads.similar P reads reads' present)

/-- **The potential is the total weight at every reading.** -/
theorem potential_eq {s : SoupState S} {value : ℕ → ClosedTerm S P.former.proc} (reads : P.Reads s value) :
    P.potential s = ∑ o ∈ s.present, P.former.weight (value o) := by
  have nonempty : {n | ∃ value : ℕ → ClosedTerm S P.former.proc, P.Reads s value ∧
      ∑ o ∈ s.present, P.former.weight (value o) = n}.Nonempty := ⟨_, value, reads, rfl⟩
  obtain ⟨value', reads', least⟩ := Nat.sInf_mem nonempty
  exact (show P.potential s = _ from least.symm).trans (Finset.sum_congr rfl fun o present =>
    admissible.weight_alike (Presentation.Reads.similar P reads' reads present))

/-- The instance of the members a reaction takes, as members of the soup. -/
theorem taken_soup {x : Reaction S P.former.proc} (member : x ∈ P.reactions) (h : Grounding S x.frame) :
    ((x.take.map (instantiate h)).map P.soup).sum = P.takenClasses x h := by
  rw [List.map_map, List.map_congr_left (f := P.soup ∘ instantiate h)
    (g := fun t => ({P.classOf (instantiate h t)} : Multiset P.MemberClass))
    (fun t inside => P.soup_of_isMember (admissible.takes_members x member h t inside))]
  exact sum_map_singleton _ _

/-- Two instances of a reaction whose taken members are similar make the same soup. -/
theorem madeSoup_eq {x : Reaction S P.former.proc} (member : x ∈ P.reactions) {h h' : Grounding S x.frame}
    (alike : ∀ t ∈ x.take, P.Similar (instantiate h t) (instantiate h' t)) :
    P.madeSoup x h = P.madeSoup x h' :=
  congrArg List.sum (List.map_congr_left fun u inside =>
    admissible.members_alike (admissible.determined x member h h' alike u inside))

/-- **A firing of a structural rule is silent**: its result holds the same soup, at less potential. -/
theorem structural_silent {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)} {s : SoupState S}
    {m : Multiset P.MemberClass} (holds : P.Holds s m) (f : SoupFiring Prog s)
    {x : Reaction S P.former.proc} (structural : P.Structural x)
    (isRule : f.rule = P.former.reactionRule x) (admitted : f.Admits (knowledgeOf P.similarity) s) :
    P.Holds (f.result (knowledgeOf P.similarity) s) m ∧
      P.potential (f.result (knowledgeOf P.similarity) s) < P.potential s := by
  obtain ⟨value, reads, rfl⟩ := holds
  obtain ⟨h, value', takes, makes, outcome, reads'⟩ :=
    Presentation.Reads.fires P admissible.inhabited reads f x isRule structural.determined admitted
  obtain ⟨soupBefore, soupAfter⟩ :=
    P.sums_of_fires outcome takes makes P.soup (fun _ _ => admissible.members_alike)
  obtain ⟨weightBefore, weightAfter⟩ :=
    P.sums_of_fires outcome takes makes P.former.weight (fun _ _ => admissible.weight_alike)
  refine ⟨⟨value', reads', ?_⟩, ?_⟩
  · rw [soupAfter, soupBefore, structural.members h]
  · rw [admissible.potential_eq reads', admissible.potential_eq reads, weightAfter, weightBefore]
    exact Nat.add_lt_add_left (structural.lighter h) _

/-- **What the firing of a reaction does to a read state**: the instance of its taken members leaves the soup, and
the soup of the instance of its made members joins it. -/
theorem reaction_result {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)} {s : SoupState S}
    {value : ℕ → ClosedTerm S P.former.proc} (reads : P.Reads s value) (f : SoupFiring Prog s)
    {x : Reaction S P.former.proc} (member : x ∈ P.reactions) (isRule : f.rule = P.former.reactionRule x)
    (admitted : f.Admits (knowledgeOf P.similarity) s) :
    ∃ (h : Grounding S x.frame) (value' : ℕ → ClosedTerm S P.former.proc),
      List.Forall₂ (fun t o => P.Similar (instantiate h t) (value o)) x.take f.selection.taken ∧
      P.Reads (f.result (knowledgeOf P.similarity) s) value' ∧
      ∑ o ∈ s.present, P.soup (value o) =
        P.takenClasses x h + ∑ o ∈ s.present \ f.selection.taken.toFinset, P.soup (value o) ∧
      ∑ o ∈ (f.result (knowledgeOf P.similarity) s).present, P.soup (value' o) =
        P.madeSoup x h + ∑ o ∈ s.present \ f.selection.taken.toFinset, P.soup (value o) := by
  obtain ⟨h, value', takes, makes, outcome, reads'⟩ :=
    Presentation.Reads.fires P admissible.inhabited reads f x isRule (admissible.determined x member) admitted
  obtain ⟨before, after⟩ := P.sums_of_fires outcome takes makes P.soup (fun _ _ => admissible.members_alike)
  refine ⟨h, value', takes, reads', ?_, ?_⟩
  · rw [before, admissible.taken_soup member h, add_comm]
  · rw [after, P.made_soup x h, add_comm]

/-- **The firing of a reaction is a reaction of the soup.** -/
theorem reaction_reacts {Prog : RuleSyntax.Program (RuleSyntax.Contextual.Terms S)} {s : SoupState S}
    {m : Multiset P.MemberClass} (holds : P.Holds s m) (f : SoupFiring Prog s)
    {x : Reaction S P.former.proc} (member : x ∈ P.reactions) (isRule : f.rule = P.former.reactionRule x)
    (admitted : f.Admits (knowledgeOf P.similarity) s) :
    ∃ m', P.Reacts m m' ∧ P.Holds (f.result (knowledgeOf P.similarity) s) m' := by
  obtain ⟨value, reads, rfl⟩ := holds
  obtain ⟨h, value', -, reads', before, after⟩ := admissible.reaction_result reads f member isRule admitted
  refine ⟨_, ?_, value', reads', after⟩
  rw [before]
  exact .mk x member h _

/-- **Every transition of the compiled program is silent or a reaction of the soup.** -/
theorem target_step {s s' : SoupState S} {m : Multiset P.MemberClass} (holds : P.Holds s m)
    (stepped : (soupTarget P).Step s s') :
    (P.Holds s' m ∧ P.potential s' < P.potential s) ∨ ∃ m', P.Reacts m m' ∧ P.Holds s' m' := by
  obtain ⟨f, admitted, rfl⟩ := (soupTarget_step P).mp stepped
  rcases (mem_compile P f.rule).mp f.member with ⟨x, member, isRule⟩ | isRule | isRule | isRule
  · exact .inr (admissible.reaction_reacts holds f member isRule admitted)
  · exact .inl (admissible.structural_silent holds f (P.heat_structural admissible.heat_determined) isRule
      admitted)
  · exact .inl (admissible.structural_silent holds f P.clearBag_structural isRule admitted)
  · exact .inl (admissible.structural_silent holds f P.clearUnit_structural isRule admitted)

/-- **Heating to members**: silent transitions lead to a state that holds the soup with a member at every
occurrence. -/
theorem heats_below {m : Multiset P.MemberClass} :
    ∀ (n : ℕ) {s : SoupState S}, P.Holds s m → P.potential s < n →
      ∃ (s₁ : SoupState S) (value : ℕ → ClosedTerm S P.former.proc),
        Relation.ReflTransGen (P.Silent m) s s₁ ∧ P.Reads s₁ value ∧
          ∑ o ∈ s₁.present, P.soup (value o) = m ∧ ∀ o ∈ s₁.present, P.former.IsMember (value o)
  | 0, _, _, below => absurd below (Nat.not_lt_zero _)
  | n + 1, s, holds, below => by
      obtain ⟨value, reads, total⟩ := holds
      by_cases heated : ∀ o ∈ s.present, P.former.IsMember (value o)
      · exact ⟨s, value, .refl, reads, total, heated⟩
      · simp only [not_forall] at heated
        obtain ⟨o, present, notMember⟩ := heated
        obtain ⟨x, h, structural, inProgram, taken⟩ :=
          P.exists_structural admissible.heat_determined (value o) notMember
        obtain ⟨t₀, takeEq, atTake⟩ := List.map_eq_singleton_iff.mp taken
        obtain ⟨g₀, known⟩ := reads.solvable
        have matched : List.Forall₂ (fun t o => P.similarity.similar (P.former.obs (instantiate h t))
            (instantiateObservation g₀ (s.label o))) x.take [o] := by
          rw [takeEq]
          refine .cons ?_ .nil
          rw [atTake]
          exact P.similarity.equivalence.symm (reads.determined g₀ known o present)
        obtain ⟨f, isRule, admitted, -⟩ := reaction_fires P.similarity P.former x inProgram known h
          (List.nodup_singleton o) (fun o' at' => by rw [List.mem_singleton.mp at']; exact present) matched
        obtain ⟨holds', lower⟩ :=
          admissible.structural_silent ⟨value, reads, total⟩ f structural isRule admitted
        obtain ⟨s₁, value₁, run, rest⟩ := heats_below n holds' (by omega)
        exact ⟨s₁, value₁, .head ⟨(soupTarget_step P).mpr ⟨f, admitted, rfl⟩, holds', lower⟩ run, rest⟩

/-- **Every reaction of a held soup is answered**: silent transitions, then the firing of the reaction's rule,
whose result holds the new soup. -/
theorem reacts_answered {s : SoupState S} {m m' : Multiset P.MemberClass} (holds : P.Holds s m)
    (reacts : P.Reacts m m') :
    ∃ (s₁ : SoupState S) (f : SoupFiring (compile P) s₁), Relation.ReflTransGen (P.Silent m) s s₁ ∧
      (∃ x ∈ P.reactions, f.rule = P.former.reactionRule x) ∧ f.Admits (knowledgeOf P.similarity) s₁ ∧
      P.Holds (f.result (knowledgeOf P.similarity) s₁) m' := by
  obtain ⟨x, member, h, rest⟩ := reacts
  obtain ⟨s₁, value, run, reads, total, heated⟩ := admissible.heats_below _ holds (Nat.lt_succ_self _)
  have heatedSum : ∀ D : Finset ℕ, D ⊆ s₁.present →
      ∑ o ∈ D, P.soup (value o) = D.val.map fun o => P.classOf (value o) := fun D inside =>
    (Finset.sum_congr rfl fun o inD => P.soup_of_isMember (heated o (inside inD))).trans (sum_singleton _ D)
  have images : s₁.present.val.map (fun o => P.classOf (value o)) =
      Multiset.ofList (x.take.map fun t => P.classOf (instantiate h t)) + rest :=
    (heatedSum s₁.present (Finset.Subset.refl _)).symm.trans total
  obtain ⟨taken, nodup, inside, mapped, remaining⟩ :=
    exists_selection (fun o => P.classOf (value o)) _ s₁.present rest images
  have pairs : List.Forall₂ (fun t o => P.classOf (instantiate h t) = P.classOf (value o)) x.take taken :=
    forall₂_of_map_eq mapped.symm
  have lengths := (List.forall₂_iff_zip.mp pairs).1
  obtain ⟨g₀, known⟩ := reads.solvable
  have matched : List.Forall₂ (fun t o => P.similarity.similar (P.former.obs (instantiate h t))
      (instantiateObservation g₀ (s₁.label o))) x.take taken :=
    List.forall₂_iff_zip.mpr ⟨lengths, fun {t o} pair =>
      P.similarity.equivalence.trans (P.classOf_eq_iff.mp ((List.forall₂_iff_zip.mp pairs).2 pair))
        (P.similarity.equivalence.symm (reads.determined g₀ known o (inside o (List.of_mem_zip pair).2)))⟩
  obtain ⟨f, isRule, admitted, takenEq⟩ :=
    reaction_fires P.similarity P.former x (P.reaction_mem member) known h nodup inside matched
  obtain ⟨h', value', takes', reads', -, after⟩ := admissible.reaction_result reads f member isRule admitted
  rw [takenEq] at takes' after
  refine ⟨s₁, f, run, ⟨x, member, isRule⟩, admitted, value', reads', ?_⟩
  rw [after, heatedSum _ Finset.sdiff_subset, remaining]
  congr 1
  refine admissible.madeSoup_eq member fun t inT => ?_
  obtain ⟨o, pair⟩ := exists_zip_of_mem_left (Nat.le_of_eq lengths) t inT
  have fromFiring : P.Similar (instantiate h' t) (value o) := (List.forall₂_iff_zip.mp takes').2 pair
  exact fromFiring.trans (P.classOf_eq_iff.mp ((List.forall₂_iff_zip.mp pairs).2 pair)).symm

/-! ## The three clauses of the hosting -/

/-- **Heating and clearing are silent**: an admitted firing of the heating rule or of a clearing rule, at a state
that hosts a source state, reaches a state that hosts it at less potential. -/
theorem administration_silent {a : (soupSource P).Term} {s : SoupState S} (hosted : P.Hosts a s)
    (f : SoupFiring (compile P) s)
    (isRule : f.rule = P.former.heatRule ∨ f.rule = P.former.clearBagRule ∨ f.rule = P.former.clearUnitRule)
    (admitted : f.Admits (knowledgeOf P.similarity) s) :
    SilentStep (soupTarget P) P.Hosts (fun _ => P.potential) a s (f.result (knowledgeOf P.similarity) s) := by
  obtain ⟨u, rfl, holds⟩ := hosted
  have silent : P.Holds (f.result (knowledgeOf P.similarity) s) (P.soup u) ∧
      P.potential (f.result (knowledgeOf P.similarity) s) < P.potential s := by
    rcases isRule with isRule | isRule | isRule
    · exact admissible.structural_silent holds f (P.heat_structural admissible.heat_determined) isRule admitted
    · exact admissible.structural_silent holds f P.clearBag_structural isRule admitted
    · exact admissible.structural_silent holds f P.clearUnit_structural isRule admitted
  exact ⟨(soupTarget_step P).mpr ⟨f, admitted, rfl⟩, ⟨u, rfl, silent.1⟩, silent.2⟩

/-- **The firing of a reaction is observed**: an admitted firing of the rule of a reaction, at a state that hosts a
source state, is a step of the source to a source state that its result hosts. -/
theorem reaction_observed {a : (soupSource P).Term} {s : SoupState S} (hosted : P.Hosts a s)
    (f : SoupFiring (compile P) s) {x : Reaction S P.former.proc} (member : x ∈ P.reactions)
    (isRule : f.rule = P.former.reactionRule x) (admitted : f.Admits (knowledgeOf P.similarity) s) :
    ∃ b, (soupSource P).Step a b ∧ P.Hosts b (f.result (knowledgeOf P.similarity) s) := by
  obtain ⟨u, rfl, holds⟩ := hosted
  obtain ⟨m', reacts, holds'⟩ := admissible.reaction_reacts holds f member isRule admitted
  obtain ⟨w, rfl⟩ := holds'.exists_term
  exact ⟨P.stateOf w, soupSource_step_of_reacts P reacts, w, rfl, holds'⟩

/-- **Every source step is answered by silent firings and then the firing of a reaction.** -/
theorem step_answered {a b : (soupSource P).Term} {s : SoupState S} (hosted : P.Hosts a s)
    (stepped : (soupSource P).Step a b) :
    ∃ (s₁ : SoupState S) (f : SoupFiring (compile P) s₁),
      Relation.ReflTransGen (SilentStep (soupTarget P) P.Hosts (fun _ => P.potential) a) s s₁ ∧
      (∃ x ∈ P.reactions, f.rule = P.former.reactionRule x) ∧ f.Admits (knowledgeOf P.similarity) s₁ ∧
      P.Hosts b (f.result (knowledgeOf P.similarity) s₁) := by
  obtain ⟨u, rfl, holds⟩ := hosted
  obtain ⟨u', w, sameU, rfl, reacts⟩ := (soupSource_step_iff P).mp stepped
  rw [(P.stateOf_eq_iff).mp sameU] at reacts
  obtain ⟨s₁, f, run, isReaction, admitted, holds'⟩ := admissible.reacts_answered holds reacts
  exact ⟨s₁, f, P.silent_run run, isReaction, admitted, w, rfl, holds'⟩

end Admissible

end Presentation

/-! ## The hosting -/

/-- **The compiled program hosts the soup semantics of an admissible presentation.** -/
noncomputable def soupHosting (P : Presentation S) (admissible : P.Admissible) :
    WeakCorrespondence (soupSource P) (soupTarget P) where
  related := P.Hosts
  shows := P.Hosts
  shows_unique := by
    rintro a b t ⟨u, rfl, first⟩ ⟨w, rfl, second⟩
    exact (P.stateOf_eq_iff).mpr (admissible.holds_unique first second)
  potential _ := P.potential
  readStep := by
    rintro a t t' ⟨u, rfl, holds⟩ stepped
    rcases admissible.target_step holds stepped with ⟨holds', lower⟩ | ⟨m', reacts, holds'⟩
    · exact .inl ⟨⟨u, rfl, holds'⟩, lower⟩
    · obtain ⟨w, rfl⟩ := holds'.exists_term
      exact .inr ⟨P.stateOf w, soupSource_step_of_reacts P reacts, ⟨w, rfl, holds'⟩, ⟨w, rfl, holds'⟩⟩
  forward := by
    intro a b t hosted stepped
    obtain ⟨t₁, f, run, -, admitted, hosted'⟩ := admissible.step_answered hosted stepped
    exact ⟨t₁, _, run, (soupTarget_step P).mpr ⟨f, admitted, rfl⟩, hosted', hosted'⟩

/-- **The initial state of a term hosts its source state.** -/
theorem soupHosting_initial (P : Presentation S) (admissible : P.Admissible) (v : ClosedTerm S P.former.proc) :
    (soupHosting P admissible).related (P.stateOf v) (initialState P.former v) :=
  ⟨v, rfl, P.initial_holds v⟩

/-- **Every source state is hosted.** -/
theorem hosts_every_state (P : Presentation S) (admissible : P.Admissible) (a : (soupSource P).Term) :
    ∃ s, (soupHosting P admissible).related a s :=
  Quotient.inductionOn a fun v => ⟨_, soupHosting_initial P admissible v⟩

/-- **No added divergence**: from a state that hosts a terminating source state, the compiled program has no
infinite run. -/
theorem soupHosting_terminates (P : Presentation S) (admissible : P.Admissible) {a : (soupSource P).Term}
    {t : SoupState S} (hosted : (soupHosting P admissible).related a t)
    (accessible : Acc (fun after before => (soupSource P).Step before after) a) :
    Acc (fun after before => (soupTarget P).Step before after) t :=
  (soupHosting P admissible).acc_of_acc accessible hosted

#print axioms soupHosting
#print axioms soupHosting_initial
#print axioms hosts_every_state
#print axioms soupHosting_terminates
#print axioms Presentation.Admissible.administration_silent
#print axioms Presentation.Admissible.reaction_observed
#print axioms Presentation.Admissible.step_answered

end Mettapedia.GSLT.Compilation.Hosting.Soup
