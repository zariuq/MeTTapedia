module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Necessity

/-!
# Heating whose made members are not determined

A control for the condition `heat_determined` of admissible presentations, for the reading relation.

* **The presentation** (`Witness.heatUnlike`): no reaction; the similarity identifies the bag of `c` then `e` with the
  bag of `e` then `c`. It violates `heat_determined` (`Witness.heatUnlike_violates`) and keeps the other five
  conditions (`Witness.heatUnlike_others`).
* **Heating fires** at the initial state of the first bag (`Witness.heatUnlike_heats`). The state it reaches is read
  by no values (`Witness.heatUnlike_not_read`): one solution of its knowledge labels the first made occurrence `c`,
  another labels it `e`. So that state hosts no source state (`Witness.heatUnlike_not_hosts`), and the step is not
  silent for the reading relation (`Witness.heatUnlike_not_silent`).
* **No weak correspondence of this presentation has the reading relation as its relation**
  (`Witness.heatUnlike_no_reading_correspondence`). The correspondence of an admissible presentation has it
  (`Presentation.Admissible.reading_correspondence`).
* Not shown here: that no weak correspondence at all relates the bag to its initial state.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.GSLT
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
open Interface.Frames (Frame)

variable {S : Signature}

/-- **Positive example**: the weak correspondence of an admissible presentation has the reading relation as its
relation. -/
theorem Presentation.Admissible.reading_correspondence {P : Presentation S} (admissible : P.Admissible) :
    ∃ C : WeakCorrespondence (soupSource P) (soupTarget P), ∀ a s, C.related a s ↔ P.Hosts a s :=
  ⟨soupHosting P admissible, fun _ _ => Iff.rfl⟩

namespace Witness

/-- The bag of `c` then `e`. -/
abbrev bagCE : ClosedTerm sig former.proc := former.bagT (former.consT cT (former.consT eT former.nilT))

/-- The bag of `e` then `c`. -/
abbrev bagEC : ClosedTerm sig former.proc := former.bagT (former.consT eT (former.consT cT former.nilT))

/-- **A presentation with no reaction whose similarity identifies the bag of `c` then `e` with the bag of `e` then
`c`.** -/
abbrev heatUnlike : Presentation sig := ⟨former, [], identifying (former.obs bagCE) (former.obs bagEC)⟩

/-- `c` is not a bag with a first member. -/
theorem cT_ne_bag (p : ClosedTerm sig former.proc) (l : ClosedTerm sig former.list) :
    (cT : ClosedTerm sig former.proc) ≠ former.bagT (former.consT p l) := by
  intro same
  have weights := congrArg former.weight same
  rw [(former.weight_eq_zero_iff _).mpr cT_isMember, former.weight_bagT_consT] at weights
  omega

/-- It violates `heat_determined`: two instances of heating take similar bags and make `c`, respectively `e`. -/
theorem heatUnlike_violates : ¬ heatUnlike.Determines former.heat := by
  intro determined
  have made := determined (former.heatGrounding cT (former.consT eT former.nilT))
    (former.heatGrounding eT (former.consT cT former.nilT)) (fun t inside => by
      obtain rfl : t = former.heatTake := List.mem_singleton.mp inside
      rw [former.instantiate_heatTake, former.instantiate_heatTake]
      exact .inr (.inl ⟨rfl, rfl⟩)) (generator former.heatArity .first) List.mem_cons_self
  have firstC : (instantiate (former.heatGrounding cT (former.consT eT former.nilT))
      (generator former.heatArity .first) : ClosedTerm sig former.proc) = cT :=
    instantiate_generator (former.heatGrounding cT (former.consT eT former.nilT)) .first
  have firstE : (instantiate (former.heatGrounding eT (former.consT cT former.nilT))
      (generator former.heatArity .first) : ClosedTerm sig former.proc) = eT :=
    instantiate_generator (former.heatGrounding eT (former.consT cT former.nilT)) .first
  have both : heatUnlike.Similar (cT : ClosedTerm sig former.proc) eT :=
    (congrArg₂ heatUnlike.Similar firstC firstE).mp made
  rcases (similar_identifying_iff former _ _ _).mp both with same | ⟨same, -⟩ | ⟨same, -⟩
  · exact cT_ne_eT same
  · exact cT_ne_bag _ _ same
  · exact cT_ne_bag _ _ same

/-- It keeps the other five conditions. -/
theorem heatUnlike_others : (∀ s : sig.Srt, Nonempty (ClosedTerm sig s)) ∧
    (∀ {u v : ClosedTerm sig former.proc}, heatUnlike.Similar u v → heatUnlike.soup u = heatUnlike.soup v) ∧
    (∀ {u v : ClosedTerm sig former.proc}, heatUnlike.Similar u v → former.weight u = former.weight v) ∧
    (∀ x ∈ heatUnlike.reactions, ∀ (h : Grounding sig x.frame), ∀ t ∈ x.take,
      heatUnlike.former.IsMember (instantiate h t)) ∧
    ∀ x ∈ heatUnlike.reactions, heatUnlike.Determines x := by
  have soups : heatUnlike.soup bagCE = heatUnlike.soup bagEC := by
    show heatUnlike.soup (former.bagT (former.consT cT (former.consT eT former.nilT))) =
      heatUnlike.soup (former.bagT (former.consT eT (former.consT cT former.nilT)))
    rw [heatUnlike.soup_bagT_consT, heatUnlike.soup_bagT_consT, heatUnlike.soup_bagT_consT,
      heatUnlike.soup_bagT_consT]
    exact add_left_comm _ _ _
  have weights : former.weight bagCE = former.weight bagEC := by
    have first := former.weight_bagT_consT (cT : ClosedTerm sig former.proc) (former.consT eT former.nilT)
    have second := former.weight_bagT_consT (eT : ClosedTerm sig former.proc) former.nilT
    have third := former.weight_bagT_consT (eT : ClosedTerm sig former.proc) (former.consT cT former.nilT)
    have fourth := former.weight_bagT_consT (cT : ClosedTerm sig former.proc) former.nilT
    show former.weight (former.bagT (former.consT cT (former.consT eT former.nilT))) =
      former.weight (former.bagT (former.consT eT (former.consT cT former.nilT)))
    omega
  refine ⟨inhabited, ?_, ?_, fun x inside => absurd inside List.not_mem_nil,
    fun x inside => absurd inside List.not_mem_nil⟩
  · intro u v similar
    rcases (similar_identifying_iff former _ _ _).mp similar with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact soups
    · exact soups.symm
  · intro u v similar
    rcases (similar_identifying_iff former _ _ _).mp similar with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact weights
    · exact weights.symm

/-! ## Heating at the initial state of the bag -/

/-- The firing of heating at the initial state of the bag of `c` then `e`, making the occurrences `1` and `2`. -/
noncomputable abbrev heating : SoupFiring (compile heatUnlike) (initialState former bagCE) :=
  reactionFiring former (initialState former bagCE) former.heat heatUnlike.heatSite [0] [1, 2]

/-- The state it reaches. -/
noncomputable abbrev heated : SoupState sig :=
  heating.result (knowledgeOf heatUnlike.similarity) (initialState former bagCE)

/-- An instance of heating whose taken bag is similar to the bag matches the one occurrence. -/
theorem heatUnlike_matched (g₀ : Grounding sig (initialState former bagCE).frame)
    (a : ClosedTerm sig former.proc) (l : ClosedTerm sig former.list)
    (similar : heatUnlike.Similar (former.bagT (former.consT a l)) bagCE) :
    List.Forall₂ (fun t o => heatUnlike.similarity.similar
      (former.obs (instantiate (former.heatGrounding a l) t))
      (instantiateObservation g₀ ((initialState former bagCE).label o))) former.heat.take [0] := by
  have closed : instantiateObservation g₀ (former.obs bagCE) = former.obs bagCE :=
    instantiateObservation_closed g₀ (former.obs bagCE)
  refine List.Forall₂.cons ?_ List.Forall₂.nil
  show heatUnlike.similarity.similar (former.obs (instantiate (former.heatGrounding a l) former.heatTake))
    (instantiateObservation g₀ (former.obs bagCE))
  rw [closed, former.instantiate_heatTake]
  exact similar

/-- The firing is admitted. -/
theorem heatUnlike_admits : heating.Admits (knowledgeOf heatUnlike.similarity) (initialState former bagCE) := by
  obtain ⟨g₀, known⟩ := (heatUnlike.initial_reads bagCE).solvable
  exact reactionFiring_admits heatUnlike.similarity former former.heat heatUnlike.heatSite known
    (former.heatGrounding cT (former.consT eT former.nilT)) (List.nodup_singleton 0)
    (fun o inside => by
      obtain rfl : o = 0 := List.mem_singleton.mp inside
      exact Finset.mem_singleton_self 0)
    (heatUnlike_matched g₀ cT (former.consT eT former.nilT) (.inl rfl)) (by decide)
    (fun o inside present => by
      have isZero : o = 0 := Finset.mem_singleton.mp present
      have isMade : o = 1 ∨ o = 2 := by simpa using inside
      omega) rfl

/-- Under each instance of heating whose taken bag is similar to the bag, a reading of the reached state gives the
first made occurrence a value similar to the instance's first member. -/
theorem heatUnlike_first (a : ClosedTerm sig former.proc) (l : ClosedTerm sig former.list)
    (similar : heatUnlike.Similar (former.bagT (former.consT a l)) bagCE)
    {value : ℕ → ClosedTerm sig former.proc} (reads : heatUnlike.Reads heated value) :
    heatUnlike.Similar a (value 1) := by
  obtain ⟨g₀, known⟩ := (heatUnlike.initial_reads bagCE).solvable
  have solved := reactionFiring_solves heatUnlike.similarity former former.heat heatUnlike.heatSite known
    (former.heatGrounding a l) [1, 2] (heatUnlike_matched g₀ a l similar)
  have labels := (reactionFiring_labels heatUnlike.similarity former former.heat heatUnlike.heatSite g₀
    (former.heatGrounding a l) heatUnlike_admits.1).2
  have made : former.heat.make.map (fun u => former.obs (instantiate (former.heatGrounding a l) u)) =
      [former.obs a, former.obs (former.bagT l)] := by
    have instances := congrArg (List.map former.obs) (former.instantiate_heat_make (former.heatGrounding a l))
    rw [List.map_map] at instances
    exact instances
  have first : instantiateObservation (firingGrounding former former.heat g₀ (former.heatGrounding a l))
      (heated.label 1) = former.obs a := (List.cons.inj (labels.trans made)).1
  have present : 1 ∈ heated.present := by
    show 1 ∈ ((initialState former bagCE).present \ [0].toFinset) ∪ [1, 2].toFinset
    simp [initialState]
  have atom := reads.determined _ solved 1 present
  exact (congrArg (fun z => heatUnlike.similarity.similar z (former.obs (value 1))) first).mp atom

/-- **The state heating reaches is read by no values**: one solution of its knowledge labels the first made
occurrence `c`, another labels it `e`. -/
theorem heatUnlike_not_read : ¬ ∃ value : ℕ → ClosedTerm sig former.proc, heatUnlike.Reads heated value := by
  rintro ⟨value, reads⟩
  have first := heatUnlike_first cT (former.consT eT former.nilT) (.inl rfl) reads
  have second := heatUnlike_first eT (former.consT cT former.nilT) (.inr (.inr ⟨rfl, rfl⟩)) reads
  have both : heatUnlike.Similar (cT : ClosedTerm sig former.proc) eT :=
    heatUnlike.similarity.equivalence.trans first (heatUnlike.similarity.equivalence.symm second)
  rcases (similar_identifying_iff former _ _ _).mp both with same | ⟨same, -⟩ | ⟨same, -⟩
  · exact cT_ne_eT same
  · exact cT_ne_bag _ _ same
  · exact cT_ne_bag _ _ same

/-- The initial state of the bag hosts its source state. -/
theorem heatUnlike_initial : heatUnlike.Hosts (heatUnlike.stateOf bagCE) (initialState former bagCE) :=
  ⟨bagCE, rfl, heatUnlike.initial_holds bagCE⟩

/-- **Heating fires** at the initial state of the bag. -/
theorem heatUnlike_heats : (soupTarget heatUnlike).Step (initialState former bagCE) heated :=
  (soupTarget_step heatUnlike).mpr ⟨heating, heatUnlike_admits, rfl⟩

/-- **The state it reaches hosts no source state.** -/
theorem heatUnlike_not_hosts (a : (soupSource heatUnlike).Term) : ¬ heatUnlike.Hosts a heated := by
  rintro ⟨u, -, value, reads, -⟩
  exact heatUnlike_not_read ⟨value, reads⟩

/-- **Heating is not silent** for the reading relation, at any potential. -/
theorem heatUnlike_not_silent (potential : (soupSource heatUnlike).Term → SoupState sig → ℕ)
    (a : (soupSource heatUnlike).Term) :
    ¬ SilentStep (soupTarget heatUnlike) heatUnlike.Hosts potential a (initialState former bagCE) heated :=
  fun silent => heatUnlike_not_hosts a silent.2.1

/-- **No weak correspondence of this presentation has the reading relation as its relation**: the step of heating
from the hosted initial state is neither silent nor observed. -/
theorem heatUnlike_no_reading_correspondence :
    ¬ ∃ C : WeakCorrespondence (soupSource heatUnlike) (soupTarget heatUnlike),
      ∀ a s, C.related a s ↔ heatUnlike.Hosts a s := by
  rintro ⟨C, reading⟩
  rcases C.readStep ((reading _ _).mpr heatUnlike_initial) heatUnlike_heats with
    ⟨related, -⟩ | ⟨b, -, related, -⟩
  · exact heatUnlike_not_hosts _ ((reading _ _).mp related)
  · exact heatUnlike_not_hosts _ ((reading _ _).mp related)

end Witness

#print axioms Presentation.Admissible.reading_correspondence
#print axioms Witness.heatUnlike_violates
#print axioms Witness.heatUnlike_others
#print axioms Witness.heatUnlike_heats
#print axioms Witness.heatUnlike_not_read
#print axioms Witness.heatUnlike_not_hosts
#print axioms Witness.heatUnlike_not_silent
#print axioms Witness.heatUnlike_no_reading_correspondence

end Mettapedia.GSLT.Compilation.Hosting.Soup
