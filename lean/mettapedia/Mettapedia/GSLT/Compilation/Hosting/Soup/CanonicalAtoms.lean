module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Markings

/-!
# Atoms in a canonical form are compared as they are written

A transform such as `(take (n?.{p}) (n!(q)))` takes two atoms with the same name `n`. In the definition names are the
same up to its equations, for instance `@(*N) = N`; a program compares them as they are written. Both agree if the
program keeps every atom in a canonical form, also the atoms that it makes.

What is asked of the canonical form (`CanonicalForm`):

* the canonical form of a term is equal to it, and equal terms have one canonical form;
* a transform that takes a term takes its canonical form too, and then each unknown stands for the canonical form of
  what it stood for before. This is so if no form of a transform contains a constructor that has a law;
* what is made of canonical forms has the canonical form of what is made of the terms themselves;
* what is made of closed terms is closed, as the types of the rewrites say.

Then the firings as they are written are exactly the steps of the definition (`written_iff`), and the classes of its
terms are the canonical spaces, compared by plain equality (`canonicalClasses`).

If no equation is about the sorts of the atoms, as in a Petri net, atoms are compared as they are written without any
canonical form (`marking_step_plain`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.GSLT
open Mettapedia.GSLT.GSLT (StructuralIsomorphism)
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting (sortedPath_carrier_iff)
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt)

/-! ## Matching what is in a canonical form -/

section Matching

variable {form : Pattern → Pattern}

/-- Each unknown stands for the canonical form of what it stood for. -/
def mapped (form : Pattern → Pattern) (bindings : Bindings) : Bindings :=
  bindings.map fun entry => (entry.1, form entry.2)

theorem find_mapped (bindings : Bindings) (name : String) :
    (mapped form bindings).find? (·.1 == name) =
      (bindings.find? (·.1 == name)).map fun entry => (entry.1, form entry.2) := by
  simp only [mapped, List.find?_map, Function.comp_def]

/-- Two values that are the same have the same canonical form, so an unknown that occurs twice still stands for one
value. -/
theorem merge_mapped : ∀ {second first whole : Bindings}, mergeBindings first second = some whole →
    mergeBindings (mapped form first) (mapped form second) = some (mapped form whole)
  | [], first, whole, merged => by
      rw [LanguageDef.RestMatching.merge_nil, Option.some.injEq] at merged
      subst merged
      rfl
  | entry :: second, first, whole, merged => by
      rw [LanguageDef.RestMatching.merge_cons] at merged
      change mergeBindings (mapped form first) ((entry.1, form entry.2) :: mapped form second) = _
      rw [LanguageDef.RestMatching.merge_cons, find_mapped]
      cases found : first.find? (·.1 == entry.1) with
      | none =>
        rw [found] at merged
        exact merge_mapped (first := entry :: first) merged
      | some hit =>
        rw [found] at merged
        simp only at merged
        split at merged
        · rename_i same
          have same : hit.2 = entry.2 := by simpa using same
          simp only [Option.map_some, same, beq_self_eq_true, ite_true]
          exact merge_mapped merged
        · cases merged

/-- **Atoms that match the forms of a transform match them in their canonical form.** -/
theorem bag_mapped {kind : CollType} {good : Pattern → Prop} : ∀ {takes members : List Pattern} {bindings : Bindings},
    (∀ pattern ∈ takes, ∀ {term : Pattern} {found : Bindings}, good term → MatchRel pattern term found →
      MatchRel pattern (form term) (mapped form found)) →
    (∀ member ∈ members, good member) → MatchBagRel takes none kind members bindings →
      MatchBagRel takes none kind (members.map form) (mapped form bindings)
  | [], members, _, _, _, matched => by cases matched; exact .nilNoRest
  | pattern :: takes, members, bindings, each, all, .cons index bound here later merged => by
      have later := bag_mapped (fun other inside => each other (List.mem_cons_of_mem _ inside))
        (fun member inside => all member (List.mem_of_mem_eraseIdx inside)) later
      refine .cons index (by simpa using bound) ?_ (by rw [List.eraseIdx_map]; exact later) (merge_mapped merged)
      rw [List.getElem_map]
      exact each pattern List.mem_cons_self (all _ (List.getElem_mem bound)) here

end Matching

/-! ## The canonical form -/

/-- What an unknown stands for, put into what a transform makes. -/
abbrev filled (reaction : ReactionShape) (bindings : Bindings) (pattern : Pattern) : Pattern :=
  applyBindingsScoped (.collection .hashBag reaction.take none) bindings 0 pattern

/-- **A canonical form of the atoms of a definition**, for its transforms. -/
structure CanonicalForm (base : BasePremiseEvaluator) (language : LanguageDef.Source) (sort : String)
    (reactions : List ReactionShape) (form : Pattern → Pattern) : Prop where
  equal : ∀ {term : Pattern}, Closed language sort term →
    Closed language sort (form term) ∧ EqualAt base language (.base sort) term (form term)
  one : ∀ {first second : Pattern}, Closed language sort first →
    EqualAt base language (.base sort) first second → form first = form second
  taken : ∀ reaction ∈ reactions, ∀ pattern ∈ reaction.take, ∀ {term : Pattern} {bindings : Bindings},
    Closed language sort term → MatchRel pattern term bindings → MatchRel pattern (form term) (mapped form bindings)
  made : ∀ reaction ∈ reactions, ∀ pattern ∈ reaction.make, ∀ bindings : Bindings,
    form (filled reaction (mapped form bindings) pattern) = form (filled reaction bindings pattern)
  keeps : ∀ reaction ∈ reactions, ∀ {taken made : List Pattern},
    LanguageSteps.Takes reaction.take reaction.make taken made → (∀ term ∈ taken, Closed language sort term) →
      ∀ term ∈ made, Closed language sort term

/-- A firing whose made terms are opened by `opened`: into their atoms, or not at all. -/
def FiresWith (opened : Pattern → List Pattern) (reactions : List ReactionShape) (before after : Multiset Pattern) :
    Prop :=
  ∃ reaction ∈ reactions, ∃ (taken made : List Pattern) (others : Multiset Pattern),
    LanguageSteps.Takes reaction.take reaction.make taken made ∧ before = ↑taken + others ∧
      after = ↑(made.flatMap opened) + others

/-- **A firing as it is written**: the atoms match the forms as they are, and every atom that is made is put in its
canonical form. -/
def FiresWritten (opened : Pattern → List Pattern) (form : Pattern → Pattern) (reactions : List ReactionShape)
    (before after : Multiset Pattern) : Prop :=
  ∃ reaction ∈ reactions, ∃ (taken made : List Pattern) (others : Multiset Pattern),
    LanguageSteps.Takes reaction.take reaction.make taken made ∧ before = ↑taken + others ∧
      after = ↑((made.flatMap opened).map form) + others

/-- What is needed of opening: equal terms have equal parts, and the parts of a closed term are closed. -/
structure Opening (base : BasePremiseEvaluator) (language : LanguageDef.Source) (sort : String)
    (opened : Pattern → List Pattern) : Prop where
  equal : ∀ {first second : Pattern}, Closed language sort first → EqualAt base language (.base sort) first second →
    Same base language sort ↑(opened first) ↑(opened second)
  closed : ∀ {term : Pattern}, Closed language sort term → ∀ atom ∈ opened term, Closed language sort atom

section Theorem

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort : String} {reactions : List ReactionShape}
  {form : Pattern → Pattern} {opened : Pattern → List Pattern}

/-- Equal terms are both closed, or neither is. -/
theorem closed_iff {first second : Pattern} (equal : EqualAt base language (.base sort) first second) :
    Closed language sort first ↔ Closed language sort second := sortedPath_carrier_iff equal

/-- **Equal spaces have one canonical form.** -/
theorem map_of_same (canonical : CanonicalForm base language sort reactions form) {first second : Multiset Pattern}
    (same : Same base language sort first second) (closed : ∀ atom ∈ first, Closed language sort atom) :
    first.map form = second.map form := by
  induction same with
  | zero => rfl
  | cons equal _ earlier =>
    rw [Multiset.map_cons, Multiset.map_cons, canonical.one (closed _ (Multiset.mem_cons_self _ _)) equal,
      earlier fun atom inside => closed atom (Multiset.mem_cons_of_mem inside)]

/-- A closed space is equal to its canonical form. -/
theorem same_map (canonical : CanonicalForm base language sort reactions form) {space : Multiset Pattern}
    (closed : ∀ atom ∈ space, Closed language sort atom) : Same base language sort space (space.map form) := by
  induction space using Multiset.induction_on with
  | empty => exact .refl _
  | cons atom space earlier =>
    rw [Multiset.map_cons]
    exact .cons (canonical.equal (closed _ (Multiset.mem_cons_self _ _))).2
      (earlier fun other inside => closed other (Multiset.mem_cons_of_mem inside))

theorem map_self {space : Multiset Pattern} (canonical : ∀ atom ∈ space, form atom = atom) :
    space.map form = space := by
  induction space using Multiset.induction_on with
  | empty => rfl
  | cons atom space earlier =>
    rw [Multiset.map_cons, canonical atom (Multiset.mem_cons_self _ _), earlier fun other inside =>
      canonical other (Multiset.mem_cons_of_mem inside)]

theorem closed_of_same {first second : Multiset Pattern} (same : Same base language sort first second)
    (closed : ∀ atom ∈ first, Closed language sort atom) : ∀ atom ∈ second, Closed language sort atom := by
  intro atom inside
  obtain ⟨partner, there, equal⟩ := Multiset.exists_mem_of_rel_of_mem same.symm inside
  exact (closed_iff equal).mpr (closed partner there)

/-- **In canonical spaces the firings as they are written are exactly the firings up to the equations.** -/
theorem written_iff (canonical : CanonicalForm base language sort reactions form)
    (opening : Opening base language sort opened) {first second : Multiset Pattern}
    (one : ∀ atom ∈ first, Closed language sort atom ∧ form atom = atom)
    (two : ∀ atom ∈ second, form atom = atom) :
    (∃ before after, Same base language sort first before ∧ FiresWith opened reactions before after ∧
      Same base language sort after second) ↔ FiresWritten opened form reactions first second := by
  have closedMade : ∀ {reaction : ReactionShape} {taken made : List Pattern}, reaction ∈ reactions →
      LanguageSteps.Takes reaction.take reaction.make taken made → (∀ term ∈ taken, Closed language sort term) →
        ∀ atom ∈ made.flatMap opened, Closed language sort atom := by
    intro reaction taken made known fits closed atom inside
    obtain ⟨term, there, found⟩ := List.mem_flatMap.mp inside
    exact opening.closed (canonical.keeps reaction known fits closed term there) atom found
  constructor
  · rintro ⟨_, _, starts, ⟨reaction, known, taken, made, others, fits, rfl, rfl⟩, ends⟩
    have closed := closed_of_same starts fun atom inside => (one atom inside).1
    have takenClosed : ∀ term ∈ taken, Closed language sort term := fun term inside =>
      closed term (Multiset.mem_add.mpr (.inl inside))
    have afterClosed : ∀ atom ∈ (↑(made.flatMap opened) + others : Multiset Pattern), Closed language sort atom := by
      intro atom inside
      rcases Multiset.mem_add.mp inside with inside | inside
      · exact closedMade known fits takenClosed atom inside
      · exact closed atom (Multiset.mem_add.mpr (.inr inside))
    have starts := map_of_same canonical starts fun atom inside => (one atom inside).1
    have ends := map_of_same canonical ends afterClosed
    rw [map_self fun atom inside => (one atom inside).2, Multiset.map_add, Multiset.map_coe] at starts
    rw [map_self two, Multiset.map_add, Multiset.map_coe] at ends
    obtain ⟨bindings, matched, rfl⟩ := id fits
    have again : LanguageSteps.Takes reaction.take reaction.make (taken.map form)
        (reaction.make.map (filled reaction (mapped form bindings))) :=
      ⟨_, bag_mapped (fun pattern inside _ _ => canonical.taken reaction known pattern inside) takenClosed matched, rfl⟩
    refine ⟨reaction, known, _, _, others.map form, again, starts, ?_⟩
    rw [← ends]
    congr 1
    -- What is made of the canonical forms is equal to what is made of the terms.
    have againClosed : ∀ term ∈ taken.map form, Closed language sort term := by
      intro term inside
      obtain ⟨origin, there, rfl⟩ := List.mem_map.mp inside
      exact (canonical.equal (takenClosed origin there)).1
    have each : ∀ pattern ∈ reaction.make, Same base language sort
        ↑(opened (filled reaction bindings pattern)) ↑(opened (filled reaction (mapped form bindings) pattern)) := by
      intro pattern inside
      have here := canonical.keeps reaction known fits takenClosed _ (List.mem_map_of_mem inside)
      have there := canonical.keeps reaction known again againClosed _ (List.mem_map_of_mem inside)
      refine opening.equal here (.trans _ _ _ (canonical.equal here).2 (.symm _ _ ?_))
      rw [← canonical.made reaction known pattern inside bindings]
      exact (canonical.equal there).2
    have whole : ∀ patterns : List Pattern, (∀ pattern ∈ patterns, pattern ∈ reaction.make) →
        Same base language sort ↑((patterns.map (filled reaction bindings)).flatMap opened)
          ↑((patterns.map (filled reaction (mapped form bindings))).flatMap opened) := by
      intro patterns
      induction patterns with
      | nil => exact fun _ => .refl _
      | cons pattern patterns earlier =>
        intro all
        simp only [List.map_cons, List.flatMap_cons]
        exact same_append (each pattern (all pattern List.mem_cons_self))
          (earlier fun other inside => all other (List.mem_cons_of_mem _ inside))
    exact map_of_same canonical (whole _ fun _ inside => inside) (closedMade known fits takenClosed)
  · rintro ⟨reaction, known, taken, made, others, fits, rfl, rfl⟩
    refine ⟨_, _, .refl _, ⟨reaction, known, taken, made, others, fits, rfl, rfl⟩, ?_⟩
    have closed := closedMade known fits fun term inside => (one term (Multiset.mem_add.mpr (.inl inside))).1
    exact Multiset.Rel.add (same_map canonical closed) (Same.refl _)

end Theorem

/-! ## Canonical spaces -/

/-- **The canonical spaces of a definition**: closed atoms, each in its canonical form. They are equal only if they are
the same, and their steps are the firings as they are written. -/
def canonicalTheory (language : LanguageDef.Source) (sort unit : String) (form : Pattern → Pattern)
    (reactions : List ReactionShape) : GSLT where
  Term := {space : Multiset Pattern // ∀ atom ∈ space,
    Closed language sort atom ∧ atoms unit atom = [atom] ∧ form atom = atom}
  equations := ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  rewrites first second := FiresWritten (atoms unit) form reactions first.1 second.1
  rewrites_resp_left := by rintro first other second rfl step; exact ⟨second, step, rfl⟩
  rewrites_resp_right := by rintro first second other step rfl; exact step

section Classes

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort unit : String} {reactions : List ReactionShape}
  {form : Pattern → Pattern}

/-- Opening a composition into its atoms. -/
theorem opening_atoms (own : OwnSpace language sort unit reactions) : Opening base language sort (atoms unit) where
  equal closed equal := atoms_of_equal own.parallel own.between equal closed.object
  closed closed atom inside := (closed_space own.parallel closed atom inside).1

/-- The canonical space of a term. -/
def canonicalOf (own : OwnSpace language sort unit reactions)
    (canonical : CanonicalForm base language sort reactions form)
    (alone : ∀ {atom : Pattern}, Closed language sort atom → atoms unit atom = [atom] →
      atoms unit (form atom) = [form atom])
    (term : (ownTheory base language sort).Term) : (canonicalTheory language sort unit form reactions).Term :=
  ⟨(↑(atoms unit term.1) : Multiset Pattern).map form, by
    intro atom inside
    obtain ⟨origin, there, rfl⟩ := Multiset.mem_map.mp inside
    obtain ⟨closed, single⟩ := closed_space own.parallel term.2 origin there
    obtain ⟨again, equal⟩ := canonical.equal closed
    exact ⟨again, alone closed single, (canonical.one closed equal).symm⟩⟩

/-- **The terms of the definition are its canonical spaces**, up to the equations: one term, one space, with the same
steps and so the same runs. The atoms of a canonical space are compared as they are written. -/
noncomputable def canonicalClasses (own : OwnSpace language sort unit reactions)
    (canonical : CanonicalForm base language sort reactions form)
    (alone : ∀ {atom : Pattern}, Closed language sort atom → atoms unit atom = [atom] →
      atoms unit (form atom) = [form atom]) :
    StructuralIsomorphism (quotientTheory (ownTheory base language sort))
      (quotientTheory (canonicalTheory language sort unit form reactions)) :=
  .classIsomorphism (canonicalOf own canonical alone)
    (fun first second => by
      have one := fun atom inside => (closed_space own.parallel first.2 atom inside).1
      have two := fun atom inside => (closed_space own.parallel second.2 atom inside).1
      refine (equations_iff (reactions := reactions) own first second).trans
        ⟨fun same => Subtype.ext ?_, fun same => ?_⟩
      · exact map_of_same canonical same one
      · have same : Multiset.map form ↑(atoms unit first.1) = Multiset.map form ↑(atoms unit second.1) :=
          congrArg Subtype.val same
        have start := same_map canonical one
        rw [same] at start
        exact start.trans (same_map canonical two).symm)
    (fun first second => by
      have one := fun atom inside => (closed_space own.parallel first.2 atom inside).1
      have two := fun atom inside => (closed_space own.parallel second.2 atom inside).1
      refine (steps_iff (reactions := reactions) own first second).trans (Iff.trans ?_
        (written_iff canonical (opening_atoms own)
          (fun atom inside => ⟨((canonicalOf own canonical alone first).2 atom inside).1,
            ((canonicalOf own canonical alone first).2 atom inside).2.2⟩)
          fun atom inside => ((canonicalOf own canonical alone second).2 atom inside).2.2))
      constructor
      · rintro ⟨before, after, starts, fires, ends⟩
        exact ⟨before, after, (same_map canonical one).symm.trans starts, fires, ends.trans (same_map canonical two)⟩
      · rintro ⟨before, after, starts, fires, ends⟩
        exact ⟨before, after, (same_map canonical one).trans starts, fires, ends.trans (same_map canonical two).symm⟩)
    fun space => by
      obtain ⟨term, closed, same⟩ := closed_of_space own.parallel (unit := unit) (space := space.1) fun atom inside =>
        ⟨(space.2 atom inside).1, (space.2 atom inside).2.1⟩
      refine ⟨⟨term, closed⟩, Subtype.ext ?_⟩
      show Multiset.map form ↑(atoms unit term) = space.1
      rw [same]
      exact map_self fun atom inside => (space.2 atom inside).2.2

end Classes

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
