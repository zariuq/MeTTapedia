module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
public import Mettapedia.GSLT.Core.ClassIsomorphism
public import Mettapedia.OSLF.MeTTaIL.ScopedPattern

/-!
# The terms of a definition and the spaces of atoms are the same theory

If the parallel composition of a definition is a space (`OwnSteps.OwnSpace`), then taking the atoms of a term is an
isomorphism, up to the equations:

* two terms are equal exactly when their spaces are, atom by atom, and every space of closed atoms is the space of a
  term (`equations_iff`, `spaceOf_onto`, `classes`);
* the steps are the same (`steps_iff`), and so are the runs (`runs_iff`).

The transforms that open a composition and drop the unit (`Opens`) take no step of the definition: they keep the atoms
(`opens_content`), they end (`opens_ends`), and where none of them fires the space holds atoms only (`atoms_of_stuck`).
So a program may open what it makes at any time (`reacts_content`, `fires_of_content`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.GSLT
open Mettapedia.GSLT.GSLT (StructuralIsomorphism)
open Mettapedia.GSLT.IndexedOperational.Reducts (quotientTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm (isObjectPatternList_iff hasCanonicalBinderMetadataList_iff)
open Mettapedia.OSLF.MeTTaIL.ScopedPattern (isWellScopedListAt_eq_true_iff)
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (EqualAt theoryAt)

/-! ## Closed terms and closed spaces -/

section Carriers

variable (language : LanguageDef.Source) (sort unit : String)

/-- **A closed term of the sort**: it has the sort without any free name, and no rest of a collection is open in it. -/
def Closed (term : Pattern) : Prop := OpenPatternWellSorted language FreeTypeContext.empty [] (.base sort) term

/-- A space of closed atoms. -/
def ClosedSpace (space : Multiset Pattern) : Prop :=
  ∀ atom ∈ space, Closed language sort atom ∧ atoms unit atom = [atom]

end Carriers

section Same

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort member unit : String}
  {reactions : List ReactionShape}

theorem Closed.typed {term : Pattern} (closed : Closed language sort term) :
    HasType language FreeTypeContext.empty [] term (.base sort) := closed.1

theorem Closed.object {term : Pattern} (closed : Closed language sort term) : isObjectPattern term = true :=
  closed.2.2.1

/-- **A bag is a closed term of its sort exactly when its members are of theirs.** -/
theorem bag_closed (bagged : Bagged language sort member) {members : List Pattern} :
    Closed language sort (bag members) ↔ ∀ term ∈ members, Closed language member term := by
  unfold Closed OpenPatternWellSorted
  rw [bagged.bag_typed]
  simp only [Typed, Pattern.hasCanonicalBinderMetadata, hasCanonicalBinderMetadataList_iff, isObjectPattern,
    Option.isNone_none, Bool.true_and, isObjectPatternList_iff, ScopeSafeAt, Pattern.isWellScopedAt,
    isWellScopedListAt_eq_true_iff, List.length_nil]
  exact ⟨fun ⟨one, two, three, four⟩ term inside =>
      ⟨one term inside, two term inside, three term inside, four term inside⟩,
    fun each => ⟨fun term inside => (each term inside).1, fun term inside => (each term inside).2.1,
      fun term inside => (each term inside).2.2.1, fun term inside => (each term inside).2.2.2⟩⟩

/-- An atom of a term is an atom. -/
theorem atoms_alone (unit : String) (term : Pattern) : ∀ atom ∈ atoms unit term, atoms unit atom = [atom] := by
  induction term using Pattern.inductionOn with
  | hcollection kind members rest each =>
    rcases atoms_cases unit (.collection kind members rest) with ⟨_, same⟩ | same | alone
    · injection same with one two three
      subst one two three
      rw [atoms_bag]
      intro atom inside
      obtain ⟨member, known, found⟩ := List.mem_flatMap.mp inside
      exact each member known atom found
    · cases same
    · rw [alone]
      intro atom inside
      rw [List.mem_singleton.mp inside, alone]
  | happly label arguments _ =>
    rcases atoms_cases unit (.apply label arguments) with ⟨_, same⟩ | same | alone
    · cases same
    · rw [same, atoms_unit]
      exact fun _ inside => absurd inside List.not_mem_nil
    · rw [alone]
      intro atom inside
      rw [List.mem_singleton.mp inside, alone]
  | _ => simp [atoms]

/-- **A term is closed exactly when its atoms are.** -/
theorem atoms_closed (composition : Composition language sort unit) (term : Pattern) :
    Closed language sort term ↔ ∀ atom ∈ atoms unit term, Closed language sort atom := by
  induction term using Pattern.inductionOn with
  | hcollection kind members rest each =>
    rcases atoms_cases unit (.collection kind members rest) with ⟨_, same⟩ | same | alone
    · injection same with one two three
      subst one two three
      rw [atoms_bag, bag_closed composition.bagged]
      simp only [List.mem_flatMap, forall_exists_index, and_imp]
      exact ⟨fun closed atom member inside found => (each member inside).mp (closed member inside) atom found,
        fun closed member inside => (each member inside).mpr fun atom found => closed atom member inside found⟩
    · cases same
    · simp [alone]
  | happly label arguments _ =>
    rcases atoms_cases unit (.apply label arguments) with ⟨_, same⟩ | same | alone
    · cases same
    · rw [same, atoms_unit]
      refine iff_of_true ⟨composition.unit_typed, ?_, ?_, ?_⟩ fun _ inside => absurd inside List.not_mem_nil
      · simp [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
      · simp [isObjectPattern, isObjectPatternList]
      · simp [ScopeSafeAt, Pattern.isWellScopedAt, Pattern.isWellScopedListAt]
    · simp [alone]
  | _ => simp [atoms]

/-- **The atoms of a closed term are a closed space.** -/
theorem closed_space (parallel : Parallel language sort unit) {term : Pattern} (closed : Closed language sort term) :
    ClosedSpace language sort unit ↑(atoms unit term) := fun atom inside =>
  ⟨(atoms_closed parallel.toComposition term).mp closed atom inside, atoms_alone unit term atom inside⟩

/-- **Every closed space is the space of a closed term.** -/
theorem closed_of_space (parallel : Parallel language sort unit) {space : Multiset Pattern}
    (closed : ClosedSpace language sort unit space) :
    ∃ term, Closed language sort term ∧ (↑(atoms unit term) : Multiset Pattern) = space := by
  obtain ⟨members, rfl⟩ := Quot.exists_rep space
  have alone : members.flatMap (atoms unit) = members := by
    have each : ∀ member ∈ members, atoms unit member = [member] := fun member inside => (closed member inside).2
    clear closed
    induction members with
    | nil => rfl
    | cons member members earlier =>
      rw [List.flatMap_cons, each member List.mem_cons_self, earlier fun other inside =>
        each other (List.mem_cons_of_mem _ inside)]
      rfl
  refine ⟨bag members, (bag_closed parallel.bagged).mpr fun member inside => (closed member inside).1, ?_⟩
  rw [atoms_bag, alone]
  rfl

end Same

/-! ## The two theories -/

section Theories

variable (base : BasePremiseEvaluator) (language : LanguageDef.Source) (sort unit : String) (reactions : List ReactionShape)

/-- **The definition at the sort of its composition**: closed terms, its steps, and its equations at their sorts. -/
def ownTheory : GSLT where
  Term := {term : Pattern // Closed language sort term}
  equations := ⟨fun first second => EqualAt base language (.base sort) first.1 second.1,
    ⟨fun _ => .refl _, .symm _ _, .trans _ _ _⟩⟩
  rewrites first second := (theoryAt base language (.base sort)).Step first.1 second.1
  rewrites_resp_left := by
    rintro first other second same ⟨source, target, starts, step, ends⟩
    exact ⟨second, ⟨source, target, .trans _ _ _ (.symm _ _ same) starts, step, ends⟩, .refl _⟩
  rewrites_resp_right := by
    rintro first second other ⟨source, target, starts, step, ends⟩ same
    exact ⟨source, target, starts, step, .trans _ _ _ ends same⟩

/-- **The spaces of closed atoms**, with the firings of the transforms; atoms are compared up to the equations. -/
def spaceTheory : GSLT where
  Term := {space : Multiset Pattern // ClosedSpace language sort unit space}
  equations := ⟨fun first second => Same base language sort first.1 second.1, ⟨fun _ => .refl _, .symm, .trans⟩⟩
  rewrites first second := ∃ before after, Same base language sort first.1 before ∧ Fires unit reactions before after ∧
    Same base language sort after second.1
  rewrites_resp_left := by
    rintro first other second same ⟨before, after, starts, fires, ends⟩
    exact ⟨second, ⟨before, after, .trans (.symm same) starts, fires, ends⟩, .refl _⟩
  rewrites_resp_right := by
    rintro first second other ⟨before, after, starts, fires, ends⟩ same
    exact ⟨before, after, starts, fires, .trans ends same⟩

end Theories

section Isomorphism

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {sort unit : String} {reactions : List ReactionShape}

/-- The space of a term. -/
def spaceOf (own : OwnSpace language sort unit reactions) (term : (ownTheory base language sort).Term) :
    (spaceTheory base language sort unit reactions).Term :=
  ⟨↑(atoms unit term.1), closed_space own.parallel term.2⟩

/-- **Terms are equal exactly when their spaces are.** -/
theorem equations_iff (own : OwnSpace language sort unit reactions)
    (first second : (ownTheory base language sort).Term) :
    (ownTheory base language sort).equations.r first second ↔
      (spaceTheory base language sort unit reactions).equations.r (spaceOf own first) (spaceOf own second) :=
  equal_iff own.parallel own.between first.2.typed second.2.typed first.2.object

/-- **The steps of a term are the firings in its space.** -/
theorem steps_iff (own : OwnSpace language sort unit reactions) (first second : (ownTheory base language sort).Term) :
    (ownTheory base language sort).Step first second ↔
      (spaceTheory base language sort unit reactions).Step (spaceOf own first) (spaceOf own second) :=
  step_iff_fires own first.2.typed first.2.object second.2.typed second.2.object

theorem spaceOf_onto (own : OwnSpace language sort unit reactions)
    (space : (spaceTheory base language sort unit reactions).Term) :
    ∃ term : (ownTheory base language sort).Term, spaceOf own term = space := by
  obtain ⟨term, closed, same⟩ := closed_of_space own.parallel space.2
  exact ⟨⟨term, closed⟩, Subtype.ext same⟩

/-- **The parallel composition of the definition is the space**: up to the equations, the terms and the spaces are one
theory, by the map that sends a term to its atoms. -/
noncomputable def classes (own : OwnSpace language sort unit reactions) :
    StructuralIsomorphism (quotientTheory (ownTheory base language sort))
      (quotientTheory (spaceTheory base language sort unit reactions)) :=
  .classIsomorphism (spaceOf own) (equations_iff own) (steps_iff own) fun space =>
    (spaceOf_onto own space).imp fun _ same => by rw [same]

/-- **What a term reaches**: up to the equations, the definition leads from one term to another exactly when the
transforms lead from the atoms of the first to those of the second. -/
theorem runs_iff (own : OwnSpace language sort unit reactions) (first second : (ownTheory base language sort).Term) :
    (quotientTheory (ownTheory base language sort)).MultiStep (Quotient.mk _ first) (Quotient.mk _ second) ↔
      (quotientTheory (spaceTheory base language sort unit reactions)).MultiStep (Quotient.mk _ (spaceOf own first))
        (Quotient.mk _ (spaceOf own second)) :=
  ((classes own).multiStep_iff _ _).symm

end Isomorphism

/-! ## Opening compositions is no step -/

section Opening

variable {unit : String} {reactions : List ReactionShape}

/-- **The transforms that open a composition**: `{first | ...others}` becomes `first` beside `{...others}`; the empty
composition and the unit go. -/
inductive Opens (unit : String) : Multiset Pattern → Multiset Pattern → Prop where
  | first (term : Pattern) (others : List Pattern) (space : Multiset Pattern) :
      Opens unit (bag (term :: others) ::ₘ space) (term ::ₘ bag others ::ₘ space)
  | empty (space : Multiset Pattern) : Opens unit (bag [] ::ₘ space) space
  | unit (space : Multiset Pattern) : Opens unit (.apply unit [] ::ₘ space) space

/-- **The atoms that a space holds**, those in unopened compositions among them. -/
def content (unit : String) (space : Multiset Pattern) : Multiset Pattern :=
  space.bind fun term => ↑(atoms unit term)

@[simp] theorem content_cons (term : Pattern) (space : Multiset Pattern) :
    content unit (term ::ₘ space) = ↑(atoms unit term) + content unit space := Multiset.cons_bind ..

@[simp] theorem content_add (first second : Multiset Pattern) :
    content unit (first + second) = content unit first + content unit second := Multiset.add_bind ..

theorem content_list (terms : List Pattern) : content unit ↑terms = ↑(terms.flatMap (atoms unit)) := by
  induction terms with
  | nil => rfl
  | cons term terms earlier =>
    rw [← Multiset.cons_coe, content_cons, earlier, List.flatMap_cons, Multiset.coe_add]

/-- What a space holds are atoms. -/
theorem content_atoms (space : Multiset Pattern) : ∀ atom ∈ content unit space, atoms unit atom = [atom] := by
  intro atom inside
  obtain ⟨term, _, found⟩ := Multiset.mem_bind.mp inside
  exact atoms_alone unit term atom found

/-- A space of atoms holds itself. -/
theorem content_alone {space : Multiset Pattern} (alone : ∀ atom ∈ space, atoms unit atom = [atom]) :
    content unit space = space := by
  induction space using Multiset.induction_on with
  | empty => rfl
  | cons atom space earlier =>
    rw [content_cons, alone atom (Multiset.mem_cons_self _ _), earlier fun other inside =>
      alone other (Multiset.mem_cons_of_mem inside)]
    rfl

/-- **Opening keeps the atoms.** -/
theorem opens_content {first second : Multiset Pattern} (opens : Opens unit first second) :
    content unit first = content unit second := by
  cases opens with
  | first term others space =>
    simp only [content_cons, atoms_bag, List.flatMap_cons, ← Multiset.coe_add, add_assoc]
  | empty space => simp
  | unit space => simp

/-- How much there is to open in a space. -/
def closedness (space : Multiset Pattern) : ℕ := (space.map size).sum
where
  size : Pattern → ℕ
    | .collection .hashBag members none => 1 + sizes members
    | _ => 1
  sizes : List Pattern → ℕ
    | [] => 0
    | term :: terms => 1 + size term + sizes terms

/-- **Opening ends**: each transform that opens leaves less to open. -/
theorem opens_ends {first second : Multiset Pattern} (opens : Opens unit first second) :
    closedness second < closedness first := by
  cases opens with
  | first term others space =>
    simp only [closedness, Multiset.map_cons, Multiset.sum_cons, closedness.size, closedness.sizes]
    omega
  | empty space => simp [closedness, closedness.size, closedness.sizes]
  | unit space => simp [closedness, closedness.size]

/-- **Where nothing can be opened the space holds atoms only**, namely its own content. -/
theorem atoms_of_stuck {space : Multiset Pattern} (stuck : ∀ next, ¬ Opens unit space next) :
    content unit space = space := by
  induction space using Multiset.induction_on with
  | empty => rfl
  | cons term space earlier =>
    have later : ∀ next, ¬ Opens unit space next := by
      intro next opens
      cases opens with
      | first head others rest =>
        refine stuck (head ::ₘ bag others ::ₘ term ::ₘ rest) ?_
        rw [Multiset.cons_swap]
        exact .first head others (term ::ₘ rest)
      | empty => exact stuck (term ::ₘ next) (by rw [Multiset.cons_swap]; exact .empty _)
      | unit => exact stuck (term ::ₘ next) (by rw [Multiset.cons_swap]; exact .unit _)
    rw [content_cons, earlier later]
    rcases atoms_cases unit term with ⟨members, rfl⟩ | rfl | alone
    · cases members with
      | nil => exact absurd (.empty _) (stuck space)
      | cons head others => exact absurd (.first head others space) (stuck _)
    · exact absurd (.unit _) (stuck space)
    · rw [alone]; rfl

/-- **Every space opens to its atoms.** -/
theorem opens_to_content (space : Multiset Pattern) :
    Relation.ReflTransGen (Opens unit) space (content unit space) := by
  induction size : closedness space using Nat.strong_induction_on generalizing space with
  | _ size earlier =>
    subst size
    by_cases stuck : ∃ next, Opens unit space next
    · obtain ⟨next, opens⟩ := stuck
      rw [opens_content opens]
      exact .head opens (earlier _ (opens_ends opens) next rfl)
    · rw [atoms_of_stuck fun next opens => stuck ⟨next, opens⟩]

/-- **A transform as it fires in a program**: it takes atoms and puts in the terms it makes, unopened. -/
def Reacts (reactions : List ReactionShape) (before after : Multiset Pattern) : Prop :=
  ∃ reaction ∈ reactions, ∃ (taken made : List Pattern) (others : Multiset Pattern),
    LanguageSteps.Takes reaction.take reaction.make taken made ∧ before = ↑taken + others ∧ after = ↑made + others

/-- **A firing among unopened terms is a firing among their atoms.** -/
theorem reacts_content (headed : ∀ reaction ∈ reactions, ∀ form ∈ reaction.take, Headed unit form)
    {before after : Multiset Pattern} (reacts : Reacts reactions before after) :
    Fires unit reactions (content unit before) (content unit after) := by
  obtain ⟨reaction, known, taken, made, others, fits, rfl, rfl⟩ := reacts
  refine ⟨reaction, known, taken, made, content unit others, fits, ?_, ?_⟩
  · rw [content_add, content_list, taken_atoms (headed reaction known) fits]
  · rw [content_add, content_list]

/-- **A firing among the atoms is one that the program reaches by opening**: before it, what it takes, and after it,
what it makes. -/
theorem fires_of_content {space after : Multiset Pattern} (fires : Fires unit reactions (content unit space) after) :
    ∃ opened made, Relation.ReflTransGen (Opens unit) space opened ∧ Reacts reactions opened made ∧
      content unit made = after := by
  obtain ⟨reaction, known, taken, made, others, fits, before, rfl⟩ := fires
  refine ⟨_, ↑made + others, opens_to_content space, ⟨reaction, known, taken, made, others, fits, before, rfl⟩, ?_⟩
  have alone : content unit others = others := content_alone fun atom inside =>
    content_atoms space atom (by rw [before]; exact Multiset.mem_add.mpr (.inr inside))
  rw [content_add, content_list, alone]

end Opening

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
