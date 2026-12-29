module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.CanonicalAtoms

/-!
# The canonical form of a term, by the laws of its constructors

Two kinds of laws can be used whenever a term is made:

* one constructor cancels another, `q(d(X)) = X`, as in `@(*N) = N`;
* the laws of the parallel composition, inside terms too: a nested composition is opened, the unit is dropped, a single
  member stands for itself, and the order of the members does not matter.

`Laws.canonical` makes a term again from below with constructors that use these laws. It ends, because each use makes
the term smaller or sorts it, and the order in which the laws are used does not matter (`Use.canonical_eq`), if no
constructor both cancels and is cancelled (`Laws.Apart`).

* A term goes to its canonical form by uses of the laws, one after the other (`to_canonical`).
* A form without a cancelling constructor and without a collection, which matches a term, matches its canonical form
  (`matches_canonical`).
* What is made of canonical forms has the canonical form of what is made of the terms, also by substitution
  (`filled_canonical`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.PatternCode (sortPatterns sortPatterns_eq_of_perm)
open Mettapedia.OSLF.MeTTaIL.Substitution

/-- **The laws of a definition's constructors**: the unit of its composition, and the pairs of a constructor and the one
that it cancels. -/
structure Laws where
  unit : String
  cancels : List (String × String)
deriving DecidableEq, Repr

namespace Laws

variable (laws : Laws)

/-- **A constructor that cancels another** when it is applied to it. -/
def cancel (label : String) : List Pattern → Pattern
  | [.apply inner [term]] => if (label, inner) ∈ laws.cancels then term else .apply label [.apply inner [term]]
  | arguments => .apply label arguments

/-- **The composition of these atoms**: one alone stands for itself, and no atom is the unit. -/
def compose : List Pattern → Pattern
  | [] => .apply laws.unit []
  | [term] => term
  | terms => bag terms

mutual
  /-- **The canonical form of a term**: every constructor that has a law uses it when the term is made. -/
  def canonical : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name => .fvar name
    | .apply label arguments => laws.cancel label (canonicalList arguments)
    | .lambda binder body => .lambda binder (canonical body)
    | .multiLambda arity binders body => .multiLambda arity binders (canonical body)
    | .subst body replacement => .subst (canonical body) (canonical replacement)
    | .collection .hashBag members none =>
        laws.compose (sortPatterns ((canonicalList members).flatMap (atoms laws.unit)))
    | .collection kind members rest => .collection kind (canonicalList members) rest

  def canonicalList : List Pattern → List Pattern
    | [] => []
    | term :: terms => canonical term :: canonicalList terms
end

/-- No constructor both cancels and is cancelled. -/
def Apart : Prop := ∀ outer ∈ laws.cancels, ∀ inner ∈ laws.cancels, outer.2 ≠ inner.1

instance : Decidable laws.Apart := by unfold Apart; infer_instance

end Laws

section Canonical

variable {laws : Laws}

@[simp] theorem canonicalList_eq_map : ∀ terms, laws.canonicalList terms = terms.map laws.canonical
  | [] => rfl
  | term :: terms => by simp only [Laws.canonicalList, List.map_cons, canonicalList_eq_map terms]

theorem canonical_apply (label : String) (arguments : List Pattern) :
    laws.canonical (.apply label arguments) = laws.cancel label (arguments.map laws.canonical) := by
  simp only [Laws.canonical, canonicalList_eq_map]

theorem canonical_bag (members : List Pattern) : laws.canonical (bag members) =
    laws.compose (sortPatterns ((members.map laws.canonical).flatMap (atoms laws.unit))) := by
  simp only [Laws.canonical, canonicalList_eq_map]

theorem canonical_collection {kind : CollType} {rest : Option String} (other : kind ≠ .hashBag ∨ rest ≠ none)
    (members : List Pattern) :
    laws.canonical (.collection kind members rest) = .collection kind (members.map laws.canonical) rest := by
  cases kind <;> cases rest <;> simp_all [Laws.canonical]

theorem sort_perm (terms : List Pattern) : (sortPatterns terms).Perm terms :=
  Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.sortPatterns_perm terms

/-- A constructor that cancels nothing is applied as it is. -/
theorem cancel_free {label : String} (free : ∀ pair ∈ laws.cancels, pair.1 ≠ label) (arguments : List Pattern) :
    laws.cancel label arguments = .apply label arguments := by
  unfold Laws.cancel
  split
  · exact ite_eq_right fun inside => free _ inside rfl
  · rfl

/-! ## A composition of atoms -/

theorem flatMap_alone {terms : List Pattern} (alone : ∀ term ∈ terms, atoms laws.unit term = [term]) :
    terms.flatMap (atoms laws.unit) = terms := by
  induction terms with
  | nil => rfl
  | cons term terms earlier =>
    rw [List.flatMap_cons, alone term List.mem_cons_self, earlier fun other inside =>
      alone other (List.mem_cons_of_mem _ inside)]
    rfl

/-- The composition of atoms has these atoms. -/
theorem atoms_compose {terms : List Pattern} (alone : ∀ term ∈ terms, atoms laws.unit term = [term]) :
    atoms laws.unit (laws.compose terms) = terms := by
  match terms with
  | [] => simp [Laws.compose]
  | [term] => exact alone term (List.mem_singleton_self _)
  | first :: second :: terms =>
    simp only [Laws.compose, atoms_bag]
    exact flatMap_alone alone

/-- The atoms of members are atoms. -/
theorem members_alone (members : List Pattern) :
    ∀ atom ∈ members.flatMap (atoms laws.unit), atoms laws.unit atom = [atom] := by
  intro atom inside
  obtain ⟨member, _, found⟩ := List.mem_flatMap.mp inside
  exact atoms_alone laws.unit member atom found

theorem sort_alone {terms : List Pattern} (alone : ∀ term ∈ terms, atoms laws.unit term = [term]) :
    ∀ term ∈ sortPatterns terms, atoms laws.unit term = [term] := fun term inside =>
  alone term ((sort_perm terms).mem_iff.mp inside)

/-! ## Canonical terms -/

/-- **A term that is made with the constructors that use their laws**: each composition in it is the sorted composition
of its atoms. -/
inductive Settled (laws : Laws) : Pattern → Prop where
  | bvar (index : ℕ) : Settled laws (.bvar index)
  | fvar (name : String) : Settled laws (.fvar name)
  | apply (label : String) {arguments : List Pattern} (each : ∀ term ∈ arguments, Settled laws term) :
      Settled laws (.apply label arguments)
  | lambda (binder : Option String) {body : Pattern} (inner : Settled laws body) : Settled laws (.lambda binder body)
  | multiLambda (arity : ℕ) (binders : List String) {body : Pattern} (inner : Settled laws body) :
      Settled laws (.multiLambda arity binders body)
  | subst {body replacement : Pattern} (one : Settled laws body) (two : Settled laws replacement) :
      Settled laws (.subst body replacement)
  | bag {members : List Pattern} (each : ∀ term ∈ members, Settled laws term)
      (sorted : laws.compose (sortPatterns (atoms laws.unit (bag members))) = OwnSteps.bag members) :
      Settled laws (OwnSteps.bag members)
  | collection {kind : CollType} {rest : Option String} (other : kind ≠ .hashBag ∨ rest ≠ none) {members : List Pattern}
      (each : ∀ term ∈ members, Settled laws term) : Settled laws (.collection kind members rest)

/-- **A canonical term is the sorted composition of its atoms.** -/
theorem Settled.sorted {term : Pattern} (settled : Settled laws term) :
    laws.compose (sortPatterns (atoms laws.unit term)) = term := by
  have single : ∀ other : Pattern, sortPatterns [other] = [other] := fun other =>
    List.perm_singleton.mp (sort_perm [other])
  have none : sortPatterns [] = [] := (sort_perm []).eq_nil
  rcases atoms_cases laws.unit term with ⟨members, rfl⟩ | rfl | alone
  · cases settled with
    | bag _ sorted => exact sorted
    | collection other _ => simp at other
  · rw [atoms_unit, none]; rfl
  · rw [alone, single]; rfl

theorem Settled.atoms {term : Pattern} (settled : Settled laws term) :
    ∀ atom ∈ OwnSteps.atoms laws.unit term, Settled laws atom := by
  induction settled with
  | bag each _ earlier =>
    intro atom inside
    rw [atoms_bag] at inside
    obtain ⟨member, there, found⟩ := List.mem_flatMap.mp inside
    exact earlier member there atom found
  | @apply label arguments each _ =>
    intro atom inside
    rcases atoms_cases laws.unit (.apply label arguments) with ⟨_, same⟩ | same | alone
    · cases same
    · rw [same, atoms_unit] at inside; cases inside
    · rw [alone] at inside; rw [List.mem_singleton.mp inside]; exact .apply label each
  | @collection kind rest other members each _ =>
    intro atom inside
    rcases atoms_cases laws.unit (.collection kind members rest) with ⟨_, same⟩ | same | alone
    · injection same with one two three
      subst one three
      simp at other
    · cases same
    · rw [alone] at inside; rw [List.mem_singleton.mp inside]; exact .collection other each
  | bvar index => simpa [OwnSteps.atoms] using Settled.bvar index
  | fvar name => simpa [OwnSteps.atoms] using Settled.fvar name
  | lambda binder inner _ => simpa [OwnSteps.atoms] using Settled.lambda binder inner
  | multiLambda arity binders inner _ => simpa [OwnSteps.atoms] using Settled.multiLambda arity binders inner
  | subst one two _ _ => simpa [OwnSteps.atoms] using Settled.subst one two

theorem settled_compose {terms : List Pattern} (each : ∀ term ∈ terms, Settled laws term)
    (alone : ∀ term ∈ terms, atoms laws.unit term = [term]) : Settled laws (laws.compose (sortPatterns terms)) := by
  have again : sortPatterns (sortPatterns terms) = sortPatterns terms := sortPatterns_eq_of_perm (sort_perm terms)
  have sorted := sort_alone alone
  have settled : ∀ term ∈ sortPatterns terms, Settled laws term := fun term inside =>
    each term ((sort_perm terms).mem_iff.mp inside)
  generalize sortPatterns terms = list at again sorted settled
  match list with
  | [] => exact .apply _ fun _ inside => absurd inside List.not_mem_nil
  | [term] => exact settled term (List.mem_singleton_self _)
  | first :: second :: rest =>
    refine .bag settled ?_
    rw [atoms_bag, flatMap_alone sorted, again]
    rfl

/-- **The canonical form is canonical.** -/
theorem settled_canonical (term : Pattern) : Settled laws (laws.canonical term) := by
  induction term using Pattern.inductionOn with
  | hbvar index => exact .bvar index
  | hfvar name => exact .fvar name
  | happly label arguments each =>
    rw [canonical_apply]
    have all : ∀ term ∈ arguments.map laws.canonical, Settled laws term := by
      intro term inside
      obtain ⟨argument, there, rfl⟩ := List.mem_map.mp inside
      exact each argument there
    unfold Laws.cancel
    split
    · rename_i inner term shape
      split
      · have here := all (.apply inner [term]) (by rw [shape]; exact List.mem_singleton_self _)
        cases here with
        | apply _ each => exact each term (List.mem_singleton_self _)
      · exact .apply label (by rw [← shape]; exact all)
    · exact .apply label all
  | hlambda binder body inner => simp only [Laws.canonical]; exact .lambda binder inner
  | hmultiLambda arity binders body inner => simp only [Laws.canonical]; exact .multiLambda arity binders inner
  | hsubst body replacement one two => simp only [Laws.canonical]; exact .subst one two
  | hcollection kind members rest each =>
    have all : ∀ term ∈ members.map laws.canonical, Settled laws term := by
      intro term inside
      obtain ⟨member, there, rfl⟩ := List.mem_map.mp inside
      exact each member there
    by_cases other : kind ≠ .hashBag ∨ rest ≠ none
    · rw [canonical_collection other]
      exact .collection other all
    · simp only [ne_eq, not_or, not_not] at other
      obtain ⟨rfl, rfl⟩ := other
      rw [canonical_bag]
      refine settled_compose (fun atom inside => ?_) (members_alone _)
      obtain ⟨member, there, found⟩ := List.mem_flatMap.mp inside
      exact (all member there).atoms atom found

end Canonical

/-! ## Uses of the laws -/

/-- **One law, used at the top of a term**, in the direction that makes it smaller or sorts it. -/
inductive Law (laws : Laws) : Pattern → Pattern → Prop where
  | cancel {outer inner : String} {term : Pattern} (known : (outer, inner) ∈ laws.cancels) :
      Law laws (.apply outer [.apply inner [term]]) term
  | order {first second : List Pattern} (same : first.Perm second) : Law laws (bag first) (bag second)
  | opens (before inner after : List Pattern) :
      Law laws (bag (before ++ bag inner :: after)) (bag (before ++ inner ++ after))
  | single (term : Pattern) : Law laws (bag [term]) term
  | unit (before after : List Pattern) :
      Law laws (bag (before ++ .apply laws.unit [] :: after)) (bag (before ++ after))
  | empty : Law laws (bag []) (.apply laws.unit [])

/-- **One law, used somewhere in a term.** -/
inductive Use (laws : Laws) : Pattern → Pattern → Prop where
  | here {first second : Pattern} (law : Law laws first second) : Use laws first second
  | argument (label : String) (before after : List Pattern) {first second : Pattern} (use : Use laws first second) :
      Use laws (.apply label (before ++ first :: after)) (.apply label (before ++ second :: after))
  | lambda (binder : Option String) {first second : Pattern} (use : Use laws first second) :
      Use laws (.lambda binder first) (.lambda binder second)
  | multiLambda (arity : ℕ) (binders : List String) {first second : Pattern} (use : Use laws first second) :
      Use laws (.multiLambda arity binders first) (.multiLambda arity binders second)
  | body (replacement : Pattern) {first second : Pattern} (use : Use laws first second) :
      Use laws (.subst first replacement) (.subst second replacement)
  | replacement (body : Pattern) {first second : Pattern} (use : Use laws first second) :
      Use laws (.subst body first) (.subst body second)
  | member (kind : CollType) (rest : Option String) (before after : List Pattern) {first second : Pattern}
      (use : Use laws first second) :
      Use laws (.collection kind (before ++ first :: after) rest) (.collection kind (before ++ second :: after) rest)

/-- Uses of the laws, one after the other. -/
abbrev Uses (laws : Laws) : Pattern → Pattern → Prop := Relation.ReflTransGen (Use laws)

section Uses

variable {laws : Laws}

/-- **The order in which the laws are used does not matter**: each use leaves the canonical form as it is. -/
theorem Law.canonical_eq (apart : laws.Apart) {first second : Pattern} (law : Law laws first second) :
    laws.canonical first = laws.canonical second := by
  have pieces : ∀ terms : List Pattern,
      ((terms.map laws.canonical).flatMap (atoms laws.unit)).flatMap (atoms laws.unit) =
        (terms.map laws.canonical).flatMap (atoms laws.unit) := fun terms => flatMap_alone (members_alone _)
  cases law with
  | @cancel outer inner _ known =>
    have free : laws.canonical (.apply inner [second]) = .apply inner [laws.canonical second] := by
      rw [canonical_apply, cancel_free fun pair inside same => apart _ known pair inside same.symm]
      rfl
    rw [canonical_apply, List.map_singleton, free]
    simp [Laws.cancel, known]
  | order same =>
    rw [canonical_bag, canonical_bag, sortPatterns_eq_of_perm ((same.map _).flatMap_right _)]
  | opens before inner after =>
    rw [canonical_bag, canonical_bag]
    congr 1
    refine sortPatterns_eq_of_perm ?_
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    rw [canonical_bag, atoms_compose (sort_alone (members_alone _))]
    exact sort_perm _
  | single =>
    rw [canonical_bag, List.map_singleton, List.flatMap_singleton]
    exact (settled_canonical _).sorted
  | unit before after =>
    have none : atoms laws.unit (laws.canonical (.apply laws.unit [])) = [] := by
      rw [canonical_apply]
      simp [Laws.cancel]
    rw [canonical_bag, canonical_bag]
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, none, List.nil_append]
  | empty =>
    rw [canonical_bag, canonical_apply]
    have none : sortPatterns [] = [] := (sort_perm []).eq_nil
    simp [none, Laws.compose, Laws.cancel]

theorem Use.canonical_eq (apart : laws.Apart) {first second : Pattern} (use : Use laws first second) :
    laws.canonical first = laws.canonical second := by
  induction use with
  | here law => exact law.canonical_eq apart
  | argument label before after _ earlier =>
    rw [canonical_apply, canonical_apply, List.map_append, List.map_append, List.map_cons, List.map_cons, earlier]
  | lambda _ _ earlier | multiLambda _ _ _ earlier | body _ _ earlier | replacement _ _ earlier =>
    simp only [Laws.canonical, earlier]
  | member kind rest before after _ earlier =>
    by_cases other : kind ≠ .hashBag ∨ rest ≠ none
    · rw [canonical_collection other, canonical_collection other, List.map_append, List.map_append, List.map_cons,
        List.map_cons, earlier]
    · simp only [ne_eq, not_or, not_not] at other
      obtain ⟨rfl, rfl⟩ := other
      rw [canonical_bag, canonical_bag, List.map_append, List.map_append, List.map_cons, List.map_cons, earlier]

theorem Uses.canonical_eq (apart : laws.Apart) {first second : Pattern} (uses : Uses laws first second) :
    laws.canonical first = laws.canonical second := by
  induction uses with
  | refl => rfl
  | tail _ use earlier => exact earlier.trans (use.canonical_eq apart)

/-! ## A term goes to its canonical form -/

theorem Uses.lift {build : Pattern → Pattern} (each : ∀ {first second}, Use laws first second →
    Use laws (build first) (build second)) {first second : Pattern} (uses : Uses laws first second) :
    Uses laws (build first) (build second) := by
  induction uses with
  | refl => exact .refl
  | tail _ use earlier => exact earlier.tail (each use)

/-- Uses in the parts of a term, one part after the other. -/
theorem uses_parts {build : List Pattern → Pattern}
    (each : ∀ (before after : List Pattern) {first second : Pattern}, Use laws first second →
      Use laws (build (before ++ first :: after)) (build (before ++ second :: after))) {change : Pattern → Pattern} :
    ∀ (terms before : List Pattern), (∀ term ∈ terms, Uses laws term (change term)) →
      Uses laws (build (before ++ terms)) (build (before ++ terms.map change))
  | [], _, _ => .refl
  | term :: terms, before, all => by
      have one : Uses laws (build (before ++ term :: terms)) (build (before ++ change term :: terms)) :=
        Uses.lift (build := fun part => build (before ++ part :: terms)) (fun use => each before terms use)
          (all term List.mem_cons_self)
      have two := uses_parts each terms (before ++ [change term]) fun other inside =>
        all other (List.mem_cons_of_mem _ inside)
      simp only [List.append_assoc, List.singleton_append] at two
      exact one.trans two

theorem size_member {term : Pattern} {members : List Pattern} (inside : term ∈ members) :
    sizeOf term < sizeOf (bag members) := by
  have := List.sizeOf_lt_of_mem inside
  simp only [bag, Pattern.collection.sizeOf_spec]
  omega

/-- The members of a composition are opened into their atoms. -/
theorem uses_open : ∀ (terms before : List Pattern),
    Uses laws (bag (before ++ terms)) (bag (before ++ terms.flatMap (atoms laws.unit)))
  | [], _ => .refl
  | term :: terms, before => by
      have later : ∀ atoms' : List Pattern, Uses laws (bag (before ++ atoms' ++ terms))
          (bag (before ++ atoms' ++ terms.flatMap (atoms laws.unit))) := fun atoms' =>
        uses_open terms (before ++ atoms')
      rw [List.flatMap_cons, ← List.append_assoc]
      refine Relation.ReflTransGen.trans ?_ (later _)
      rcases atoms_cases laws.unit term with ⟨members, shape⟩ | shape | alone
      · have smaller : sizeOf members < sizeOf term := by
          rw [shape]
          simp only [Pattern.collection.sizeOf_spec]
          omega
        rw [shape, atoms_bag]
        refine .head (.here (.opens before members terms)) ?_
        have turned : ∀ parts : List Pattern, (parts ++ terms).Perm (terms ++ parts) := fun _ => List.perm_append_comm
        -- Open the members at the end, where nothing stands behind them.
        have start : Use laws (bag (before ++ members ++ terms)) (bag (before ++ terms ++ members)) :=
          .here (.order (by rw [List.append_assoc, List.append_assoc]; exact (turned members).append_left before))
        have finish : Use laws (bag (before ++ terms ++ members.flatMap (atoms laws.unit)))
            (bag (before ++ members.flatMap (atoms laws.unit) ++ terms)) :=
          .here (.order (by rw [List.append_assoc, List.append_assoc]; exact (turned _).symm.append_left before))
        exact .head start ((uses_open members (before ++ terms)).tail finish)
      · rw [shape, atoms_unit, List.append_nil]
        exact .single (.here (.unit before terms))
      · rw [alone, List.append_assoc]
        exact .refl
termination_by terms => sizeOf terms
decreasing_by
  all_goals simp only [List.cons.sizeOf_spec]
  all_goals omega

theorem uses_compose (terms : List Pattern) : Uses laws (bag terms) (laws.compose terms) := by
  match terms with
  | [] => exact .single (.here .empty)
  | [term] => exact .single (.here (.single term))
  | _ :: _ :: _ => exact .refl

/-- **A term goes to its canonical form** by uses of the laws, one after the other. -/
theorem to_canonical (term : Pattern) : Uses laws term (laws.canonical term) := by
  induction term using Pattern.inductionOn with
  | hbvar _ | hfvar _ => exact .refl
  | happly label arguments each =>
    rw [canonical_apply]
    have parts := uses_parts (build := .apply label) (fun before after _ _ use => .argument label before after use)
      arguments [] each
    refine Relation.ReflTransGen.trans parts ?_
    simp only [List.nil_append]
    generalize arguments.map laws.canonical = made
    unfold Laws.cancel
    split
    · split
      · exact .single (.here (.cancel ‹_›))
      · exact .refl
    · exact .refl
  | hlambda binder body inner =>
    simp only [Laws.canonical]
    exact Uses.lift (fun use => .lambda binder use) inner
  | hmultiLambda arity binders body inner =>
    simp only [Laws.canonical]
    exact Uses.lift (fun use => .multiLambda arity binders use) inner
  | hsubst body replacement one two =>
    simp only [Laws.canonical]
    exact (Uses.lift (fun use => .body replacement use) one).trans (Uses.lift (fun use => .replacement _ use) two)
  | hcollection kind members rest each =>
    have parts := uses_parts (build := fun parts => .collection kind parts rest)
      (fun before after _ _ use => .member kind rest before after use) members [] each
    simp only [List.nil_append] at parts
    by_cases other : kind ≠ .hashBag ∨ rest ≠ none
    · rw [canonical_collection other]
      exact parts
    · simp only [ne_eq, not_or, not_not] at other
      obtain ⟨rfl, rfl⟩ := other
      rw [canonical_bag]
      refine (parts.trans (uses_open _ [])).trans ?_
      simp only [List.nil_append]
      exact .head (.here (.order (sort_perm _).symm)) (uses_compose _)

/-! ## Uses of the laws and substitution -/

theorem Use.lifted {first second : Pattern} (use : Use laws first second) : ∀ cutoff shift : ℕ,
    Use laws (liftBVars cutoff shift first) (liftBVars cutoff shift second) := by
  induction use with
  | here law =>
    intro cutoff shift
    refine .here ?_
    cases law with
    | cancel known => simpa only [liftBVars, liftBVarsList_eq_map, List.map_singleton] using Law.cancel known
    | order same => simpa only [liftBVars, liftBVarsList_eq_map] using Law.order (same.map _)
    | opens before inner after =>
      simpa only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons] using Law.opens (laws := laws) _ _ _
    | single term => simpa only [liftBVars, liftBVarsList_eq_map, List.map_singleton] using Law.single (laws := laws) _
    | unit before after =>
      simpa only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons, List.map_nil] using
        Law.unit (laws := laws) _ _
    | empty => simpa only [liftBVars, liftBVarsList_eq_map, List.map_nil] using Law.empty (laws := laws)
  | argument label before after _ earlier =>
    intro cutoff shift
    simp only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons]
    exact .argument label _ _ (earlier cutoff shift)
  | lambda binder _ earlier => intro cutoff shift; simp only [liftBVars]; exact .lambda binder (earlier _ shift)
  | multiLambda arity binders _ earlier =>
    intro cutoff shift; simp only [liftBVars]; exact .multiLambda arity binders (earlier _ shift)
  | body replacement _ earlier => intro cutoff shift; simp only [liftBVars]; exact .body _ (earlier _ shift)
  | replacement body _ earlier => intro cutoff shift; simp only [liftBVars]; exact .replacement _ (earlier _ shift)
  | member kind rest before after _ earlier =>
    intro cutoff shift
    simp only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons]
    exact .member kind rest _ _ (earlier cutoff shift)

theorem Use.instantiated (replaced : Pattern) {first second : Pattern} (use : Use laws first second) : ∀ depth : ℕ,
    Use laws (instantiateBVarAt depth replaced first) (instantiateBVarAt depth replaced second) := by
  induction use with
  | here law =>
    intro depth
    refine .here ?_
    cases law with
    | cancel known => simpa only [instantiateBVarAt, List.map_singleton] using Law.cancel known
    | order same => simpa only [instantiateBVarAt] using Law.order (same.map _)
    | opens before inner after =>
      simpa only [instantiateBVarAt, List.map_append, List.map_cons] using Law.opens (laws := laws) _ _ _
    | single term => simpa only [instantiateBVarAt, List.map_singleton] using Law.single (laws := laws) _
    | unit before after =>
      simpa only [instantiateBVarAt, List.map_append, List.map_cons, List.map_nil] using Law.unit (laws := laws) _ _
    | empty => simpa only [instantiateBVarAt, List.map_nil] using Law.empty (laws := laws)
  | argument label before after _ earlier =>
    intro depth
    simp only [instantiateBVarAt, List.map_append, List.map_cons]
    exact .argument label _ _ (earlier depth)
  | lambda binder _ earlier => intro depth; simp only [instantiateBVarAt]; exact .lambda binder (earlier _)
  | multiLambda arity binders _ earlier =>
    intro depth; simp only [instantiateBVarAt]; exact .multiLambda arity binders (earlier _)
  | body replacement _ earlier => intro depth; simp only [instantiateBVarAt]; exact .body _ (earlier _)
  | replacement body _ earlier => intro depth; simp only [instantiateBVarAt]; exact .replacement _ (earlier _)
  | member kind rest before after _ earlier =>
    intro depth
    simp only [instantiateBVarAt, List.map_append, List.map_cons]
    exact .member kind rest _ _ (earlier depth)

/-- Uses in two readings of the parts of a term. -/
theorem uses_readings {build : List Pattern → Pattern}
    (each : ∀ (before after : List Pattern) {first second : Pattern}, Use laws first second →
      Use laws (build (before ++ first :: after)) (build (before ++ second :: after))) {one two : Pattern → Pattern} :
    ∀ (terms before : List Pattern), (∀ term ∈ terms, Uses laws (one term) (two term)) →
      Uses laws (build (before ++ terms.map one)) (build (before ++ terms.map two))
  | [], _, _ => .refl
  | term :: terms, before, all => by
      have start : Uses laws (build (before ++ one term :: terms.map one))
          (build (before ++ two term :: terms.map one)) :=
        Uses.lift (build := fun part => build (before ++ part :: terms.map one)) (fun use => each before _ use)
          (all term List.mem_cons_self)
      have rest := uses_readings each terms (before ++ [two term]) fun other inside =>
        all other (List.mem_cons_of_mem _ inside)
      simp only [List.append_assoc, List.singleton_append] at rest
      exact start.trans rest

/-- Uses in what is put for a bound variable. -/
theorem uses_replaced {first second : Pattern} (uses : Uses laws first second) (body : Pattern) : ∀ depth : ℕ,
    Uses laws (instantiateBVarAt depth first body) (instantiateBVarAt depth second body) := by
  induction body using Pattern.inductionOn with
  | hbvar index =>
    intro depth
    simp only [instantiateBVarAt]
    split
    · exact .refl
    · split
      · exact Uses.lift (fun use => use.lifted 0 depth) uses
      · exact .refl
  | hfvar _ => intro depth; simp only [instantiateBVarAt]; exact .refl
  | happly label arguments each =>
    intro depth
    simp only [instantiateBVarAt]
    exact uses_readings (build := .apply label) (fun before after _ _ use => .argument label before after use)
      arguments [] fun term inside => each term inside depth
  | hlambda binder body inner =>
    intro depth; simp only [instantiateBVarAt]; exact Uses.lift (fun use => .lambda binder use) (inner _)
  | hmultiLambda arity binders body inner =>
    intro depth; simp only [instantiateBVarAt]; exact Uses.lift (fun use => .multiLambda arity binders use) (inner _)
  | hsubst body replacement one two =>
    intro depth
    simp only [instantiateBVarAt]
    exact (Uses.lift (fun use => .body _ use) (one _)).trans (Uses.lift (fun use => .replacement _ use) (two _))
  | hcollection kind members rest each =>
    intro depth
    simp only [instantiateBVarAt]
    exact uses_readings (build := fun parts => .collection kind parts rest)
      (fun before after _ _ use => .member kind rest before after use) members [] fun term inside =>
        each term inside depth

/-! ## What a transform makes -/

mutual
  /-- No collection in the pattern has an open rest. -/
  def restless : Pattern → Bool
    | .bvar _ | .fvar _ => true
    | .apply _ arguments => restlessList arguments
    | .lambda _ body | .multiLambda _ _ body => restless body
    | .subst body replacement => restless body && restless replacement
    | .collection _ members rest => rest.isNone && restlessList members

  def restlessList : List Pattern → Bool
    | [] => true
    | pattern :: patterns => restless pattern && restlessList patterns
end

theorem restlessList_iff : ∀ {patterns : List Pattern},
    restlessList patterns = true ↔ ∀ pattern ∈ patterns, restless pattern = true
  | [] => by simp [restlessList]
  | pattern :: patterns => by simp [restlessList, restlessList_iff]

/-- **An instance goes to the instance with canonical values** by uses of the laws. -/
theorem uses_instance (sites : Pattern) (bindings : Bindings) (pattern : Pattern) : ∀ depth : ℕ,
    restless pattern = true → Uses laws (applyBindingsScoped sites bindings depth pattern)
      (applyBindingsScoped sites (mapped laws.canonical bindings) depth pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _; simp only [applyBindingsScoped]; exact .refl
  | hfvar name =>
    intro depth _
    simp only [applyBindingsScoped, find_mapped]
    cases bindings.find? (·.1 == name) with
    | none => exact .refl
    | some entry =>
      simp only [Option.map_some]
      cases captureDepth name 0 sites with
      | none => exact to_canonical entry.2
      | some deep => exact Uses.lift (fun use => use.lifted 0 (depth - deep)) (to_canonical entry.2)
  | happly label arguments each =>
    intro depth closed
    simp only [restless, restlessList_iff] at closed
    simp only [applyBindingsScoped_apply]
    exact uses_readings (build := .apply label) (fun before after _ _ use => .argument label before after use)
      arguments [] fun term inside => each term inside depth (closed term inside)
  | hlambda binder body inner =>
    intro depth closed
    simp only [applyBindingsScoped]
    exact Uses.lift (fun use => .lambda binder use) (inner _ closed)
  | hmultiLambda arity binders body inner =>
    intro depth closed
    simp only [applyBindingsScoped]
    exact Uses.lift (fun use => .multiLambda arity binders use) (inner _ closed)
  | hsubst body replacement one two =>
    intro depth closed
    simp only [restless, Bool.and_eq_true] at closed
    simp only [applyBindingsScoped, instantiateBVar]
    exact (Uses.lift (fun use => use.instantiated _ 0) (one _ closed.1)).trans (uses_replaced (two _ closed.2) _ 0)
  | hcollection kind members rest each =>
    intro depth closed
    simp only [restless, Bool.and_eq_true, Option.isNone_iff_eq_none, restlessList_iff] at closed
    obtain ⟨rfl, closed⟩ := closed
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, restSplice, List.append_nil]
    exact uses_readings (build := fun parts => .collection kind parts none)
      (fun before after _ _ use => .member kind none before after use) members [] fun term inside =>
        each term inside depth (closed term inside)

/-- **What is made of canonical forms has the canonical form of what is made of the terms.** -/
theorem filled_canonical (apart : laws.Apart) (reaction : ReactionShape) (bindings : Bindings) {pattern : Pattern}
    (closed : restless pattern = true) : laws.canonical (filled reaction (mapped laws.canonical bindings) pattern) =
      laws.canonical (filled reaction bindings pattern) :=
  ((uses_instance _ bindings pattern 0 closed).canonical_eq apart).symm

/-! ## What a transform takes -/

mutual
  /-- **The form contains no constructor that has a law**: none that cancels another, no composition, and no
  substitution. -/
  def lawless (laws : Laws) : Pattern → Bool
    | .bvar _ | .fvar _ => true
    | .apply label arguments => laws.cancels.all (fun pair => pair.1 != label) && lawlessList laws arguments
    | .lambda _ body | .multiLambda _ _ body => lawless laws body
    | .subst _ _ | .collection _ _ _ => false

  def lawlessList (laws : Laws) : List Pattern → Bool
    | [] => true
    | pattern :: patterns => lawless laws pattern && lawlessList laws patterns
end

/-- **A form without a constructor that has a law, which matches a term, matches its canonical form**, and each unknown
then stands for the canonical form of what it stood for. -/
theorem matches_canonical {pattern : Pattern} : ∀ {term : Pattern} {bindings : Bindings},
    lawless laws pattern = true → MatchRel pattern term bindings →
      MatchRel pattern (laws.canonical term) (mapped laws.canonical bindings) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _ _ matched; cases matched; simp only [Laws.canonical]; exact .bvar
  | hfvar _ => intro _ _ _ matched; cases matched; exact .fvar
  | happly label arguments each =>
    intro term bindings free matched
    simp only [lawless, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at free
    obtain ⟨apart, free⟩ := free
    cases matched with
    | @apply _ parts _ _ found lengths =>
      rw [canonical_apply, cancel_free apart]
      refine .apply ?_ (by simpa using lengths)
      clear lengths
      induction arguments generalizing parts bindings with
      | nil => cases found; exact .nil
      | cons argument arguments later =>
        simp only [lawlessList, Bool.and_eq_true] at free
        cases found with
        | cons here rest merged =>
          exact .cons (each argument List.mem_cons_self free.1 here)
            (later (fun other inside => each other (List.mem_cons_of_mem _ inside)) free.2 rest) (merge_mapped merged)
  | hlambda _ body inner =>
    intro _ _ free matched
    cases matched with
    | lambda found => simp only [Laws.canonical]; exact .lambda (inner free found)
  | hmultiLambda _ _ body inner =>
    intro _ _ free matched
    cases matched with
    | multiLambda found => simp only [Laws.canonical]; exact .multiLambda (inner free found)
  | hsubst _ _ _ _ => intro _ _ free; cases free
  | hcollection _ _ _ _ => intro _ _ free; cases free

end Uses

end Mettapedia.GSLT.Compilation.Hosting.Soup.OwnSteps
