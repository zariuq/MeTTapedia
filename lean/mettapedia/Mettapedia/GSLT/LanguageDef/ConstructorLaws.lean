module

public import Mettapedia.GSLT.LanguageDef.CollectionMembers
public import Mettapedia.OSLF.MeTTaIL.CanonicalBags

/-!
# The canonical form of a term, by the laws of its constructors

Two kinds of laws can be used whenever a term is made:

* one constructor cancels another, `q(d(X)) = X`, as in `@(*N) = N`;
* the laws of a collection `{...}`, inside terms too: a nested collection is opened, the unit is dropped, a single
  member stands for itself, the order of a bag does not matter, and a set names each member once.

`Laws.canonical` makes a term again from below with constructors that use these laws. It ends, because each use makes
the term smaller or sorts it, and the order in which the laws are used does not matter (`Use.canonical_eq`), if a
constructor that cancels and is cancelled itself has one and the same partner (`Laws.Apart`), as in `@(*N) = N` and
`*(@P) = P`.

* A term goes to its canonical form by uses of the laws, one after the other (`to_canonical`), and a canonical form is
  its own (`Settled.canonical_eq`).
* What is made of canonical values has the canonical form of what is made of the values themselves, also by substitution
  and if the rest of a collection is handed on (`canonical_instance`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (arrange Presents Unordered arrange_eq_of_presents presents_of_arrange_eq
  arrange_mem presents_of_perm)
open Mettapedia.OSLF.MeTTaIL.PatternLexOrder (sortLex sortLex_perm)
open Mettapedia.OSLF.MeTTaIL.Substitution
open CollectionParts (membersOf membersOf_collection membersOf_unit membersOf_apply members_cases)

/-! ## The members of a collection in their order

`CanonicalBags.arrange` sorts a bag, and a set too, which names each member once then. A vector stays as it is. -/

section Order

variable {kind : CollType}

theorem unordered_of_ne (unordered : kind ≠ .vec) : Unordered kind = true := by
  cases kind with
  | vec => exact absurd rfl unordered
  | hashBag | hashSet => rfl

theorem presents_trans {first second third : List Pattern} (one : Presents kind first second)
    (two : Presents kind second third) : Presents kind first third :=
  presents_of_arrange_eq ((arrange_eq_of_presents one).trans (arrange_eq_of_presents two))

theorem presents_symm {first second : List Pattern} (same : Presents kind first second) :
    Presents kind second first := presents_of_arrange_eq (arrange_eq_of_presents same).symm

theorem presents_append {first second third fourth : List Pattern} (one : Presents kind first second)
    (two : Presents kind third fourth) : Presents kind (first ++ third) (second ++ fourth) := by
  have left := one.surround [] third
  have right := two.surround second []
  simp only [List.nil_append, List.append_nil] at left right
  exact presents_trans left right

/-- The members in their order are the same members. -/
theorem presents_arrange (terms : List Pattern) : Presents kind (arrange kind terms) terms := by
  cases kind with
  | vec => rfl
  | hashBag => exact sortLex_perm terms
  | hashSet => exact fun term => arrange_mem term

theorem arrange_arrange (terms : List Pattern) : arrange kind (arrange kind terms) = arrange kind terms :=
  arrange_eq_of_presents (presents_arrange terms)

/-- Parts of a collection can be put in order before the whole. -/
theorem arrange_append (first second : List Pattern) :
    arrange kind (arrange kind first ++ arrange kind second) = arrange kind (first ++ second) :=
  arrange_eq_of_presents (presents_append (presents_arrange first) (presents_arrange second))

@[simp] theorem arrange_nil : arrange kind [] = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun term inside => List.not_mem_nil ((arrange_mem term).mp inside)

@[simp] theorem arrange_single (term : Pattern) : arrange kind [term] = [term] := by
  have sorted : sortLex [term] = [term] := List.perm_singleton.mp (sortLex_perm [term])
  cases kind with
  | vec => rfl
  | hashBag => exact sorted
  | hashSet => show (sortLex [term]).dedup = [term]; rw [sorted]; simp

end Order

/-! ## The laws -/

/-- **The laws of a definition's constructors**: the kind of its collection `{...}`, which opens nested collections, the
unit of this collection if it has one, and the pairs of a constructor and the one that it cancels. -/
structure Laws extends Mettapedia.OSLF.MeTTaIL.CollectionLaws.Laws where
  cancels : List (String × String)
deriving DecidableEq, Repr

namespace Laws

variable (laws : Laws)

/-- The members of a term, side by side. -/
abbrev members : Pattern → List Pattern := membersOf laws.kind laws.unit

/-- The collection of these terms. -/
abbrev whole (terms : List Pattern) : Pattern := .collection laws.kind terms none

/-- **A constructor that cancels another** when it is applied to it. -/
def cancel (label : String) : List Pattern → Pattern
  | [.apply inner [term]] => if (label, inner) ∈ laws.cancels then term else .apply label [.apply inner [term]]
  | arguments => .apply label arguments

/-- **The collection of these members**: one alone stands for itself, and the unit for none. -/
def compose : List Pattern → Pattern
  | [] => match laws.unit with
    | some unit => .apply unit []
    | none => laws.whole []
  | [term] => term
  | terms => laws.whole terms

mutual
  /-- **The canonical form of a term**: every constructor that has a law uses it when the term is made. The terms of a
  definition have no open rest; a term that has one is read without it, as the matcher does. -/
  def canonical : Pattern → Pattern
    | .bvar index => .bvar index
    | .fvar name => .fvar name
    | .apply label arguments => laws.cancel label (canonicalList arguments)
    | .lambda binder body => .lambda binder (canonical body)
    | .multiLambda arity binders body => .multiLambda arity binders (canonical body)
    | .subst body replacement => .subst (canonical body) (canonical replacement)
    | .collection kind terms _ =>
        if kind = laws.kind then laws.compose (arrange laws.kind ((canonicalList terms).flatMap laws.members))
        else .collection kind (canonicalList terms) none

  def canonicalList : List Pattern → List Pattern
    | [] => []
    | term :: terms => canonical term :: canonicalList terms
end

/-- **A constructor that cancels and is cancelled has one and the same partner.** -/
def Apart : Prop := ∀ first ∈ laws.cancels, ∀ second ∈ laws.cancels, first.2 = second.1 → second.2 = first.1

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

theorem canonical_own (terms : List Pattern) (rest : Option String) :
    laws.canonical (.collection laws.kind terms rest) =
      laws.compose (arrange laws.kind ((terms.map laws.canonical).flatMap laws.members)) := by
  simp only [Laws.canonical, canonicalList_eq_map, ite_true]

theorem canonical_other {kind : CollType} (other : kind ≠ laws.kind) (terms : List Pattern) (rest : Option String) :
    laws.canonical (.collection kind terms rest) = .collection kind (terms.map laws.canonical) none := by
  simp only [Laws.canonical, canonicalList_eq_map, other, ite_false]

/-- A constructor that cancels nothing is applied as it is. -/
theorem cancel_free {label : String} (free : ∀ pair ∈ laws.cancels, pair.1 ≠ label) (arguments : List Pattern) :
    laws.cancel label arguments = .apply label arguments := by
  unfold Laws.cancel
  split
  · exact ite_eq_right fun inside => free _ inside rfl
  · rfl

/-- What a constructor makes of its arguments: it cancels one, or it is applied. -/
theorem cancel_cases (label : String) (arguments : List Pattern) :
    (∃ inner term, arguments = [.apply inner [term]] ∧ (label, inner) ∈ laws.cancels ∧
      laws.cancel label arguments = term) ∨ laws.cancel label arguments = .apply label arguments := by
  unfold Laws.cancel
  split
  · rename_i inner term
    by_cases known : (label, inner) ∈ laws.cancels
    · exact .inl ⟨inner, term, rfl, known, by simp [known]⟩
    · exact .inr (by simp [known])
  · exact .inr rfl

/-! ## A collection of single members -/

/-- The members of a member are the member itself. -/
theorem members_alone (kind : CollType) (unit : Option String) (term : Pattern) :
    ∀ member ∈ membersOf kind unit term, membersOf kind unit member = [member] := by
  induction term using Pattern.inductionOn with
  | hcollection other terms rest each =>
    intro member inside
    rcases members_cases kind unit (.collection other terms rest) with ⟨_, same⟩ | ⟨_, _, same⟩ | alone
    · injection same with one two three
      subst one two three
      rw [membersOf_collection] at inside
      obtain ⟨term, there, found⟩ := List.mem_flatMap.mp inside
      exact each term there member found
    · cases same
    · rw [alone] at inside; rw [List.mem_singleton.mp inside, alone]
  | happly label arguments _ =>
    intro member inside
    rcases members_cases kind unit (.apply label arguments) with ⟨_, same⟩ | ⟨_, named, same⟩ | alone
    · cases same
    · rw [same, membersOf_unit named] at inside; cases inside
    · rw [alone] at inside; rw [List.mem_singleton.mp inside, alone]
  | _ =>
    intro member inside
    simp only [membersOf, List.mem_singleton] at inside
    subst inside
    simp only [membersOf]

theorem flatMap_alone {terms : List Pattern} (alone : ∀ term ∈ terms, laws.members term = [term]) :
    terms.flatMap laws.members = terms := by
  induction terms with
  | nil => rfl
  | cons term terms earlier =>
    rw [List.flatMap_cons, alone term List.mem_cons_self, earlier fun other inside =>
      alone other (List.mem_cons_of_mem _ inside)]
    rfl

/-- The collection of single members has these members. -/
theorem members_compose {terms : List Pattern} (alone : ∀ term ∈ terms, laws.members term = [term]) :
    laws.members (laws.compose terms) = terms := by
  match terms with
  | [] =>
    unfold Laws.compose
    cases named : laws.unit with
    | none => simp [Laws.members]
    | some unit => exact membersOf_unit named
  | [term] => exact alone term (List.mem_singleton_self _)
  | first :: second :: terms =>
    simp only [Laws.compose, Laws.members, membersOf_collection]
    exact flatMap_alone alone

/-- The members of some terms, in their order, are single members. -/
theorem arrange_alone (terms : List Pattern) :
    ∀ member ∈ arrange laws.kind (terms.flatMap laws.members), laws.members member = [member] := by
  intro member inside
  obtain ⟨term, _, found⟩ := List.mem_flatMap.mp ((arrange_mem _).mp inside)
  exact members_alone _ _ term member found

/-- The members of a canonical collection. -/
theorem members_canonical (terms : List Pattern) (rest : Option String) :
    laws.members (laws.canonical (.collection laws.kind terms rest)) =
      arrange laws.kind ((terms.map laws.canonical).flatMap laws.members) := by
  rw [canonical_own]
  exact members_compose (arrange_alone _)

/-! ## Canonical terms -/

/-- **A term that is made with the constructors that use their laws**: nothing in it can be cancelled, and each
collection in it is the collection of its members in their order. -/
inductive Settled (laws : Laws) : Pattern → Prop where
  | bvar (index : ℕ) : Settled laws (.bvar index)
  | fvar (name : String) : Settled laws (.fvar name)
  | apply (label : String) {arguments : List Pattern} (each : ∀ term ∈ arguments, Settled laws term)
      (free : laws.cancel label arguments = .apply label arguments) : Settled laws (.apply label arguments)
  | lambda (binder : Option String) {body : Pattern} (inner : Settled laws body) : Settled laws (.lambda binder body)
  | multiLambda (arity : ℕ) (binders : List String) {body : Pattern} (inner : Settled laws body) :
      Settled laws (.multiLambda arity binders body)
  | subst {body replacement : Pattern} (one : Settled laws body) (two : Settled laws replacement) :
      Settled laws (.subst body replacement)
  | own {terms : List Pattern} (each : ∀ term ∈ terms, Settled laws term)
      (sorted : laws.compose (arrange laws.kind (laws.members (laws.whole terms))) = laws.whole terms) :
      Settled laws (laws.whole terms)
  | other {kind : CollType} (other : kind ≠ laws.kind) {terms : List Pattern}
      (each : ∀ term ∈ terms, Settled laws term) : Settled laws (.collection kind terms none)

/-- **A canonical term is the collection of its members**, in their order. -/
theorem Settled.sorted {term : Pattern} (settled : Settled laws term) :
    laws.compose (arrange laws.kind (laws.members term)) = term := by
  rcases members_cases laws.kind laws.unit term with ⟨terms, rfl⟩ | ⟨unit, named, rfl⟩ | alone
  · cases settled with
    | own _ sorted => exact sorted
    | other other _ => exact absurd rfl other
  · rw [Laws.members, membersOf_unit named, arrange_nil]
    simp only [Laws.compose, named]
  · rw [Laws.members, alone, arrange_single]; rfl

theorem Settled.members {term : Pattern} (settled : Settled laws term) :
    ∀ member ∈ laws.members term, Settled laws member := by
  induction settled with
  | own each _ earlier =>
    intro member inside
    simp only [Laws.members, membersOf_collection] at inside
    obtain ⟨term, there, found⟩ := List.mem_flatMap.mp inside
    exact earlier term there member found
  | @apply label arguments each free _ =>
    intro member inside
    rcases members_cases laws.kind laws.unit (.apply label arguments) with ⟨_, same⟩ | ⟨_, named, same⟩ | alone
    · cases same
    · rw [Laws.members, same, membersOf_unit named] at inside; cases inside
    · rw [Laws.members, alone] at inside; rw [List.mem_singleton.mp inside]; exact .apply label each free
  | @other kind different terms each _ =>
    intro member inside
    rcases members_cases laws.kind laws.unit (.collection kind terms none) with ⟨_, same⟩ | ⟨_, _, same⟩ | alone
    · injection same with same
      exact absurd same different
    · cases same
    · rw [Laws.members, alone] at inside; rw [List.mem_singleton.mp inside]; exact .other different each
  | bvar index => simpa [Laws.members, membersOf] using Settled.bvar index
  | fvar name => simpa [Laws.members, membersOf] using Settled.fvar name
  | lambda binder inner _ => simpa [Laws.members, membersOf] using Settled.lambda binder inner
  | multiLambda arity binders inner _ => simpa [Laws.members, membersOf] using Settled.multiLambda arity binders inner
  | subst one two _ _ => simpa [Laws.members, membersOf] using Settled.subst one two

theorem settled_compose {terms : List Pattern} (each : ∀ term ∈ terms, Settled laws term)
    (alone : ∀ term ∈ terms, laws.members term = [term]) (sorted : arrange laws.kind terms = terms) :
    Settled laws (laws.compose terms) := by
  match terms with
  | [] =>
    cases named : laws.unit with
    | none =>
      simp only [Laws.compose, named]
      exact .own (fun _ inside => absurd inside List.not_mem_nil) (by simp [Laws.members, Laws.compose, named])
    | some unit =>
      simp only [Laws.compose, named]
      exact .apply _ (fun _ inside => absurd inside List.not_mem_nil) rfl
  | [term] => exact each term (List.mem_singleton_self _)
  | first :: second :: rest =>
    refine .own each ?_
    rw [Laws.members, membersOf_collection, flatMap_alone alone, sorted]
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
    rcases cancel_cases (laws := laws) label (arguments.map laws.canonical) with ⟨inner, term, shape, _, made⟩ | made
    · rw [made]
      have here := all (.apply inner [term]) (by rw [shape]; exact List.mem_singleton_self _)
      cases here with
      | apply _ each _ => exact each term (List.mem_singleton_self _)
    · rw [made]; exact .apply label all made
  | hlambda binder body inner => simp only [Laws.canonical]; exact .lambda binder inner
  | hmultiLambda arity binders body inner => simp only [Laws.canonical]; exact .multiLambda arity binders inner
  | hsubst body replacement one two => simp only [Laws.canonical]; exact .subst one two
  | hcollection kind terms rest each =>
    have all : ∀ term ∈ terms.map laws.canonical, Settled laws term := by
      intro term inside
      obtain ⟨member, there, rfl⟩ := List.mem_map.mp inside
      exact each member there
    by_cases own : kind = laws.kind
    · subst own
      rw [canonical_own]
      refine settled_compose (fun member inside => ?_) (arrange_alone _) (arrange_arrange _)
      obtain ⟨term, there, found⟩ := List.mem_flatMap.mp ((arrange_mem _).mp inside)
      exact (all term there).members member found
    · rw [canonical_other own]
      exact .other own all

/-- **A canonical term is its own canonical form.** -/
theorem Settled.canonical_eq {term : Pattern} (settled : Settled laws term) : laws.canonical term = term := by
  have mapped : ∀ {terms : List Pattern}, (∀ term ∈ terms, laws.canonical term = term) →
      terms.map laws.canonical = terms := fun each => (List.map_congr_left each).trans (List.map_id _)
  induction settled with
  | bvar _ | fvar _ => rfl
  | apply label _ free each => rw [canonical_apply, mapped each, free]
  | lambda _ _ inner | multiLambda _ _ _ inner => simp only [Laws.canonical, inner]
  | subst _ _ one two => simp only [Laws.canonical, one, two]
  | own _ sorted each =>
    rw [canonical_own, mapped each]
    simpa only [Laws.members, membersOf_collection] using sorted
  | other different _ each => rw [canonical_other different, mapped each]

@[simp] theorem canonical_canonical (term : Pattern) : laws.canonical (laws.canonical term) = laws.canonical term :=
  (settled_canonical term).canonical_eq

/-- The canonical form of a collection depends only on the canonical forms of its terms. -/
theorem canonical_whole (terms : List Pattern) :
    laws.canonical (laws.whole (terms.map laws.canonical)) = laws.canonical (laws.whole terms) := by
  rw [canonical_own, canonical_own, List.map_map]
  congr 3
  exact List.map_congr_left fun term _ => canonical_canonical term

end Canonical

/-! ## Uses of the laws -/

/-- **One law, used at the top of a term**, in the direction that makes it smaller or sorts it. The last one concerns
only terms with an open rest, which no term of a definition has. -/
inductive Law (laws : Laws) : Pattern → Pattern → Prop where
  | cancel {outer inner : String} {term : Pattern} (known : (outer, inner) ∈ laws.cancels) :
      Law laws (.apply outer [.apply inner [term]]) term
  | order (unordered : laws.kind ≠ .vec) {first second : List Pattern} (same : first.Perm second) :
      Law laws (laws.whole first) (laws.whole second)
  | twice (set : laws.kind = .hashSet) (term : Pattern) (terms : List Pattern) :
      Law laws (laws.whole (term :: term :: terms)) (laws.whole (term :: terms))
  | opens (before inner after : List Pattern) :
      Law laws (laws.whole (before ++ laws.whole inner :: after)) (laws.whole (before ++ inner ++ after))
  | single (term : Pattern) : Law laws (laws.whole [term]) term
  | unit {name : String} (named : laws.unit = some name) (before after : List Pattern) :
      Law laws (laws.whole (before ++ .apply name [] :: after)) (laws.whole (before ++ after))
  | empty {name : String} (named : laws.unit = some name) : Law laws (laws.whole []) (.apply name [])
  | close (kind : CollType) (terms : List Pattern) (rest : String) :
      Law laws (.collection kind terms (some rest)) (.collection kind terms none)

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
  -- Members that are the same give the same canonical collection.
  have members : ∀ {one two : List Pattern}, Presents laws.kind ((one.map laws.canonical).flatMap laws.members)
      ((two.map laws.canonical).flatMap laws.members) →
        laws.canonical (laws.whole one) = laws.canonical (laws.whole two) := fun same => by
    rw [canonical_own, canonical_own, arrange_eq_of_presents same]
  cases law with
  | @cancel outer inner _ known =>
    rw [canonical_apply, List.map_singleton, canonical_apply, List.map_singleton]
    have settled := settled_canonical (laws := laws) second
    rcases cancel_cases (laws := laws) inner [laws.canonical second] with ⟨third, term, shape, found, made⟩ | made
    · -- The inner constructor cancels the outer one.
      obtain rfl : third = outer := apart _ known _ found rfl
      rw [made]
      have same : laws.canonical second = .apply third [term] := by simpa using shape
      rw [same] at settled ⊢
      cases settled with
      | apply _ _ free => exact free
    · rw [made]
      simp [Laws.cancel, known]
  | order unordered same => exact members (presents_of_perm (unordered_of_ne unordered) ((same.map _).flatMap_right _))
  | twice set term terms =>
    refine members ?_
    rw [set]
    intro member
    simp
  | opens before inner after =>
    refine members ?_
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    exact presents_append (Presents.refl _ _) (presents_append (by rw [members_canonical]; exact presents_arrange _)
      (Presents.refl _ _))
  | single =>
    rw [canonical_own, List.map_singleton, List.flatMap_singleton]
    exact (settled_canonical _).sorted
  | @unit name named before after =>
    refine members ?_
    have none : laws.members (laws.canonical (.apply name [])) = [] := by
      rw [canonical_apply]
      exact membersOf_unit named
    simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, none, List.nil_append]
    exact Presents.refl _ _
  | empty named =>
    rw [canonical_own, canonical_apply]
    simp [Laws.compose, Laws.cancel, named]
  | close kind terms rest =>
    by_cases own : kind = laws.kind
    · subst own; rw [canonical_own, canonical_own]
    · rw [canonical_other own, canonical_other own]

theorem Use.canonical_eq (apart : laws.Apart) {first second : Pattern} (use : Use laws first second) :
    laws.canonical first = laws.canonical second := by
  induction use with
  | here law => exact law.canonical_eq apart
  | argument label before after _ earlier =>
    rw [canonical_apply, canonical_apply, List.map_append, List.map_append, List.map_cons, List.map_cons, earlier]
  | lambda _ _ earlier | multiLambda _ _ _ earlier | body _ _ earlier | replacement _ _ earlier =>
    simp only [Laws.canonical, earlier]
  | member kind rest before after _ earlier =>
    by_cases own : kind = laws.kind
    · subst own
      rw [canonical_own, canonical_own, List.map_append, List.map_append, List.map_cons, List.map_cons, earlier]
    · rw [canonical_other own, canonical_other own, List.map_append, List.map_append, List.map_cons, List.map_cons,
        earlier]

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

/-- Uses in two readings of the parts of a term, one part after the other. -/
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

/-- The members of a collection are opened. -/
theorem uses_open : ∀ (terms before after : List Pattern), Uses laws (laws.whole (before ++ terms ++ after))
    (laws.whole (before ++ terms.flatMap laws.members ++ after))
  | [], _, _ => .refl
  | term :: terms, before, after => by
      have later := uses_open terms (before ++ laws.members term) after
      rw [List.flatMap_cons, ← List.append_assoc]
      refine Relation.ReflTransGen.trans ?_ later
      have shape : ∀ part : List Pattern, before ++ part ++ terms ++ after = before ++ part ++ (terms ++ after) :=
        fun part => by rw [List.append_assoc]
      rw [shape]
      rcases members_cases laws.kind laws.unit term with ⟨inner, same⟩ | ⟨name, named, same⟩ | alone
      · have smaller : sizeOf inner < sizeOf term := by
          rw [same]
          simp only [Pattern.collection.sizeOf_spec]
          omega
        rw [same, Laws.members, membersOf_collection]
        have opened := Law.opens (laws := laws) before inner (terms ++ after)
        simp only [List.append_assoc, List.cons_append] at opened ⊢
        refine .head (.here opened) ?_
        have parts := uses_open inner before (terms ++ after)
        simpa only [List.append_assoc] using parts
      · rw [same, Laws.members, membersOf_unit named, List.append_nil]
        have gone := Law.unit (laws := laws) named before (terms ++ after)
        simp only [List.append_assoc, List.cons_append] at gone ⊢
        exact .single (.here gone)
      · rw [Laws.members, alone]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact .refl
termination_by terms => sizeOf terms
decreasing_by
  all_goals simp only [List.cons.sizeOf_spec]
  all_goals omega

/-- A member of a set that is there twice is named once. -/
theorem uses_dedup (set : laws.kind = .hashSet) : ∀ terms before : List Pattern,
    Uses laws (laws.whole (before ++ terms)) (laws.whole (before ++ terms.dedup))
  | [], _ => .refl
  | term :: terms, before => by
      have unordered : laws.kind ≠ .vec := by rw [set]; decide
      by_cases inside : term ∈ terms
      · rw [List.dedup_cons_of_mem inside]
        refine Relation.ReflTransGen.trans ?_ (uses_dedup set terms before)
        have found := List.perm_cons_erase inside
        have start : (before ++ term :: terms).Perm (term :: term :: (terms.erase term ++ before)) :=
          (List.perm_append_comm.trans ((found.cons term).append_right before))
        have finish : (term :: (terms.erase term ++ before)).Perm (before ++ terms) :=
          (List.Perm.append_right before found.symm).trans List.perm_append_comm
        exact .head (.here (.order unordered start)) (.head (.here (.twice set _ _))
          (.single (.here (.order unordered finish))))
      · rw [List.dedup_cons_of_notMem inside]
        simpa only [List.append_assoc, List.singleton_append] using uses_dedup set terms (before ++ [term])

/-- The members of a collection are put in their order. -/
theorem uses_arrange (terms : List Pattern) : Uses laws (laws.whole terms) (laws.whole (arrange laws.kind terms)) := by
  cases kind : laws.kind with
  | vec => exact .refl
  | hashBag =>
    have unordered : laws.kind ≠ .vec := by rw [kind]; decide
    exact .single (.here (.order unordered (sortLex_perm terms).symm))
  | hashSet =>
    have unordered : laws.kind ≠ .vec := by rw [kind]; decide
    have once := uses_dedup (laws := laws) kind (sortLex terms) []
    exact .head (.here (.order unordered (sortLex_perm terms).symm)) once

theorem uses_compose (terms : List Pattern) : Uses laws (laws.whole terms) (laws.compose terms) := by
  match terms with
  | [] =>
    unfold Laws.compose
    cases named : laws.unit with
    | none => exact .refl
    | some name => exact .single (.here (.empty named))
  | [term] => exact .single (.here (.single term))
  | _ :: _ :: _ => exact .refl

/-- **A term goes to its canonical form** by uses of the laws, one after the other. -/
theorem to_canonical (term : Pattern) : Uses laws term (laws.canonical term) := by
  have mapped : ∀ terms : List Pattern, terms.map id = terms := List.map_id
  induction term using Pattern.inductionOn with
  | hbvar _ | hfvar _ => exact .refl
  | happly label arguments each =>
    rw [canonical_apply]
    have parts := uses_readings (one := id) (build := .apply label)
      (fun before after _ _ use => .argument label before after use) arguments [] each
    simp only [List.nil_append, mapped] at parts
    refine parts.trans ?_
    rcases cancel_cases (laws := laws) label (arguments.map laws.canonical) with
      ⟨inner, term, shape, known, made⟩ | made
    · rw [made, shape]; exact .single (.here (.cancel known))
    · rw [made]
  | hlambda binder body inner =>
    simp only [Laws.canonical]
    exact Uses.lift (fun use => .lambda binder use) inner
  | hmultiLambda arity binders body inner =>
    simp only [Laws.canonical]
    exact Uses.lift (fun use => .multiLambda arity binders use) inner
  | hsubst body replacement one two =>
    simp only [Laws.canonical]
    exact (Uses.lift (fun use => .body replacement use) one).trans (Uses.lift (fun use => .replacement _ use) two)
  | hcollection kind terms rest each =>
    have closed : Uses laws (.collection kind terms rest) (.collection kind terms none) := by
      cases rest with
      | none => exact .refl
      | some rest => exact .single (.here (.close kind terms rest))
    have parts := uses_readings (one := id) (build := fun parts => .collection kind parts none)
      (fun before after _ _ use => .member kind none before after use) terms [] each
    simp only [List.nil_append, mapped] at parts
    by_cases own : kind = laws.kind
    · subst own
      rw [canonical_own]
      have opened := uses_open (laws := laws) (terms.map laws.canonical) [] []
      simp only [List.nil_append, List.append_nil] at opened
      exact ((closed.trans parts).trans opened).trans ((uses_arrange _).trans (uses_compose _))
    · rw [canonical_other own]
      exact closed.trans parts

end Uses

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
