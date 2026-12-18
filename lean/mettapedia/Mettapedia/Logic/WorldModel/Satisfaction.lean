module

public import Mettapedia.Logic.WorldModel.Basic
public import Mettapedia.Logic.WorldModel.Observation
public import Mettapedia.Logic.TheoryModel.Basic
public import Mathlib.Data.Set.Card

/-!
# The world model of a satisfaction relation

A satisfaction relation between structures and sentences gives a world model whose states are
bases of declared sentences (`world`).  Revision adds sentences, and a query is answered by the
structures the base leaves possible, split into those satisfying it and those refuting it
(`answer`).  The states are commitments rather than observations: revision is idempotent and
commutative (`revise_idempotent`, `revise_comm`).

* **Possibilities merge exactly** (`answer_union`, `exactWorld`): the answer after a revision is the
  pointwise intersection of the answers before it, so this is an overlap world model whose overlap
  carries nothing.  The answer keeps the identities of the possible structures.
* **The verdict is the absence of refutation** (`entails_iff_refuting_eq_empty`).
* **Verdicts and counts do not merge** (`Control.verdicts_do_not_merge`,
  `Control.counts_do_not_merge`): two bases can each leave a query open while their union settles
  it, and two others with the same verdicts and the same numbers of supporting and refuting
  structures leave it open together.
* **A catalog of structures as evidence** (`CatalogSupports`).  Every entailed query is supported by
  every catalog (`catalog_sound`).  A catalog decides every query of a base exactly when its
  admitted structures have the same theory as all models of the base (`catalog_decides_iff`), and one
  admitted structure satisfying only the base's consequences suffices (`catalog_decides_of_generic`).
  A structure satisfying every sentence supports every query (`catalog_of_everything`).
* **Weakness is evidence mass** (`counts_add_up`): over a finite catalog, the supporting and refuting
  counts of any query add up to the number of catalogued models of the base, its Bennett weakness
  over the catalog.
* **Translations are revision maps** (`translationMap`): a translation of sentences with a reduction
  of structures that preserves satisfaction maps the world model of one relation to that of the other,
  pulling answers back along the reduction (`answer_translate`).  The translations of
  `TheoryModel.Basic` and the maps of `WorldModel.Observation` are one notion here.
* **Forgetting a declared sentence** undoes its revision on a base that did not declare it
  (`forget_revise_of_not_mem`), while removing a sentence from the closed theory can leave it a
  consequence of what remains (`Control.closed_forgetting_not_exact`).  The least memory supporting
  exact withdrawal of named sentences is `TheoryModel.Withdrawal.key`; these are its base-level edge.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.Satisfaction

open Set
open Mettapedia.Logic.TheoryModel

universe uStr uSent uStr' uSent'

/-- The structures a base leaves possible, split by a query. -/
structure Possibilities (Str : Type uStr) where
  supporting : Set Str
  refuting : Set Str

/-- Pointwise intersection of answers. -/
def Possibilities.meet {Str : Type uStr} (first second : Possibilities Str) : Possibilities Str :=
  ⟨first.supporting ∩ second.supporting, first.refuting ∩ second.refuting⟩

variable {Str : Type uStr} {Sent : Type uSent} (Sat : Str → Sent → Prop)

/-- **The answer of a base to a query**: its models satisfying the query, and its models refuting
it. -/
def answer (base : Set Sent) (query : Sent) : Possibilities Str where
  supporting := {m | m ∈ models Sat base ∧ Sat m query}
  refuting := {m | m ∈ models Sat base ∧ ¬ Sat m query}

/-- **The world model of a satisfaction relation**: declared bases, revised by union, answered by
the structures they leave possible. -/
@[instance_reducible]
def world : MonoidalWorldModel (Set Sent) Sent (Possibilities Str) where
  revise := (· ∪ ·)
  empty := ∅
  extract := answer Sat
  revise_assoc := union_assoc
  revise_empty_left := empty_union
  revise_empty_right := union_empty

theorem revise_idempotent (base : Set Sent) : (world Sat).revise base base = base :=
  union_self base

theorem revise_comm (first second : Set Sent) :
    (world Sat).revise first second = (world Sat).revise second first :=
  union_comm first second

/-- **Possibilities merge exactly**: the answer after a revision is the intersection of the answers
before it. -/
theorem answer_union (first second : Set Sent) (query : Sent) :
    answer Sat (first ∪ second) query = (answer Sat first query).meet (answer Sat second query) := by
  simp only [answer, Possibilities.meet, models_union]
  congr 1 <;> ext m <;> simp only [mem_ofPred_eq, mem_inter_iff] <;> tauto

/-- **An overlap world model whose overlap carries nothing.** -/
@[instance_reducible]
def exactWorld : OverlapWorldModel (Set Sent) Sent (Possibilities Str) Unit where
  toMonoidalWorldModel := world Sat
  overlap _ _ _ := ()
  combine first second _ := first.meet second
  extract_revise first second query := answer_union Sat first second query

/-- **The verdict is the absence of refutation.** -/
theorem entails_iff_refuting_eq_empty {base : Set Sent} {query : Sent} :
    Entails Sat base query ↔ (answer Sat base query).refuting = ∅ := by
  constructor
  · intro entails
    exact eq_empty_iff_forall_notMem.mpr fun _ refutes => refutes.2 (entails refutes.1)
  · intro empty m model
    by_contra refutes
    have member : m ∈ (answer Sat base query).refuting := ⟨model, refutes⟩
    rw [empty] at member
    exact member

/-! ## A catalog of structures as evidence -/

/-- **A catalog supports a query** for a base when every catalogued model of the base satisfies
it. -/
def CatalogSupports (catalog : Set Str) (base : Set Sent) (query : Sent) : Prop :=
  ∀ ⦃m⦄, m ∈ catalog → m ∈ models Sat base → Sat m query

/-- Support is the absence of catalogued refutation. -/
theorem catalogSupports_iff (catalog : Set Str) (base : Set Sent) (query : Sent) :
    CatalogSupports Sat catalog base query ↔ (answer Sat base query).refuting ∩ catalog = ∅ := by
  constructor
  · intro supports
    exact eq_empty_iff_forall_notMem.mpr fun _ member => member.1.2 (supports member.2 member.1.1)
  · intro empty m inCatalog model
    by_contra refutes
    have member : m ∈ (answer Sat base query).refuting ∩ catalog := ⟨⟨model, refutes⟩, inCatalog⟩
    rw [empty] at member
    exact member

/-- **Every catalog supports what the base entails.** -/
theorem catalog_sound (catalog : Set Str) {base : Set Sent} {query : Sent}
    (entails : Entails Sat base query) : CatalogSupports Sat catalog base query :=
  fun _ _ model => entails model

/-- **A catalog decides a base exactly when its admitted structures have the theory of all models of
the base.** -/
theorem catalog_decides_iff (catalog : Set Str) (base : Set Sent) :
    (∀ query, CatalogSupports Sat catalog base query → Entails Sat base query) ↔
      theoryOf Sat (catalog ∩ models Sat base) = theoryOf Sat (models Sat base) := by
  constructor
  · intro decides
    apply Subset.antisymm
    · intro query supported
      exact decides query fun _ inCatalog model => supported ⟨inCatalog, model⟩
    · intro query entailed _ admitted
      exact entailed admitted.2
  · intro same query supported
    have member : query ∈ theoryOf Sat (catalog ∩ models Sat base) :=
      fun _ admitted => supported admitted.1 admitted.2
    rw [same] at member
    exact member

/-- **One generic structure decides**: when the catalog holds a model of the base that satisfies
only the base's consequences, catalog support is entailment. -/
theorem catalog_decides_of_generic {catalog : Set Str} {base : Set Sent} {generic : Str}
    (inCatalog : generic ∈ catalog) (model : generic ∈ models Sat base)
    (onlyConsequences : ∀ query, Sat generic query → Entails Sat base query) (query : Sent) :
    CatalogSupports Sat catalog base query ↔ Entails Sat base query :=
  ⟨fun supported => onlyConsequences query (supported inCatalog model), catalog_sound Sat catalog⟩

/-- A catalog holding only a structure that satisfies every sentence supports every query. -/
theorem catalog_of_everything {everything : Str} (satisfiesAll : ∀ φ, Sat everything φ)
    (base : Set Sent) (query : Sent) : CatalogSupports Sat {everything} base query := by
  intro m inCatalog _
  rw [mem_singleton_iff.mp inCatalog]
  exact satisfiesAll query

/-! ## Counts over a catalog -/

/-- The supporting and refuting structures of a query, counted in a catalog. -/
noncomputable def counts (catalog : Set Str) (base : Set Sent) (query : Sent) : ℕ × ℕ :=
  (((answer Sat base query).supporting ∩ catalog).ncard, ((answer Sat base query).refuting ∩ catalog).ncard)

/-- **Weakness is evidence mass**: over a finite catalog, the supporting and refuting counts of any
query add up to the number of catalogued models of the base. -/
theorem counts_add_up {catalog : Set Str} (finite : catalog.Finite) (base : Set Sent) (query : Sent) :
    (counts Sat catalog base query).1 + (counts Sat catalog base query).2 =
      (models Sat base ∩ catalog).ncard := by
  have disjoint : Disjoint ((answer Sat base query).supporting ∩ catalog)
      ((answer Sat base query).refuting ∩ catalog) :=
    disjoint_left.mpr fun _ supporting refuting => refuting.1.2 supporting.1.2
  rw [counts, ← ncard_union_eq disjoint (finite.subset inter_subset_right)
    (finite.subset inter_subset_right)]
  congr 1
  ext m
  simp only [answer, mem_union, mem_inter_iff, mem_ofPred_eq]
  tauto

/-! ## Translations are revision maps -/

section Translation

variable {Str' : Type uStr'} {Sent' : Type uSent'} {Sat' : Str' → Sent' → Prop}

/-- Answers pulled back along a reduction of structures. -/
def Possibilities.pullback (reduce : Str' → Str) (possible : Possibilities Str) : Possibilities Str' :=
  ⟨reduce ⁻¹' possible.supporting, reduce ⁻¹' possible.refuting⟩

/-- A translated base answers a translated query with the reducts' answers. -/
theorem answer_translate (reduce : Str' → Str) (translate : Sent → Sent')
    (sat_iff : ∀ m φ, Sat' m (translate φ) ↔ Sat (reduce m) φ) (base : Set Sent) (query : Sent) :
    answer Sat' (translate '' base) (translate query) = (answer Sat base query).pullback reduce := by
  simp only [answer, Possibilities.pullback,
    models_image_eq_preimage (Sat := Sat) (Sat' := Sat') reduce translate sat_iff base]
  congr 1 <;> ext m <;> simp only [mem_ofPred_eq, mem_preimage, sat_iff]

/-- **A satisfaction-preserving translation is a revision map** between the world models of the two
relations: sentences move forward, structures are reduced backward, and answers are pulled back. -/
def translationMap (reduce : Str' → Str) (translate : Sent → Sent')
    (sat_iff : ∀ m φ, Sat' m (translate φ) ↔ Sat (reduce m) φ) :
    @Mettapedia.Logic.WorldModel.RevisionMap (Set Sent) Sent (Possibilities Str) (Set Sent') Sent'
      (Possibilities Str') (world Sat).toWorldModel (world Sat').toWorldModel :=
  letI := (world Sat).toWorldModel
  letI := (world Sat').toWorldModel
  { state := fun base => translate '' base
    query := translate
    value := Possibilities.pullback reduce
    observe := fun base query => answer_translate Sat reduce translate sat_iff base query
    empty := image_empty translate
    revise := fun first second => image_union translate first second }

end Translation

/-! ## Forgetting a declared sentence -/

/-- Forgetting a declared sentence. -/
def forget (sentence : Sent) (base : Set Sent) : Set Sent := base \ {sentence}

/-- **Forgetting undoes a revision** on a base that did not declare the sentence. -/
theorem forget_revise_of_not_mem {base : Set Sent} {sentence : Sent} (clean : sentence ∉ base) :
    forget sentence ((world Sat).revise base {sentence}) = base := by
  ext φ
  simp only [forget, mem_sdiff, mem_singleton_iff]
  constructor
  · rintro ⟨member | rfl, different⟩
    · exact member
    · exact absurd rfl different
  · intro member
    exact ⟨Or.inl member, fun same => clean (same ▸ member)⟩

/-- The answers are restored with the base. -/
theorem answer_forget_revise {base : Set Sent} {sentence : Sent} (clean : sentence ∉ base)
    (query : Sent) :
    answer Sat (forget sentence ((world Sat).revise base {sentence})) query = answer Sat base query := by
  rw [forget_revise_of_not_mem Sat clean]

/-! ## Controls on two atoms -/

namespace Control

/-- Two atoms and their conjunction. -/
inductive Atom where
  | left
  | right
  | both
  deriving DecidableEq

/-- Satisfaction over the four valuations of the two atoms. -/
def holds : Bool × Bool → Atom → Prop
  | v, .left => v.1 = true
  | v, .right => v.2 = true
  | v, .both => v.1 = true ∧ v.2 = true

theorem refuting_left :
    (answer holds {Atom.left} Atom.both).refuting = {(true, false)} := by
  ext ⟨x, y⟩
  simp only [answer, mem_ofPred_eq, mem_models, mem_singleton_iff, forall_eq, holds, Prod.mk.injEq]
  cases x <;> cases y <;> simp

theorem refuting_right :
    (answer holds {Atom.right} Atom.both).refuting = {(false, true)} := by
  ext ⟨x, y⟩
  simp only [answer, mem_ofPred_eq, mem_models, mem_singleton_iff, forall_eq, holds, Prod.mk.injEq]
  cases x <;> cases y <;> simp

theorem supporting_left :
    (answer holds {Atom.left} Atom.both).supporting = {(true, true)} := by
  ext ⟨x, y⟩
  simp only [answer, mem_ofPred_eq, mem_models, mem_singleton_iff, forall_eq, holds, Prod.mk.injEq]
  cases x <;> cases y <;> simp

theorem supporting_right :
    (answer holds {Atom.right} Atom.both).supporting = {(true, true)} := by
  ext ⟨x, y⟩
  simp only [answer, mem_ofPred_eq, mem_models, mem_singleton_iff, forall_eq, holds, Prod.mk.injEq]
  cases x <;> cases y <;> simp

theorem refuting_left_right :
    (answer holds ({Atom.left} ∪ {Atom.right}) Atom.both).refuting = ∅ := by
  rw [answer_union, Possibilities.meet, refuting_left, refuting_right]
  ext v
  simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  simp

theorem left_union_left : ({Atom.left} ∪ {Atom.left} : Set Atom) = {Atom.left} := union_self _

/-- **Verdicts do not merge**: neither atom entails the conjunction, both together do, and either
atom twice does not. -/
theorem verdicts_do_not_merge :
    ¬ Entails holds {Atom.left} Atom.both ∧ ¬ Entails holds {Atom.right} Atom.both ∧
      Entails holds ({Atom.left} ∪ {Atom.right}) Atom.both ∧
        ¬ Entails holds ({Atom.left} ∪ {Atom.left}) Atom.both := by
  simp only [entails_iff_refuting_eq_empty, refuting_left, refuting_right, refuting_left_right,
    left_union_left]
  exact ⟨singleton_ne_empty _, singleton_ne_empty _, trivial, singleton_ne_empty _⟩


/-- **Counts do not merge**: the left atom and the right atom each have one supporting and one
refuting valuation for the conjunction, as the left atom does; revising the left atom by the right
one leaves no refutation, and by the left one leaves one. -/
theorem counts_do_not_merge :
    counts holds univ {Atom.left} Atom.both = (1, 1) ∧ counts holds univ {Atom.right} Atom.both = (1, 1) ∧
      counts holds univ ({Atom.left} ∪ {Atom.right}) Atom.both ≠
        counts holds univ ({Atom.left} ∪ {Atom.left}) Atom.both := by
  refine ⟨?_, ?_, ?_⟩
  · simp [counts, supporting_left, refuting_left]
  · simp [counts, supporting_right, refuting_right]
  · intro same
    have second := congrArg Prod.snd same
    simp only [counts] at second
    rw [refuting_left_right, left_union_left, refuting_left] at second
    simp at second

/-- **Forgetting from a closed theory is not exact**: remove the right atom from the consequences of
both atoms; the conjunction that remains entails it again, which the left atom alone does not. -/
theorem closed_forgetting_not_exact :
    Entails holds (forget Atom.right (theoryOf holds (models holds ({Atom.left} ∪ {Atom.right}))))
        Atom.right ∧
      ¬ Entails holds {Atom.left} Atom.right := by
  constructor
  · intro v model
    have both : holds v Atom.both := model ⟨fun _ member => by
      simp only [models_union, mem_inter_iff, mem_models, mem_singleton_iff, forall_eq] at member
      exact ⟨member.1, member.2⟩, by simp⟩
    exact both.2
  · intro entails
    have refuted := entails (m := (true, false)) (by simp [mem_models, holds])
    simp [holds] at refuted

end Control

end Mettapedia.Logic.WorldModel.Satisfaction
