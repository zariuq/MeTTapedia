module

public import Mettapedia.CategoryTheory.LaxRelFunctors
public import Mettapedia.GSLT.Compilation.Correctness.CollectionMatchDescent

/-!
# Receiving collection matches along maps of positions

A collection match pairs each pattern position with a subject position and
stores the premise evidence selected below it (`Matching` of
`CollectionMatchDescent`). Maps of positions with an admissible-image relation
on premises carry matches by `Matching.Transfers`; these relations form a lax
functor into relations.

When the first leg is surjective on positions, a composite is exact on a pair
precisely when the first leg identifies pattern positions exactly as it
identifies their subject positions, and every shared intermediate position
admits one premise image accepted by the second leg. This is
`Matching.factor_iff`, and `Matching.factors` decides it.

When premises are carried by equality and the pattern positions are covered,
there is at most one receiving match. When both position maps are surjective,
it exists precisely for compatible matches, and the compiled receiving table
computes it.

Position maps here go from source positions to receiving positions. They can
identify positions, and they need not be surjective: a receiving position that no
source position reaches is not constrained by the relation. Positions that are
copied or erased are carried contravariantly in `ReceivingSplits`, whose
receiving derivations also carry premise derivations. Members with binders are
in `ReceivingBinders`. Receiving firings of shared stages are in
`ReceivingFirings`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (LaxRelFunctor)
open CollectionSelections.Descent (Matching)

/-! ## Matches -/

/-- The positions of a collection pattern, the positions of its subject, and the premise
evidence stored below each matched position. -/
structure MatchShape where
  Pattern : Type
  Subject : Type
  Premise : Type

/-- Where each pattern and subject position goes, and which premise evidence may receive each
premise. -/
@[ext] structure MatchMap (S T : MatchShape) where
  pattern : S.Pattern → T.Pattern
  subject : S.Subject → T.Subject
  premise : S.Pattern → S.Premise → T.Premise → Prop

namespace MatchMap

variable {S T U V : MatchShape}

def id (S : MatchShape) : MatchMap S S :=
  ⟨fun x => x, fun x => x, fun _ e e' => e' = e⟩

/-- Positions compose. A premise image of the composite passes through some image at its
own intermediate position. -/
def comp (a : MatchMap S T) (b : MatchMap T U) : MatchMap S U :=
  ⟨b.pattern ∘ a.pattern, b.subject ∘ a.subject,
    fun x e z => ∃ y, a.premise x e y ∧ b.premise (a.pattern x) y z⟩

theorem id_comp (a : MatchMap S T) : comp (id S) a = a := by
  apply MatchMap.ext
  · rfl
  · rfl
  · funext x e z
    exact propext ⟨fun ⟨_, h, r⟩ => h ▸ r, fun r => ⟨e, rfl, r⟩⟩

theorem comp_id (a : MatchMap S T) : comp a (id T) = a := by
  apply MatchMap.ext
  · rfl
  · rfl
  · funext x e z
    exact propext ⟨fun ⟨_, r, h⟩ => h ▸ r, fun r => ⟨z, r, rfl⟩⟩

theorem assoc (a : MatchMap S T) (b : MatchMap T U) (c : MatchMap U V) :
    comp (comp a b) c = comp a (comp b c) := by
  apply MatchMap.ext
  · rfl
  · rfl
  · funext x e w
    exact propext ⟨fun ⟨z, ⟨y, l, m⟩, r⟩ => ⟨y, l, z, m, r⟩,
      fun ⟨y, l, z, m, r⟩ => ⟨z, ⟨y, l, m⟩, r⟩⟩

end MatchMap

instance : Category MatchShape where
  Hom := MatchMap
  id := MatchMap.id
  comp := MatchMap.comp
  id_comp := MatchMap.id_comp
  comp_id := MatchMap.comp_id
  assoc := MatchMap.assoc

/-- Matches related by `Matching.Transfers`. -/
abbrev matchRel : LaxRelFunctor.{0} MatchShape where
  obj S := Matching S.Pattern S.Subject S.Premise
  rel a x y := x.Transfers a.pattern a.subject a.premise y
  rel_id _ _ := fun _ => ⟨rfl, rfl⟩
  rel_comp := by
    intro S T U a b x y z l r
    have h := Matching.Transfers.comp l r
    exact h

theorem matchRel_rel {S T : MatchShape} (a : S ⟶ T) (x : matchRel.obj S) (y : matchRel.obj T) :
    matchRel.rel a x y ↔ x.Transfers a.pattern a.subject a.premise y := Iff.rfl

/-- **Which composites of match interpretations pass through an intermediate match.** -/
theorem matchRel_factor_iff {S T U : MatchShape} (a : S ⟶ T) (b : T ⟶ U)
    (hp : Function.Surjective a.pattern) (hq : Function.Surjective a.subject)
    (x : matchRel.obj S) (z : matchRel.obj U) :
    (∃ y, matchRel.rel a x y ∧ matchRel.rel b y z) ↔
      (∀ s t, a.pattern s = a.pattern t ↔ a.subject (x.position s) = a.subject (x.position t)) ∧
      (∀ s, z.position (b.pattern (a.pattern s)) = b.subject (a.subject (x.position s))) ∧
      ∀ i, ∃ e, b.premise i e (z.child (b.pattern i)) ∧
        ∀ s, a.pattern s = i → a.premise s (x.child s) e :=
  Matching.factor_iff hp hq

/-- **Exactness of a composite of match interpretations.** For a first leg surjective on
positions, every pair related by the composite passes through an intermediate match exactly
when, for each such pair, the first leg identifies pattern positions as it identifies their
subject positions, and every shared intermediate position has a joint premise image accepted by
the second leg. -/
theorem matchRel_exact_iff {S T U : MatchShape} (a : S ⟶ T) (b : T ⟶ U)
    (hp : Function.Surjective a.pattern) (hq : Function.Surjective a.subject) :
    matchRel.Exact a b ↔
      ∀ (x : matchRel.obj S) (z : matchRel.obj U), matchRel.rel (a ≫ b) x z →
        (∀ s t, a.pattern s = a.pattern t ↔
          a.subject (x.position s) = a.subject (x.position t)) ∧
        ∀ i, ∃ e, b.premise i e (z.child (b.pattern i)) ∧
          ∀ s, a.pattern s = i → a.premise s (x.child s) e := by
  constructor
  · intro h x z r
    obtain ⟨slots, -, joint⟩ := (matchRel_factor_iff a b hp hq x z).mp (h x z r)
    exact ⟨slots, joint⟩
  · intro h x z r
    obtain ⟨slots, joint⟩ := h x z r
    exact (matchRel_factor_iff a b hp hq x z).mpr ⟨slots, fun s => (r s).1, joint⟩

/-- A first leg that is bijective on pattern and subject positions is exact against every second
leg. -/
theorem matchRel_exact_of_injective {S T U : MatchShape} (a : S ⟶ T) (b : T ⟶ U)
    (hp : Function.Bijective a.pattern) (hq : Function.Bijective a.subject) : matchRel.Exact a b := by
  rw [matchRel_exact_iff a b hp.2 hq.2]
  intro x z r
  refine ⟨fun s t => ⟨fun e => ?_, fun e => ?_⟩, fun i => ?_⟩
  · rw [hp.1 e]
  · have := x.position.injective (hq.1 e)
    rw [this]
  · obtain ⟨s, rfl⟩ := hp.2 i
    obtain ⟨-, e, l, m⟩ := r s
    refine ⟨e, m, fun t ht => ?_⟩
    rw [hp.1 ht]
    exact l

/-- **The executable checker decides factorization.** When the premise images are given by
finite offers and a Boolean acceptance test, `Matching.factors` decides whether a pair related
by the composite passes through an intermediate match. -/
theorem factors_iff_exists {S T U : MatchShape} [DecidableEq T.Pattern] [DecidableEq T.Premise]
    [DecidableEq T.Subject] [DecidableEq U.Subject] (a : S ⟶ T) (b : T ⟶ U)
    (xs : List S.Pattern) (all : ∀ s, s ∈ xs)
    (hp : Function.Surjective a.pattern) (hq : Function.Surjective a.subject)
    (offers : S.Pattern → S.Premise → List T.Premise)
    (hoffers : a.premise = fun s e t => t ∈ offers s e)
    (accept : T.Pattern → T.Premise → U.Premise → Bool)
    (haccept : b.premise = fun i t z => accept i t z = true)
    (x : matchRel.obj S) (z : matchRel.obj U) :
    Matching.factors xs x a.pattern a.subject offers b.pattern b.subject accept z = true ↔
      ∃ y, matchRel.rel a x y ∧ matchRel.rel b y z := by
  rw [Matching.factors_iff all hp hq]
  simp only [hoffers, haccept]

/-! ### Carrying premises by equality -/

/-- Positions move along two maps and premises are carried unchanged. -/
def carrying {S : MatchShape} {P Q : Type} (p : S.Pattern → P) (q : S.Subject → Q) :
    S ⟶ (⟨P, Q, S.Premise⟩ : MatchShape) :=
  ⟨p, q, fun _ e e' => e' = e⟩

theorem carrying_rel {S : MatchShape} {P Q : Type} (p : S.Pattern → P) (q : S.Subject → Q)
    (x : matchRel.obj S) (y : Matching P Q S.Premise) :
    matchRel.rel (carrying p q) x y ↔ x.Carries p q y := Iff.rfl

/-- **When the relation is a function.** With premises carried by equality, a match has at most
one receiving match, and it has one exactly when it is compatible. -/
theorem carrying_univalent {S : MatchShape} {P Q : Type} (p : S.Pattern → P) (q : S.Subject → Q)
    (hp : Function.Surjective p) : matchRel.Univalent (carrying p q) :=
  fun _ _ _ l r => Matching.Carries.unique hp l r

theorem carrying_total_iff {S : MatchShape} {P Q : Type} (p : S.Pattern → P) (q : S.Subject → Q)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (x : matchRel.obj S) :
    (∃ y, matchRel.rel (carrying p q) x y) ↔ x.Compatible p q := by
  constructor
  · rintro ⟨y, h⟩
    exact Matching.Carries.compatible h
  · intro h
    obtain ⟨y, hy, -⟩ := (Matching.descent_iff hp hq).mpr h
    exact ⟨y, hy⟩

/-- The compiled receiving table computes the carried match. -/
theorem carrying_iff_table {S : MatchShape} {n m : ℕ} [DecidableEq S.Premise]
    (p : S.Pattern → Fin n) (q : S.Subject → Fin m) (hp : Function.Surjective p)
    (enum : List S.Pattern) (all : ∀ s, s ∈ enum)
    (order : (enum.map fun s => (p s).val).Pairwise (· ≤ ·))
    (x : matchRel.obj S) (y : Matching (Fin n) (Fin m) S.Premise) :
    matchRel.rel (carrying p q) x y ↔
      CollectionSelections.Descent.Rows.run m (CollectionSelections.Descent.Rows.rows x p q enum) =
        some (CollectionSelections.Descent.Rows.reading y) :=
  (CollectionSelections.Descent.Rows.declared_iff all hp order y).symm

/-! ## Discriminating examples -/

namespace Examples

open CollectionSelections.Descent

/-- Two members matched in order. -/
def straight {E : Type} (e : E) : Matching (Fin 2) (Fin 2) E := ⟨Equiv.refl _, fun _ => e⟩

/-- The same two members matched crosswise. -/
def crossed {E : Type} (e : E) : Matching (Fin 2) (Fin 2) E := ⟨Equiv.swap 0 1, fun _ => e⟩

/-- Two equal members, matched through different occurrences. -/
theorem straight_ne_crossed {E : Type} (e : E) : straight e ≠ crossed e := by
  intro h
  have := congrArg (fun m : Matching (Fin 2) (Fin 2) E => m.position 0) h
  simp [straight, crossed] at this

/-- A shape of two pattern and two subject positions. -/
abbrev pair (E : Type) : MatchShape := ⟨Fin 2, Fin 2, E⟩

/-- A shape of one position. -/
abbrev single (E : Type) : MatchShape := ⟨Fin 1, Fin 1, E⟩

/-- A set interpretation: both positions are identified and premises are carried. -/
def toSet (E : Type) : pair E ⟶ single E :=
  carrying (S := pair E) (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))

/-- The identity on positions, carrying premises: a bag stays a bag. -/
def keepBag (E : Type) : pair E ⟶ pair E := carrying (S := pair E) id id

/-- The one-member receiving match. -/
def merged {E : Type} (e : E) : Matching (Fin 1) (Fin 1) E := ⟨Equiv.refl _, fun _ => e⟩

/-- **Two equal bag members with different occurrences.** A bag interpretation keeps the two
matches apart: each has exactly its own receiving match. -/
theorem bag_keeps_occurrences {E : Type} (e : E) (y : Matching (Fin 2) (Fin 2) E) :
    (matchRel.rel (keepBag E) (straight e) y ↔ y = straight e) ∧
    (matchRel.rel (keepBag E) (crossed e) y ↔ y = crossed e) := by
  have carried (x : Matching (Fin 2) (Fin 2) E) : matchRel.rel (keepBag E) x y ↔ y = x := by
    constructor
    · intro h
      apply Matching.ext
      · ext i
        exact congrArg Fin.val (h i).1
      · funext i
        exact (h i).2
    · rintro rfl
      exact fun _ => ⟨rfl, rfl⟩
  exact ⟨carried _, carried _⟩

/-- **Two members identified by a set interpretation.** Both matches of the two equal members
have the same receiving match. -/
theorem set_identifies {E : Type} (e : E) :
    matchRel.rel (toSet E) (straight e) (merged e) ∧ matchRel.rel (toSet E) (crossed e) (merged e) :=
  ⟨fun _ => ⟨Subsingleton.elim _ _, rfl⟩, fun _ => ⟨Subsingleton.elim _ _, rfl⟩⟩

/-- Two members with the given premises, matched in order. -/
def twoPremises {E : Type} (e₀ e₁ : E) : Matching (Fin 2) (Fin 2) E :=
  ⟨Equiv.refl _, fun i => if i = 0 then e₀ else e₁⟩

/-- A set interpretation identifies two members only when their premises agree. -/
theorem set_needs_agreement {E : Type} (e₀ e₁ : E) :
    (∃ y, matchRel.rel (toSet E) (twoPremises e₀ e₁) y) ↔ e₀ = e₁ := by
  refine (carrying_total_iff (S := pair E) (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) (fun _ => ⟨0, Subsingleton.elim _ _⟩) _).trans ?_
  constructor
  · intro h
    simpa [twoPremises] using h.children 0 1 rfl
  · intro h
    refine ⟨fun s t => ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun s t _ => ?_⟩
    simp [twoPremises, h]

/-- The obstruction of `CollectionMatchDescent` as two interpretations: the first identifies
three positions and offers two of three premise words at each, the second accepts any
one-letter word. -/
def identifyThree :
    (⟨Fin 3, Fin 3, Fin 3⟩ : MatchShape) ⟶ ⟨Fin 1, Fin 1, CollectionSelections.Word⟩ :=
  ⟨Intermediate.collapse, Intermediate.collapse,
    fun x e t => t ∈ Intermediate.allow false x e⟩

def acceptLetter :
    (⟨Fin 1, Fin 1, CollectionSelections.Word⟩ : MatchShape) ⟶
      ⟨Fin 1, Fin 1, CollectionSelections.Word⟩ :=
  ⟨id, id, fun i t z => Intermediate.erase i t z = true⟩

/-- **A composite that identifies conflicting intermediate choices.** The composite admits the
receiving match, but no intermediate match passes the three conflicting premises. -/
theorem conflicting_choices :
    matchRel.rel (identifyThree ≫ acceptLetter) Intermediate.source Intermediate.target ∧
    ¬ ∃ y, matchRel.rel identifyThree Intermediate.source y ∧
      matchRel.rel acceptLetter y Intermediate.target :=
  Intermediate.obstruction

theorem not_exact : ¬ matchRel.Exact identifyThree acceptLetter := fun h =>
  conflicting_choices.2 (h _ _ conflicting_choices.1)

end Examples

end Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidence
