module

public import Mettapedia.Logic.Provenance
public import Mettapedia.GSLT.Core.AnnotatedHornLeastModel
public import Mettapedia.GSLT.Causality.SemiringFactStores

/-!
# Four annotated semantics, one provenance

* **Annotated Horn programs** (`AnnotatedHornLeastModel.step`) and **annotated fact stores**
  (`ResourceInteraction.System.kStep`) are polynomial systems (`horn_step`, `store_step`). Their homomorphism laws
  (`AnnotatedHornLeastModel.map_stage`, `SemiringFactStores.map_kStage`) are `PolySystem.map_stage`
  (`horn_map_stage`, `store_map_kStage`); their stages are evaluations of one provenance polynomial
  (`horn_stage_eq_aeval`, `store_stage_eq_aeval`); and over any positive semiring their support is the provenance's
  (`horn_ne_zero_iff_provenance_ne_zero`).
* **Graded rewriting** (`GradedSupport.denote`) branches on zero-ness, so it is natural for homomorphisms that reflect
  zero (`map_denote`). The support homomorphism reflects zero, so support adequacy over every positive semiring is the
  Boolean case transported (`denote_ne_zero_iff_reachIn'`).
* **Weighted adequacy** (`WeightedAdequacy`): the support logic reads weights only through zero-reflecting maps
  (`sat_supportTest_map`), so the support logic of a weighted span over any positive semiring is the logic of its
  Boolean image (`logicallyEquivalent_supportTest_iff_boolean`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Provenance.Instances

open MvPolynomial
open Mettapedia.Logic.Provenance
open Mettapedia.GSLT.GradedSupport (NoCancellation OrBool)

/-! ## Annotated Horn programs -/

section Horn

open Mettapedia.GSLT.Core.AnnotatedHorn

variable {Atom : Type*} [DecidableEq Atom] {K : Type*} [CommSemiring K]

/-- A definite program as a polynomial system: an atom's base annotation plus, for each rule deriving it, the
product of its body. -/
noncomputable def hornSystem (rules : List (DefiniteRule Atom)) : PolySystem Atom Atom where
  next atom := X (.inl atom) + ((rules.filter fun rule => decide (rule.head = atom)).map fun rule =>
    (rule.body.map fun body => (X (.inr body) : MvPolynomial (Atom ⊕ Atom) ℕ)).prod).sum

theorem horn_step (rules : List (DefiniteRule Atom)) (base assign : Atom → K) (atom : Atom) :
    (hornSystem rules).step base assign atom =
      Mettapedia.GSLT.Core.AnnotatedHornLeastModel.step rules base assign atom := by
  simp [PolySystem.step, hornSystem, Mettapedia.GSLT.Core.AnnotatedHornLeastModel.step, map_list_sum,
    map_list_prod, List.map_map, Function.comp_def]

theorem horn_stage (rules : List (DefiniteRule Atom)) (base : Atom → K) (n : ℕ) :
    (hornSystem rules).stage base n = Mettapedia.GSLT.Core.AnnotatedHornLeastModel.stage rules base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [PolySystem.stage_succ, Mettapedia.GSLT.Core.AnnotatedHornLeastModel.stage_succ, ← ih]
      funext atom
      exact horn_step rules base _ atom

/-- **`AnnotatedHornLeastModel.map_stage` is the naturality of polynomial systems.** -/
theorem horn_map_stage {L : Type*} [CommSemiring L] (φ : K →+* L) (rules : List (DefiniteRule Atom))
    (base : Atom → K) (n : ℕ) :
    φ ∘ Mettapedia.GSLT.Core.AnnotatedHornLeastModel.stage rules base n =
      Mettapedia.GSLT.Core.AnnotatedHornLeastModel.stage rules (φ ∘ base) n := by
  rw [← horn_stage, ← horn_stage, PolySystem.map_stage]

/-- **Every annotated stage is the evaluation of the Horn provenance at the base annotations.** -/
theorem horn_stage_eq_aeval (rules : List (DefiniteRule Atom)) (base : Atom → K) (n : ℕ) (atom : Atom) :
    Mettapedia.GSLT.Core.AnnotatedHornLeastModel.stage rules base n atom =
      aeval base ((hornSystem rules).provenance n atom) := by
  rw [← horn_stage, PolySystem.stage_eq_aeval]

/-- **Over any positive semiring with nonzero base annotations, an atom is annotated exactly when its provenance
polynomial is nonzero.** -/
theorem horn_ne_zero_iff_provenance_ne_zero (noCancel : NoCancellation K) (rules : List (DefiniteRule Atom))
    (base : Atom → K) (nonzero : ∀ atom, base atom ≠ 0) (n : ℕ) (atom : Atom) :
    Mettapedia.GSLT.Core.AnnotatedHornLeastModel.stage rules base n atom ≠ 0 ↔
      (hornSystem rules).provenance n atom ≠ 0 := by
  rw [← horn_stage]
  exact (hornSystem rules).stage_ne_zero_iff_provenance_ne_zero noCancel base nonzero n atom

end Horn

/-! ## Annotated fact stores -/

section Store

open Mettapedia.GSLT.Causality.ResourceInteraction

variable {R : Type*} [DecidableEq R] (S : System R) {K : Type*} [CommSemiring K]

/-- An annotated fact store as a polynomial system: the parameters are the seeds and the weights. -/
noncomputable def storeSystem (catalogue : List S.Entry) : PolySystem R (R ⊕ S.Entry) where
  next r := X (.inl (.inl r)) + (catalogue.map fun entry =>
    (((S.produce entry.2).count r : ℕ) : MvPolynomial ((R ⊕ S.Entry) ⊕ R) ℕ) *
      (X (.inl (.inr entry)) * ((S.read entry.2).map fun a => X (.inr a)).prod)).sum

theorem store_step (catalogue : List S.Entry) (seed : R → K) (weight : S.Entry → K) (f : R → K) (r : R) :
    (storeSystem S catalogue).step (Sum.elim seed weight) f r = S.kStep catalogue seed weight f r := by
  simp [PolySystem.step, storeSystem, System.kStep, System.firingValue, map_list_sum, map_multiset_prod,
    List.map_map, Multiset.map_map, Function.comp_def]

theorem store_stage (catalogue : List S.Entry) (seed : R → K) (weight : S.Entry → K) (n : ℕ) :
    (storeSystem S catalogue).stage (Sum.elim seed weight) n = S.kStage catalogue seed weight n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [PolySystem.stage_succ, System.kStage_succ, ← ih]
      funext r
      exact store_step S catalogue seed weight _ r

/-- **`SemiringFactStores.map_kStage` is the naturality of polynomial systems.** -/
theorem store_map_kStage {L : Type*} [CommSemiring L] (φ : K →+* L) (catalogue : List S.Entry) (seed : R → K)
    (weight : S.Entry → K) (n : ℕ) :
    (fun r => φ (S.kStage catalogue seed weight n r)) = S.kStage catalogue (φ ∘ seed) (φ ∘ weight) n := by
  rw [← store_stage, ← store_stage]
  have := (storeSystem S catalogue).map_stage φ (Sum.elim seed weight) n
  rw [Sum.comp_elim] at this
  exact this

/-- **Every annotated store is the evaluation of the store provenance at the seeds and weights.** -/
theorem store_stage_eq_aeval (catalogue : List S.Entry) (seed : R → K) (weight : S.Entry → K) (n : ℕ) (r : R) :
    S.kStage catalogue seed weight n r = aeval (Sum.elim seed weight) ((storeSystem S catalogue).provenance n r) := by
  rw [← store_stage, PolySystem.stage_eq_aeval]

end Store

/-! ## Graded rewriting -/

section Graded

open Mettapedia.GSLT.GradedSupport

variable {S : Type*} [DecidableEq S] {V W : Type*} [Semiring V] [DecidableEq V] [Semiring W] [DecidableEq W]

/-- Map the clause values of a graded program. -/
def mapStep (φ : V →+* W) (step : S → List (S × V)) (s : S) : List (S × W) := (step s).map fun p => (p.1, φ p.2)

variable {φ : V →+* W} (reflects : ∀ x, φ x = 0 ↔ x = 0) (step : S → List (S × V))
include reflects

omit [DecidableEq S] [DecidableEq V] [DecidableEq W] in
theorem isNormal_map (s : S) : IsNormal (mapStep φ step) s ↔ IsNormal step s := by
  simp only [IsNormal, mapStep, List.mem_map]
  constructor
  · intro all p member
    exact (reflects p.2).mp (all _ ⟨p, member, rfl⟩)
  · rintro all _ ⟨p, member, rfl⟩
    exact (reflects p.2).mpr (all p member)

/-- **Graded rewriting is natural for homomorphisms that reflect zero.** -/
theorem map_denote (β : ℕ) (s q : S) : φ (denote step β s q) = denote (mapStep φ step) β s q := by
  induction β generalizing s with
  | zero => simp only [denote]; split <;> simp
  | succ β ih =>
      by_cases normal : IsNormal step s
      · rw [denote_succ_of_normal step normal,
          denote_succ_of_normal (mapStep φ step) ((isNormal_map reflects step s).mpr normal)]
        split <;> simp
      · rw [denote_succ_of_not_normal step normal,
          denote_succ_of_not_normal (mapStep φ step) (mt (isNormal_map reflects step s).mp normal)]
        simp [map_list_sum, mapStep, List.map_map, Function.comp_def, ih]

omit [DecidableEq S] [DecidableEq V] [DecidableEq W] in
theorem reachIn_map (β : ℕ) (s q : S) : ReachIn (mapStep φ step) β s q ↔ ReachIn step β s q := by
  constructor
  · intro reached
    induction reached with
    | refl s => exact .refl s
    | stay normal => exact .stay ((isNormal_map reflects step _).mp normal)
    | fire member enabled _ ih =>
        obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
        exact .fire inside (fun zero => enabled ((reflects _).mpr zero)) ih
  · intro reached
    induction reached with
    | refl s => exact .refl s
    | stay normal => exact .stay ((isNormal_map reflects step _).mpr normal)
    | @fire β s q p member enabled _ ih =>
        exact .fire (p := (p.1, φ p.2)) (List.mem_map.mpr ⟨p, member, rfl⟩)
          (fun zero => enabled ((reflects _).mp zero)) ih

end Graded

section GradedSupport

open Mettapedia.GSLT.GradedSupport

variable {S : Type*} [DecidableEq S] {V : Type*} [CommSemiring V] [DecidableEq V]

/-- **Support adequacy over every positive semiring is the Boolean case transported along the support map.** -/
theorem denote_ne_zero_iff_reachIn' (noCancel : NoCancellation V) (step : S → List (S × V)) (β : ℕ) (s q : S) :
    denote step β s q ≠ 0 ↔ ReachIn step β s q := by
  have reflects := PolySystem.supp_eq_zero_iff noCancel
  rw [Ne, ← reflects, map_denote reflects, ← Ne, denote_ne_zero_iff_reachIn OrBool.noCancellation,
    reachIn_map reflects]

end GradedSupport

/-! ## Weighted adequacy -/

section Adequacy

open Mettapedia.GSLT.WeightedAdequacy

universe uX uK uL uE uLab uA

variable {X : Type uX} {K : Type uK} [AddCommMonoid K] {L : Type uL} [AddCommMonoid L]

/-- Map the weights of a weighted span. -/
def mapWeights (W : WeightedSpan.{uX, uK, uE, uLab, uA} X K) (φ : K →+ L) : WeightedSpan.{uX, uL, uE, uLab, uA} X L :=
  { W with weight := fun e => φ (W.weight e) }

/-- **The support logic reads weights only up to zero**: mapping weights along a map that reflects zero keeps every
formula of the support logic. -/
theorem sat_supportTest_map (W : WeightedSpan.{uX, uK, uE, uLab, uA} X K) {φ : K →+ L}
    (reflects : ∀ x, φ x = 0 ↔ x = 0) :
    ∀ (f : Formula W.Atom W.Label Unit) (x : X),
      (mapWeights W φ).sat supportTest f x ↔ W.sat supportTest f x
  | .top, _ => Iff.rfl
  | .atom _, _ => Iff.rfl
  | .neg f, x => not_congr (sat_supportTest_map W reflects f x)
  | .conj f g, x => and_congr (sat_supportTest_map W reflects f x) (sat_supportTest_map W reflects g x)
  | .test ℓ () f, x => by
      change (mapWeights W φ).Reaches supportTest ℓ x ((mapWeights W φ).sat supportTest f) () ↔
        W.Reaches supportTest ℓ x (W.sat supportTest f) ()
      exact ((WeightedSpan.reaches_supportTest_iff (mapWeights W φ) (ℓ := ℓ) (x := x)).trans
        (exists_congr fun e => and_congr Iff.rfl (and_congr Iff.rfl (and_congr
          (sat_supportTest_map W reflects f _) (not_congr (reflects (W.weight e))))))).trans
        (WeightedSpan.reaches_supportTest_iff W).symm

/-- **The support logic of a span over a positive semiring is the logic of its Boolean image.** -/
theorem logicallyEquivalent_supportTest_iff_boolean {K : Type uK} [CommSemiring K] (noCancel : NoCancellation K)
    (W : WeightedSpan.{uX, uK, uE, uLab, uA} X K) (x y : X) :
    W.LogicallyEquivalent supportTest x y ↔
      (mapWeights W (PolySystem.supp noCancel).toAddMonoidHom).LogicallyEquivalent supportTest x y := by
  have same := sat_supportTest_map W (φ := (PolySystem.supp noCancel).toAddMonoidHom)
    (PolySystem.supp_eq_zero_iff noCancel)
  exact forall_congr' fun f => by rw [same f x, same f y]

end Adequacy

end Mettapedia.Logic.Provenance.Instances
