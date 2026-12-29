module

public import Mettapedia.TypeTheory.HostChoiceContextualPresheafAmbient
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.CoveredFuturePowerControls
public import Mathlib.CategoryTheory.SingleObj

/-!
# Infinite and nonclassical controls for the optional presheaf model

A genuinely growing successor-bound presheaf is proof-small and has the
constructed universal classification. Its compatible section roundtrips
through both classification maps. The ambient Heyting implication fails
double-negation elimination, and an advancing natural-number cover is an epi
with a Collection square but has no natural splitting.

Receipt quotienting erases duplicated authored tags. The finite iterator
control computes the actual indexed natural-number recursion.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.HostChoiceContextualPresheafControls

open _root_.CategoryTheory ContextualWitnessCover ContextualImageFactorization ContextualCoherentSmallMaps
open ContextualPresheafExactness HostChoiceContextualSmallMapModel
open HostChoiceContextualPresheafAmbient
open Mettapedia.TypeTheory.MaterialSets.Hypersets
open PowerClassPresheafDescent.Controls
open CoveredFuturePowerControls
open CoveredFuturePowerClassifier

namespace Growing

def collapse : NaturalHom raised (HostChoiceContextualSmallMapModel.terminal (D := Stagesᵒᵖ)) where
  app _ _ := PUnit.unit
  naturality _ _ := rfl

def enumeration (point : Stagesᵒᵖ) (value : (HostChoiceContextualSmallMapModel.terminal (D := Stagesᵒᵖ)).obj point) :
    Enumeration.{0, 1} (Fibre collapse point value) where
  Carrier := growingSource.obj point
  value code := ⟨ULift.up code, Subsingleton.elim (α := PUnit.{2}) _ _⟩
  covered receipt := ⟨receipt.val.down, Subtype.ext rfl⟩

theorem small : SmallFibres collapse := fun point value => ⟨enumeration point value⟩

def originSection : raised.sections :=
  ⟨fun point => ULift.up (⟨0, Nat.zero_lt_succ (stageIndex point)⟩, false), by
    intro first second step
    apply congrArg ULift.up
    exact Prod.ext (Fin.ext rfl) rfl⟩

/-- This is a whole compatible section comparison, not present support. -/
theorem classified_section_roundtrip :
    (HostChoiceContextualSmallMapRepresentation.classificationSectionEquiv collapse small).symm
      ((HostChoiceContextualSmallMapRepresentation.classificationSectionEquiv collapse small) originSection) =
        originSection :=
  (HostChoiceContextualSmallMapRepresentation.classificationSectionEquiv collapse small).symm_apply_apply originSection

def growthArrow : world 0 ⟶ world 1 := (homOfLE (Nat.zero_le 1)).op.op

def newArgument : raised.obj (world 1) := ULift.up (stageValue 1 1 (Nat.lt_succ_self 1) false)

theorem new_argument_has_no_old_preimage :
    ¬ ∃ argument : raised.obj (world 0), raised.map growthArrow argument = newArgument := by
  rintro ⟨argument, same⟩
  have index : argument.down.1.val = 1 := congrArg (fun value => value.down.1.val) same
  have bound := argument.down.1.isLt
  change argument.down.1.val < 1 at bound
  omega

theorem classified_new_argument_recovered :
    (HostChoiceContextualSmallMapRepresentation.classificationBackward collapse small).app (world 1)
      ((HostChoiceContextualSmallMapRepresentation.classificationForward collapse small).app (world 1) newArgument) =
        newArgument := HostChoiceContextualSmallMapRepresentation.classification_left collapse small (world 1) newArgument

end Growing

namespace Logic

abbrev ambient := HostChoiceContextualSmallMapModel.terminal (D := Stagesᵒᵖ)

def laterTruth : StablePredicate ambient where
  holds point := 1 ≤ stageIndex point.1
  closed step available := available.trans (growthLe step.1)

def falsity : StablePredicate ambient where
  holds _ := False
  closed _ := False.elim

def negative (predicate : StablePredicate ambient) : StablePredicate ambient := implication predicate falsity

def initial : ambient.Elements := { obj := world 0, val := PUnit.unit }

theorem laterTruth_absent_now : ¬ laterTruth.holds initial := Nat.not_succ_le_zero 0

theorem negative_empty (point : ambient.Elements) : ¬ (negative laterTruth).holds point := by
  intro negativeWitness
  let next := world (stageIndex point.1 + 1)
  let arrival : point.1 ⟶ next := (homOfLE (Nat.le_succ (stageIndex point.1))).op.op
  exact negativeWitness next arrival (Nat.succ_le_succ (Nat.zero_le _))

theorem doubleNegative_now : (negative (negative laterTruth)).holds initial :=
  fun _ _ negativeWitness => negative_empty _ negativeWitness

/-- External choice in the checking model does not make its internal
all-future subobject logic Boolean. -/
theorem internal_doubleNegation_fails : ¬ Included (negative (negative laterTruth)) laterTruth :=
  fun eliminate => laterTruth_absent_now (eliminate initial doubleNegative_now)

end Logic

/-! A choice at every world need not be a choice in the model. -/
namespace Representatives

open StableEquivalence StableEquivalence.Fixed

def arrives (i : Stagesᵒᵖ) : Prop := 1 ≤ stageIndex i

theorem persists {i j : Stagesᵒᵖ} (e : i ⟶ j) : arrives i → arrives j :=
  fun h => h.trans (growthLe e)

def merge := identify arrives persists

def chooseAt (i : Stagesᵒᵖ) : (quotient _ merge).obj i → Bool :=
  localPick arrives persists i (inferInstanceAs (Decidable (1 ≤ stageIndex i)))

theorem each (i : Stagesᵒᵖ) (y : (quotient _ merge).obj i) :
    (projection _ merge).app i (chooseAt i y) = y :=
  localPick_right arrives persists i (inferInstanceAs (Decidable (1 ≤ stageIndex i))) y

theorem no_joint : ¬ Nonempty (StableEquivalence.Representatives _ merge) := by
  intro s
  obtain ⟨v,h,naturality⟩ := (identify_iff arrives persists).mp s
  have yes := (h (world 1)).mpr (Nat.le_refl 1)
  have no := (h (world 0)).mp ((naturality Growing.growthArrow).trans yes)
  exact Nat.not_succ_le_zero 0 no

/-- Two classes of infinitely many labelled observations. Duplicate
entries are allowed and the first suitable one wins. -/
def labels : StableEquivalence (names Stagesᵒᵖ (Bool × ℕ)) where
  relation _ := Setoid.ker Prod.fst
  restricted := by intro i j e x y h; exact h

def colour : Test labels where
  ask _ x y := decide (x.1 = y.1)
  correct _ _ _ := decide_eq_true_iff
  natural _ _ _ := rfl

def sample := [(false, (8 : ℕ)), (true, 13), (false, 21)]

theorem covered : Meets labels sample := by
  rintro i ⟨b,n⟩
  cases b
  · exact ⟨(false,8),by simp [sample],rfl⟩
  · exact ⟨(true,13),by simp [sample],rfl⟩

def palette := representatives colour sample covered

theorem chooses (i : Stagesᵒᵖ) (b : Bool) (n : ℕ) :
    palette.pick.app i ((projection _ labels).app i (b,n)) =
      (b,if b then 13 else 8) := by cases b <;> rfl

end Representatives

namespace Receipts

def duplicate : Enumeration.{0, 1} PUnit.{2} where
  Carrier := Bool
  value _ := PUnit.unit
  covered _ := ⟨false, Subsingleton.elim _ _⟩

def retainedFalse : HostChoiceContextualSmallMapRepresentation.ReceiptClass duplicate := Quotient.mk _ false
def retainedTrue : HostChoiceContextualSmallMapRepresentation.ReceiptClass duplicate := Quotient.mk _ true

theorem duplicate_classes_equal : retainedFalse = retainedTrue := Quotient.sound rfl

theorem no_tag_recovery : ¬ ∃ recover : HostChoiceContextualSmallMapRepresentation.ReceiptClass duplicate → Bool,
    recover retainedFalse = false ∧ recover retainedTrue = true := by
  rintro ⟨recover, falseLaw, trueLaw⟩
  have impossible : false = true := falseLaw.symm.trans
    ((congrArg recover duplicate_classes_equal).trans trueLaw)
  exact Bool.false_ne_true impossible

end Receipts

namespace Advancing

abbrev Worlds := SingleObj (Multiplicative Nat)
def point : Worlds := SingleObj.star (Multiplicative Nat)
def loop (number : Nat) : point ⟶ point := Multiplicative.ofAdd number

def wide : Worlds ⥤ Type 1 where
  obj _ := ULift.{1} Nat
  map step := TypeCat.ofHom fun value => ULift.up (step.toAdd + value.down)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro value
    apply congrArg ULift.up
    exact Nat.zero_add value.down
  map_comp first second := by
    apply ConcreteCategory.hom_ext
    intro value
    apply congrArg ULift.up
    change second.toAdd + first.toAdd + value.down = second.toAdd + (first.toAdd + value.down)
    exact Nat.add_assoc _ _ _

def zeroWitness (_ : Worlds) : wide.obj point := ULift.up 0

theorem no_wide_section : ¬ Nonempty wide.sections := by
  rintro ⟨term⟩
  have fixed := congrArg ULift.down (term.property (loop 1))
  change 1 + (term.val point).down = (term.val point).down at fixed
  omega

abbrev parameters := HostChoiceContextualSmallMapModel.terminal (D := Worlds)

def cover : NaturalHom wide parameters where
  app _ _ := PUnit.unit
  naturality _ _ := rfl

theorem cover_onto : Cover cover := fun point _ => ⟨zeroWitness point, Subsingleton.elim (α := PUnit.{2}) _ _⟩

def parameterSection : parameters.sections := ⟨fun _ => PUnit.unit, fun _ => rfl⟩

theorem epi_has_no_natural_splitting :
    @Epi (Worlds ⥤ Type 1) _ wide parameters cover.toNatTrans ∧
      ¬ ∃ selected : NaturalHom parameters wide,
        selected.comp cover = ContextualSmallMapConstructions.identity parameters := by
  refine ⟨(natTrans_epi_iff_cover cover).mpr cover_onto, ?_⟩
  rintro ⟨selected, _⟩
  exact no_wide_section ⟨selected.mapSection parameterSection⟩

theorem full_collection_despite_no_split :
    Cover (ContextualCollectionGenerators.parameterMap (ContextualSmallMapConstructions.identity parameters) cover) ∧
      Cover (ContextualCollectionGenerators.comparison (ContextualSmallMapConstructions.identity parameters) cover) ∧
      SmallFibres (ContextualCollectionGenerators.collectedMap (ContextualSmallMapConstructions.identity parameters) cover) := by
  have diagram := HostChoiceContextualCollection.collection_in_successor_category
    (ContextualSmallMapConstructions.identity parameters) cover (small_identity parameters) cover_onto
  exact ⟨diagram.1, diagram.2.1, diagram.2.2.1⟩

namespace Positions

open StableEquivalence

/-- Waiting does not act on either of the recorded fields. -/
def fields : Worlds ⥤ Type where
  obj _ := Nat × Bool
  map _ := TypeCat.ofHom id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every receipt has a length parameter, a label, and a clock advanced
by each transition. The quotient retains only the length parameter. -/
def receipts : Worlds ⥤ Type 1 := product fields wide

def forget : StableEquivalence receipts where
  relation _ := Setoid.ker fun x => x.1.1
  restricted := by
    intro d e step x y same
    exact same

abbrev lengths := quotient receipts forget

def length {d : Worlds} (q : lengths.obj d) : Nat :=
  Quotient.lift (fun x : receipts.obj d => x.1.1) (fun _ _ same => same) q

def atLength (n : Nat) : lengths.sections :=
  ⟨fun d => (StableEquivalence.projection receipts forget).app d ((n, false), ULift.up 0), by
    intro d e step
    exact Quotient.sound (s := forget.relation e) rfl⟩

/-- Even at one fixed length a natural choice would stop the clock. -/
theorem no_representative : ¬ Nonempty (NaturalHom lengths receipts) := by
  rintro ⟨pick⟩
  let clock : NaturalHom receipts wide := ⟨fun _ r => r.2, fun _ _ => rfl⟩
  exact no_wide_section ⟨(pick.comp clock).mapSection (atLength 0)⟩

theorem unchanged {p q : lengths.Elements} (step : p ⟶ q) :
    length p.val = length q.val := by
  rw [← step.map_val]
  obtain ⟨r, hr⟩ := StableEquivalence.projection_surjective receipts forget p.obj p.val
  rw [← hr]
  rfl

/-- Different lengths have different finite sets of valid positions. -/
def positions : lengths.Elements ⥤ Type where
  obj p := Fin (length p.val + 2)
  map step := TypeCat.ofHom (Fin.cast (congrArg (· + 2) (unchanged step)))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro _
    exact Fin.ext rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    exact Fin.ext rfl

def answer (f : ∀ n : Nat, Bool → Fin (n + 2)) : (onSource receipts forget positions).sections :=
  ⟨fun r => f r.val.1.1 r.val.1.2, by
    rintro @⟨d, a⟩ @⟨e, b⟩ ⟨step, same⟩
    change d ⟶ e at step
    change receipts.map step a = b at same
    subst b
    exact Fin.ext rfl⟩

theorem factors_iff (f : ∀ n : Nat, Bool → Fin (n + 2)) :
    (∃! t, restrictSection receipts forget positions t = answer f) ↔
      ∀ n, f n false = f n true := by
  rw [dependent_iff]
  constructor
  · intro respect n
    exact eq_of_heq (respect point (x := ((n, false), ULift.up 0))
      (y := ((n, true), ULift.up 0)) rfl)
  · rintro same d ⟨⟨n, x⟩, _⟩ ⟨⟨m, y⟩, _⟩ h
    change n = m at h
    subst m
    change HEq (f n x) (f n y)
    apply heq_of_eq
    cases x <;> cases y
    · rfl
    · exact same n
    · exact (same n).symm
    · rfl

theorem last_descends :
    ∃! t, restrictSection receipts forget positions t = answer (fun n _ => Fin.last (n+1)) :=
  (factors_iff _).mpr fun _ => rfl

theorem label_cannot_descend :
    ¬ ∃ t, restrictSection receipts forget positions t =
      answer (fun n b => if b then Fin.last (n+1) else 0) := by
  rintro ⟨t, same⟩
  have impossible := (factors_iff _).mp
    ⟨t, same, fun _ h => restrictSection_injective _ _ _ (h.trans same.symm)⟩ 0
  exact Nat.zero_ne_one (congrArg Fin.val impossible)

end Positions

end Advancing

namespace Iteration

abbrev parameters := HostChoiceContextualSmallMapModel.terminal (D := Stagesᵒᵖ)
abbrev numbers := HostChoiceContextualSmallMapModel.naturalNumbers (D := Stagesᵒᵖ)

def initial : NaturalHom parameters numbers where
  app _ _ := ULift.up 0
  naturality _ _ := rfl

def successorStep : NaturalHom (product parameters numbers) numbers where
  app _ value := ULift.up (value.2.down + 1)
  naturality _ _ := rfl

theorem actual_iteration (point : Stagesᵒᵖ) (parameter : parameters.obj point) (number : Nat) :
    iterateValue initial successorStep point parameter number = ULift.up number := by
  induction number with
  | zero => rfl
  | succ number hypothesis =>
      change ULift.up ((iterateValue initial successorStep point parameter number).down + 1) = _
      rw [hypothesis]

theorem thirtyTwo : (iterate initial successorStep).app (world 0) (PUnit.unit, ULift.up 32) = ULift.up 32 :=
  actual_iteration (world 0) PUnit.unit 32

end Iteration

end Mettapedia.TypeTheory.HostChoiceContextualPresheafControls
