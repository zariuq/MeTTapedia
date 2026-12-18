module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StoredBinders
public import Mettapedia.GSLT.Scope.NicheCapacity

/-!
# Comparison: separately computed memories compose over independent state, not over shared state

A language usually has several features, and the Atlas computes the exact memory of each feature
alone: the coarsest abstraction of the state that keeps that feature's observations (its
bisimilarity). Whether these separate results describe the language depends on how the features
share state.

* **Independent state.** When each feature acts on its own component, the exact memory of the
  language is the product of the separate ones (`LabelledBisimulation.parallel_bisimilar_iff`). For
  instance, a store whose operations compare by alpha-class beside a store that quotes literally
  remembers exactly the alpha-classes of the first and the spellings of the second
  (`nominal_beside_literal`).
* **Shared state.** When features act on one state, the joint memory is the intersection of the
  separate ones exactly when each feature's steps preserve the other's memory on states both
  identify (`LabelledBisimulation.sum_memory_iff`). On two bits, swapping them observes nothing on
  its own (`swap_alone`):
  - beside a reading of the number of true bits, which the swap preserves, the memories compose
    (`respects_count`, `count_composes`);
  - beside a reading of the first bit, which the swap does not preserve (`not_respects_first`), the
    joint memory is strictly finer: `(true, false)` and `(true, true)` are equivalent for each
    feature alone and distinguished by the two together (`first_does_not_compose`,
    `shared_state_finer`, with `swap_and_first`: together they keep both bits).

The edit criterion of `Atlas.StoredBinders` is such a failure of respect. Adding declarations with
quotation by alpha-class remembers the alpha-classes (`add_memory`), and removal alone, unobserved,
identifies every two stores (`remove_alone`). Removal by alpha-class respects the alpha memory, so
the two compose to the alpha-classes (`nominalRemoval_respects`, `nominalRemoval_composes`); literal
removal does not respect it, so they do not compose (`literalRemoval_not_respects`,
`literalRemoval_does_not_compose`).

So joint satisfiability of memory requirements cannot be read off separate examples unless the
features act on independent components or respect each other's memories; otherwise it must be shown
on the joint system.

The same memories decide how many bounded agents two niches need (the capacity section): one bit serves
each consumer of a still pair of bits but not both, and once the bits may be swapped, the consumer of
the first bit needs both.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.JointMemory

open Mettapedia.GSLT.Scope.LabelledBisimulation
open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.OSLF.Binding.Nominal

/-! ## Independent state: the product law -/

section Independent

open StoredBinders

variable {S : Signature} [DecidableEq S.Srt] {s : S.Srt}

/-- **A nominal store beside a literally quoted store** remembers exactly the alpha-classes of the
first and the spellings of the second. -/
theorem nominal_beside_literal (a b x y : Store S s) :
    Bisimilar ((system S s .nominal).parallel (system S s .literal))
        (observeBoth (quote .nominal) (quote .literal)) (a, x) (b, y) ↔
      classes a = classes b ∧ x = y :=
  parallel_bisimilar_iff.trans (and_congr (nominal_memory a b) (literalQuotation_memory .literal x y))

end Independent

/-! ## Shared state: a strict interaction -/

/-- Swapping two bits. -/
def swapSystem : Labelled (Bool × Bool) Unit Unit where
  offers _ _ := True
  accepts _ _ _ := True
  next w _ _ _ _ := (w.2, w.1)

/-- The same state with no operations. -/
def idleSystem : Labelled (Bool × Bool) Empty Unit where
  offers _ _ := True
  accepts _ _ _ := True
  next _ l _ _ _ := l.elim

/-- **Swapping alone observes nothing.** -/
theorem swap_alone (w v : Bool × Bool) : Bisimilar swapSystem (fun _ => ()) w v :=
  ⟨fun _ _ => True,
    { observe_eq := fun _ => rfl
      offers_eq := fun _ => rfl
      accepts_eq := fun _ => rfl
      next_rel := fun _ _ _ _ _ => trivial },
    trivial⟩

/-- **Reading the first bit alone keeps only the first bit.** -/
theorem first_alone (w v : Bool × Bool) : Bisimilar idleSystem Prod.fst w v ↔ w.1 = v.1 := by
  constructor
  · exact fun related => (bisimilar_isBisimulation _ _).observe_eq related
  · intro same
    exact ⟨fun x y => x.1 = y.1,
      { observe_eq := id
        offers_eq := fun _ => rfl
        accepts_eq := fun _ => rfl
        next_rel := fun _ l => l.elim },
      same⟩

/-- **Together they keep both bits.** -/
theorem swap_and_first (w v : Bool × Bool) : Bisimilar swapSystem Prod.fst w v ↔ w = v := by
  constructor
  · intro related
    have first : w.1 = v.1 := (bisimilar_isBisimulation swapSystem Prod.fst).observe_eq related
    have swapped := (bisimilar_isBisimulation swapSystem Prod.fst).observe_eq
      ((bisimilar_isBisimulation swapSystem Prod.fst).next_rel related () trivial () trivial)
    exact Prod.ext first swapped
  · rintro rfl
    exact ⟨Eq, eq_isBisimulation _ _, rfl⟩

/-- **On shared state the joint memory is strictly finer**: `(true, false)` and `(true, true)` are
equivalent for each feature alone and distinguished by the two together. -/
theorem shared_state_finer :
    (Bisimilar swapSystem (fun _ => ()) (true, false) (true, true) ∧
        Bisimilar idleSystem Prod.fst (true, false) (true, true)) ∧
      ¬ Bisimilar swapSystem Prod.fst (true, false) (true, true) := by
  refine ⟨⟨swap_alone _ _, (first_alone _ _).mpr rfl⟩, fun related => ?_⟩
  have same := (swap_and_first _ _).mp related
  cases same

/-! ## The characterization on the two controls -/

/-- The number of true bits. -/
def countBits (w : Bool × Bool) : ℕ := w.1.toNat + w.2.toNat

theorem count_alone (w v : Bool × Bool) :
    Bisimilar idleSystem countBits w v ↔ countBits w = countBits v := by
  constructor
  · exact fun related => (bisimilar_isBisimulation _ _).observe_eq related
  · intro same
    exact ⟨fun x y => countBits x = countBits y,
      { observe_eq := id
        offers_eq := fun _ => rfl
        accepts_eq := fun _ => rfl
        next_rel := fun _ l => l.elim },
      same⟩

/-- **The swap preserves the count of true bits**, and the idle reading has no steps. -/
theorem respects_count : MutuallyRespect swapSystem (fun _ => ()) idleSystem countBits := by
  refine ⟨fun _ _ _ _ l => l.elim, fun w v _ second _ _ _ _ _ _ => ?_⟩
  have same := (count_alone w v).mp second
  apply (count_alone _ _).mpr
  change w.2.toNat + w.1.toNat = v.2.toNat + v.1.toNat
  unfold countBits at same
  omega

/-- **So the memories compose**: the joint memory is the intersection. -/
theorem count_composes (w v : Bool × Bool) :
    Bisimilar (swapSystem.sum idleSystem) (observePair (fun _ => ()) countBits) w v ↔
      Bisimilar swapSystem (fun _ => ()) w v ∧ Bisimilar idleSystem countBits w v :=
  sum_memory_iff.mpr respects_count w v

/-- **The swap does not preserve the first bit** on states both readings identify. -/
theorem not_respects_first : ¬ MutuallyRespect swapSystem (fun _ => ()) idleSystem Prod.fst := by
  rintro ⟨_, respects⟩
  have after := respects (true, false) (true, true) (swap_alone _ _) ((first_alone _ _).mpr rfl)
    () trivial () trivial trivial trivial
  have bits : (false : Bool) = true := (first_alone _ _).mp after
  cases bits

/-- **So the memories do not compose.** -/
theorem first_does_not_compose :
    ¬ ∀ w v : Bool × Bool,
      Bisimilar (swapSystem.sum idleSystem) (observePair (fun _ => ()) Prod.fst) w v ↔
        Bisimilar swapSystem (fun _ => ()) w v ∧ Bisimilar idleSystem Prod.fst w v :=
  fun composes => not_respects_first (sum_memory_iff.mp composes)

/-! ## The edit criterion is a failure of respect -/

section EditCriterion

open scoped Classical
open StoredBinders
open Mettapedia.OSLF.Binding.Nominal.Controls (lamSig star)

variable {S : Signature} [DecidableEq S.Srt] {s : S.Srt}

/-- Adding declarations, as a feature of its own. -/
def addSystem (S : Signature) (s : S.Srt) : Labelled (Store S s) (Raw S s) Unit where
  offers _ _ := True
  accepts _ _ _ := True
  next store x _ _ _ := x ::ₘ store

/-- Removing declarations under a policy, as a feature of its own. -/
noncomputable def removeSystem (S : Signature) [DecidableEq S.Srt] (s : S.Srt) (r : Removal) :
    Labelled (Store S s) (Raw S s) Unit where
  offers _ _ := True
  accepts _ _ _ := True
  next store x _ _ _ := apply r (.remove x) store

/-- **Adding, with quotation by alpha-class, remembers exactly the alpha-classes.** -/
theorem add_memory (a b : Store S s) :
    Bisimilar (addSystem S s) (quote .nominal) a b ↔ classes a = classes b := by
  constructor
  · exact fun related => (bisimilar_isBisimulation _ _).observe_eq related
  · intro same
    refine ⟨fun x y => classes x = classes y,
      { observe_eq := id
        offers_eq := fun _ => rfl
        accepts_eq := fun _ => rfl
        next_rel := fun {x y} related l _ _ _ => ?_ },
      same⟩
    change (l ::ₘ x).map Alpha.mk = (l ::ₘ y).map Alpha.mk
    rw [Multiset.map_cons, Multiset.map_cons]
    exact congrArg (Alpha.mk l ::ₘ ·) related

/-- **Removal alone, unobserved, identifies every two stores.** -/
theorem remove_alone (r : Removal) (a b : Store S s) : Bisimilar (removeSystem S s r) (fun _ => ()) a b :=
  ⟨fun _ _ => True,
    { observe_eq := fun _ => rfl
      offers_eq := fun _ => rfl
      accepts_eq := fun _ => rfl
      next_rel := fun _ _ _ _ _ => trivial },
    trivial⟩

/-- **Removal by alpha-class respects the alpha memory.** -/
theorem nominalRemoval_respects :
    MutuallyRespect (addSystem S s) (quote .nominal) (removeSystem S s .nominal) (fun _ => ()) := by
  refine ⟨fun a b first _ x _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ => remove_alone _ _ _⟩
  have same := (add_memory a b).mp first
  apply (add_memory _ _).mpr
  change classes (eraseClass a x) = classes (eraseClass b x)
  rw [classes_eraseClass, classes_eraseClass, same]

/-- **So adding and removal by class compose**: their joint memory is the alpha-classes. -/
theorem nominalRemoval_composes (a b : Store S s) :
    Bisimilar ((addSystem S s).sum (removeSystem S s .nominal))
        (observePair (quote .nominal) (fun _ => ())) a b ↔ classes a = classes b :=
  (sum_memory_iff.mpr nominalRemoval_respects a b).trans
    ⟨fun both => (add_memory a b).mp both.1, fun same => ⟨(add_memory a b).mpr same, remove_alone _ _ _⟩⟩

/-- **Literal removal does not respect the alpha memory**: `{λ0.0}` and `{λ1.1}` have the same
alpha-classes, and literally removing `λ1.1` separates them. -/
theorem literalRemoval_not_respects :
    ¬ MutuallyRespect (addSystem lamSig star) (quote .nominal) (removeSystem lamSig star .literal)
      (fun _ => ()) := by
  rintro ⟨respects, _⟩
  have classesEqual : classes ({ident 0} : Store lamSig star) = classes {ident 1} := by
    simp [classes, Alpha.mk_eq_mk.mpr ident_alpha]
  have after := respects {ident 0} {ident 1} ((add_memory _ _).mpr classesEqual)
    (remove_alone _ _ _) (ident 1) trivial () trivial trivial trivial
  have separated := (add_memory _ _).mp after
  have kept : ({ident 0} : Store lamSig star).erase (ident 1) = {ident 0} :=
    Multiset.erase_of_notMem (by simpa using ident_ne.symm)
  change classes (({ident 0} : Store lamSig star).erase (ident 1)) =
    classes (({ident 1} : Store lamSig star).erase (ident 1)) at separated
  rw [kept, Multiset.erase_singleton] at separated
  simp [classes] at separated

/-- **So adding and literal removal do not compose.** -/
theorem literalRemoval_does_not_compose :
    ¬ ∀ a b : Store lamSig star,
      Bisimilar ((addSystem lamSig star).sum (removeSystem lamSig star .literal))
          (observePair (quote .nominal) (fun _ => ())) a b ↔
        Bisimilar (addSystem lamSig star) (quote .nominal) a b ∧
          Bisimilar (removeSystem lamSig star .literal) (fun _ => ()) a b :=
  fun composes => literalRemoval_not_respects (sum_memory_iff.mp composes)

end EditCriterion

/-! ## Capacity: how many agents two niches need

An agent with memory states `V` serves a consumer when some memory into `V` keeps what it observes
(`NicheCapacity.Serves`).

* **Shared updates.**  Of a still pair of bits, one bit serves the consumer of the first bit and one bit
  the consumer of the second, but no one bit serves both (`one_bit_plurality`).
* **Interference.**  Once another niche may swap the bits, no one bit serves the consumer of the first
  bit: its specialist must keep both bits (`swap_specialist_needs_both`, `swap_specialist_two_bits`).
* **Respect.**  The consumer of the number of true bits is served by its three values whether or not the
  bits may be swapped (`count_served_under_swap`), since the swap preserves the count
  (`respects_count`).
-/

section Capacity

open Mettapedia.GSLT.Scope.NicheCapacity

theorem idle_keeps_first : KeepsObservables idleSystem Prod.fst Prod.fst where
  observe_factors := ⟨id, fun _ => rfl⟩
  offers_factors := ⟨fun _ => idleSystem.offers (false, false), fun _ => rfl⟩
  accepts_factors := ⟨fun _ => idleSystem.accepts (false, false), fun _ => rfl⟩
  next_respects := fun _ l => l.elim

theorem idle_keeps_second : KeepsObservables idleSystem Prod.snd Prod.snd where
  observe_factors := ⟨id, fun _ => rfl⟩
  offers_factors := ⟨fun _ => idleSystem.offers (false, false), fun _ => rfl⟩
  accepts_factors := ⟨fun _ => idleSystem.accepts (false, false), fun _ => rfl⟩
  next_respects := fun _ l => l.elim

/-- **No one bit serves both consumers of a still pair of bits.** -/
theorem one_bit_not_both : ¬ Serves idleSystem (observePair Prod.fst Prod.snd) Bool := by
  rintro ⟨memory, keeps⟩
  have injective : Function.Injective memory := fun w v same => by
    have both := keeps.observe_factors.constantOnFibers w v same
    exact Prod.ext (congrArg Prod.fst both) (congrArg Prod.snd both)
  exact absurd (Fintype.card_le_of_injective memory injective) (by simp)

/-- **Plurality at one bit**: no one-bit agent serves both consumers; two one-bit specialists do. -/
theorem one_bit_plurality :
    ¬ Serves idleSystem (observePair Prod.fst Prod.snd) Bool ∧ Serves idleSystem Prod.fst Bool ∧
      Serves idleSystem Prod.snd Bool :=
  ⟨one_bit_not_both, ⟨_, idle_keeps_first⟩, ⟨_, idle_keeps_second⟩⟩

/-- **Interference**: once the bits may be swapped, no one bit serves the consumer of the first bit. -/
theorem swap_specialist_needs_both : ¬ Serves (swapSystem.sum idleSystem) Prod.fst Bool := by
  rintro ⟨memory, keeps⟩
  have injective : Function.Injective memory := fun w v same =>
    (swap_and_first w v).mp (specialist_mixed idleSystem (Quotient.exact (kernel_le_bisimilar keeps same)))
  exact absurd (Fintype.card_le_of_injective memory injective) (by simp)

/-- Both bits serve it. -/
theorem swap_specialist_two_bits : Serves (swapSystem.sum idleSystem) Prod.fst (Bool × Bool) :=
  ⟨id,
    { observe_factors := ⟨Prod.fst, fun _ => rfl⟩
      offers_factors := ⟨(swapSystem.sum idleSystem).offers, fun _ => rfl⟩
      accepts_factors := ⟨(swapSystem.sum idleSystem).accepts, fun _ => rfl⟩
      next_respects := fun same _ _ _ _ _ _ => by subst same; rfl }⟩

/-- The number of true bits, as one of three values. -/
def countValue (w : Bool × Bool) : Fin 3 :=
  ⟨countBits w, by
    have := Bool.toNat_le w.1
    have := Bool.toNat_le w.2
    unfold countBits
    omega⟩

/-- **Respect**: three values serve the consumer of the number of true bits, though the bits may be
swapped. -/
theorem count_served_under_swap : Serves (swapSystem.sum idleSystem) countBits (Fin 3) := by
  refine ⟨countValue,
    { observe_factors := ⟨fun c => c.val, fun _ => rfl⟩
      offers_factors := ⟨fun _ => (swapSystem.sum idleSystem).offers (false, false), fun _ => rfl⟩
      accepts_factors := ⟨fun _ => (swapSystem.sum idleSystem).accepts (false, false), fun _ => rfl⟩
      next_respects := ?_ }⟩
  intro w w' same l offered offered' r accepted accepted'
  rcases l with u | e
  · rcases r with x | x
    · apply Fin.ext
      have counts := congrArg Fin.val same
      change countBits (w.2, w.1) = countBits (w'.2, w'.1)
      simp only [countValue, countBits] at counts ⊢
      omega
    · exact False.elim accepted
  · exact e.elim

end Capacity

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.JointMemory
