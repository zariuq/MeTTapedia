module

public import Mettapedia.OSLF.Syntax.NominalControls
public import Mettapedia.GSLT.Scope.LabelledBisimulation

/-!
# Comparison: renaming, quotation and revision of stored declarations with binders

One store holds declarations with binders, raw terms of one sort of a binding signature, with
multiplicity. Every design adds declarations the same way, and answers a **use** (a query) by
counting the stored declarations alpha-equivalent to it. A design fixes how two further operations
compare a stored declaration with a given one:

* **quotation** returns the stored declarations literally, as spelled, or as alpha-classes (which
  can be given as native terms, `Raw.alphaQuotientEquiv`);
* **removal** deletes one copy of the literally equal declaration, or of some declaration
  alpha-equivalent to the given one.

For every binding signature, the exact memory of each design is its bisimilarity, the coarsest
abstraction keeping the observations (`LabelledBisimulation.factors_through_bisimilarity`):

| quotation \ removal | by alpha-class | literal |
|---|---|---|
| alpha-classes | the alpha-classes (`nominal_memory`) | the stored spellings (`literalRemoval_memory`) |
| literal | the stored spellings (`literalQuotation_memory`) | the stored spellings |

So, at a sort with two distinct alpha-equivalent terms, **renaming a stored declaration is
unobservable exactly when both operations compare by alpha-class** (`renaming_invisible_iff`); the
λ-calculus signature has such terms (`lam_renamable`). The nominal case is proved by a morphism of
labelled systems onto the system of alpha-classes (`projection_morphism`), which preserves and
reflects bisimilarity; the observational quotient of the nominal design is the bag of alpha-classes
(`nominalQuotientEquiv`), and the two systems are equivalent presentations
(`nominal_presentations_equivalent`).

The identity declaration, spelled `λ0.0` and `λ1.1`, tests the two criteria for the alpha reading
separately:

* **one premise**: the alpha reading identifies two declarations exactly when a store holding one
  of them alone answers a use of the other (`one_premise`), so uses after any additions are
  determined by the alpha-classes (`additions_respect_classes`, `uses_eq_count`);
* **revision**: with literal removal, one revision between two uses separates the two spellings
  (`literal_revision_between_uses`), while removal by alpha-class does not
  (`nominal_revision_between_uses`). Literal removal may need more than one revision: the stores
  `{λ0.0, λ1.1}` and `{λ1.1, λ1.1}` agree on their alpha-classes after one literal removal of `λ1.1`
  and differ after two (`two_revisions_needed`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StoredBinders

open scoped Classical
open Mettapedia.OSLF.Binding.Nominal
open Mettapedia.GSLT.Scope.LabelledBisimulation
open Mettapedia.OSLF.Binding (Signature)

section General

variable {S : Signature} [DecidableEq S.Srt] {s : S.Srt}

/-- A store of declarations with binders, with multiplicity. -/
abbrev Store (S : Signature) (s : S.Srt) : Type := Multiset (Raw S s)

/-- The alpha-classes of a store. -/
def classes (x : Store S s) : Multiset (Alpha S s) := x.map Alpha.mk

/-- How quotation reads stored declarations. -/
inductive Quotation where
  | literal
  | nominal
  deriving DecidableEq

/-- How removal compares a stored declaration with the given one. -/
inductive Removal where
  | literal
  | nominal
  deriving DecidableEq

/-- A design of the store. -/
structure Design where
  quotation : Quotation
  removal : Removal

/-- Operations that revise the store. -/
inductive Op (S : Signature) (s : S.Srt) where
  | add (x : Raw S s)
  | remove (x : Raw S s)

/-- Remove one copy of some stored declaration alpha-equivalent to `x`, if there is one. -/
noncomputable def eraseClass (store : Store S s) (x : Raw S s) : Store S s :=
  if h : ∃ y ∈ store, AlphaEq y x then store.erase (Classical.choose h) else store

/-- The effect of an operation under a removal policy. -/
noncomputable def apply : Removal → Op S s → Store S s → Store S s
  | _, .add x, store => x ::ₘ store
  | .literal, .remove x, store => store.erase x
  | .nominal, .remove x, store => eraseClass store x

/-- The labelled system of a removal policy: every operation is offered, with one response. -/
noncomputable def system (S : Signature) [DecidableEq S.Srt] (s : S.Srt) (r : Removal) :
    Labelled (Store S s) (Op S s) Unit where
  offers _ _ := True
  accepts _ _ _ := True
  next store l _ _ _ := apply r l store

/-- What quotation returns. -/
def Quoted (S : Signature) [DecidableEq S.Srt] (s : S.Srt) : Quotation → Type
  | .literal => Store S s
  | .nominal => Multiset (Alpha S s)

/-- Quotation of the whole store. -/
def quote : (q : Quotation) → Store S s → Quoted S s q
  | .literal, store => store
  | .nominal, store => classes store

/-- The behavioural equivalence of a design. -/
def Equivalent (S : Signature) [DecidableEq S.Srt] (s : S.Srt) (d : Design) :
    Store S s → Store S s → Prop :=
  Bisimilar (system S s d.removal) (quote d.quotation)

/-- A use: the number of stored declarations alpha-equivalent to the query. -/
noncomputable def uses (store : Store S s) (q : Raw S s) : ℕ := (store.filter fun y => AlphaEq y q).card

/-! ### Uses and additions see only alpha-classes -/

/-- **Uses are determined by the alpha-classes.** -/
theorem uses_eq_count (store : Store S s) (q : Raw S s) :
    uses store q = (classes store).count (Alpha.mk q) := by
  rw [uses, classes, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun y _ =>
    ⟨fun h => (Alpha.mk_eq_mk.mpr h).symm, fun h => Alpha.mk_eq_mk.mp h.symm⟩)

theorem uses_singleton (x q : Raw S s) : uses {x} q = if AlphaEq x q then 1 else 0 := by
  unfold uses
  rw [Multiset.filter_singleton]
  split <;> rfl

/-- **The one-premise criterion holds for uses**: the alpha reading identifies two declarations
exactly when a store holding one of them alone answers a use of the other. -/
theorem one_premise (x y : Raw S s) : Alpha.mk x = Alpha.mk y ↔ uses {x} y = 1 := by
  rw [uses_singleton, Alpha.mk_eq_mk]
  by_cases h : AlphaEq x y <;> simp [h]

/-- **One premise, for additions**: adding alpha-equivalent declarations to stores with the same
alpha-classes gives stores with the same alpha-classes. -/
theorem additions_respect_classes {a b : Store S s} {x y : Raw S s} (same : classes a = classes b)
    (renamed : AlphaEq x y) : classes (x ::ₘ a) = classes (y ::ₘ b) := by
  simp only [classes, Multiset.map_cons] at same ⊢
  rw [same, Alpha.mk_eq_mk.mpr renamed]

/-- Removal by alpha-class acts on alpha-classes. -/
theorem classes_eraseClass (store : Store S s) (x : Raw S s) :
    classes (eraseClass store x) = (classes store).erase (Alpha.mk x) := by
  unfold eraseClass classes
  split
  · rename_i found
    rw [Multiset.map_erase_of_mem _ _ (Classical.choose_spec found).1,
      Alpha.mk_eq_mk.mpr (Classical.choose_spec found).2]
  · rename_i none
    rw [Multiset.erase_of_notMem]
    intro mem
    obtain ⟨y, stored, same⟩ := Multiset.mem_map.mp mem
    exact none ⟨y, stored, Alpha.mk_eq_mk.mp same⟩

/-! ### The nominal design: a morphism onto alpha-classes -/

/-- An operation on alpha-classes. -/
noncomputable def classApply : Op S s → Multiset (Alpha S s) → Multiset (Alpha S s)
  | .add x, c => Alpha.mk x ::ₘ c
  | .remove x, c => c.erase (Alpha.mk x)

/-- The labelled system of alpha-classes. -/
noncomputable def classSystem (S : Signature) [DecidableEq S.Srt] (s : S.Srt) :
    Labelled (Multiset (Alpha S s)) (Op S s) Unit where
  offers _ _ := True
  accepts _ _ _ := True
  next c l _ _ _ := classApply l c

theorem classes_apply (l : Op S s) (store : Store S s) :
    classes (apply .nominal l store) = classApply l (classes store) := by
  cases l with
  | add x => simp [apply, classApply, classes]
  | remove x => exact classes_eraseClass store x

/-- **Taking alpha-classes is a morphism of labelled systems** from the nominal design. -/
theorem projection_morphism :
    Morphism (system S s .nominal) (quote .nominal) (classSystem S s)
      (fun c : Multiset (Alpha S s) => c) classes where
  observe_eq _ := rfl
  offers_eq _ := rfl
  accepts_eq _ := rfl
  next_eq store l _ _ _ := classes_apply l store

/-- The system of alpha-classes distinguishes all its states. -/
theorem classSystem_bisimilar_iff {c c' : Multiset (Alpha S s)} :
    Bisimilar (classSystem S s) (fun c : Multiset (Alpha S s) => c) c c' ↔ c = c' := by
  refine ⟨fun related => (bisimilar_isBisimulation _ _).observe_eq related, ?_⟩
  rintro rfl
  exact ⟨Eq, eq_isBisimulation _ _, rfl⟩

/-- **The nominal design remembers exactly the alpha-classes.** -/
theorem nominal_memory (a b : Store S s) :
    Equivalent S s ⟨.nominal, .nominal⟩ a b ↔ classes a = classes b :=
  projection_morphism.bisimilar_iff.trans classSystem_bisimilar_iff

/-- **The observational quotient of the nominal design is the bag of alpha-classes.** -/
noncomputable def nominalQuotientEquiv :
    Observational (system S s .nominal) (quote .nominal) ≃ Multiset (Alpha S s) :=
  Equiv.ofBijective (Quotient.lift classes fun a b related => (nominal_memory a b).mp related)
    ⟨fun q q' same => by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      obtain ⟨b, rfl⟩ := Quotient.exists_rep q'
      exact Quotient.sound ((nominal_memory a b).mpr same),
     fun c => ⟨Quotient.mk _ (c.map Quotient.out), by
      change classes (c.map Quotient.out) = c
      simp [classes, Multiset.map_map]⟩⟩

theorem nominalQuotientEquiv_mk (store : Store S s) :
    nominalQuotientEquiv (Quotient.mk _ store) = classes store := rfl

/-- Every bag of alpha-classes is the classes of some store. -/
theorem classes_surjective : Function.Surjective (classes : Store S s → Multiset (Alpha S s)) :=
  fun c => ⟨c.map Quotient.out, by simp [classes, Multiset.map_map]⟩

/-- **The nominal store and the store of alpha-classes present the same language.** -/
theorem nominal_presentations_equivalent :
    PresentationsEquivalent (system S s .nominal) (quote .nominal) (classSystem S s)
      (fun c : Multiset (Alpha S s) => c) :=
  projection_morphism.presentationsEquivalent classes_surjective

/-! ### Literal designs remember the spellings -/

/-- **Literal quotation remembers the stored spellings.** -/
theorem literalQuotation_memory (r : Removal) (a b : Store S s) :
    Equivalent S s ⟨.literal, r⟩ a b ↔ a = b := by
  refine ⟨fun related => (bisimilar_isBisimulation _ _).observe_eq related, ?_⟩
  rintro rfl
  exact ⟨Eq, eq_isBisimulation _ _, rfl⟩

/-- Apply operations in order. -/
noncomputable def run (r : Removal) : List (Op S s) → Store S s → Store S s
  | [], store => store
  | l :: ls, store => run r ls (apply r l store)

theorem bisimilar_run {r : Removal} {q : Quotation} {a b : Store S s}
    (related : Bisimilar (system S s r) (quote q) a b) (ls : List (Op S s)) :
    Bisimilar (system S s r) (quote q) (run r ls a) (run r ls b) := by
  induction ls generalizing a b with
  | nil => exact related
  | cons l ls ih => exact ih ((bisimilar_isBisimulation _ _).next_rel related l trivial () trivial)

/-- Removing `x` literally `n` times lowers the size by the copies of `x` it finds. -/
theorem card_run_remove (x : Raw S s) (n : ℕ) (a : Store S s) :
    (run .literal (List.replicate n (.remove x)) a).card + min n (a.count x) = a.card := by
  induction n generalizing a with
  | zero => simp [run]
  | succ n ih =>
    change (run .literal (List.replicate n (.remove x)) (a.erase x)).card + _ = _
    have step := ih (a.erase x)
    by_cases h : x ∈ a
    · rw [Multiset.card_erase_of_mem h, Nat.pred_eq_sub_one, Multiset.count_erase_self] at step
      have copies := Multiset.count_pos.mpr h
      have size : 0 < a.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, h⟩
      omega
    · rw [Multiset.erase_of_notMem h] at step ⊢
      simpa [Multiset.count_eq_zero_of_notMem h] using step

/-- **Literal removal remembers the stored spellings**, even when quotation returns only
alpha-classes: removing a spelling repeatedly counts its copies. -/
theorem literalRemoval_memory (a b : Store S s) :
    Equivalent S s ⟨.nominal, .literal⟩ a b ↔ a = b := by
  refine ⟨fun related => ?_, ?_⟩
  · ext x
    have cards (n : ℕ) : (run .literal (List.replicate n (.remove x)) a).card =
        (run .literal (List.replicate n (.remove x)) b).card := by
      have same : classes (run .literal (List.replicate n (.remove x)) a) =
          classes (run .literal (List.replicate n (.remove x)) b) :=
        (bisimilar_isBisimulation _ _).observe_eq (bisimilar_run related _)
      simpa [classes] using congrArg Multiset.card same
    have before := cards 0
    have after := cards (a.count x + b.count x)
    have ca := card_run_remove x (a.count x + b.count x) a
    have cb := card_run_remove x (a.count x + b.count x) b
    simp only [List.replicate_zero, run] at before
    omega
  · rintro rfl
    exact ⟨Eq, eq_isBisimulation _ _, rfl⟩

/-! ### Renaming -/

/-- **Renaming a stored declaration is unobservable exactly in the nominal design**, at a sort with
two distinct alpha-equivalent terms. -/
theorem renaming_invisible_iff (renamable : ∃ x y : Raw S s, AlphaEq x y ∧ x ≠ y) (d : Design) :
    (∀ (store : Store S s) (x y : Raw S s), AlphaEq x y → Equivalent S s d (x ::ₘ store) (y ::ₘ store)) ↔
      d.quotation = .nominal ∧ d.removal = .nominal := by
  obtain ⟨x₀, y₀, alpha, distinct⟩ := renamable
  rcases d with ⟨quotation, removal⟩
  constructor
  · intro invisible
    have spelled := invisible 0 _ _ alpha
    have separated : ¬ ((x₀ ::ₘ 0 : Store S s) = y₀ ::ₘ 0) := fun same =>
      distinct (Multiset.singleton_inj.mp same)
    cases quotation with
    | literal => exact (separated ((literalQuotation_memory removal _ _).mp spelled)).elim
    | nominal =>
        cases removal with
        | literal => exact (separated ((literalRemoval_memory _ _).mp spelled)).elim
        | nominal => exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩ store x y renamed
    exact (nominal_memory _ _).mpr (additions_respect_classes rfl renamed)

end General

/-! ## The identity declaration in the λ-calculus signature -/

section Identity

open Mettapedia.OSLF.Binding.Nominal.Controls

/-- The identity declaration spelled with binder `n`. -/
def ident (n : ℕ) : Tm := lam n (var n)

theorem ident_alpha : AlphaEq (ident 0) (ident 1) := alpha_lam_id

theorem ident_ne : ident 0 ≠ ident 1 := by
  intro same
  have occurs := congrArg Raw.occurs same
  have zero : (ident 0).occurs = {at_ 0} := by decide
  have one : (ident 1).occurs = {at_ 1} := by decide
  rw [zero, one] at occurs
  exact absurd occurs (by decide)

/-- The λ-calculus signature has two distinct alpha-equivalent terms. -/
theorem lam_renamable : ∃ x y : Tm, AlphaEq x y ∧ x ≠ y := ⟨_, _, ident_alpha, ident_ne⟩

/-- **With literal removal, one revision between two uses separates the spellings.** -/
theorem literal_revision_between_uses :
    uses ({ident 0} : Store lamSig star) (ident 0) = uses {ident 1} (ident 0) ∧
      uses (apply .literal (.remove (ident 1)) ({ident 0} : Store lamSig star)) (ident 0) = 1 ∧
      uses (apply .literal (.remove (ident 1)) ({ident 1} : Store lamSig star)) (ident 0) = 0 := by
  have refl0 : AlphaEq (ident 0) (ident 0) := by decide
  have back : AlphaEq (ident 1) (ident 0) := by decide
  have absent : ident 1 ∉ ({ident 0} : Store lamSig star) := by simpa using ident_ne.symm
  refine ⟨by simp [uses_singleton, refl0, back], ?_, ?_⟩
  · change uses (({ident 0} : Store lamSig star).erase (ident 1)) (ident 0) = 1
    rw [Multiset.erase_of_notMem absent]
    simp [uses_singleton, refl0]
  · change uses (({ident 1} : Store lamSig star).erase (ident 1)) (ident 0) = 0
    rw [Multiset.erase_singleton]
    rfl

/-- **Removal by alpha-class does not separate them.** -/
theorem nominal_revision_between_uses :
    uses (apply .nominal (.remove (ident 1)) ({ident 0} : Store lamSig star)) (ident 0) = 0 ∧
      uses (apply .nominal (.remove (ident 1)) ({ident 1} : Store lamSig star)) (ident 0) = 0 := by
  have same : Alpha.mk (ident 0) = Alpha.mk (ident 1) := Alpha.mk_eq_mk.mpr ident_alpha
  constructor <;>
    rw [uses_eq_count, classes_apply] <;>
    simp [classApply, classes, same]

/-- **Literal removal may need two revisions**: `{λ0.0, λ1.1}` and `{λ1.1, λ1.1}` have the same
alpha-classes before and after one literal removal of `λ1.1`, and different ones after two. -/
theorem two_revisions_needed :
    let a : Store lamSig star := {ident 0, ident 1}
    let b : Store lamSig star := {ident 1, ident 1}
    let once := apply (S := lamSig) (s := star) .literal (.remove (ident 1))
    classes a = classes b ∧ classes (once a) = classes (once b) ∧
      classes (once (once a)) ≠ classes (once (once b)) := by
  intro a b once
  have same : Alpha.mk (ident 0) = Alpha.mk (ident 1) := Alpha.mk_eq_mk.mpr ident_alpha
  have first : once a = {ident 0} := by
    change (ident 0 ::ₘ {ident 1} : Store lamSig star).erase (ident 1) = _
    rw [Multiset.erase_cons_tail _ ident_ne, Multiset.erase_singleton]
    rfl
  have second : once b = {ident 1} := by
    change (ident 1 ::ₘ {ident 1} : Store lamSig star).erase (ident 1) = _
    rw [Multiset.erase_cons_head]
  have third : once {ident 0} = {ident 0} := by
    change ({ident 0} : Store lamSig star).erase (ident 1) = _
    exact Multiset.erase_of_notMem (by simpa using ident_ne.symm)
  have fourth : once {ident 1} = 0 := by
    change ({ident 1} : Store lamSig star).erase (ident 1) = _
    rw [Multiset.erase_singleton]
  refine ⟨?_, ?_, ?_⟩
  · simp [a, b, classes, same]
  · rw [first, second]
    simp [classes, same]
  · rw [first, second, third, fourth]
    simp [classes]

end Identity

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StoredBinders
