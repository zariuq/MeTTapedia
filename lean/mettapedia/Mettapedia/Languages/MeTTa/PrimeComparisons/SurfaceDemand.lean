module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLiveRevision
public import Mettapedia.GSLT.Dynamics.DemandAgreement

/-!
# Sharing and the three observations of a pair

Observe either the bag with all occurrences, its support, or just a
claim that the two uses agree. An equality witness requires an actual
answer. None of these observations is an implementation of another
language's evaluation strategy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.SurfaceDemand

open Mettapedia.GSLT.Dynamics.DemandAgreement
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration SourceLanguage.ExampleLiveRevision

def encode (p : MClosed × MClosed) := pairOf p.1 p.2

theorem encode_injective : Function.Injective encode := by
  intro x y same
  obtain ⟨left,right⟩ := pairOf_inj same
  exact Prod.ext left right

variable (xs : List MClosed)

theorem shared : diagBag xs = (sharedPair (xs : Multiset MClosed)).map encode := by
  induction xs with
  | nil => simp [diagBag, sharedPair]
  | cons x xs ih =>
    rw [diagBag, ih, sharedPair, sharedPair]
    simp only [← Multiset.cons_coe, Multiset.cons_bind, Multiset.map_add, Multiset.map_singleton]
    rfl

theorem row (x : MClosed) :
    rowBag x xs = ((xs : Multiset MClosed).bind (fun y => {(x,y)})).map encode := by
  induction xs with
  | nil => simp [rowBag]
  | cons y ys ih =>
    rw [rowBag, ih]
    simp only [← Multiset.cons_coe, Multiset.cons_bind, Multiset.map_add, Multiset.map_singleton]
    rfl

theorem independent (ys : List MClosed) :
    prodBag xs ys = ((ys : Multiset MClosed).bind
      fun x => (xs : Multiset MClosed).bind (fun y => {(x,y)})).map encode := by
  induction ys with
  | nil => simp [prodBag]
  | cons y ys ih =>
    rw [prodBag, ih, row]
    simp only [← Multiset.cons_coe, Multiset.cons_bind, Multiset.map_add]

theorem fresh :
    prodBag xs xs = (resampledPair (xs : Multiset MClosed)).map encode :=
  independent xs xs

def answers (xs : List MClosed) (mode : String) :=
  SharedWorld.Outcomes D (Pat (bagBody xs)) supply (start mode)

def support (bag : Multiset (Set MClosed)) : Set (Set MClosed) := {q | q ∈ bag}

theorem exact_bag :
    answers xs "Share" = answers xs "Fresh" ↔ xs.length ≤ 1 := by
  rw [answers, answers, share_bag, fresh_bag, Set.singleton_eq_singleton_iff, shared, fresh,
    (Multiset.map_injective encode_injective).eq_iff, sharedPair_eq_resampledPair_iff]
  rfl

theorem same_support :
    support '' answers xs "Share" = support '' answers xs "Fresh" ↔
      ∀ g ∈ xs, ∀ h ∈ xs, g = h := by
  rw [answers, answers, share_bag, fresh_bag, Set.image_singleton, Set.image_singleton,
    Set.singleton_eq_singleton_iff]
  constructor
  · intro same
    apply (prodBag_usesEqual_iff xs).mp
    intro q hq
    have mem : q ∈ support (prodBag xs xs) := hq
    rw [← same] at mem
    exact diagBag_usesEqual xs q mem
  · intro all
    ext q
    change q ∈ diagBag xs ↔ q ∈ prodBag xs xs
    rw [mem_diagBag, mem_prodBag]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,x,hx,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      rw [all x hx y hy]
      exact ⟨y,hy,rfl⟩

/-- A nonempty diagonal outcome is stronger than a universal
statement about all its possible answers. -/
def ReturnsEqual (bag : Multiset (Set MClosed)) : Prop := bag ≠ 0 ∧ UsesEqual bag

theorem returns_equal :
    (∀ result ∈ answers xs "Fresh", ReturnsEqual result) ↔
      ∃! x, x ∈ xs := by
  rw [answers, fresh_bag, Set.forall_mem_singleton]
  constructor
  · rintro ⟨present,eq⟩
    obtain ⟨q,hq⟩ := Multiset.exists_mem_of_ne_zero present
    obtain ⟨x,hx,_⟩ := mem_prodBag.mp hq
    exact ⟨x,hx,fun y hy => (prodBag_usesEqual_iff xs).mp eq y hy x hx⟩
  · rintro ⟨x,hx,unique⟩
    have produced : pairOf x x ∈ prodBag xs xs := mem_prodBag.mpr ⟨x,hx,x,hx,rfl⟩
    exact ⟨fun h => by simp [h] at produced, (prodBag_usesEqual_iff xs).mpr
      (fun a ha b hb => (unique a ha).trans (unique b hb).symm)⟩

section Witnesses

open scoped Classical

/-- An abstract ordinal for each occurrence, not a reconstruction of
the order in which the answers were obtained. -/
noncomputable def Copies (q : Set MClosed) (b : Multiset (Set MClosed)) :=
  Fin (b.count q)

theorem fibre_equivalence (a b : Multiset (Set MClosed)) :
    (∀ q, Nonempty (Copies q a ≃ Copies q b)) ↔ a = b := by
  constructor
  · intro equiv
    ext q
    obtain ⟨e⟩ := equiv q
    simpa [Copies] using Fintype.card_congr
      (show Fin (a.count q) ≃ Fin (b.count q) from e)
  · rintro rfl q
    exact ⟨Equiv.refl _⟩

theorem every_fibre :
    (∀ a ∈ answers xs "Share", ∀ b ∈ answers xs "Fresh",
      ∀ q, Nonempty (Copies q a ≃ Copies q b)) ↔ xs.length ≤ 1 := by
  simp only [← exact_bag, answers, share_bag, fresh_bag, Set.forall_mem_singleton,
    Set.singleton_eq_singleton_iff, fibre_equivalence]

theorem duplicate (x : MClosed) :
    support '' answers [x,x] "Share" = support '' answers [x,x] "Fresh" ∧
    (∀ b ∈ answers [x,x] "Fresh", ReturnsEqual b) ∧
    ¬ ∀ a ∈ answers [x,x] "Share", ∀ b ∈ answers [x,x] "Fresh",
      ∀ q, Nonempty (Copies q a ≃ Copies q b) := by
  rw [same_support, returns_equal, every_fibre]
  simp

theorem empty :
    (∀ b ∈ answers [] "Fresh", UsesEqual b) ∧
    ¬ ∀ b ∈ answers [] "Fresh", ReturnsEqual b := by
  rw [returns_equal]
  simp [answers, fresh_bag, prodBag, UsesEqual]

end Witnesses

end Mettapedia.Languages.MeTTa.PrimeComparisons.SurfaceDemand
