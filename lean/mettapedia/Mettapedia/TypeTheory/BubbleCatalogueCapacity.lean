module

public import Mettapedia.TypeTheory.BubbleCatalogue
public import Mettapedia.Logic.Metaphysics.UltrainfiniteShadowsCantor
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Countable
public import Mettapedia.Logic.Metaphysics.UltrainfiniteLawvere

/-!
# One conversion question, many possible contexts

Each declaration connects a fresh closed base type to one of two
anchors. The query always compares the two anchors. A catalogue must
refute spurious equations after extensions, not just at the empty
base. Finite tests, all finite prefixes, and a completed assignment
make different demands on a fixed catalogue.

This is a bound for one particular form of reasoning: retaining actual
strict congruences, filtering them by the current rules and testing
catalogue support. It is not a space lower bound on all proof systems.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.BubbleCatalogueCapacity

open Mettapedia.Logic.TheoryModel CommitmentFrontier
open Mettapedia.Logic.WorldModel Satisfaction SeparatingCatalogues
open Mettapedia.Logic.HOL Embedding.SimpleSliceOfDependent
open Mettapedia.Logic.Metaphysics.Ultrainfinite
open BubbleConversion BubbleWeakness Set

abbrev Const : Ty ℕ → Type := fun _ => Empty
abbrev Term := Expr ℕ Const
abbrev Model := Congruence ℕ Const
abbrev Stream := ℕ → Bool
abbrev Formula := Term × Term

def anchor : Bool → Term
  | false => .base 0
  | true => .base 1

def symbol (i : ℕ) : Term := .base (i + 2)

def question : Formula := (anchor false,anchor true)

def declare (S : Set ℕ) (x : Stream) : Set Formula :=
  (fun i => (symbol i,anchor (x i))) '' S

def rules (S : Set ℕ) (x : Stream) (a b : Term) := (a,b) ∈ declare S x

theorem typed (S : Set ℕ) (x : Stream) {q : Formula} (mem : q ∈ insert question (declare S x)) :
    HasType [] q.1 .univ ∧ HasType [] q.2 .univ := by
  rcases mem with rfl|⟨i,_,rfl⟩
  · exact ⟨.base _,.base _⟩
  cases h : x i <;> simp only [h] <;> exact ⟨.base _,.base _⟩

def paint (x : Stream) : Term → Bool
  | .base 0 => false
  | .base 1 => true
  | .base (i+2) => x i
  | _ => false

def witness (x : Stream) : Model where
  rel a b := paint x a = paint x b
  equivalence := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  compatible := by
    intro a b step
    cases step with
    | root h => exact h
    | _ => rfl

theorem separates (x : Stream) : ¬ strictSat (witness x) question := by
  change ¬ false = true
  decide

theorem paints (x y : Stream) (S : Set ℕ) :
    witness x ∈ models strictSat (declare S y) ↔ ∀ i ∈ S, x i = y i := by
  have point (i : ℕ) :
      strictSat (witness x) (symbol i,anchor (y i)) ↔ x i = y i := by
    change x i = paint x (anchor (y i)) ↔ _
    cases y i <;> rfl
  constructor
  · intro h i m
    exact (point i).mp (h (show (symbol i,anchor (y i)) ∈ declare S y from ⟨i,m,rfl⟩))
  rintro h _ ⟨i,m,rfl⟩
  exact (point _).mpr (h _ m)

theorem nonconversion (S : Set ℕ) (x : Stream) :
    ¬ Convertible (rules S x) question.1 question.2 := fun h =>
  separates x (convertible_iff_entails.mp h (m := witness x) ((paints x x S).mpr fun _ _ => rfl))

def correct (C : Set Model) (S : Set ℕ) :=
  ∀ x, CatalogSupports strictSat C (declare S x) question ↔
    Convertible (rules S x) question.1 question.2

theorem correct_iff (C : Set Model) (S : Set ℕ) :
    correct C S ↔ ∀ x, ∃ m ∈ C, m ∈ models strictSat (declare S x) ∧ ¬ strictSat m question := by
  constructor
  · intro test x
    by_contra! none
    exact nonconversion S x ((test x).mp (fun _ m good => none _ m good))
  intro enough x
  obtain ⟨m,mem,ok,out⟩ := enough x
  exact ⟨fun h => (out (h mem ok)).elim,fun h => (nonconversion S x h).elim⟩

open scoped Classical

/-- Only definedness in the model is used. There is no assumption
    that testing its relation on two expressions is computable. -/
noncomputable def decode (m : Model) : Stream :=
  fun i => decide (m.rel (symbol i) (anchor true))

theorem read_bit {m : Model} {S : Set ℕ} {x : Stream}
    (ok : m ∈ models strictSat (declare S x)) (out : ¬ strictSat m question)
    (i : ℕ) (mem : i ∈ S) : decode m i = x i := by
  have eq : m.rel (symbol i) (anchor (x i)) :=
    ok (show (symbol i,anchor (x i)) ∈ declare S x from ⟨i,mem,rfl⟩)
  cases v : x i
  · rw [v] at eq
    exact decide_eq_false fun h => out (m.equivalence.trans (m.equivalence.symm eq) h)
  rw [v] at eq
  exact decide_eq_true eq

theorem read_stream (x : Stream) : decode (witness x) = x :=
  funext fun i => read_bit ((paints x x univ).mpr fun _ _ => rfl) (separates x) i (mem_univ _)

theorem incompatible_assignments {x y : Stream} {m : Model} {S : Set ℕ}
    (left : m ∈ models strictSat (declare S x)) (right : m ∈ models strictSat (declare S y))
    (out : ¬ strictSat m question) (i : ℕ) (member : i ∈ S) : x i = y i :=
  (read_bit left out i member).symm.trans (read_bit right out i member)

def initial (n : ℕ) := {i : ℕ | i < n}

def padded {n : ℕ} (p : Fin n → Bool) : Stream := splice p (fun _ => false)

def finitePanel (n : ℕ) : Set Model :=
  range fun p : Fin n → Bool => witness (padded p)

theorem exact_at (n : ℕ) : correct (finitePanel n) (initial n) := by
  apply (correct_iff ..).mpr
  intro x
  refine ⟨_,⟨depth n x,rfl⟩, (paints ..).mpr ?_,separates _⟩
  exact depth_eq_depth_iff.mp (depth_splice (depth n x) _)

theorem panel_size (n : ℕ) : (finitePanel n).ncard = 2 ^ n := by
  have inv : Function.LeftInverse (depth n ∘ decode)
      (fun p : Fin n → Bool => witness (padded p)) := by
    intro p
    rw [Function.comp_apply,read_stream,padded,depth_splice]
  rw [finitePanel,ncard_range_of_injective inv.injective,Nat.card_eq_fintype_card]
  simp

theorem lower_bound {C : Set Model} (finite : C.Finite) (n : ℕ)
    (test : correct C (initial n)) : 2 ^ n ≤ C.ncard := by
  have all : Set.univ ⊆ (depth n ∘ decode) '' C := by
    intro p _
    obtain ⟨m,mem,ok,out⟩ := (correct_iff ..).mp test (padded p)
    have eq : depth n (decode m) = depth n (padded p) :=
      depth_eq_depth_iff.mpr (read_bit ok out)
    exact ⟨m,mem,eq.trans (depth_splice ..)⟩
  have eq := Set.ncard_le_ncard all (finite.image _)
  rw [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at eq
  exact eq.trans (Set.ncard_image_le (hs := finite))

def growing : Set Model := ⋃ n, finitePanel n

theorem growing_countable : growing.Countable :=
  Set.countable_iUnion fun _ => (Set.finite_range _).countable

theorem more {C D : Set Model} {S T : Set ℕ} (catalogue : C ⊆ D) (scope : T ⊆ S)
    (test : correct C S) : correct D T := by
  apply (correct_iff ..).mpr
  intro x
  obtain ⟨m,mem,ok,out⟩ := (correct_iff ..).mp test x
  exact ⟨m,catalogue mem,fun _ h => ok (Set.image_mono scope h),out⟩

theorem all_prefixes (n : ℕ) : correct growing (initial n) :=
  more (Set.subset_iUnion _ n) (Set.Subset.refl _) (exact_at n)

theorem no_fixed_finite {C : Set Model} (finite : C.Finite) :
    ¬ ∀ n, correct C (initial n) :=
  fun ok => (Nat.lt_two_pow_self (n := C.ncard)).not_ge (lower_bound finite _ (ok _))

theorem onto_streams {C : Set Model} (ok : correct C Set.univ) :
    Function.Surjective fun a : C => decode a.val := by
  intro x
  obtain ⟨m,mem,here,out⟩ := (correct_iff ..).mp ok x
  exact ⟨⟨m,mem⟩,funext fun i => read_bit here out i (mem_univ _)⟩

/-- An indefinite list of explicit test models can pass *all*
    finite tests and yet fail the completed contexts. -/
theorem no_countable {C : Set Model} (few : C.Countable) :
    ¬ correct C Set.univ := by
  intro ok
  have maps := onto_streams ok
  obtain ⟨m,_⟩ := maps (fun _ => false)
  obtain ⟨e,onto⟩ := Set.Countable.exists_surjective ⟨m.val,m.property⟩ few
  exact not_surjective_bool _ (maps.comp onto)

theorem completed : correct (range witness) Set.univ :=
  (correct_iff ..).mpr fun x => ⟨witness x,⟨x,rfl⟩,
    (paints ..).mpr (fun _ _ => rfl),separates x⟩

/-- Revision by two agents' declarations. A private entry with no
    overlapping declaration cannot force the anchors to coincide. -/
theorem overlap (S T : Set ℕ) (x y : Stream) :
    Entails strictSat (declare S x ∪ declare T y) question ↔
      ∃ i ∈ S ∩ T, x i ≠ y i := by
  constructor
  · intro test
    by_contra! same
    let z : Stream := fun i => if i ∈ S then x i else y i
    have modelsBoth : witness z ∈ models strictSat (declare S x ∪ declare T y) := by
      rw [models_union]
      refine ⟨(paints ..).mpr (fun i a => ite_eq_left a),(paints ..).mpr ?_⟩
      intro i b
      by_cases a : i ∈ S
      · exact (ite_eq_left a).trans (same i ⟨a,b⟩)
      exact ite_eq_right a
    exact separates z (test modelsBoth)
  rintro ⟨i,⟨s,t⟩,ne⟩ m inside
  rw [models_union] at inside
  exact by_contra fun out => ne ((read_bit inside.1 out i s).symm.trans (read_bit inside.2 out i t))

/-- The nonconstant query on the merged rule system. -/
theorem merged_conversion (S T : Set ℕ) (x y : Stream) :
    Convertible (fun a b => rules S x a b ∨ rules T y a b) question.1 question.2 ↔
      ∃ i ∈ S ∩ T, x i ≠ y i :=
  convertible_iff_entails.trans (overlap S T x y)

/-- Which messages suffice to answer the query after any merge
    on a specified pair of domains? The two encoders need not agree. -/
def sufficient {V W : Type*} (S T : Set ℕ) (send : Stream → V) (share : Stream → W) :=
  ∃ decide : V → W → Prop, ∀ x y, decide (send x) (share y) ↔
    Entails strictSat (declare S x ∪ declare T y) question

def remembers {V : Type*} (S : Set ℕ) (send : Stream → V) :=
  ∀ x y, send x = send y → ∀ i ∈ S, x i = y i

theorem sufficient_iff {V W : Type*} (S T : Set ℕ) (send : Stream → V) (share : Stream → W) :
    sufficient S T send share ↔ remembers (S ∩ T) send ∧ remembers (S ∩ T) share := by
  constructor
  · rintro ⟨predict,ok⟩
    have tells (x y : Stream) := (ok x y).trans (overlap S T x y)
    have self (x : Stream) : ¬ predict (send x) (share x) := by
      intro got
      obtain ⟨_,_,diff⟩ := (tells x x).mp got
      exact diff rfl
    constructor
    · intro x y same i m
      exact by_contra fun diff => self y (same ▸ (tells x y).mpr ⟨i,m,diff⟩)
    intro x y same i m
    exact by_contra fun diff => self x (same.symm ▸ (tells x y).mpr ⟨i,m,diff⟩)
  rintro ⟨left,right⟩
  refine ⟨fun u v => ∃ x y, send x = u ∧ share y = v ∧ ∃ i ∈ S ∩ T, x i ≠ y i,?_⟩
  intro x y
  rw [overlap]
  constructor
  · rintro ⟨x',y',one,two,i,m,ne⟩
    exact ⟨i,m,fun e => ne ((left x' x one i m).trans (e.trans (right y' y two i m).symm))⟩
  exact fun h => ⟨x,y,rfl,rfl,h⟩

/-- Requiring correctness also on all revisions supported on S
    does not raise the catalogue bound. Both outcomes occur whenever
    the two agents share at least one position. -/
theorem revision_iff (C : Set Model) (S : Set ℕ) :
    (∀ U ⊆ S, ∀ V ⊆ S, ∀ x y, CatalogSupports strictSat C (declare U x ∪ declare V y) question ↔
      Entails strictSat (declare U x ∪ declare V y) question) ↔ correct C S := by
  constructor
  · intro revises x
    have self := revises S (Subset.refl _) S (Subset.refl _) x x
    rw [Set.union_self] at self
    rw [convertible_iff_entails]
    exact self
  intro test U u V v x y
  refine ⟨?_,catalog_sound strictSat C⟩
  intro yes
  by_contra no
  have same := (overlap U V x y).not.mp no
  push Not at same
  let z : Stream := fun i => if i ∈ U then x i else y i
  have sub : declare U x ∪ declare V y ⊆ declare S z := by
    rintro _ (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
    · exact ⟨i,u m,by simp [z,m]⟩
    refine ⟨i,v m,?_⟩
    by_cases h : i ∈ U
    · simp [z,h,same i ⟨h,m⟩]
    simp [z,h]
  exact nonconversion S z ((test z).mp (fun _ here model => yes here (fun _ h => model (sub h))))

theorem exact_shadows {S T : Set ℕ} (n : ℕ) (I : S ∩ T = initial n) :
    sufficient S T (depth n) (depth n) := by
  rw [sufficient_iff,I]
  exact ⟨fun _ _ h => depth_eq_depth_iff.mp h,fun _ _ h => depth_eq_depth_iff.mp h⟩

theorem message_size {V : Type*} [Fintype V] {send : Stream → V} (n : ℕ)
    (test : remembers (initial n) send) : 2 ^ n ≤ Fintype.card V := by
  have inject : Function.Injective (fun p : Fin n → Bool => send (padded p)) := by
    intro x y h
    have eq := depth_eq_depth_iff.mpr (test _ _ h)
    simpa [padded,depth_splice] using eq
  simpa using Fintype.card_le_of_injective _ inject

theorem all_finite {S : Set ℕ} (finite : S.Finite) : correct growing S := by
  obtain ⟨n,bound⟩ := finite.bddAbove
  exact more (Set.Subset.refl _)
    (show S ⊆ initial (n+1) from fun _ m => Nat.lt_succ_of_le (bound m)) (all_prefixes _)

theorem completion_gap :
    (∀ S : Set ℕ, S.Finite → correct growing S) ∧ ¬ correct growing Set.univ :=
  ⟨fun _ => all_finite,no_countable growing_countable⟩

theorem disagreement (S T : Set ℕ) {i : ℕ} (s : i ∈ S) (t : i ∈ T) :
    Convertible (fun a b => rules S (fun _ => false) a b ∨ rules T (fun _ => true) a b)
      question.1 question.2 :=
  (merged_conversion ..).mpr ⟨i,⟨s,t⟩,by decide⟩

end Mettapedia.TypeTheory.BubbleCatalogueCapacity
