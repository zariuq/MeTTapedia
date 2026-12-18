module

public import Mettapedia.Logic.WorldModel.EqualityExperiments
public import Mettapedia.TypeTheory.BubbleCredalCapacity

/-!
# The cost of learning a strict interpretation of the named base types

The observer probes a *fixed hidden congruence* at a permitted pair
of closed base types. This is different from checking derivability in
the declared bubble. No procedure for deciding arbitrary congruences
is assumed. Context assumptions are themselves typed equations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.BubbleEqualityExperiments

open Mettapedia.Logic.TheoryModel Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.Logic.WorldModel PositiveQueryCost EqualityExperiments
open Mettapedia.Logic.HOL Embedding.SimpleSliceOfDependent
open BubbleConversion BubbleWeakness BubbleCatalogueCapacity Set

variable {A : Type*} (T : Tests ℕ)

def compareAt (i j : ℕ) : Formula := (.base i, .base j)

theorem typed (i j : ℕ) :
    HasType [] (compareAt i j).1 .univ ∧ HasType [] (compareAt i j).2 .univ :=
  ⟨.base i, .base j⟩

def declarations : Set Formula :=
  {p | ∃ i j, T.given i j ∧ compareAt i j = p}

def groundRules (x y : Term) := (x,y) ∈ declarations T

def target := compareAt T.start T.goal

def colour (c : ℕ → A) : Term → A
  | .base i => c i
  | _ => c 0

def kernel (c : ℕ → A) : Model where
  rel a b := colour c a = colour c b
  equivalence := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  compatible := by
    intro x y step
    cases step with
    | root h => exact h
    | _ => rfl

theorem legal_model (c : ℕ → A) :
    kernel c ∈ models strictSat (declarations T) ↔ T.legal c := by
  constructor
  · intro admits i j given
    exact admits (show compareAt i j ∈ declarations T from ⟨i,j,given,rfl⟩)
  rintro ok _ ⟨i,j,given,rfl⟩
  exact ok i j given

open scoped Classical

noncomputable def read (m : Model) (i : ℕ) : Bool :=
  decide (strictSat m (compareAt (T.ask i).1 (T.ask i).2))

def learns (catalogue : Set Model) (n : ℕ) :=
  feasible (catalogue ∩ models strictSat (declarations T))
    (fun m => strictSat m (target T)) (read T) T.allowed n

def colours (A : Type*) : Set Model := range (kernel (A := A))

theorem same_probes [DecidableEq A] (c : ℕ → A) :
    read T (kernel c) = T.reply c := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [read,Tests.reply,decide_eq_true_iff]
  rfl

theorem restricted_iff (A : Type*) [DecidableEq A] (n : ℕ) :
    learns T (colours A) n ↔ T.success A n := by
  constructor
  · rintro ⟨d,works⟩
    refine ⟨d,?_⟩
    intro c ok
    have result := works _ ⟨⟨c,rfl⟩,(legal_model T c).mpr ok⟩
    rw [same_probes] at result
    exact result
  rintro ⟨d,works⟩
  refine ⟨d,?_⟩
  rintro _ ⟨⟨c,rfl⟩,ok⟩
  rw [same_probes]
  exact works c ((legal_model T c).mp ok)

theorem binary (n : ℕ) :
    learns T (colours Bool) n ↔ T.layer n T.goal :=
  (restricted_iff ..).trans Tests.binary_iff

theorem on_free {m : Model} (ok : m ∈ models strictSat (declarations T)) {i j : ℕ}
    (h : T.free i j) : strictSat m (compareAt i j) := by
  induction h with
  | rel i j e => exact ok (show compareAt i j ∈ declarations T from ⟨i,j,e,rfl⟩)
  | refl => exact m.equivalence.refl _
  | symm _ _ _ ih => exact m.equivalence.symm ih
  | trans _ y _ _ _ l r => exact m.equivalence.trans (y := .base y) l r

theorem converted_iff :
    Convertible (groundRules T) (target T).1 (target T).2 ↔ T.free T.start T.goal := by
  rw [convertible_iff_entails]
  constructor
  · intro test
    have here := (legal_model T (T.cut 0)).mpr (Tests.cut_legal T 0)
    have bit : T.cut 0 T.start = T.cut 0 T.goal := test here
    have eq : T.cut 0 T.start = true := decide_eq_true (Tests.at_start T 0)
    exact of_decide_eq_true (bit.symm.trans eq)
  exact fun eq _ ok => on_free T ok eq

theorem subcatalogue {D C : Set Model} {n : ℕ} (le : D ⊆ C) (ok : learns T C n) :
    learns T D n := by
  obtain ⟨d,h⟩ := ok
  exact ⟨d,fun _ m => h _ ⟨le m.1,m.2⟩⟩

theorem direct_test {i : ℕ} (allowed : i ∈ T.allowed)
    (test : ∀ m ∈ models strictSat (declarations T), read T m i = true ↔ strictSat m (target T))
    (n : ℕ) : learns T univ (n+1) := by
  refine ⟨.query i (.answer false) (.answer true),?_⟩
  intro m h
  have asGoal := test m h.2
  simp [asked,DecisionTree.trace,DecisionTree.run,allowed,asGoal]

/-- With no bound on the number of equivalence classes, direct
    comparison modulo the declared equalities is both necessary and
    sufficient as soon as one probe is affordable. -/
theorem unrestricted (n : ℕ) :
    learns T univ (n+1) ↔ T.layer 1 T.goal := by
  constructor
  · intro test
    have tern := (restricted_iff T (Fin 3) (n+1)).mp (subcatalogue T (Set.subset_univ _) test)
    exact (Tests.ternary_iff (x := (0 : Fin 3)) (y := 1) (z := 2)
      (by decide) (by decide) (by decide)).mp tern
  rintro ⟨u,v,before,step,after⟩
  have first : T.free T.start u := before
  rcases step with rfl|⟨i,here,both⟩
  · have eq : T.free T.start T.goal := .trans _ _ _ first after
    exact ⟨.answer true,fun m h => ⟨⟨fun _ => on_free T h.2 eq,fun _ => rfl⟩,
      Nat.zero_le _,by simp [asked,DecisionTree.trace]⟩⟩
  apply direct_test T here _ n
  intro m ok
  have a : m.rel (.base T.start) (.base u) := on_free T ok first
  have b : m.rel (.base v) (.base T.goal) := on_free T ok after
  have through : strictSat m (compareAt u v) ↔ strictSat m (target T) :=
    ⟨fun h => m.equivalence.trans a (m.equivalence.trans h b),
    fun h => m.equivalence.trans (m.equivalence.symm a)
      (m.equivalence.trans h (m.equivalence.symm b))⟩
  rw [read,decide_eq_true_iff]
  rcases both with e|e
  · rw [e]
    exact through
  rw [e]
  exact (Iff.intro (fun h => m.equivalence.symm h) (fun h => m.equivalence.symm h)).trans through

theorem free_iff :
    learns T univ 0 ↔ Convertible (groundRules T) (target T).1 (target T).2 := by
  rw [converted_iff]
  constructor
  · intro test
    exact (binary T 0).mp (subcatalogue T (Set.subset_univ _) test)
  exact fun eq => ⟨.answer true,fun m h => ⟨⟨fun _ => on_free T h.2 eq,fun _ => rfl⟩,
    le_rfl,by simp [asked,DecisionTree.trace]⟩⟩

theorem example_line (k r n : ℕ) :
    (learns (Corridor.line k r) (colours Bool) n ↔ r ≤ n) ∧
    (learns (Corridor.line k r) univ (n+1) ↔ r ≤ 1) :=
  ⟨(restricted_iff ..).trans Corridor.binary,
    (unrestricted ..).trans (Tests.binary_iff.symm.trans Corridor.binary)⟩

end Mettapedia.TypeTheory.BubbleEqualityExperiments
