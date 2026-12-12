module

public import Mettapedia.GSLT.Compilation.Correctness.FiniteAssignments
public import Mettapedia.GSLT.Compilation.Correctness.FairExecution

/-!
# Finitary inferences over a filtered family of languages

Form the ambient judgments by identifying each judgment with its images.
Close them under the rules from all the stages. A derivation formed in
this order can mix premise proofs from different stages. Nevertheless,
one stage and one route already witness the answer. The argument allows
a rule to be implemented by a derived rule with the mapped premises.

The witness is a return on the compiled rule machine. Its discovery
requires a cofinal supply of visits and a way to try local instances.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FilteredJudgments

open _root_.CategoryTheory
open Mettapedia.TypeTheory.JudgmentDerivation
open Control.FilteredEvaluationSearch (Probe Cofinal)
open Control.ListedStageRoutes (StageArrow listed)
open OpenTypingSearch (Test)

variable {J : Type} [SmallCategory J]

structure Diagram (J : Type) [SmallCategory J] where
  signature : J → Signature.{0}
  layout : ∀ i, JudgmentCalls.Layout (signature i)
  map : ∀ {i j : J}, (i ⟶ j) → (signature i).Judgment → (signature j).Judgment
  id : ∀ i x, map (𝟙 i) x = x
  comp : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (x), map (f ≫ g) x = map g (map f x)
  realize : ∀ {i j : J} (f : i ⟶ j) {x} (r : (signature i).Rule x),
    (∀ p, Nonempty (Derivation (signature j) (map f ((signature i).hypothesis r p)))) →
      Nonempty (Derivation (signature j) (map f x))

/-- Mapping a primitive rule is one way of realizing it. Its target
can select or reuse positions of the source. -/
theorem byRule {S T : Signature.{0}} (F : SignatureMap S T) {x} (r : S.Rule x)
    (premises : ∀ p, Nonempty (Derivation T (F.judgment (S.hypothesis r p)))) :
    Nonempty (Derivation T (F.judgment x)) := by
  refine ⟨.node (F.rule r) fun i => ?_⟩
  exact cast (congrArg (Derivation T) (F.hypothesis r i))
    (Classical.choice (premises (F.position r i)))

namespace Diagram

variable (D : Diagram J)

abbrev At (i : J) := (D.signature i).Judgment
abbrev Holds (i : J) (x : D.At i) := Nonempty (Derivation (D.signature i) x)

theorem carry {i j : J} (f : i ⟶ j) {x : D.At i} (h : D.Holds i x) : D.Holds j (D.map f x) := by
  obtain ⟨d⟩ := h
  induction d with
  | node r _ ih => exact D.realize f r ih

inductive Along : (Σ i, D.At i) → (Σ i, D.At i) → Prop
  | image {i j : J} (f : i ⟶ j) (x : D.At i) : Along ⟨i,x⟩ ⟨j,D.map f x⟩

abbrev Object := Quot D.Along
def inject (i : J) (x : D.At i) : D.Object := Quot.mk _ ⟨i,x⟩

/-- Least closure after all judgments have been identified along the arrows. -/
inductive Derives : D.Object → Prop
  | infer (i : J) {x : D.At i} (r : (D.signature i).Rule x)
      (parents : ∀ p, Derives (D.inject i ((D.signature i).hypothesis r p))) :
      Derives (D.inject i x)

theorem introduce {i : J} {x : D.At i} (h : D.Holds i x) : D.Derives (D.inject i x) := by
  obtain ⟨d⟩ := h
  induction d with
  | node r _ ih => exact .infer i r ih

def Later (i : J) (x : D.At i) := ∃ j, ∃ f : i ⟶ j, D.Holds j (D.map f x)

variable [IsFilteredOrEmpty J]

theorem later_map {i j : J} (f : i ⟶ j) (x : D.At i) :
    D.Later i x ↔ D.Later j (D.map f x) := by
  constructor
  · rintro ⟨k,g,h⟩
    obtain ⟨m,u,v,square⟩ := IsFiltered.span f g
    exact ⟨m,u,by rw [← D.comp,square,D.comp]; exact D.carry v h⟩
  · rintro ⟨k,g,h⟩
    exact ⟨k,f ≫ g,by rw [D.comp]; exact h⟩

def Supported : D.Object → Prop :=
  Quot.lift (fun t => D.Later t.1 t.2) (by
    rintro _ _ ⟨f,x⟩
    exact propext (D.later_map f x))

theorem gather {i : J} (xs : List (D.At i)) (all : ∀ x ∈ xs, D.Later i x) :
    ∃ j, ∃ f : i ⟶ j, ∀ x ∈ xs, D.Holds j (D.map f x) := by
  induction xs with
  | nil => exact ⟨i,𝟙 i,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,f,first⟩ := all x List.mem_cons_self
    obtain ⟨k,g,rest⟩ := ih (fun y mem => all y (List.mem_cons_of_mem _ mem))
    obtain ⟨m,u,v,square⟩ := IsFiltered.span f g
    refine ⟨m,f ≫ u,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨by rw [D.comp]; exact D.carry u first,
      fun y mem => by rw [square,D.comp]; exact D.carry v (rest y mem)⟩

theorem finite_stage (a : D.Object) (h : D.Derives a) : D.Supported a := by
  induction h with
  | @infer i x r parents ih =>
    let L := D.layout i
    have available (y : D.At i) (m : y ∈ JudgmentSearch.questions L r) : D.Later i y := by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp m
      exact ih _
    obtain ⟨j,f,ready⟩ := D.gather _ available
    change D.Later i x
    refine ⟨j,f,D.realize f r (fun p => ready _ ?_)⟩
    obtain ⟨k,rfl⟩ := (L.port r).surjective p
    exact List.mem_ofFn.mpr ⟨k,rfl⟩

theorem along {i : J} (x : D.At i) :
    D.Derives (D.inject i x) ↔ D.Later i x := by
  constructor
  · exact D.finite_stage _
  · rintro ⟨j,f,h⟩
    have same : D.inject i x = D.inject j (D.map f x) := Quot.sound (.image f x)
    exact same.symm ▸ D.introduce h

theorem calls {i : J} (x : D.At i) :
    D.Derives (D.inject i x) ↔ ∃ j, ∃ f : i ⟶ j, ∃ t,
      JudgmentCalls.returns (D.layout j) (D.map f x) t := by
  rw [D.along, Later]
  exact exists_congr fun j => exists_congr fun _ => (JudgmentCalls.answers_iff _ _).symm

#print axioms calls

/-- Revisit a candidate stage at all later work levels. This search
does not decide equality of objects in the quotient. -/
def discover {i : J} {visits : Nat → Option (Probe i i)} (covers : Cofinal visits)
    (check : ∀ k x, Test (D.Holds k x)) (x : D.At i) : Test (D.Derives (D.inject i x)) :=
  (FairExecution.visit visits (fun p => check p.stage (D.map p.first x))).via (by
    rw [D.along]
    constructor
    · rintro ⟨_,p,_,h⟩
      exact ⟨p.stage,p.first,h⟩
    · rintro ⟨k,f,h⟩
      obtain ⟨n,p,seen,g,hf,_⟩ := covers ⟨k,f,f⟩
      change f ≫ g = p.first at hf
      exact ⟨n,p,seen,by rw [← hf,D.comp]; exact D.carry g h⟩)

def search [DecidableEq J] {arrows : Nat → Option (StageArrow J)}
    (generates : ∀ {i j : J} (f : i ⟶ j), (listed arrows).multiplicativeClosure f)
    (choices : ∀ j, JudgmentSearch.Choices (D.signature j))
    (complete : ∀ j, JudgmentSearch.CoversQuestions (D.layout j) (choices j))
    (i : J) (x : D.At i) : Test (D.Derives (D.inject i x)) :=
  D.discover (FairExecution.visits_cofinal generates i)
    (fun k => JudgmentSearch.provable _ _ (complete k)) x

#print axioms search

end Diagram

namespace Authored

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Declaration Inference)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Model)
open InferenceSearch (source Goal Tests Propose)

variable (M : J → Model) (ds : J → List Declaration) (rules : J → List Inference)

/-- An interpretation can change sorts, models, and the number of rules.
It implements each single source rule under its mapped premises. -/
structure Maps where
  map : ∀ {i j : J}, (i ⟶ j) → Goal (M i) (ds i) → Goal (M j) (ds j)
  id : ∀ i x, map (𝟙 i) x = x
  comp : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (x), map (f ≫ g) x = map g (map f x)
  realize : ∀ {i j : J} (f : i ⟶ j) {x}
    (r : (source (M i) (ds i) (rules i)).Rule x),
    (∀ p, Nonempty (Derivation (source (M j) (ds j) (rules j))
      (map f ((source (M i) (ds i) (rules i)).hypothesis r p)))) →
    Nonempty (Derivation (source (M j) (ds j) (rules j)) (map f x))

variable {M ds rules} (F : Maps M ds rules)

def Maps.diagram : Diagram J where
  signature i := source (M i) (ds i) (rules i)
  layout i := TelescopeCalls.Authored.compiled (M i) (ds i) (rules i)
  map := F.map
  id := F.id
  comp := F.comp
  realize := F.realize

/-- Only term values, local claim tests and a supply of visits need
effective presentations. No supply of rule instances is assumed. -/
def Maps.search [IsFilteredOrEmpty J] [∀ k, Encodable (M k).Val] [∀ k, DecidableEq (M k).Val]
    (finite : ∀ k, FiniteAssignments.Finitary (M k)) (tests : ∀ k, Tests (M k))
    (hints : ∀ k, Propose (M k) (ds k))
    {i : J} {visits : Nat → Option (Probe i i)} (covers : Cofinal visits)
    (x : Goal (M i) (ds i)) : Test (F.diagram.Derives (F.diagram.inject i x)) :=
  F.diagram.discover covers (fun k =>
    FiniteAssignments.guided (ds k) (rules k) (tests k) (finite k) (hints k)) x

#print axioms Maps.search

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (signature Instance weakening slots)

/-- A slot depends on the inference value, independently of its
position in the enclosing list of declarations. -/
def child (m : Model) (d : List Declaration) (p : Goal m d) (r : Inference)
    (u : Instance m d r p.concl)
    (s : Fin (slots r).length) : Goal m d :=
  TelescopeCalls.atPort
    (S := signature m d [r])
    weakening p
    (⟨0,by simp⟩ : Fin [r].length) u s

theorem apply_later {m : Model} {d : List Declaration} (p : Goal m d)
    {r : Inference} (u : Instance m d r p.concl) {later : List Inference} (present : r ∈ later)
    (children : ∀ s, Nonempty (Derivation (source m d later) (child m d p r u s))) :
    Nonempty (Derivation (source m d later) p) := by
  obtain ⟨index,rfl⟩ := List.mem_iff_get.mp present
  exact ⟨.node (.inr ⟨index,u⟩) (fun s => Classical.choice (children s))⟩

/-- Adding inferences can reorder old sites. Their slots still refer
to exactly the same sequents. -/
def inclusion (m : Model) (d : List Declaration)
    (rs : J → List Inference)
    (grows : ∀ {i j : J}, (i ⟶ j) → ∀ r ∈ rs i, r ∈ rs j) :
    Maps (fun _ => m) (fun _ => d) rs where
  map _ := fun x => x
  id _ _ := rfl
  comp _ _ _ := rfl
  realize {i j} f {p} step children := by
    rcases step with pos | ⟨index,u⟩
    · exact ⟨.node (.inl pos) fun slot => nomatch slot⟩
    · exact apply_later p (r := (rs i).get index) u
        (grows f _ (List.get_mem _ _)) children

#print axioms inclusion

end Authored
end Mettapedia.GSLT.Compilation.Correctness.FilteredJudgments
