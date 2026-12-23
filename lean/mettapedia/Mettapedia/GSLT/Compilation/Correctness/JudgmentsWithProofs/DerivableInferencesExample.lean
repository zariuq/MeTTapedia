module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DerivableInferences

/-!
# A lemma, and an inference that is not one

The page has one judgment, `x ⟶ y` between terms of one sort, and one inference: from `x ⟶ y` and `y ⟶ z` follows
`x ⟶ z`.

* `three` is a lemma: from `x ⟶ y`, `y ⟶ z` and `z ⟶ w` follows `x ⟶ w`. It is derivable (`three_derivable`), so the
  page with it derives the same sequents (`three_adds_nothing`).
* `reversal` is not one: from `x ⟶ y` follows `y ⟶ x`. Without hypotheses nothing is derivable on this page, with or
  without the reversal (`nothing_derivable`), so it does no harm there. Under the hypothesis `a ⟶ b` it gives `b ⟶ a`
  (`reversal_gives`), and the page does not (`page_does_not`).

So an inference that is true of everything derivable can still add something. What is asked of a lemma is that it is
derived.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Steps

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Query Facts)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (Instances DerivesWith)

/-! ## The page -/

/-- One sort without parameters. -/
def sorts : Sorts := fun name => if name = "T" then some 0 else none

abbrev T (V : Type) : Ty sorts V := .con "T" [] (show sorts "T" = some 0 by decide)

/-- The judgment and the objects have no sort parameters, so there is nothing to choose for them. -/
def noSorts {V : Type} : Parameter [] → Ty sorts V := nofun

/-- The inferences have none either. -/
def noChoice {V : Type} : Empty → Ty sorts V := nofun

/-- Two objects. -/
inductive Object
  | a | b
  deriving DecidableEq

def constructors : Schemes sorts Constructor where
  Site := Object
  entry
    | .a => ⟨[], .nil, ⟨"a", [], T _, []⟩⟩
    | .b => ⟨[], .nil, ⟨"b", [], T _, []⟩⟩

instance : DecidableEq constructors.Site := inferInstanceAs (DecidableEq Object)

/-- One judgment `x ⟶ y`. -/
def judgments : Schemes sorts Relation where
  Site := Unit
  entry _ := ⟨[], .nil, ⟨"step", [⟨"x", [], T _⟩, ⟨"y", [], T _⟩], []⟩⟩

def noTests : Schemes sorts Relation where
  Site := Empty
  entry := nofun

/-- Terms of the page. -/
abbrev Tm {V : Type} (B : Frame (Constructor.signature (CollectionSplices.extend constructors) V))
    (Γ : List (Ty sorts V)) :=
  Term (ParameterTerms (CollectionSplices.extend constructors) B) Γ (T V)

section Judgments
variable {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend constructors) V)}
  {Γ : List (Ty sorts V)}

/-- `x ⟶ y`, among the declared judgments. -/
def arrow (τ : Parameter [] → Ty sorts V) (x y : Tm B Γ) :
    JudgmentAt (arities (CollectionSplices.extend constructors) judgments V) B Γ :=
  ⟨⟨(), τ⟩, .cons (bs := []) x (.cons (bs := []) y .nil)⟩

/-- `x ⟶ y`. -/
def step (x y : Tm B Γ) :
    JudgmentAt (arities (CollectionSplices.extend constructors) (table judgments noTests) V) B Γ :=
  plain (tests := noTests) (arrow noSorts x y)

theorem plain_arrow (τ : Parameter [] → Ty sorts V) (x y : Tm B Γ) :
    plain (tests := noTests) (arrow τ x y) = step x y :=
  congrArg (fun τ => plain (tests := noTests) (arrow τ x y)) (funext nofun)

theorem step_injective {x y x' y' : Tm B Γ} (same : step x y = step x' y') : x = x' ∧ y = y' := by
  cases same
  exact ⟨rfl, rfl⟩

/-- The object `a`. -/
def a : Tm B Γ :=
  .op (S := ParameterTerms (CollectionSplices.extend constructors) B)
    (.inl ⟨.declared (cs := CollectionSplices.extend constructors) ⟨.inl .a, noSorts⟩, rfl⟩) .nil

/-- The object `b`. -/
def b : Tm B Γ :=
  .op (S := ParameterTerms (CollectionSplices.extend constructors) B)
    (.inl ⟨.declared (cs := CollectionSplices.extend constructors) ⟨.inl .b, noSorts⟩, rfl⟩) .nil

theorem a_ne_b : (a : Tm B Γ) ≠ b := nofun
end Judgments

/-- `n` unknowns for terms. -/
abbrev unknowns (n : Nat) : Frame (Constructor.signature (CollectionSplices.extend constructors) Empty) where
  Names := Fin n
  arity _ := ([], T _)

/-- An unknown. -/
def unknown {n : Nat} (i : Fin n) : Tm (unknowns n) [] := atOwn (unknowns n) i

/-- An inference with `n` unknowns, given by the ends of its premises and of its conclusion. -/
def inference (n : Nat) (premises : List (Fin n × Fin n)) (conclusion : Fin n × Fin n) :
    Page constructors judgments noTests where
  Site := Unit
  Parameters _ := Empty
  frame _ := unknowns n
  asks _ := premises.map fun p => ⟨[], [], arrow noSorts (unknown p.1) (unknown p.2)⟩
  checks _ := []
  conclusion _ := step (unknown conclusion.1) (unknown conclusion.2)

/-- **The page**: from `x ⟶ y` and `y ⟶ z` follows `x ⟶ z`. -/
def page : Page constructors judgments noTests := inference 3 [(0, 1), (1, 2)] (0, 2)

/-- **The lemma**: from `x ⟶ y`, `y ⟶ z` and `z ⟶ w` follows `x ⟶ w`. -/
def three : Page constructors judgments noTests := inference 4 [(0, 1), (1, 2), (2, 3)] (0, 3)

/-- **Not a lemma**: from `x ⟶ y` follows `y ⟶ x`. -/
def reversal : Page constructors judgments noTests := inference 2 [(0, 1)] (1, 0)

/-! ## What these inferences say -/

section Reading
variable {V : Type} {B : Frame (Constructor.signature (CollectionSplices.extend constructors) V)}
  {Ω : List (Ty sorts V)}

/-- A step between two unknowns is read as the step between their values. -/
theorem answer_step {n : Nat} (σ : Empty → Ty sorts V)
    (θ : RecordedProofs.Values (table judgments noTests) (unknowns n) B Ω σ) (i j : Fin n) :
    answer σ θ (step (unknown i) (unknown j)) = step (θ i) (θ j) := by
  have value (k : Fin n) := read_atOwn (rs := table judgments noTests) (unknowns n) σ θ k
  refine ((answer_read _ θ _).trans ?_).trans (congrArg₂ step (value i) (value j))
  exact plain_arrow _ _ _

/-- The same for a premise. -/
theorem premise_step {n : Nat} (σ : Empty → Ty sorts V)
    (θ : RecordedProofs.Values (table judgments noTests) (unknowns n) B Ω σ)
    (hs : Facts (table judgments noTests) B Ω) (i j : Fin n) :
    premise (bs := []) σ [] (step (unknown i) (unknown j)) θ hs = ⟨Ω, hs, step (θ i) (θ j)⟩ :=
  congrArg₂ (fun hs' j' => (⟨Ω, hs', j'⟩ : Query (table judgments noTests) B)) (JudgmentAt.map_weaken_nil hs)
    ((answer_read σ θ _).symm.trans (answer_step σ θ i j))

/-- **What it means that a set of sequents is closed under such an inference.** -/
theorem closed_iff {n : Nat} {premises : List (Fin n × Fin n)} {conclusion : Fin n × Fin n}
    {D : Query (table judgments noTests) B → Prop} : (inference n premises conclusion).Closed B D ↔
      (∀ {Γ : List (Ty sorts V)} {hs : Facts (table judgments noTests) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩) ∧
      ∀ {Γ : List (Ty sorts V)} (hs : Facts (table judgments noTests) B Γ) (values : Fin n → Tm B Γ),
        (∀ p ∈ premises, D ⟨Γ, hs, step (values p.1) (values p.2)⟩) →
          D ⟨Γ, hs, step (values conclusion.1) (values conclusion.2)⟩ := by
  constructor
  · intro closed
    refine ⟨closed.hypothesis, fun {Γ} hs values known => ?_⟩
    have made := closed.rule () (Ω := Γ) noChoice values hs (fun a mem => ?_) fun c mem => nomatch mem
    · exact cast (congrArg (fun j => D ⟨Γ, hs, j⟩) (answer_step noChoice values _ _)) made
    · obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
      exact cast (congrArg D (premise_step noChoice values hs p.1 p.2).symm) (known p inside)
  · rintro ⟨hypothesis, rule⟩
    refine ⟨hypothesis, fun _ Ω σ θ hs asks _ => ?_⟩
    refine cast (congrArg (fun j => D ⟨Ω, hs, j⟩) (answer_step σ θ _ _).symm) (rule hs θ fun p mem => ?_)
    exact cast (congrArg D (premise_step σ θ hs p.1 p.2)) (asks _ (List.mem_map_of_mem mem))
end Reading

/-! ## The lemma -/

abbrev common : CommonLaws constructors judgments noTests := .none constructors judgments noTests

/-- **The lemma is derivable**: two times transitivity. -/
theorem three_derivable : page.Derives common three := by
  intro s
  have parameters : DecidableEq (three.Parameters s) := inferInstanceAs (DecidableEq Empty)
  have names : DecidableEq (three.frame s).Names := inferInstanceAs (DecidableEq (Fin 4))
  refine ⟨parameters, ⟨PremiseValues.canonical _, fun _ => none⟩, ?_⟩
  intro D closed further
  have rules := closed_iff.mp ((page.closed_logic _ _ D).mp closed)
  have given (p : Fin 4 × Fin 4) (mem : p ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3)]) :
      D ⟨[], [], step (unknown p.1) (unknown p.2)⟩ := by
    have used := ((Instances.holds_sup _ _ _).mp further).2 _ _
      (.use (.ask (List.mem_map_of_mem mem)) (GuardedPremises.unit _) []) fun _ none => (List.not_mem_nil none).elim
    exact cast (congrArg (fun j => D ⟨[], [], j⟩) (moved_unit _)) used
  have first := rules.2 [] ![unknown 0, unknown 1, unknown 2] fun p mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact given (0, 1) (by simp)
    · obtain rfl := List.mem_singleton.mp mem
      exact given (1, 2) (by simp)
  exact rules.2 [] ![unknown 0, unknown 2, unknown 3] fun p mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · obtain rfl := List.mem_singleton.mp mem
      exact given (2, 3) (by simp)

section Statements
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature (CollectionSplices.extend constructors) V)}
  (C : GuardedPremises.Interpretation B)

/-- **So it adds nothing**, whatever is known. -/
theorem three_adds_nothing (A : ClosedJudgment (table judgments noTests) B → Prop)
    (q : Query (table judgments noTests) B) :
    (page.withInferences three).Known common B C A q ↔ page.Known common B C A q :=
  page.lemmas_add_nothing common three three_derivable B C C A q

/-! ## The reversal -/

/-- Nothing is known apart from what is derivable. -/
theorem known_iff {L : Page constructors judgments noTests} (q : Query (table judgments noTests) B) :
    L.Known common B C (fun _ => False) q ↔ ∀ D, L.Closed B D → D q := by
  refine ⟨fun derived D closed => derived D ((L.closed_logic B C D).mpr closed) ?_,
    fun all D closed _ => all D ((L.closed_logic B C D).mp closed)⟩
  exact (Instances.holds_sup _ _ _).mpr ⟨fun _ _ ⟨_, law⟩ => law.elim, fun _ _ line => by cases line; contradiction⟩

/-- **Without hypotheses nothing is derivable**, with or without the reversal. -/
theorem nothing_derivable {Γ : List (Ty sorts V)} (j) :
    ¬ (page.withInferences reversal).Known common B C (fun _ => False) ⟨Γ, [], j⟩ := by
  intro derived
  refine (known_iff C _).mp derived (fun q => q.hypotheses ≠ []) (Page.closed_withInferences.mpr ⟨?_, ?_⟩) rfl
  · exact closed_iff.mpr ⟨fun mem => List.ne_nil_of_mem mem, fun hs values known => known (0, 1) (by simp)⟩
  · exact closed_iff.mpr ⟨fun mem => List.ne_nil_of_mem mem, fun hs values known => known (0, 1) (by simp)⟩

/-- **From `a ⟶ b` the reversal derives `b ⟶ a`.** -/
theorem reversal_gives : (page.withInferences reversal).Known common B C (fun _ => False)
    ⟨[], [step a b], step b a⟩ := by
  refine (known_iff C _).mpr fun D closed => ?_
  have rules := closed_iff.mp (Page.closed_withInferences.mp closed).2
  exact rules.2 _ ![a, b] fun p mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact rules.1 (List.mem_singleton_self _)

/-- **The page does not derive it.** -/
theorem page_does_not : ¬ page.Known common B C (fun _ => False)
    ⟨[], [step a b], step b a⟩ := by
  intro derived
  have only := (known_iff C _).mp derived
    (fun q => q.hypotheses = [step a b] → q.conclusion = step a b)
    (closed_iff.mpr ⟨fun mem same => List.mem_singleton.mp (same ▸ mem), fun hs values known same => ?_⟩) rfl
  · exact a_ne_b (step_injective only).1.symm
  · have first := step_injective (known (0, 1) (by simp) same)
    have second := step_injective (known (1, 2) (by simp) same)
    exact (a_ne_b (second.1.symm.trans first.2)).elim
end Statements

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Steps
