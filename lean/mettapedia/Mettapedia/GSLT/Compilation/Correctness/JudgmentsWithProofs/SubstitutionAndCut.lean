module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DerivableInferences

/-!
# Substitution and cut with further inferences

Sequents are derived by the inferences of a page and by further inferences `I` (`Page.DerivesBy`). This can be done with
any inferences that can be used in every context and under all hypotheses (`Instances.Stable`): those for the tests,
such as equality, and those that cite what was said or proved before. Then a derivation stays a derivation

* after a substitution, and with more hypotheses (`Page.derivesBy_moved`);
* without the hypotheses that are derivable where it is used (`Page.derivesBy_cut`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query unit)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith Instances)

variable {H : Sorts} {V : Type}

/-! ## The places where a derivation is used -/

section Places
variable {cs : Schemes H Constructor} {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}

/-- Two substitutions in a judgment can be made at once. -/
theorem moved_moved {Γ Δ Θ : List (Ty H V)} (δ : Local B Γ Δ) (μ : Local B Δ Θ) (j : JudgmentAt (arities cs rs V) B Γ) :
    moved μ (moved δ j) = moved (fun s v => bind μ (δ s v)) j :=
  congrArg (JudgmentAt.mk j.head) (bindArgs_comp δ μ j.arguments)

/-- **What is known of the hypotheses of a derivation at the place where it is used**: it holds of what is assumed
there, it stays true below further variables, and what is known belongs to `D`. -/
structure Knows (G : ∀ {Δ : List (Ty H V)}, Facts rs B Δ → JudgmentAt (arities cs rs V) B Δ → Prop)
    (D : Query rs B → Prop) : Prop where
  assumed : ∀ {Δ : List (Ty H V)} {hs : Facts rs B Δ} {j}, j ∈ hs → G hs j
  below : ∀ {Δ : List (Ty H V)} {hs : Facts rs B Δ} {j} (bs : List (Ty H V)) {hs' : Facts rs B (bs ++ Δ)},
    (∀ h ∈ hs, h.weaken bs ∈ hs') → G hs j → G hs' (j.weaken bs)
  enough : ∀ {Δ : List (Ty H V)} {hs : Facts rs B Δ} {j}, G hs j → D ⟨Δ, hs, j⟩

/-- The sequents that belong to `D` at every place where their hypotheses are known. -/
def Placed (G : ∀ {Δ : List (Ty H V)}, Facts rs B Δ → JudgmentAt (arities cs rs V) B Δ → Prop) (D : Query rs B → Prop)
    (q : Query rs B) : Prop :=
  ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (hs' : Facts rs B Δ), (∀ h ∈ q.hypotheses, G hs' (moved δ h)) →
    D ⟨Δ, hs', moved δ q.conclusion⟩

/-- **Inferences that can be used at every place.** -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Instances.Stable (I : Instances rs B) : Prop :=
  ∀ (G : ∀ {Δ : List (Ty H V)}, Facts rs B Δ → JudgmentAt (arities cs rs V) B Δ → Prop) (D : Query rs B → Prop),
    Knows G D → I.Holds D → I.Holds (Placed G D)

theorem _root_.Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Instances.Stable.sup {I J : Instances rs B}
    (one : I.Stable) (two : J.Stable) : Instances.Stable (I ⊔ J) := fun G D knows holds =>
  have ⟨first, second⟩ := (Instances.holds_sup _ _ _).mp holds
  (Instances.holds_sup _ _ _).mpr ⟨one G D knows first, two G D knows second⟩

/-- Lines can be used at every place. -/
theorem lines_stable (A : ClosedJudgment rs B → Prop) : (Lines A).Stable := by
  rintro G D - holds _ _ @⟨Γ, hs, j, line⟩ - Δ δ hs' -
  exact (moved_everywhere δ j).symm ▸ holds _ _ (.line hs' line) fun _ none => (List.not_mem_nil none).elim
end Places

/-! ## Pages -/

section Pages
variable {cs : Schemes H Constructor} {decl tests : Schemes H Relation}
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- An instance of an inference of a page is one at every place. -/
theorem Page.closed_placed (L : Page cs decl tests)
    {G : ∀ {Δ : List (Ty H V)}, Facts (table decl tests) B Δ →
      JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Δ → Prop}
    {D : Query (table decl tests) B → Prop} (knows : Knows G D) (closed : L.Closed B D) :
    L.Closed B (Placed G D) where
  hypothesis mem := fun _ _ _ given => knows.enough (given _ mem)
  rule s Ω σ θ hs asks checks := fun Δ δ hs' given => by
    have one {bs : List (Ty H (L.Parameters s))} (hyps j)
        (known : Placed G D (premise (rs := table decl tests) (A := L.frame s) (bs := bs) σ hyps j θ hs)) :
        D (premise σ hyps j (push δ θ) hs') := by
      have derived := known _ (liftSub δ (bs.map (Ty.subst σ))) (premise σ hyps j (push δ θ) hs').hypotheses
        fun h mem => by
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
            exact knows.assumed (List.mem_append_left _ (List.mem_map.mpr ⟨k, inside, read_push σ θ δ bs k⟩))
          · obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
            exact cast (congrArg (G _) (moved_weaken δ (bs.map (Ty.subst σ)) k).symm)
              (knows.below _ (fun _ there => List.mem_append_right _ (List.mem_map_of_mem there)) (given k inside))
      exact cast (congrArg (fun j' => D ⟨_, (premise σ hyps j (push δ θ) hs').hypotheses, j'⟩)
        (read_push σ θ δ bs j).symm) derived
    have made := closed.rule s σ (push δ θ) hs' (fun a mem => one _ _ (asks a mem)) fun c mem => one _ _ (checks c mem)
    exact cast (congrArg (fun j' => D ⟨Δ, hs', j'⟩) (answer_push σ θ δ (L.conclusion s))) made

/-- Inferences for tests that are preserved by substitution can be used at every place. -/
theorem Laws.Stable.instances {E : Laws tests B} (stable : E.Stable) : (E.instances decl).Stable := by
  rintro G D knows holds _ _ @⟨Γ, hs, ps, j, law⟩ all Δ δ hs' given
  refine holds _ _ (.mk hs' (stable δ law)) fun p mem => ?_
  obtain ⟨p₁, mem₁, rfl⟩ := List.mem_map.mp mem
  obtain ⟨p₀, mem₀, rfl⟩ := List.mem_map.mp mem₁
  refine all _ (List.mem_map.mpr ⟨p₀, mem₀, rfl⟩) _ (liftSub δ p₀.1) _ fun h mem => ?_
  obtain ⟨k, inside, rfl⟩ := List.mem_map.mp mem
  exact cast (congrArg (G _) (moved_weaken δ p₀.1 k).symm)
    (knows.below _ (fun _ there => List.mem_map_of_mem there) (given k inside))

/-- **What a page derives with the further inferences `I`.** -/
def Page.DerivesBy (L : Page cs decl tests) (I : Instances (table decl tests) B) (q : Query (table decl tests) B) :
    Prop :=
  ∀ D, L.Closed B D → I.Holds D → D q

variable (L : Page cs decl tests) {I : Instances (table decl tests) B}

theorem Page.derivesBy_iff [DecidableEq V] (C : GuardedPremises.Interpretation B) (q : Query (table decl tests) B) :
    L.DerivesBy I q ↔ DerivesWith L.logic B C I q :=
  forall_congr' fun D => imp_congr_left (L.closed_logic B C D).symm

theorem Page.derivesBy_closed : L.Closed B (L.DerivesBy I) where
  hypothesis mem := fun _ closed _ => closed.hypothesis mem
  rule s _ σ θ hs asks checks := fun D closed further => closed.rule s σ θ hs (fun a mem => asks a mem D closed further)
    fun c mem => checks c mem D closed further

theorem Page.derivesBy_holds : I.Holds (L.DerivesBy I) := fun ps q law all D closed further =>
  further ps q law fun p mem => all p mem D closed further

/-- With more inferences, more can be derived. -/
theorem Page.DerivesBy.mono {J : Instances (table decl tests) B} (more : ∀ {D}, J.Holds D → I.Holds D)
    {q : Query (table decl tests) B} (derived : L.DerivesBy I q) : L.DerivesBy J q :=
  fun D closed further => derived D closed (more further)

variable (stable : I.Stable)
include stable

/-- **A derivation is preserved by substitution**, and by further hypotheses. -/
theorem Page.derivesBy_moved {q : Query (table decl tests) B} (derived : L.DerivesBy I q) (Δ : List (Ty H V))
    (δ : Local B q.context Δ) (hs' : Facts (table decl tests) B Δ) (given : ∀ h ∈ q.hypotheses, moved δ h ∈ hs') :
    L.DerivesBy I ⟨Δ, hs', moved δ q.conclusion⟩ := by
  have knows : Knows (fun hs j => j ∈ hs) (L.DerivesBy I) :=
    ⟨id, fun _ _ more mem => more _ mem, L.derivesBy_closed.hypothesis⟩
  exact derived (Placed (fun hs j => j ∈ hs) (L.DerivesBy I)) (L.closed_placed knows L.derivesBy_closed)
    (stable _ _ knows L.derivesBy_holds) Δ δ hs' given

/-- **Cut**: the hypotheses of a derivation need not be assumed where it is used, if they are derivable there. -/
theorem Page.derivesBy_cut : Cut (L.DerivesBy I) := by
  intro Γ Δ δ hs hs' j derived given
  have knows : Knows (fun hs j => L.DerivesBy I ⟨_, hs, j⟩) (L.DerivesBy I) := by
    refine ⟨L.derivesBy_closed.hypothesis, fun {Δ hs j} bs hs' more known => ?_, id⟩
    have value (k : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Δ) :
        moved (fun s v => .var (weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) bs v)) k =
          k.weaken bs := (renamed_eq_moved _ k).symm.trans (weaken_eq bs k).symm
    exact value j ▸ L.derivesBy_moved stable known (bs ++ Δ) _ hs' fun h mem => (value h).symm ▸ more h mem
  exact derived (Placed (fun hs j => L.DerivesBy I ⟨_, hs, j⟩) (L.DerivesBy I))
    (L.closed_placed knows L.derivesBy_closed) (stable _ _ knows L.derivesBy_holds) Δ δ hs' given
end Pages

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
