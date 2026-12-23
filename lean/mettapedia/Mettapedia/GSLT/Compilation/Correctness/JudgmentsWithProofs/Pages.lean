module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Premises

/-!
# The checker of a logic, computed from its page

A page says how its judgments are derived. `Page.checker` is the page in which every declared judgment has a
proof as its first argument: an inference gets one unknown for the proof of each premise, which may use the
fresh variables of the premise and the proofs of its hypotheses. Tests, such as equality, get no proof.

`Page.derives_iff` says that a declared judgment is derivable exactly when the page with proofs derives it with some
proof. It holds for every way of writing the proof of a conclusion, `Page.Proofs`, and together with further
inferences for the tests, such as the laws of equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change atContext atContext_strict under)
open GuardedPremises (Local Facts Query Requires supply request unit empty liftCaller)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (ElaboratedFamily AssignmentOf ClosedOf Instances DerivesWith derivesWith_closed)

variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

/-- A judgment that an inference asks for, below fresh variables and under hypotheses. -/
structure Claim (cs : Schemes H Constructor) (rs T : Schemes H Relation) {U : Type}
    (A : Frame (Constructor.signature cs U)) where
  binders : List (Ty H U)
  hypotheses : List (JudgmentAt (arities cs rs U) A (binders ++ []))
  judgment : JudgmentAt (arities cs T U) A (binders ++ [])

/-- A page of inferences whose premises are judgments that are proved and judgments that are tested. -/
structure Page (cs : Schemes H Constructor) (decl tests : Schemes H Relation) where
  Site : Type
  Parameters : Site → Type
  frame : (s : Site) → Frame (Constructor.signature (CollectionSplices.extend cs) (Parameters s))
  asks : (s : Site) → List (Claim (CollectionSplices.extend cs) (table decl tests) decl (frame s))
  checks : (s : Site) → List (Claim (CollectionSplices.extend cs) (table decl tests) tests (frame s))
  conclusion : (s : Site) →
    JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) (Parameters s)) (frame s) []

namespace Page

/-- The page as it is written. -/
def logic (L : Page cs decl tests) : ElaboratedFamily cs (table decl tests) where
  Site := L.Site
  Parameters := L.Parameters
  frame := L.frame
  premises s := (L.asks s).map (fun a => .claim ⟨a.binders, a.hypotheses, plain a.judgment⟩) ++
    (L.checks s).map fun c => .claim ⟨c.binders, c.hypotheses, tested c.judgment⟩
  conclusion := L.conclusion

/-- The unknowns for the proofs of the premises. -/
def proofs (L : Page cs decl tests) (P : ProofSort H) (s : L.Site) (k : Fin (L.asks s).length) :
    MetaArity (Constructor.signature (CollectionSplices.extend cs) (L.Parameters s)) :=
  (guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders, P.at _)

/-- A way of writing the proofs: the conclusion of every inference with some proof, which may use all
unknowns of the inference and the proofs of its premises. -/
structure Proofs (L : Page cs decl tests) (P : ProofSort H) where
  answer : (s : L.Site) → JudgmentAt
    (arities (CollectionSplices.extend cs) (table (withProofs P decl) tests) (L.Parameters s))
    (extended (L.frame s) (L.proofs P s)) []
  forgets : ∀ s, forget (answer s) = lifted (L.proofs P s) P 0 (bs := []) (L.conclusion s)

/-- **The page with proofs.** -/
def checker (L : Page cs decl tests) {P : ProofSort H} (W : L.Proofs P) :
    ElaboratedFamily cs (table (withProofs P decl) tests) where
  Site := L.Site
  Parameters := L.Parameters
  frame s := extended (L.frame s) (L.proofs P s)
  premises s :=
    (List.ofFn fun k : Fin (L.asks s).length => .claim
      ⟨guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders,
        decorated P (L.proofs P s) ((L.asks s).get k).hypotheses,
        asked (unknown (L.proofs P s) k) (lifted (L.proofs P s) P _ ((L.asks s).get k).judgment)⟩) ++
    (L.checks s).map fun c => .claim
      ⟨guarded P c.hypotheses.length c.binders, decorated P (L.proofs P s) c.hypotheses,
        tested (lifted (L.proofs P s) P _ c.judgment)⟩
  conclusion := W.answer

/-! ## What the two pages say -/

section Reading
variable {V : Type} (L : Page cs decl tests) {P : ProofSort H}
  (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) {Ω : List (Ty H V)}

/-- Values for the unknowns of an inference. -/
abbrev Values (Ω : List (Ty H V)) (s : L.Site) (σ : L.Parameters s → Ty H V) :=
  OpenAssignment ((change (CollectionSplices.extend cs) (table decl tests) σ).frame (L.frame s)).arity B.arity Ω

/-- Proofs for the premises of an inference. -/
abbrev Given (P : ProofSort H) (Ω : List (Ty H V)) (s : L.Site) (σ : L.Parameters s → Ty H V) :=
  (k : Fin (L.asks s).length) → Term (ParameterTerms (CollectionSplices.extend cs) B)
    ((guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders).map (Ty.subst σ) ++ Ω) (P.at V)

variable {B} in
/-- The two together. -/
def values {s : L.Site} {σ : L.Parameters s → Ty H V} (θ : L.Values B Ω s σ) (p : L.Given B P Ω s σ) :
    OpenAssignment ((change (CollectionSplices.extend cs) (table decl tests) σ).frame
      (extended (L.frame s) (L.proofs P s))).arity B.arity Ω
  | .inl i => θ i
  | .inr k => p k

/-- A set of sequents that contains the hypotheses and is closed under the inferences of the page. -/
structure Closed (D : Query (table decl tests) B → Prop) : Prop where
  hypothesis : ∀ {Γ : List (Ty H V)} {hs : Facts (table decl tests) B Γ} {j}, j ∈ hs → D ⟨Γ, hs, j⟩
  rule : ∀ (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
    (hs : Facts (table decl tests) B Ω),
    (∀ a ∈ L.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs)) →
    (∀ c ∈ L.checks s, D (premise σ c.hypotheses (tested c.judgment) θ hs)) →
      D ⟨Ω, hs, answer (rs := table decl tests) σ θ (L.conclusion s)⟩

/-- The same for the page with proofs: from a proof of every premise, under proofs of its hypotheses, an
inference makes a proof of its conclusion. -/
structure ClosedWithProofs (W : L.Proofs P) (D : Query (table (withProofs P decl) tests) B → Prop) :
    Prop where
  hypothesis : ∀ {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ} {j},
    j ∈ hs → D ⟨Γ, hs, j⟩
  rule : ∀ (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
    (p : L.Given B P Ω s σ) (hs : Facts (table (withProofs P decl) tests) B Ω),
    (∀ k, D ⟨_, provedFacts σ ((L.asks s).get k).hypotheses θ hs,
      asked (p k) (renamed (across P σ _ _) (read (rs := decl) σ θ _ ((L.asks s).get k).judgment))⟩) →
    (∀ c ∈ L.checks s, D ⟨_, provedFacts σ c.hypotheses θ hs,
      tested (renamed (across P σ _ _) (read (rs := tests) σ θ _ c.judgment))⟩) →
      D ⟨Ω, hs, answer (rs := table (withProofs P decl) tests) σ (L.values θ p) (W.answer s)⟩

variable [DecidableEq V] (C : GuardedPremises.Interpretation B)

theorem closed_logic (D : Query (table decl tests) B → Prop) :
    ClosedOf L.logic B C (fun _ _ => True) D ↔ L.Closed B D := by
  have each (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V) (θ : L.Values B Ω s σ)
      (hs : Facts (table decl tests) B Ω) :
      (∀ p ∈ L.logic.premises s, Requires C σ θ D p (unit B) (empty B) hs) ↔
        (∀ a ∈ L.asks s, D (premise σ a.hypotheses (plain a.judgment) θ hs)) ∧
          ∀ c ∈ L.checks s, D (premise σ c.hypotheses (tested c.judgment) θ hs) := by
    refine List.forall_mem_append.trans (and_congr ?_ ?_)
    · refine List.forall_mem_map.trans (forall₂_congr fun a _ => ?_)
      exact requires_claim C σ θ D hs _
    · refine List.forall_mem_map.trans (forall₂_congr fun c _ => ?_)
      exact requires_claim C σ θ D hs _
  exact ⟨fun h => ⟨h.hypothesis, fun s Ω σ θ hs asks checks =>
      h.rule s Ω trivial σ θ hs ((each s σ θ hs).mpr ⟨asks, checks⟩)⟩,
    fun h => ⟨h.hypothesis, fun s Ω _ σ θ hs all =>
      h.rule s σ θ hs ((each s σ θ hs).mp all).1 ((each s σ θ hs).mp all).2⟩⟩

theorem closed_checker (W : L.Proofs P) (D : Query (table (withProofs P decl) tests) B → Prop) :
    ClosedOf (L.checker W) B C (fun _ _ => True) D ↔ L.ClosedWithProofs B W D := by
  have each (s : L.Site) {Ω : List (Ty H V)} (σ : L.Parameters s → Ty H V)
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) (table (withProofs P decl) tests) σ).frame
        (extended (L.frame s) (L.proofs P s))).arity B.arity Ω)
      (hs : Facts (table (withProofs P decl) tests) B Ω) :
      (∀ p ∈ (L.checker W).premises s,
        Requires (rs := table (withProofs P decl) tests) C σ θ D p (unit B) (empty B) hs) ↔
        (∀ k, D ⟨_, provedFacts σ ((L.asks s).get k).hypotheses (olds (L.proofs P s) σ θ) hs,
          asked (θ (.inr k)) (renamed (across P σ _ _)
            (read (rs := decl) σ (olds (L.proofs P s) σ θ) _ ((L.asks s).get k).judgment))⟩) ∧
        ∀ c ∈ L.checks s, D ⟨_, provedFacts σ c.hypotheses (olds (L.proofs P s) σ θ) hs,
          tested (renamed (across P σ _ _) (read (rs := tests) σ (olds (L.proofs P s) σ θ) _ c.judgment))⟩ := by
    refine List.forall_mem_append.trans (and_congr ?_ ?_)
    · refine List.forall_mem_ofFn_iff.trans (forall_congr' fun k => ?_)
      refine (requires_claim C σ θ D hs _).trans (iff_of_eq (congrArg D ?_))
      have judged : read (rs := table (withProofs P decl) tests) σ θ
          (guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders)
          (asked (unknown (L.proofs P s) k) (lifted (L.proofs P s) P _ ((L.asks s).get k).judgment)) =
          asked (θ (.inr k)) (renamed (across P σ _ _)
            (read (rs := decl) σ (olds (L.proofs P s) σ θ) _ ((L.asks s).get k).judgment)) :=
        (read_asked (decl := decl) (tests := tests) (A := extended (L.frame s) (L.proofs P s)) σ θ
          (guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders)
          (unknown (L.proofs P s) k) (lifted (L.proofs P s) P _ ((L.asks s).get k).judgment)).trans
            ((congrArg (asked _)
              (read_lifted (rs := decl) (L.proofs P s) σ θ P _ _ ((L.asks s).get k).judgment)).trans
                (congrArg (fun p => asked p _) (read_unknown (L.proofs P s) σ θ k)))
      have hypotheses := read_decorated P (L.proofs P s) σ ((L.asks s).get k).hypotheses θ
      exact congrArg₂ (fun fs j => (⟨_, fs ++ hs.map (·.weaken _), j⟩ : Query (table (withProofs P decl) tests) B))
        hypotheses judged
    · refine List.forall_mem_map.trans (forall₂_congr fun c _ => ?_)
      refine (requires_claim C σ θ D hs _).trans (iff_of_eq (congrArg D ?_))
      exact congrArg₂ (fun fs j => (⟨_, fs ++ hs.map (·.weaken _), j⟩ : Query (table (withProofs P decl) tests) B))
        (read_decorated P (L.proofs P s) σ c.hypotheses θ)
        (congrArg tested (read_lifted (rs := tests) (L.proofs P s) σ θ P _ _ c.judgment))
  refine ⟨fun h => ⟨h.hypothesis, fun s Ω σ θ p hs asks checks =>
      h.rule s Ω trivial σ (L.values θ p) hs ((each s σ (L.values θ p) hs).mpr ⟨asks, checks⟩)⟩,
    fun h => ⟨h.hypothesis, fun s Ω _ σ θ hs all => ?_⟩⟩
  have same : θ = L.values (olds (L.proofs P s) σ θ) (fun k => θ (.inr k)) :=
    funext fun i => match i with
      | .inl _ => rfl
      | .inr _ => rfl
  rw [same]
  exact h.rule s σ (olds (L.proofs P s) σ θ) (fun k => θ (.inr k)) hs ((each s σ θ hs).mp all).1
    ((each s σ θ hs).mp all).2
end Reading

end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
