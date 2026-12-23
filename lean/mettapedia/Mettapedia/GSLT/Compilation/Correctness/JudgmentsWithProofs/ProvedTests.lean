module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Provability
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.EqualityAsLaws

/-!
# Tests that are proved

A page divides its premises into judgments that are proved and judgments that are tested. A test has inferences of its
own (`Laws`), and whoever checks a proof has to find a derivation by them. If these inferences are written with
unknowns, like the inferences of a page (`LawSchemes`), nothing has to be found: they can stand on the page, and a test
becomes a judgment with proofs.

* `Page.joined L X` is the page `L` with the inferences `X` among its own. It derives what `L` derives together with
  the instances of `X` (`Page.derivesOf_joined`).
* `Page.proving L` is the page `L` on which every judgment is proved, and nothing is tested. It derives the same
  (`Page.derivesOf_proving`).
* `Page.recording L X` does both (`Page.derivesOf_recording`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities change)
open GuardedPremises (Facts Query)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (DerivesWith DerivesOf Instances)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor} {decl tests : Schemes H Relation}

/-! ## Inferences for tests -/

/-- **Inferences for the tests, written with unknowns.** They ask for tests, below fresh variables, and conclude a test.
They pass all hypotheses on. -/
structure LawSchemes (cs : Schemes H Constructor) (tests : Schemes H Relation) where
  Site : Type
  Parameters : Site → Type
  frame : (s : Site) → Frame (Constructor.signature (CollectionSplices.extend cs) (Parameters s))
  asks : (s : Site) → List ((bs : List (Ty H (Parameters s))) ×
    JudgmentAt (arities (CollectionSplices.extend cs) tests (Parameters s)) (frame s) (bs ++ []))
  conclusion : (s : Site) → JudgmentAt (arities (CollectionSplices.extend cs) tests (Parameters s)) (frame s) []

/-- Their instances, at all sorts and all values of the unknowns. -/
inductive LawSchemes.laws (X : LawSchemes cs tests)
    (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) : Laws tests B
  | mk {Γ : List (Ty H V)} (s : X.Site) (σ : X.Parameters s → Ty H V)
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) tests σ).frame (X.frame s)).arity B.arity Γ) :
      X.laws B Γ ((X.asks s).map fun p => ⟨p.1.map (Ty.subst σ), read (rs := tests) σ θ p.1 p.2⟩)
        (answer (rs := tests) σ θ (X.conclusion s))

namespace Page

/-- **The page `L` with the inferences `X` among its own.** -/
def joined (L : Page cs decl tests) (X : LawSchemes cs tests) : Page cs decl tests where
  Site := L.Site ⊕ X.Site
  Parameters
    | .inl s => L.Parameters s
    | .inr s => X.Parameters s
  frame
    | .inl s => L.frame s
    | .inr s => X.frame s
  asks
    | .inl s => L.asks s
    | .inr _ => []
  checks
    | .inl s => L.checks s
    | .inr s => (X.asks s).map fun p => ⟨p.1, [], p.2⟩
  conclusion
    | .inl s => L.conclusion s
    | .inr s => tested (X.conclusion s)

section Joined
variable (L : Page cs decl tests) (X : LawSchemes cs tests)
  {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

theorem closed_joined (D : Query (table decl tests) B → Prop) :
    (L.joined X).Closed B D ↔ L.Closed B D ∧ ((X.laws B).instances decl).Holds D := by
  constructor
  · intro closed
    refine ⟨⟨closed.hypothesis, fun s _ σ θ hs => closed.rule (.inl s) σ θ hs⟩, ?_⟩
    rintro _ _ ⟨hs, law⟩ all
    cases law with
    | mk s σ θ =>
        refine closed.rule (.inr s) σ θ hs (fun _ none => (List.not_mem_nil none).elim) fun c mem => ?_
        obtain ⟨p, inside, rfl⟩ := List.mem_map.mp mem
        exact all _ (List.mem_map_of_mem (List.mem_map_of_mem inside))
  · rintro ⟨closed, laws⟩
    refine ⟨closed.hypothesis, fun s => ?_⟩
    cases s with
    | inl s => exact closed.rule s
    | inr s =>
        intro Ω σ θ hs _ checks
        refine laws _ _ (Laws.instances.mk hs (LawSchemes.laws.mk s σ θ)) fun q mem => ?_
        obtain ⟨_, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨p, present, rfl⟩ := List.mem_map.mp inside
        exact checks _ (List.mem_map_of_mem present)

/-- **Inferences for the tests can stand on the page.** -/
theorem derivesOf_joined [DecidableEq V] (C : GuardedPremises.Interpretation B) (q : Query (table decl tests) B) :
    DerivesOf (L.joined X).logic B C q ↔ DerivesWith L.logic B C ((X.laws B).instances decl) q := by
  constructor
  · intro derived D closed holds
    exact derived D (((L.joined X).closed_logic B C D).mpr
      ((L.closed_joined X D).mpr ⟨(L.closed_logic B C D).mp closed, holds⟩))
  · intro derived D closed
    obtain ⟨rules, holds⟩ := (L.closed_joined X D).mp (((L.joined X).closed_logic B C D).mp closed)
    exact derived D ((L.closed_logic B C D).mpr rules) holds
end Joined
end Page

/-! ## A page without tests -/

theorem map_commute {X Y Y' Z : Type*} (f : X → Y) (g : Y → Z) (f' : X → Y') (g' : Y' → Z)
    (same : ∀ x, g (f x) = g' (f' x)) (xs : List X) : (xs.map f).map g = (xs.map f').map g' := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => same x

/-- A table without judgments. -/
def nothing (H : Sorts) : Schemes H Relation := ⟨Empty, fun e => nomatch e⟩

section Alone
variable {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)}

/-- The judgment of a table that has no tests. -/
def alone : JudgmentAt (arities cs (table rs (nothing H)) V) B Γ → JudgmentAt (arities cs rs V) B Γ
  | ⟨⟨.inl i, τ⟩, xs⟩ => ⟨⟨i, τ⟩, xs⟩
  | ⟨⟨.inr e, _⟩, _⟩ => nomatch e

theorem plain_alone : ∀ j : JudgmentAt (arities cs (table rs (nothing H)) V) B Γ, plain (alone j) = j
  | ⟨⟨.inl _, _⟩, _⟩ => rfl
  | ⟨⟨.inr e, _⟩, _⟩ => nomatch e

/-- A sequent, on a page without tests. -/
def allProved {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)} (q : Query rs B) :
    Query (table rs (nothing H)) B :=
  ⟨q.context, q.hypotheses.map plain, plain q.conclusion⟩

theorem exists_allProved {rs : Schemes H Relation} {B : Frame (Constructor.signature cs V)}
    (q : Query (table rs (nothing H)) B) : ∃ q₀ : Query rs B, allProved q₀ = q := by
  obtain ⟨Γ, hs, j⟩ := q
  refine ⟨⟨Γ, hs.map alone, alone j⟩, ?_⟩
  have hypotheses : (hs.map alone).map (plain (tests := nothing H)) = hs :=
    List.map_map.trans ((List.map_congr_left fun j _ => plain_alone j).trans (List.map_id _))
  exact congrArg₂ (fun hs j => (⟨Γ, hs, j⟩ : Query (table rs (nothing H)) B)) hypotheses (plain_alone j)
end Alone

namespace Page

/-- **The page `L` on which every judgment is proved.** -/
def proving (L : Page cs decl tests) : Page cs (table decl tests) (nothing H) where
  Site := L.Site
  Parameters := L.Parameters
  frame := L.frame
  asks s := (L.asks s).map (fun a => ⟨a.binders, a.hypotheses.map plain, plain a.judgment⟩) ++
    (L.checks s).map fun c => ⟨c.binders, c.hypotheses.map plain, tested c.judgment⟩
  checks _ := []
  conclusion s := plain (L.conclusion s)

section Proving
variable (L : Page cs decl tests) {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

theorem closed_proving (D : Query (table (table decl tests) (nothing H)) B → Prop) :
    L.proving.Closed B D ↔ L.Closed B fun q => D (allProved q) := by
  have hypotheses {U : Type} {A : Frame (Constructor.signature (CollectionSplices.extend cs) U)}
      {Ω : List (Ty H V)} (σ : U → Ty H V) {bs : List (Ty H U)}
      (hyps : List (JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A (bs ++ [])))
      (j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) U) A (bs ++ []))
      (θ : OpenAssignment ((change (CollectionSplices.extend cs) (table decl tests) σ).frame A).arity B.arity Ω)
      (hs : Facts (table decl tests) B Ω) :
      premise (rs := table (table decl tests) (nothing H)) σ (hyps.map plain) (plain j) θ (hs.map plain) =
        allProved (premise (rs := table decl tests) σ hyps j θ hs) := by
    refine congrArg (fun hs' => (⟨bs.map (Ty.subst σ) ++ Ω, hs', plain (read (rs := table decl tests) σ θ bs j)⟩ :
      Query (table (table decl tests) (nothing H)) B)) ?_
    refine Eq.trans ?_ List.map_append.symm
    refine congrArg₂ (· ++ ·) (map_commute _ _ _ _ (fun _ => ?_) hyps) (map_commute _ _ _ _ (fun _ => ?_) hs)
    · rfl
    · rfl
  constructor
  · intro closed
    refine ⟨fun mem => closed.hypothesis (List.mem_map_of_mem mem), fun s Ω σ θ hs asks checks => ?_⟩
    refine closed.rule s σ θ (hs.map plain) (fun a mem => ?_) fun _ none => (List.not_mem_nil none).elim
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a, inside, rfl⟩ := List.mem_map.mp mem
      exact (hypotheses σ a.hypotheses (plain a.judgment) θ hs).symm ▸ asks a inside
    · obtain ⟨c, inside, rfl⟩ := List.mem_map.mp mem
      exact (hypotheses σ c.hypotheses (tested c.judgment) θ hs).symm ▸ checks c inside
  · intro closed
    refine ⟨fun {Γ hs j} mem => ?_, fun s Ω σ θ hs asks _ => ?_⟩
    · obtain ⟨⟨_, hs, j⟩, same⟩ := exists_allProved (⟨Γ, hs, j⟩ : Query (table (table decl tests) (nothing H)) B)
      cases same
      obtain ⟨k, inside, same⟩ := List.mem_map.mp mem
      have same : k = j := congrArg alone same
      exact closed.hypothesis (same ▸ inside)
    · have back : (hs.map alone).map (plain (tests := nothing H)) = hs :=
        List.map_map.trans ((List.map_congr_left fun j _ => plain_alone j).trans (List.map_id _))
      rw [← back] at asks ⊢
      refine closed.rule s σ θ (hs.map alone) (fun a mem => ?_) fun c mem => ?_
      · exact hypotheses σ a.hypotheses (plain a.judgment) θ _ ▸
          asks _ (List.mem_append_left _ (List.mem_map_of_mem mem))
      · exact hypotheses σ c.hypotheses (tested c.judgment) θ _ ▸
          asks _ (List.mem_append_right _ (List.mem_map_of_mem mem))

/-- **A page on which nothing is tested derives the same.** -/
theorem derivesOf_proving [DecidableEq V] (C : GuardedPremises.Interpretation B) (q : Query (table decl tests) B) :
    DerivesOf L.proving.logic B C (allProved q) ↔ DerivesOf L.logic B C q := by
  constructor
  · intro derived D closed
    have back (q : Query (table decl tests) B) :
        (⟨(allProved q).context, (allProved q).hypotheses.map alone, alone (allProved q).conclusion⟩ :
          Query (table decl tests) B) = q :=
      congrArg (fun hs => (⟨q.context, hs, q.conclusion⟩ : Query (table decl tests) B))
        (List.map_map.trans (List.map_id _))
    let D' : Query (table (table decl tests) (nothing H)) B → Prop :=
      fun q => D ⟨q.context, q.hypotheses.map alone, alone q.conclusion⟩
    have same : (fun q => D' (allProved q)) = D := funext fun q => congrArg D (back q)
    refine congrFun same q ▸ derived D' ((L.proving.closed_logic B C D').mpr ((L.closed_proving D').mpr ?_))
    rw [same]
    exact (L.closed_logic B C D).mp closed
  · intro derived D closed
    exact derived (fun q => D (allProved q)) ((L.closed_logic B C _).mpr
      ((L.closed_proving D).mp ((L.proving.closed_logic B C D).mp closed)))
end Proving

/-- **The page `L` whose tests are proved by the inferences `X`.** -/
def recording (L : Page cs decl tests) (X : LawSchemes cs tests) : Page cs (table decl tests) (nothing H) :=
  (L.joined X).proving

/-- It derives what `L` derives when its tests have the instances of `X`. -/
theorem derivesOf_recording [DecidableEq V] (L : Page cs decl tests) (X : LawSchemes cs tests)
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} (C : GuardedPremises.Interpretation B)
    (q : Query (table decl tests) B) :
    DerivesOf (L.recording X).logic B C (allProved q) ↔ DerivesWith L.logic B C ((X.laws B).instances decl) q :=
  ((L.joined X).derivesOf_proving C q).trans (L.derivesOf_joined X C q)

end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
