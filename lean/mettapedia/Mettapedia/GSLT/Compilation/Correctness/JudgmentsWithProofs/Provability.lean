module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.Pages

/-!
# A judgment is derivable exactly when it has a proof

`Page.derives_iff`: under hypotheses that carry proofs, a page derives a declared judgment exactly when the page with
proofs derives it with some proof. Nothing is assumed about the page, and nothing about how the proofs are written.

A test stands without a proof. For tests too, every derivation is one of the page with proofs (`Page.has_proof`). The
way back (`Page.of_proof`) needs some term of the sort of proofs in the context. It takes the place of the variables for
the proofs of hypotheses. A judgment that has a proof comes with such a term. So does every context with one more
variable for a proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (push)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt HypotheticalPremise Sequent)
open SortInstantiation (arities change atContext atContext_strict)
open GuardedPremises (Local Facts Query unit)
open ParametricSource (ParameterTerms)
open SuppliedJudgments
open FamilyFormation (ClosedOf Instances DerivesWith derivesWith_closed)

variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {V : Type}

/-! ## Further inferences for the tests -/

section Laws
variable {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}

/-- Further inferences for the tests: what they ask, below further variables, and what they conclude. -/
abbrev Laws (tests : Schemes H Relation) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V)) :=
  (Γ : List (Ty H V)) →
    List (Σ bs, JudgmentAt (arities (CollectionSplices.extend cs) tests V) B (bs ++ Γ)) →
      JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ → Prop

/-- The same inferences for sequents. They pass all hypotheses on. -/
inductive Laws.instances (E : Laws tests B) (decl : Schemes H Relation) : Instances (table decl tests) B
  | mk {Γ : List (Ty H V)} (hs : Facts (table decl tests) B Γ)
      {ps : List (Σ bs, JudgmentAt (arities (CollectionSplices.extend cs) tests V) B (bs ++ Γ))}
      {j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ} (law : E Γ ps j) :
      E.instances decl (ps.map fun p => ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested p.2⟩) ⟨Γ, hs, tested j⟩

/-- The inferences are preserved by substitution. -/
def Laws.Stable (E : Laws tests B) : Prop :=
  ∀ {Γ Δ : List (Ty H V)} (δ : Local B Γ Δ)
    {ps : List (Σ bs, JudgmentAt (arities (CollectionSplices.extend cs) tests V) B (bs ++ Γ))}
    {j : JudgmentAt (arities (CollectionSplices.extend cs) tests V) B Γ}, E Γ ps j →
      E Δ (ps.map fun p => ⟨p.1, moved (liftSub δ p.1) p.2⟩) (moved δ j)
end Laws

namespace Page

section Theorem
variable [DecidableEq V] {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  (L : Page cs decl tests) {P : ProofSort H} (W : L.Proofs P) (C : GuardedPremises.Interpretation B)
  (E : Laws tests B) (stable : E.Stable)

include stable in
/-- **Every derivation has a proof**: in every context, and under proofs of its hypotheses. -/
theorem lift {D : Query (table (withProofs P decl) tests) B → Prop} (closed : L.ClosedWithProofs B W D)
    (further : (E.instances _).Holds D) {q : Query (table decl tests) B}
    (derived : DerivesWith L.logic B C (E.instances decl) q) :
    ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ) (hs' : Facts (table (withProofs P decl) tests) B Δ),
      Covered δ q.hypotheses hs' → ∃ j', forget j' = moved δ q.conclusion ∧ D ⟨Δ, hs', j'⟩ := by
  refine derived (fun q => ∀ (Δ : List (Ty H V)) (δ : Local B q.context Δ)
    (hs' : Facts (table (withProofs P decl) tests) B Δ),
      Covered δ q.hypotheses hs' → ∃ j', forget j' = moved δ q.conclusion ∧ D ⟨Δ, hs', j'⟩)
    ((L.closed_logic B C _).mpr ⟨?_, ?_⟩) ?_
  · intro Γ hs j mem Δ δ hs' covered
    obtain ⟨h', mem', same⟩ := covered j mem
    exact ⟨h', same, closed.hypothesis mem'⟩
  · intro s Ω σ θ hs asks checks Δ δ hs' covered
    have one {bs : List (Ty H (L.Parameters s))} (hyps j)
        (given : ∀ (Δ : List (Ty H V)) (δ : Local B (premise (rs := table decl tests) (A := L.frame s)
          (bs := bs) σ hyps j θ hs).context Δ) (hs' : Facts (table (withProofs P decl) tests) B Δ),
          Covered δ (premise σ hyps j θ hs).hypotheses hs' →
            ∃ j', forget j' = moved δ (premise σ hyps j θ hs).conclusion ∧ D ⟨Δ, hs', j'⟩) :
        ∃ j', forget j' = renamed (across P σ hyps.length bs) (read (rs := table decl tests) σ (push δ θ) bs j) ∧
          D ⟨_, provedFacts σ hyps (push δ θ) hs', j'⟩ := by
      obtain ⟨j', same, derived⟩ := given _ (past σ P hyps.length bs δ) _ (covered_premise σ hyps j θ δ covered)
      refine ⟨j', same.trans ((moved_past σ _ δ _).trans (congrArg _ ?_)), derived⟩
      exact (read_push σ θ δ bs j).symm
    have proofs (k : Fin (L.asks s).length) :
        ∃ p : Term (ParameterTerms (CollectionSplices.extend cs) B)
            ((guarded P ((L.asks s).get k).hypotheses.length ((L.asks s).get k).binders).map (Ty.subst σ) ++ Δ)
            (P.at V),
          D ⟨_, provedFacts σ ((L.asks s).get k).hypotheses (push δ θ) hs',
            asked p (renamed (across P σ _ _) (read (rs := decl) σ (push δ θ) _ ((L.asks s).get k).judgment))⟩ := by
      obtain ⟨j', same, derived⟩ := one _ _ (asks _ (List.get_mem _ k))
      obtain ⟨p, rfl⟩ := forget_eq_plain (j := renamed (across P σ _ _)
        (read (rs := decl) σ (push δ θ) _ ((L.asks s).get k).judgment)) same
      exact ⟨p, derived⟩
    choose p derived using proofs
    refine ⟨_, ?_, closed.rule s σ (push δ θ) p hs' derived fun c mem => ?_⟩
    · refine (forget_answer σ (L.values (push δ θ) p) (W.answer s)).trans ?_
      rw [W.forgets s]
      exact (answer_lifted σ P (L.proofs P s) (L.values (push δ θ) p) (L.conclusion s)).trans
        (answer_push σ θ δ (L.conclusion s))
    · obtain ⟨j', same, derived⟩ := one _ _ (checks c mem)
      exact forget_eq_tested (j := renamed (across P σ _ _)
        (read (rs := tests) σ (push δ θ) _ c.judgment)) same ▸ derived
  · intro ps q instanced all Δ δ hs' covered
    obtain ⟨hs, law⟩ := instanced
    refine ⟨tested (moved δ _), rfl, further _ _ (.mk hs' (stable δ law)) fun p mem => ?_⟩
    obtain ⟨p₁, mem₁, rfl⟩ := List.mem_map.mp mem
    obtain ⟨p₀, mem₀, rfl⟩ := List.mem_map.mp mem₁
    obtain ⟨j', same, derived⟩ := all _ (List.mem_map.mpr ⟨p₀, mem₀, rfl⟩) _ (liftSub δ p₀.1) _
      (covered.weaken p₀.1)
    exact forget_eq_tested (j := moved (liftSub δ p₀.1) p₀.2) same ▸ derived

/-- There is some term of the sort of proofs. -/
abbrev Inhabited (P : ProofSort H) (B : Frame (Constructor.signature (CollectionSplices.extend cs) V))
    (Γ : List (Ty H V)) : Prop :=
  Nonempty (Term (ParameterTerms (CollectionSplices.extend cs) B) Γ (P.at V))

include stable in
/-- **What has a proof is derivable**, in every context with some term of the sort of proofs, and under what its
hypotheses say. -/
theorem lower {D : Query (table decl tests) B → Prop} (closed : L.Closed B D)
    (further : (E.instances decl).Holds D) {q : Query (table (withProofs P decl) tests) B}
    (derived : DerivesWith (L.checker W) B C (E.instances _) q) :
    ∀ (Δ : List (Ty H V)) (ρ : Local B q.context Δ) (hs : Facts (table decl tests) B Δ),
      Inhabited P B Δ → Granted ρ q.hypotheses hs → D ⟨Δ, hs, moved ρ (forget q.conclusion)⟩ := by
  have deeper (bs : List (Ty H V)) {Δ : List (Ty H V)} (some : Inhabited P B Δ) : Inhabited P B (bs ++ Δ) :=
    some.map (rename (S := ParameterTerms (CollectionSplices.extend cs) B)
      fun _ v => weakenVar (S := ParameterTerms (CollectionSplices.extend cs) B) bs v)
  refine derived (fun q => ∀ (Δ : List (Ty H V)) (ρ : Local B q.context Δ) (hs : Facts (table decl tests) B Δ),
    Inhabited P B Δ → Granted ρ q.hypotheses hs → D ⟨Δ, hs, moved ρ (forget q.conclusion)⟩)
    ((L.closed_checker B C W _).mpr ⟨?_, ?_⟩) ?_
  · intro Γ hs' j mem Δ ρ hs _ granted
    exact closed.hypothesis (granted j mem)
  · intro s Ω σ θ p hs' asks checks Δ ρ hs some granted
    have concluded : forget (answer (rs := table (withProofs P decl) tests) σ (L.values θ p) (W.answer s)) =
        answer (rs := table decl tests) σ θ (L.conclusion s) := by
      refine (forget_answer σ (L.values θ p) (W.answer s)).trans ?_
      rw [W.forgets s]
      exact answer_lifted σ P (L.proofs P s) (L.values θ p) (L.conclusion s)
    have one {bs : List (Ty H (L.Parameters s))} (hyps j)
        (j' : JudgmentAt (arities (CollectionSplices.extend cs) (table (withProofs P decl) tests) V) B
          ((guarded P hyps.length bs).map (Ty.subst σ) ++ Ω))
        (same : forget j' = renamed (across P σ hyps.length bs)
          (read (rs := table decl tests) (A := L.frame s) σ θ bs j))
        (given : ∀ (Δ : List (Ty H V)) (ρ : Local B ((guarded P hyps.length bs).map (Ty.subst σ) ++ Ω) Δ)
          (hs : Facts (table decl tests) B Δ), Inhabited P B Δ → Granted ρ (provedFacts σ hyps θ hs') hs →
            D ⟨Δ, hs, moved ρ (forget j')⟩) :
        D (premise σ hyps j (push ρ θ) hs) := by
      obtain ⟨τ, agree⟩ := exists_across P σ hyps.length bs (liftSub ρ (bs.map (Ty.subst σ)))
        (.inr (deeper (bs.map (Ty.subst σ)) some))
      have derived := given _ τ _ (deeper _ some) (granted_premise σ hyps j θ ρ granted τ agree)
      rw [same, moved_renamed] at derived
      have value : moved (fun s v => τ s (across P σ hyps.length bs s v)) (read (rs := table decl tests) σ θ bs j) =
          read (rs := table decl tests) σ (push ρ θ) bs j := by
        rw [read_push]
        exact congrArg (fun κ => moved κ _) (funext fun s => funext fun v => agree s v)
      rw [value] at derived
      exact derived
    have result := closed.rule s σ (push ρ θ) hs
      (fun a mem => by
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp mem
        exact one _ _ _ rfl (asks k))
      (fun c mem => one _ _ _ rfl (checks c mem))
    rw [answer_push, ← concluded] at result
    exact result
  · intro ps q instanced all Δ ρ hs some granted
    obtain ⟨hs', law⟩ := instanced
    refine further _ _ (.mk hs (stable ρ law)) fun p mem => ?_
    obtain ⟨p₁, mem₁, rfl⟩ := List.mem_map.mp mem
    obtain ⟨p₀, mem₀, rfl⟩ := List.mem_map.mp mem₁
    exact all _ (List.mem_map.mpr ⟨p₀, mem₀, rfl⟩) _ (liftSub ρ p₀.1) _ (deeper p₀.1 some) (granted.weaken p₀.1)

variable {Γ : List (Ty H V)} {hs : Facts (table (withProofs P decl) tests) B Γ}

include stable in
/-- **What is derivable has a proof**, from the proofs of the hypotheses. -/
theorem has_proof {j : JudgmentAt (arities (CollectionSplices.extend cs) (table decl tests) V) B Γ}
    (derived : DerivesWith L.logic B C (E.instances decl) ⟨Γ, hs.map forget, j⟩) :
    ∃ j', forget j' = j ∧ DerivesWith (L.checker W) B C (E.instances _) ⟨Γ, hs, j'⟩ := by
  obtain ⟨closed, further⟩ := derivesWith_closed (L.checker W) B C (E.instances _)
  obtain ⟨j', same, proved⟩ := L.lift W C E stable ((L.closed_checker B C W _).mp closed) further derived Γ
    (unit B) hs fun h mem => by
      obtain ⟨h', mem', rfl⟩ := List.mem_map.mp mem
      exact ⟨h', mem', (moved_unit _).symm⟩
  exact ⟨j', same.trans (moved_unit j), proved⟩

include stable in
/-- **What the page with proofs derives is derivable**, in a context with some term of the sort of proofs. -/
theorem of_proof (some : Inhabited P B Γ)
    {j : JudgmentAt (arities (CollectionSplices.extend cs) (table (withProofs P decl) tests) V) B Γ}
    (proved : DerivesWith (L.checker W) B C (E.instances _) ⟨Γ, hs, j⟩) :
    DerivesWith L.logic B C (E.instances decl) ⟨Γ, hs.map forget, forget j⟩ := by
  obtain ⟨closed, further⟩ := derivesWith_closed L.logic B C (E.instances decl)
  have derived := L.lower W C E stable ((L.closed_logic B C _).mp closed) further proved Γ (unit B)
    (hs.map forget) some fun h mem => by
      rw [moved_unit]
      exact List.mem_map_of_mem mem
  rwa [moved_unit] at derived

include stable in
/-- **A declared judgment is derivable exactly when it has a proof**, under hypotheses that carry proofs. -/
theorem derives_iff (hs : Facts (table (withProofs P decl) tests) B Γ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) decl V) B Γ) :
    DerivesWith L.logic B C (E.instances decl) ⟨Γ, hs.map forget, plain j⟩ ↔
      ∃ p, DerivesWith (L.checker W) B C (E.instances _) ⟨Γ, hs, asked p j⟩ := by
  constructor
  · intro derived
    obtain ⟨j', same, proved⟩ := L.has_proof W C E stable derived
    obtain ⟨p, rfl⟩ := forget_eq_plain same
    exact ⟨p, proved⟩
  · rintro ⟨p, proved⟩
    exact L.of_proof W C E stable ⟨p⟩ proved
end Theorem

end Page

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
