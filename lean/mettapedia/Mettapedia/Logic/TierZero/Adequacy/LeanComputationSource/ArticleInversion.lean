module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.DeclarationRuns
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Articles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LogicRange
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr

/-!
# Reading a checked article back as a sequence of declarations

Every inference that can conclude `checked` comes from one of the three
article clauses. Inverting a publication recovers its declaration in the
old environment and opens the tail with exactly one new issued name.
This also covers `Also`, which checks an assertion without extending
the environment. The result is about derivability in the source logic.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open GuardedPremises (Query)
open CodedDerivations (found withRules part readings_found)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image

namespace Articles

open CodedDerivations (judgmentOf codeLogic)
open LogicRange (number_of_conclusion)
open JudgmentsWithProofs.Page

set_option smartUnfolding false
set_option Elab.async false

/-- The selected positions exhaust the introductions in all included theories. -/
theorem article_positions : ((codes.take firstOwn).zipIdx.all fun c =>
    !(judgmentOf c.1.conclusion).any (Nat.beq 8) || places.contains c.2) = true := by
  kernel_reflexivity

theorem only_articles (s : Site logicText)
    (concludes : ((pageOf logicText).conclusion s).head.index = .inl (8 : Fin LogicRange.judgmentCount)) :
    s.reading.within rules ∈ [emptyReading, extendReading, requireReading] := by
  have there : (codes.take firstOwn)[s.position.val]? = some (codeLogic formers logic s.reading) := by
    rw [← logic_coded.2, List.getElem?_map, reading_at (readings_found logic_coded.1) s]
    rfl
  have hit := List.all_eq_true.mp article_positions (codeLogic formers logic s.reading, s.position.val)
    (List.mem_zipIdx_iff_getElem?.mpr there)
  rw [number_of_conclusion s.reading concludes, Option.any_some,
    show Nat.beq 8 (8 : Fin LogicRange.judgmentCount).val = true from rfl, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] at hit
  have same : [emptyReading, extendReading, requireReading] =
      (part (found logicText) places).map (·.within rules) :=
    Except.ok.inj (rules_read.symm.trans (CodedDerivations.readings_part logic_coded.1 places_inside))
  rw [same]
  exact List.mem_map_of_mem (List.mem_filterMap.mpr
    ⟨_, hit, reading_at (readings_found logic_coded.1) s⟩)

abbrev Env (N : Type) := constants (CollectionSplices.extend (.ofList logicText.constructors))
    (fun _ : N => ⟨"Name", name_arity⟩) Empty

variable {N : Type} {p : Policy} {D : Query Judged (Env N) → Prop}

/-- Record what the first step of an article must have been. -/
def Look (p : Policy) (D : Query Judged (Env N) → Prop) (q : Query Judged (Env N)) : Prop :=
  D q ∧ ∀ t, q = ⟨[], [], checked p.term t⟩ → (publishing N p).Unfolds D t

theorem extends_look (h : ClosedSet D) : ClosedSet (Look p D) where
  empty hs u := by
    refine ⟨h.empty hs u, fun t e => ?_⟩
    cases e
    exact .inl rfl
  extend hs u S rest l r := by
    refine ⟨h.extend hs u S rest l.1 r.1, fun t e => ?_⟩
    cases e
    refine .inr (.inl ⟨S, rest, rfl, l.1, ?_⟩)
    have hrest := r.1
    rw [policy_weaken p] at hrest
    exact hrest
  require hs u S rest l r := by
    refine ⟨h.require hs u S rest l.1 r.1, fun t e => ?_⟩
    cases e
    exact .inr (.inr ⟨S, rest, rfl, l.1, r.1⟩)

theorem article_holds (h : ClosedSet D) (C : GuardedPremises.Interpretation (Env N))
    (r : Reading (withRules logicText rules)) (mem : r ∈ [emptyReading, extendReading, requireReading]) :
    r.Holds (Env N) C D := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · intro Ω σ θ hs
    exact (empty_use hs σ θ).mpr (h.empty hs _)
  · intro Ω σ θ hs
    exact (extend_use hs σ θ).mpr fun ⟨first, rest⟩ => h.extend hs _ _ _ first rest
  · intro Ω σ θ hs
    exact (require_use hs σ θ).mpr fun ⟨first, rest⟩ => h.require hs _ _ _ first rest

theorem closed_look (h : (pageOf logicText).Closed (Env N) D) :
    (pageOf logicText).Closed (Env N) (Look p D) := by
  obtain ⟨C⟩ := exists_interpretation (Env N)
  have old := (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
    (((pageOf logicText).closed_logic (Env N) C _).mpr h)
  refine ((pageOf logicText).closed_logic _ C _).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) _).mpr ⟨?_, ?_⟩)
  · intro Γ hs j mem
    refine ⟨old.hypothesis mem, fun t same => ?_⟩
    cases same
    exact (List.not_mem_nil mem).elim
  · intro s Ω _ σ θ hs ps
    by_cases concl : ((pageOf logicText).conclusion s).head.index = .inl (8 : Fin LogicRange.judgmentCount)
    · exact article_holds (extends_look (p := p) (closedSet_of_closed h)) C _
        (only_articles s concl) Ω σ θ hs ps
    · refine ⟨old.rule s Ω trivial σ θ hs (fun a mem => ?_), fun t e => ?_⟩
      · obtain ⟨q, rfl⟩ := ofClaims_of_fits fits_logic s a mem
        exact (ps _ mem).1
      · exact (concl (congrArg (fun q => q.conclusion.head.index) e)).elim

/-- In a closed context there is no further way to derive that a file is checked. -/
theorem article_exact (N : Type) (p : Policy) : (publishing N p).Exact where
  publish_injective same := by cases same; exact ⟨rfl, rfl⟩
  require_injective same := by cases same; exact ⟨rfl, rfl⟩
  publish_size S rest := show rest.size < S.size + (rest.size + 0 + 1) + 1 by omega
  require_size S rest := show rest.size < S.size + (rest.size + 0 + 1) + 1 by omega
  declared _ := rfl
  issued_ne _ _ _ := nofun
  unfolds closed := closed_look closed

theorem article_separated (N : Type) (p : Policy) : (publishing N p).Separated where
  toExact := article_exact N p
  publish_ne_stop _ _ := nofun
  require_ne_stop _ _ := nofun
  publish_ne_require _ _ _ _ := nofun

variable [DecidableEq N] (C : GuardedPremises.Interpretation (Env N))

/-- The declarations that actually appear in the article. The equivalence works
with the same finite name table in both directions. -/
theorem article_iff {steps : List (publishing N p).Step} (names : (publishing N p).Scoped [] steps) :
    DerivesWith (reconstructed logicText) (Env N) C EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf steps)⟩ ↔
    (publishing N p).Accepts (.equality _ _) [] [] steps := by
  refine Iff.trans ?_ ((article_separated N p).run_iff C names)
  refine Iff.trans ?_ (derivesWith_split (inferences logicText) C _ (ofClaims_of_fits fits_logic) _).symm
  exact iff_of_eq (congrArg (fun I => DerivesWith (inferences logicText) (Env N) C I _) equality_instances)

/-- If no names have been chosen, any closed article can be opened
using an infinite supply. Session-local lemmas are permitted here. -/
theorem exists_session_iff [Infinite N] {t : T (Env N) [] article} (closed : ∀ c, New c t) :
    DerivesWith (reconstructed logicText) (Env N) C EqualityLaw ⟨[], [], checked p.term t⟩ ↔
      ∃ ss, (publishing N p).articleOf ss = t ∧ (publishing N p).Accepts (.equality _ _) [] [] ss := by
  refine Iff.trans ?_ (Publishing.checked_iff (article_exact N p) C closed)
  refine Iff.trans ?_ (derivesWith_split (inferences logicText) C _ (ofClaims_of_fits fits_logic) _).symm
  exact iff_of_eq (congrArg (fun I => DerivesWith (inferences logicText) (Env N) C I _) equality_instances)

end Articles
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
