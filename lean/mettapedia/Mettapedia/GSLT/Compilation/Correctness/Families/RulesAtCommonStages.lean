module

public import Mettapedia.GSLT.Compilation.Correctness.Families.OpenCompilation
public import Mettapedia.GSLT.Compilation.Correctness.Families.FixedQuestions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.AnsweredRules

/-!
# Rules with premises supplied at different stages

A rule can be used after new facts become available. Local preservation
of closed theorems alone cannot justify this. We take the least relation
closed under the actual local rules and under changes of representative
in both directions.

The required condition is cofinal. After any proposed common stage,
a later map must still act on the answers that its premises have there.
It may interpret a proper action by a path. This is weaker than a map of
the open rule systems on all arrows, and where all arrows are such maps
nothing else is required. No assumption of coherence of proof choices is
made.

What the rules derive is an answer without any condition on sorts. The
converse is a matter of the question alone. An answer about a path can
consist of parts, and it is one derivation if the parts compose at some
later stage.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Positive.Family

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages positive plain_image Plain Acts)
open Program (Reads Reading)
open Motion (observe)

variable {K : Type} [SmallCategory K] [DecidableEq K] {P : Presentation K}
    (F : Family P) (free : P.Free) (support : P.Supported)

inductive InLimit : (i : K) → (F.input i).Claim → Prop where
  | rule {i : K} {q : (F.input i).Claim} {ps : List (F.input i).Claim}
      (plain : ∀ p ∈ ps, Plain (F.input i).program p)
      (each : ∀ p ∈ ps, InLimit i p)
      (derived : (F.input i).program.system.Derives (· ∈ ps) q) : InLimit i q
  | forth {i j : K} (u : i ⟶ j) {q : (F.input i).Claim} (known : InLimit i q) :
      InLimit j ((F.action u).claim q)
  | back {i j : K} (u : i ⟶ j) {q : (F.input i).Claim}
      (known : InLimit j ((F.action u).claim q)) : InLimit i q

/-- After any leg of the cone, there is a continuation to which the source
rules can contribute, and there they act on whatever answers their premises
have. If every arrow acts on open derivations, no further condition is needed. -/
def CofinalSupport : Prop :=
  F.Open ∨ ∀ {i j : K} (u : i ⟶ j), ∃ (k : K) (v : j ⟶ k), Acts (F.action (u ≫ v))

def Holds (i : K) (q : (F.input i).Claim) :=
  (InferenceTheory.ambient (F.whole free support).F).Holds
    (InferenceTheory.inject (F.whole free support).F (P.project.obj i) q)

theorem at_image {i j : K} (u : i ⟶ j) (q : (F.input i).Claim) :
    F.Holds free support j ((F.action u).claim q) ↔ F.Holds free support i q := by
  let D := (F.whole free support).F
  exact iff_of_eq (congrArg (InferenceTheory.ambient D).Holds
    (InferenceTheory.along D (P.project.map u) q))

/-- The arrow is chosen once for the list. Equal assumptions in
different positions retain the same image and their original uses. -/
theorem gather {i : K} (ps : List (F.input i).Claim)
    (given : ∀ p ∈ ps, F.Holds free support i p) :
    ∃ (j : K) (u : i ⟶ j), ∀ p ∈ ps, answers (F.input j).program ((F.action u).claim p) := by
  let D := (F.whole free support).F
  let _ := P.filtered free support
  obtain ⟨⟨j⟩,f,proofs⟩ := InferenceTheory.gather D (fun _ => False)
    (i := P.project.obj i) ps (fun q mem => (InferenceTheory.holds_iff D _).mp (given q mem))
  obtain ⟨u,rfl⟩ := P.project.map_surjective (X := i) (Y := j) f
  exact ⟨j,u,fun p mem => (statements_iff ..).mp (proofs p mem)⟩

/-- The premises may be answered for the first time at the common stage, a
path among them in several parts. -/
theorem rule_at_stage {i : K}
    (cofinal : ∀ {j : K} (u : i ⟶ j), ∃ (k : K) (v : j ⟶ k), Acts (F.action (u ≫ v)))
    (ps : List (F.input i).Claim) (x : (F.input i).Claim)
    (facts : ∀ p ∈ ps, Plain (F.input i).program p)
    (given : ∀ p ∈ ps, F.Holds free support i p)
    (proof : (F.input i).program.system.Derives (· ∈ ps) x)
    (kind : Plain (F.input i).program x) : F.Holds free support i x := by
  obtain ⟨j,u,together⟩ := F.gather free support ps given
  obtain ⟨k,v,act⟩ := cofinal u
  have hypotheses (p) (hp : p ∈ ps) :
      Reads (.any (F.input k).program) ((F.action (u ≫ v)).claim p) := by
    rw [F.compose]
    exact (F.carry free v _ (together p hp)).2
  exact (F.facts_iff free support x).mpr
    ⟨k,u ≫ v,((plain_image _ _).mpr kind).1,act ps x facts kind proof hypotheses⟩

include free in
theorem open_route (maps : F.Open) {i j : K} (w : i ⟶ j) :
    Receiving.OpenInterpretation (F.action w) := by
  induction free.generated w with
  | id =>
    intro ps q proof
    rwa [show (F.action (𝟙 _)).claim = id from funext (F.unit _), List.map_id]
  | of u hu => exact maps u hu
  | comp_of u v _ hv ih =>
    intro ps q proof
    have carried := maps v hv _ _ (ih _ _ proof)
    rw [List.map_map] at carried
    have map := funext (F.compose u v)
    rwa [map]

variable {F} in
include free support in
/-- A diagram of open interpretations takes a derivation that mixes stages
to a proof at one of them. -/
theorem InLimit.proved (maps : F.Open) {i : K} {x : (F.input i).Claim} (known : F.InLimit i x) :
    ∃ (j : K) (u : i ⟶ j), (F.input j).program.closed ((F.action u).claim x) := by
  suffices (ruleLimit maps free support).Holds (placed maps free support x) from
    (rules_iff maps free support x).mp this
  induction known with
  | @rule i q ps _ _ derived ih =>
    let D := (installed maps free support).F ⋙ systems
    let _ := P.filtered free support
    obtain ⟨⟨j⟩,f,proofs⟩ := InferenceTheory.gather D (fun _ => False) (i := P.project.obj i) ps
      (fun p mem => (InferenceTheory.holds_iff D _).mp (ih p mem))
    obtain ⟨u,rfl⟩ := P.project.map_surjective (X := i) (Y := j) f
    exact (rules_iff maps free support q).mpr ⟨j,u,(F.open_route free maps u).carries derived
      fun p mem => (Program.closed_iff _ _).mpr (proofs p mem)⟩
  | forth u _ ih => rwa [placed_later maps free support u]
  | back u _ ih => rwa [placed_later maps free support u] at ih

/-- The rules of all stages derive only what is reported as an answer. -/
theorem limit_answered (cofinal : F.CofinalSupport) {i : K} {x : (F.input i).Claim}
    (kind : Plain (F.input i).program x) (known : F.InLimit i x) : F.Holds free support i x := by
  rcases cofinal with maps | acts
  · obtain ⟨j,u,proof⟩ := known.proved free support maps
    exact (F.facts_iff free support x).mpr
      ⟨j,u,((plain_image _ _).mpr kind).1,.proved proof⟩
  · induction known with
    | rule facts _ proof ih =>
      exact F.rule_at_stage free support acts _ _ facts
        (fun p mem => ih p mem (facts p mem)) proof kind
    | forth u _ ih =>
      exact (F.at_image free support u _).mpr (ih ((plain_image _ _).mp kind))
    | back u _ ih =>
      exact (F.at_image free support u _).mp (ih ((plain_image _ _).mpr kind))

/-- After any map there is a later stage where the path of the question, if
it asks for one, starts at a state from which paths compose. -/
def LaterComposable (i : K) (x : (F.input i).Claim) : Prop :=
  ∀ ⦃j : K⦄ (u : i ⟶ j), ∃ (k : K) (v : j ⟶ k),
    (F.input k).program.Composable ((F.action (u ≫ v)).claim x)

variable {F} in
/-- The condition is empty for a question that is not about a path. -/
theorem LaterComposable.of_other {i : K} {x : (F.input i).Claim}
    (other : ∀ s t, observe x.val ≠ .path s t) : F.LaterComposable i x :=
  fun j _ => ⟨j,𝟙 j,fun _ _ seen => absurd seen (Receiving.image_kind other _ _)⟩

variable {F} in
theorem LaterComposable.of_retypes {i : K} {x : (F.input i).Claim}
    (sorts : ∀ j, ∃ k, Nonempty (j ⟶ k) ∧ (F.input k).program.Retypes) :
    F.LaterComposable i x := by
  intro j u
  obtain ⟨k,⟨v⟩,ok⟩ := sorts j
  exact ⟨k,v,Program.Retypes.composable ok _⟩

/-- An answer is a derivation from the rules of a later stage. -/
theorem answer_in_limit {i : K} {x : (F.input i).Claim} (kind : Plain (F.input i).program x)
    (sorts : F.LaterComposable i x) (holds : F.Holds free support i x) : F.InLimit i x := by
  obtain ⟨j,u,seen⟩ := (F.facts_iff free support x).mp holds
  obtain ⟨k,v,ok⟩ := sorts u
  obtain ⟨visible,whole⟩ := (plain_image (F.action (u ≫ v)) x).mpr kind
  refine .back (u ≫ v) (.rule (ps := []) (by simp) (by simp)
    (((F.input k).program.derives_iff _ _).mpr ?_))
  apply (closed_iff_answers visible whole ok).mpr
  rw [F.compose]
  exact F.carry free v _ seen

/-- The colimit of the reported positive answers agrees with derivations
that mix rules of any number of stages. -/
theorem rules_at_common_stages (cofinal : F.CofinalSupport)
    {i : K} (x : (F.input i).Claim) (kind : Plain (F.input i).program x)
    (sorts : F.LaterComposable i x) :
    F.InLimit i x ↔ F.Holds free support i x :=
  ⟨F.limit_answered free support cofinal kind,F.answer_in_limit free support kind sorts⟩

/-- A diagram of open interpretations supplies each continuation. -/
theorem open_support (maps : F.Open) : F.CofinalSupport := .inl maps

#print axioms limit_answered
#print axioms answer_in_limit
#print axioms rules_at_common_stages

end Mettapedia.GSLT.FamilyInterpretation.Positive.Family
