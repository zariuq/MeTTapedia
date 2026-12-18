module

public import Mettapedia.GSLT.Compilation.Correctness.RuleImageSubstitution
public import Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments

/-!
# Interpreting rules under local hypotheses

The parameters of a rule and the hypotheses of its caller specialize
independently. Each premise extends the object context by its own binders.
These openings belong to the sequent and are never assigned by the
substitution for the rule's parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments

open Mettapedia.OSLF.Binding (Signature Ctx MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment instantiate)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
  (weakenNames canonicalOpening copair)
open IndCompilation (Under OpenProof)
open TheoryMaps (JudgmentMap)

variable {S T : Signature} {X Y : Type}
  {a : X → List (MetaArity S)} {b : Y → List (MetaArity T)}
  {C : Frame S} {D : Frame T}

namespace HypotheticalPresentation

variable (G : HypotheticalPresentation a) (i : G.Site)

/-- Specializing the caller slots of a rule recovers exactly the supplied
hypotheses, independently of the values of the rule's own parameters. -/
theorem callerIn_copair (σ : Assignment (G.rule i).frame.arity C.arity)
    (hs : List (JudgmentAt a C (G.rule i).context)) :
    (G.callerIn i (hs.map JudgmentAt.head)).map
      (·.instantiate (copair S σ (callerAssignment hs))) = hs := by
  rw [callerIn, List.map_map]
  refine Eq.trans (List.map_congr_left ?_) (callerHypotheses_instantiate hs)
  intro j _
  change (j.instantiate _).instantiate (copair S σ (callerAssignment hs)) = _
  rw [JudgmentAt.instantiate_instantiate, copair_opening]

variable (φ : JudgmentMap (sequentArity a) b) {H : Presentation b}

/-- One open image for each list of caller heads suffices for arbitrary
caller hypotheses and contextual assignments on both sides. Conversely,
the instance law reconstructs every open image. The target assumptions
are arbitrary, so an unavailable premise cannot be discarded by testing
only the closed consequences of the present theory. -/
theorem open_image_iff :
    (∀ heads, OpenProof H (φ.inference (G.ruleAt i heads))) ↔
      ∀ (C : Frame S) (D : Frame T)
        (σ : Assignment (G.rule i).frame.arity C.arity)
        (hs : List (JudgmentAt a C (G.rule i).context))
        (τ : Assignment (φ.frame C).arity D.arity) (Δ : Judgment b D × Unit → Prop),
        (∀ p ∈ (G.rule i).premises,
          Under H Δ ((φ.judgment (p.sequent σ hs).encode).instantiate τ)) →
        Under H Δ ((φ.judgment (Sequent.encode ⟨(G.rule i).context, hs,
          (G.rule i).conclusion.instantiate σ⟩)).instantiate τ) := by
  constructor
  · intro proofs C D σ hs τ Δ supplied
    let heads := hs.map JudgmentAt.head
    let both := copair S σ (callerAssignment hs)
    have opened := G.callerIn_copair i σ hs
    have result := (φ.open_image_iff _).mp (proofs heads) C D both τ Δ (by
      intro q member
      obtain ⟨p, atSite, rfl⟩ := List.mem_map.mp member
      dsimp only [both,heads]
      erw [Sequent.encode_instantiate, HypotheticalPremise.sequent_instantiate,
          copair_own, opened]
      exact supplied p atSite)
    dsimp only [ruleAt, both, heads] at result
    erw [Sequent.encode_instantiate] at result
    dsimp only [Sequent.instantiate] at result
    rw [opened, JudgmentAt.instantiate_instantiate, copair_own] at result
    exact result
  · intro instances heads
    apply (φ.open_image_iff _).mpr
    dsimp only [ruleAt]
    intro C D both τ Δ supplied
    rw [Sequent.encode_instantiate]
    dsimp only [Sequent.instantiate]
    rw [JudgmentAt.instantiate_instantiate]
    apply instances C D _ _ τ Δ
    intro p atSite
    have h := supplied _ (List.mem_map_of_mem atSite)
    rw [Sequent.encode_instantiate, HypotheticalPremise.sequent_instantiate] at h
    exact h

/-- A hypothesis site must work for every instantiation of its caller.
The occurrence position is retained even for equal hypotheses. -/
theorem hypothesis_image_iff :
    (∀ (Γ : Ctx S) heads pos,
      OpenProof H (φ.inference (hypothesisRule (arity := a) Γ heads pos))) ↔
      ∀ (C : Frame S) (D : Frame T) (Γ : Ctx S)
        (hs : List (JudgmentAt a C Γ)) (j : JudgmentAt a C Γ), j ∈ hs →
        ∀ (τ : Assignment (φ.frame C).arity D.arity) (Δ : Judgment b D × Unit → Prop),
          Under H Δ ((φ.judgment (Sequent.encode ⟨Γ, hs, j⟩)).instantiate τ) := by
  constructor
  · intro proofs C D Γ hs j member τ Δ
    have recover := callerHypotheses_instantiate hs
    rw [← recover] at member
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨pos, rfl⟩ := List.mem_iff_get.mp mem
    have result := (φ.open_image_iff _).mp (proofs Γ (hs.map JudgmentAt.head) pos)
      C D (callerAssignment hs) τ Δ (fun _ m => nomatch m)
    dsimp only [hypothesisRule] at result
    rw [Sequent.encode_instantiate] at result
    dsimp only [Sequent.instantiate] at result
    rw [recover] at result
    exact result
  · intro instances Γ heads pos
    apply (φ.open_image_iff _).mpr
    dsimp only [hypothesisRule]
    intro C D σ τ Δ _
    rw [Sequent.encode_instantiate]
    dsimp only [Sequent.instantiate]
    exact instances C D Γ _ _ (List.mem_map_of_mem (List.get_mem _ pos)) τ Δ

/-- If the interpreted hypothesis and rule sites have open proofs, the
compiled target answers every translated source sequent. -/
theorem answer_image
    (use : ∀ (Γ : Ctx S) heads pos,
      OpenProof H (φ.inference (hypothesisRule (arity := a) Γ heads pos)))
    (rules : ∀ i heads, OpenProof H (φ.inference (G.ruleAt i heads)))
    {s : Sequent a C} (source : ContextualBaseChange.Replies G s) :
    ContextualBaseChange.Answer H (φ.judgment s.encode) := by
  have sites : ∀ j, OpenProof H (φ.inference (G.sequents.rule j)) := by
    intro j
    cases j with
    | hypothesis Γ heads pos => exact use Γ heads pos
    | rule site heads => exact rules site heads
  exact (ContextualBaseChange.answer_iff _ _).mpr
    ((IndCompilation.forgetHypotheses φ sites).holds
      ((ContextualBaseChange.answer_iff _ _).mp source))

#print axioms callerIn_copair
#print axioms open_image_iff
#print axioms hypothesis_image_iff
#print axioms answer_image

end HypotheticalPresentation

namespace Controls

/-- Adding the desired body as an assumption under the quantifier would
turn its premise into a hypothesis, even at the body consisting of just
the bound variable. -/
def assumesBody : HypotheticalPresentation judgeArity where
  Site := Unit
  rule _ := ⟨bodyFrame [], [], [{ allPremise [] with
    hypotheses := [(allPremise []).judgment] }], allConclusion []⟩

theorem assumed_body :
    assumesBody.Derives (B := closed) ⟨[], [], truth (allF xF)⟩ := by
  let σ := single (Γ := []) xF
  rw [show truth (F := closed) (Γ := []) (allF xF) =
    (assumesBody.rule ()).conclusion.instantiate σ from (allIntro_conclusion [] σ).symm]
  refine HypotheticalPresentation.Derives.rule (G := assumesBody) (B := closed) () σ [] ?_
  intro p mem
  change p ∈ [{ allPremise [] with hypotheses := [(allPremise []).judgment] }] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact .hypothesis (List.mem_cons_self ..)

/-- The original introduction rule is certified in every caller
context. Giving its premise one extra assumption destroys the map. -/
theorem binder_image :
    (∀ heads, OpenProof logic.sequents (logic.ruleAt (.allIntro, []) heads)) ∧
    ¬ (∀ heads, OpenProof logic.sequents (assumesBody.ruleAt () heads)) := by
  refine ⟨fun heads => IndCompilation.at_site logic.sequents (.rule (.allIntro, []) heads), ?_⟩
  intro wrong
  let f := JudgmentMap.ident (sequentArity judgeArity)
  have hypotheses : ∀ (Γ : Ctx sig) heads pos,
      OpenProof logic.sequents
        (f.inference (HypotheticalPresentation.hypothesisRule (arity := judgeArity) Γ heads pos)) := by
    intro Γ heads pos
    rw [show f = JudgmentMap.ident _ from rfl, JudgmentMap.inference_ident]
    exact IndCompilation.at_site logic.sequents (.hypothesis Γ heads pos)
  have rules : ∀ i heads, OpenProof logic.sequents (f.inference (assumesBody.ruleAt i heads)) := by
    intro i heads
    rw [show f = JudgmentMap.ident _ from rfl, JudgmentMap.inference_ident]
    exact wrong heads
  let s : Sequent judgeArity closed := ⟨[], [], truth (allF xF)⟩
  have sent := assumesBody.answer_image f hypotheses rules
    ((ContextualBaseChange.replies_iff assumesBody s).mpr assumed_body)
  have convert {A B : Frame sig} {p : Judgment (sequentArity judgeArity) A}
      {q : Judgment (sequentArity judgeArity) B} (base : A = B) (eq : HEq p q)
      (yes : ContextualBaseChange.Answer logic.sequents p) :
      ContextualBaseChange.Answer logic.sequents q := by
    subst B
    rwa [← eq_of_heq eq]
  exact fresh_underivable ((ContextualBaseChange.replies_iff logic s).mp
    (convert (JudgmentMap.frame_ident _) (JudgmentMap.judgment_ident _) sent))

#print axioms assumed_body
#print axioms binder_image

end Controls

end Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments
