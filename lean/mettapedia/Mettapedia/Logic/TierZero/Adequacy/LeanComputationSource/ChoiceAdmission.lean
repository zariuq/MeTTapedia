module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAdmission
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PropextAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Hilbert choice (`Choice` / `Classical.choice`) from the authored Lean logic to the specification

This module bridges `Choice` (`LeanAxioms.module`, Lean's `Classical.choice.{u}`)
through the actual authored admission rules, earlier environment premise (`Nonempty.{u}`
at original universe arity `1`), original universe ordering (`n = 1` via
`LevelTransport.publish`, `TelescopePublication.allows`, `BinderOrder`, and
`ExportOrder.turn 1`), and safe policy admission steps across both kernel revisions
(`Revision.v436` and `Revision.v438`), together with positive and refusal controls:

* **Literal rule extraction & sole-rule `Focus.Covers` inversion**:
  `choice_read`, `chCovers`, `chMisses`, `choice_iff`, `choice_published_iff`,
  `choiceType_inj`, `choice_recovers_nonempty`, and
  `choice_of_published_nonempty` on `reconstructed logicText`.
* **Authored `Nonempty` block alignment with `HeaderArticle.first_header`**:
  `nonemptyBlock_eq_body`, `nonemptyHeader_block_eq_scheme`, and
  `nonempty_first_header` connect the `Nonempty` scheme demanded by `Choice`
  directly to `HeaderArticle.first_header`, uniquely recovering `Nonempty`'s
  header telescope `[.sort (.param 0), .sort .zero]`.
* **Original universe ordering (`n = 1`) & `FieldIndices.Scope.write` agreement**:
  `choice_binder_order_commutes`, `write_choiceType`, and `turn_one_eq_self`.
* **Safe specification admission across both editions (`Spec.Revision`)**:
  `NonemptyInstalled.mono`, `choiceType_levelWF`, unconditional
  `choiceType_typed` in `Spec.Revision.Derives` (no fuel, no erasure
  requirement), `choice_step_v438`, `choice_step_v436`, a concrete closed
  `Nonempty` environment witness (`nonemptyEnv`), and the end-to-end
  authored-to-spec bridges `choice_article_to_spec_v438` and
  `choice_article_to_spec_v436`.
* **Positive and refusal controls**: `controls_authored` (positive admission from
  published `Nonempty`; refusal on empty library, wrong inductive `Eq` in place
  of `Nonempty`, wrong policies `sealed`/`propext`/`sound`, and forged statement
  `∀ A : Sort u, A`) and `controls_spec` (positive concrete `Nonempty` admission
  on both `.v436` and `.v438`; refusal on missing `Nonempty`, unsafe `Nonempty`,
  sealed policy, wrong universe arity `U = 0`, and forged statement on both
  revisions).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Fields)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts Local unit empty)
open CodedDerivations
open FamilyFormation
open ParametricSource (objects ParameterTerms)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J name scheme issued issuedAt Policy policy admitted checked publishing image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

open UnseenValues (expr level head value saying assumed primitive declared atLevel const
  headSays convert sameLevel forLevels forAll sortAt zeroAt prop
  saysAt sameLevelAt forLevelsAt sayingAt assumedAt constAt atLevelAt
  operationOf firstOf secondOf saysOperation)
open scoped UnseenValues
open ConstructorLookup (pos first)
open AppliedFamily (appAt field)
open Elimination (under block paramAt formerAt whereAt singleAt)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open InductiveAdmission (declaration declarationAt)
open Ordinary (From from_iff params)
open DeclarationOrder (Library Allows after)
open Files (Names Issued)
open QuotientMembers (underN pushN pushN_constantAt
  writtenUnder writtenUnder_replicate
  memberAt appExprAt piExprAt appExpr member)
open QuotientAdmission (nameConst u0 spine_one_eq reverse_one_eq_id turn_one_eq_self
  eqScheme isOtherOp isOtherOp_false)
open PropextAdmission (equalPropositions_iff)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace ChoiceAdmission

/-! ## Authored `Nonempty` and `Classical.choice` syntax -/

noncomputable section AuthoredSyntax
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

section
variable (τ : Parameter [] → Ty H V)

/-- The `Nonempty` block body at level `u` as written in `Choice`:
`Parameter (Sort u) ^A. Former Prop ^J. Where (Constructor (A → J) (Complete Done))`. -/
def nonemptyBlockAt (u : T B Ω level) : T B Ω block :=
  paramAt τ (sortAt τ u)
    (formerAt τ (sortAt τ (zeroAt τ))
      (whereAt τ (singleAt τ (Returned.fieldAt τ (.var (.succ .zero)) (.var (.succ .zero))))))

/-- `Inductive zero E r (nonemptyBlock u)` as written in `Choice`. -/
def nonemptySchemeAt (u : T B Ω level) (E : T B Ω elimination) (r : T B Ω recTy) : T B Ω scheme :=
  declarationAt τ (zeroAt τ) E r (nonemptyBlockAt τ u)

/-- `Π (A : Sort u), Nonempty.{u} A → A`, the authored statement of `Classical.choice.{u}`. -/
def choiceTypeAt (n : T B Ω head) (u : T B Ω level) : T B Ω expr :=
  piExprAt τ (sortAt τ u)
    (piExprAt τ
      (appExprAt τ
        (constAt τ (memberAt τ (underN 1 n) (InductiveAdmission.firstAt τ)))
        (.var .zero))
      (.var (.succ .zero)))

end

/-- The `Nonempty` block body at level `u`. -/
abbrev nonemptyBlock (u : T B Ω level) : T B Ω block := nonemptyBlockAt noSorts u

/-- The `Nonempty` inductive scheme at level `u` demanded by `Choice`. -/
abbrev nonemptyScheme (u : T B Ω level) (E : T B Ω elimination) (r : T B Ω recTy) : T B Ω scheme :=
  nonemptySchemeAt noSorts u E r

/-- The authored statement of `Classical.choice.{u}`. -/
abbrev choiceType (n : T B Ω head) (u : T B Ω level) : T B Ω expr :=
  choiceTypeAt noSorts n u

/-- `Nonempty`'s header telescope in `FormationSpine.Header` over `params 1`. -/
def nonemptyHeader {N : Type} : FormationSpine.Header (Names N) (params 1) (expr :: expr :: params 1) :=
  .parameter (sortAt noSorts u0) (.former prop .stop)

/-- `Nonempty`'s single family row (`Nonempty.intro : A → J`) in `InductiveFiles.Family`. -/
def nonemptyFamily {N : Type} : InductiveFiles.Family (Names N) (expr :: expr :: params 1) :=
  ⟨.zero, none, [.add (.var (.succ .zero)) (.result [])]⟩

/-- `InductiveFiles.body nonemptyHeader [nonemptyFamily]` is literally `nonemptyBlock u0`. -/
theorem nonemptyBlock_eq_body {N : Type} :
    InductiveFiles.body (nonemptyHeader (N := N)) [nonemptyFamily] = nonemptyBlock u0 := rfl

/-- `HeaderArticle.block` for `Nonempty` at `params 1` equals `LevelTransport.publish (nonemptyScheme u0 E r)`. -/
theorem nonemptyHeader_block_eq_scheme {N : Type}
    (E : T (Names N) (params 1) elimination) (r : T (Names N) (params 1) recTy) :
    HeaderArticle.block (zeroAt noSorts) E r (nonemptyHeader (N := N)) [nonemptyFamily] =
      LevelTransport.publish (nonemptyScheme u0 E r) := by
  unfold HeaderArticle.block
  rw [nonemptyBlock_eq_body]
  rfl

/-- At `params 1`, `BinderOrder.read` and `BinderOrder.restore` establish exact equivalence
between declaration order and publication order on well-formed 1-universe expressions. -/
theorem choice_binder_order_commutes {N : Type} (M : Places N) {D : ConstantTable.Table}
    {x : T (Names N) (params 1) expr} {e : Spec.Expr} (wf : e.LevelWF 1) :
    LocalSyntax.Reads D 1 0 (HeaderContexts.atTerm M x) e ↔
      LocalSyntax.Reads D 1 0 (HeaderContexts.atTerm M (rename (LevelTransport.reverse 1) x))
        (ExportOrder.turn 1 e) :=
  ⟨BinderOrder.read M, fun h => by
    have hBack := BinderOrder.restore M h
    rwa [ExportOrder.twice wf] at hBack⟩

end AuthoredSyntax

/-! ## Exact `FieldIndices.Scope.write` agreement with `Spec.canonicalChoiceType` -/

section WriteAgreement
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- A `FieldIndices.Scope` interpreting `.param 0` and `Nonempty.{u}`. -/
structure ChoiceScope (env : FieldIndices.Scope B Ω) (n : T B Ω head) (u : T B Ω level) : Prop where
  param0 : env.universeAt (.param 0) = u
  nonemptyConst : env.constantAt nonemptyName [.param 0] = member n first

private theorem underN_member_first (k : Nat) (h : T B Ω head) :
    underN k (member h first) = member (underN k h) first := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg under ih

private theorem write_forall {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {a b : Spec.Expr} {x : T B Γ expr} {y : T B (expr :: Γ) expr}
    (ha : env.write a = some x) (hb : env.push.write b = some y) :
    env.write (.forallE a b) = some (field x y) := by
  rw [FieldIndices.Scope.write, ha, hb]; rfl

private theorem write_app {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {f a : Spec.Expr} {x y : T B Γ expr}
    (hf : env.write f = some x) (ha : env.write a = some y) :
    env.write (.app f a) = some (appExpr x y) := by
  rw [FieldIndices.Scope.write, hf, ha]; rfl

private theorem write_sort {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {l : VLevel} {u : T B Γ level} (hl : env.universeAt l = u) :
    env.write (.sort l) = some (sortAt noSorts u) := by
  rw [FieldIndices.Scope.write, hl]

private theorem write_const {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {c : Name} {us : List VLevel} {h : T B Γ head}
    (hc : env.constantAt c us = h) :
    env.write (.const c us) = some (const h) := by
  rw [FieldIndices.Scope.write, hc]

/-- `Classical.choice.{u}`: exact `FieldIndices.Scope.write` agreement with `Spec.canonicalChoiceType`. -/
theorem write_choiceType {env : FieldIndices.Scope B Ω} {n : T B Ω head} {u : T B Ω level}
    (sc : ChoiceScope env n u) :
    env.write canonicalChoiceType = some (choiceType n u) := by
  refine write_forall _ (write_sort _ sc.param0)
    (write_forall _ (write_app _ (write_const _ ?_) rfl) rfl)
  change (pushN 1 env).constantAt nonemptyName [.param 0] = member (underN 1 n) first
  rw [pushN_constantAt, sc.nonemptyConst, underN_member_first]

end WriteAgreement

/-! ## Literal rule extraction and `Focus.Covers` inversion for `Choice` -/

section ChoiceInversion

def chSites : List Nat := evaluated% [names.idxOf "Choice"]
def chOtherSites : List Nat := evaluated%
  (["Axiom", "Definition", "Theorem", "Opaque", "Polymorphic",
    "Declare", "DeclareQuotient", "DeclareTexts", "DeclareEncoding", "DeclareRule",
    "EqualPropositions", "EqualClasses"].map names.idxOf)
def choosePolicyId : Nat := evaluated% (operationNames.idxOf "Choose")

/-- Positive disjointness test across the 12 other `admitted` rules. -/
def chElsewhere : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ p (.cons _ (.node (.inl (.operation i _)) fields) _)) =>
    !(i == saysOperation) || isOtherOp choosePolicyId p ||
      match fields with
      | .cons _ _ (.cons _ v _) => isOtherOp Ordinary.assumedTag v
      | _ => false
  | _ => false

def chSeparateAt : Nat → Bool := Focus.testAt chElsewhere chOtherSites
kernel_checks chSeparate : chSeparateAt below 12

theorem chCovers : Focus.Covers (judgment% "admitted") chSites chOtherSites chElsewhere where
  all := by kernel_reflexivity
  other := chSeparate

/-- Focused predicate on an instantiated judgment: policy `Choose` and scheme `Says _ Assumed`. -/
def isChooseAssumption (t : Tree) : Bool :=
  ((firstOf t).bind operationOf).any (· == choosePolicyId) &&
  ((secondOf t).bind operationOf).any (· == saysOperation) &&
  (((secondOf t).bind secondOf).bind operationOf).any (· == Ordinary.assumedTag)

theorem chMisses (t : SchemeTree) (h : chElsewhere t = true) (ss : List SortCode) (vs : List Tree) :
    isChooseAssumption (instanceOf ss vs 0 t) = false := by
  match t, h with
  | .node (.inl (.judgment j js)) (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest)), h =>
    have hFirst : firstOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest)))) =
        some (instanceOf ss vs (0 + n) p) := by kernel_rfl
    have hSecOp : (secondOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest))))).bind operationOf =
        some i := by kernel_rfl
    unfold isChooseAssumption
    rw [hFirst, hSecOp, Option.bind_some, Option.any_some]
    unfold chElsewhere at h
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | hVal
    · rcases Bool.or_eq_true _ _ |>.mp h1 with hNotSays | hNotChoose
      · rw [Bool.not_eq_true'] at hNotSays
        rw [hNotSays, Bool.and_false, Bool.false_and]
      · rw [isOtherOp_false hNotChoose, Bool.false_and, Bool.false_and]
    · cases fields with
      | nil => cases hVal
      | cons a₁ f₁ rest₁ =>
        cases rest₁ with
        | nil => cases hVal
        | cons a₂ f₂ rest₂ =>
          have hValTerm : (secondOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
              (.cons n p (.cons m (.node (.inl (.operation i ls))
                (.cons a₁ f₁ (.cons a₂ f₂ rest₂))) rest))))).bind secondOf =
              some (instanceOf ss vs (0 + m + a₂) f₂) := by kernel_rfl
          rw [hValTerm, Option.bind_some, isOtherOp_false hVal, Bool.and_false]

abbrev chRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules chSites

noncomputable def choiceReading : Reading (withRules logicText chRules) :=
  let E := scope (names := [])
    [("n", head), ("u", level), ("E", elimination), ("r", recTy)]
  let n : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (1 : Fin 4))) .nil
  let el : T (unknowns E) [] elimination := .op (.inr (.mk (2 : Fin 4))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E
    ([premise [] (headSays n (nonemptyScheme u el r))],
      admitted Policy.choose.term (saying (choiceType n u) assumed))

theorem choice_read :
    readings (withRules logicText chRules) = .ok [choiceReading] := by
  kernel_reflexivity

theorem choice_present :
    [choiceReading] = (part (found logicText) chSites).map (·.within chRules) := by
  have inside : ∀ i ∈ chSites, i < logicText.rules.length := by
    have ok : chSites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  exact Except.ok.inj (choice_read.symm.trans (readings_part logic_coded.1 inside))

section CHClosed
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

private def four {P : Fin 4 → Type}
    (x0 : P 0) (x1 : P 1) (x2 : P 2) (x3 : P 3) : ∀ i, P i :=
  fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3

theorem choice_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given choiceReading σ B Ω) :
    let n : T B Ω head := kernel! θ (0 : Fin 4)
    let u : T B Ω level := kernel! θ (1 : Fin 4)
    let el : T B Ω elimination := kernel! θ (2 : Fin 4)
    let r : T B Ω recTy := kernel! θ (3 : Fin 4)
    Goes C D hs choiceReading σ θ ↔
      (D ⟨Ω, hs, headSays n (nonemptyScheme u el r)⟩ →
        D ⟨Ω, hs, admitted Policy.choose.term (saying (choiceType n u) assumed)⟩) := by
  intro n u el r
  refine imp_congr
    (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written n)
        (nonemptySchemeAt (image σ) (written u) (written el) (written r))⟩)
      (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := Articles.admittedAt (image σ) (Articles.policyAt (image σ) .choose)
      (sayingAt (image σ)
        (piExprAt (image σ) (sortAt (image σ) (written u))
          (piExprAt (image σ)
            (appExprAt (image σ)
              (constAt (image σ) (memberAt (image σ) (writtenUnder (List.replicate 1 expr) n)
                (InductiveAdmission.firstAt (image σ))))
              (.var .zero))
            (.var (.succ .zero))))
        (assumedAt (image σ))))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, writtenUnder_replicate]; rfl)

/-- Exact premises of `Choice` (`Classical.choice`). -/
def CHNeeds (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (A : T B Ω expr) : Prop :=
  ∃ (n : T B Ω head) (u : T B Ω level),
    A = choiceType n u ∧
    ∃ (el : T B Ω elimination) (r : T B Ω recTy),
      D ⟨Ω, hs, headSays n (nonemptyScheme u el r)⟩

def CHIntroduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {n u el r},
    D ⟨Γ, hs, headSays n (nonemptyScheme u el r)⟩ →
    D ⟨Γ, hs, admitted Policy.choose.term (saying (choiceType n u) assumed)⟩

variable (C) in
theorem ch_intro_iff :
    (∀ r ∈ part (found logicText) chSites, r.Holds B C D) ↔ CHIntroduces D := by
  have within : (∀ r ∈ part (found logicText) chSites, r.Holds B C D) ↔
      (∀ r ∈ [choiceReading], r.Holds B C D) := by
    rw [choice_present, List.forall_mem_map]; rfl
  rw [within]
  simp only [List.mem_singleton, forall_eq]
  constructor
  · intro pass Γ hs n u el r hNe
    exact (choice_use hs noSorts (four (kernel! n) (kernel! u) (kernel! el) (kernel! r))).mp
      (pass _ _ _ hs) hNe
  · intro step _ σ θ hs
    exact (choice_use hs σ θ).mpr fun hNe => step hNe

theorem ch_introduces (d : (pageOf logicText).Closed B D) : CHIntroduces D := by
  obtain ⟨I⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B I D).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B I D).mpr d))).2
  intro Γ hs n u el r hNe
  exact (ch_intro_iff I).mp (fun r mem => known r (mem_of_part mem)) hNe

def CHRecovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Ordinary.Clear a) →
    ∀ A, q.conclusion = admitted Policy.choose.term (saying A assumed) → CHNeeds D q.hypotheses A

omit [DecidableEq V] in
theorem ch_other {q : Query Judged B} (h : Ordinary.Clear q.conclusion) : CHRecovers D q :=
  fun _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem ch_closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ CHRecovers D q) := by
  obtain ⟨I⟩ := exists_interpretation B
  refine chCovers.closed I d (fun mem hs => ch_other (hs _ mem) hs)
    (fun q apart => ch_other apart) ?_ ((ch_intro_iff I).mpr ?_)
  · intro t h ss vs q shap _ A eq
    have hFalse := chMisses t h ss vs
    rw [← shap, eq] at hFalse
    have hTrue : isChooseAssumption (shape LogicRange.numbers
        (plain (admitted Policy.choose.term (saying A assumed)))) = true := by
      unfold isChooseAssumption
      have h1 : (firstOf (shape LogicRange.numbers
          (plain (admitted Policy.choose.term (saying A assumed))))).bind operationOf =
          some choosePolicyId := by kernel_rfl
      have h2 : (secondOf (shape LogicRange.numbers
          (plain (admitted Policy.choose.term (saying A assumed))))).bind operationOf =
          some saysOperation := by kernel_rfl
      have h3 : ((secondOf (shape LogicRange.numbers
          (plain (admitted Policy.choose.term (saying A assumed))))).bind secondOf).bind operationOf =
          some Ordinary.assumedTag := by kernel_rfl
      rw [h1, h2, h3]; rfl
    exact False.elim (Bool.false_ne_true (hFalse.symm.trans hTrue))
  · intro Γ hs n u el r hNe
    refine ⟨ch_introduces d hNe.1, fun _ A same => ?_⟩
    cases same
    exact ⟨n, u, rfl, el, r, hNe.1⟩

variable {A_lines : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

/-- **Exact bidirectional (`↔`) inversion of `Choice` (`Classical.choice`) in
`reconstructed logicText`**: under `Policy.choose`, an assumption `Says A Assumed`
is admitted iff `A = choiceType n u` for a head `n` saying `Nonempty` at level `u`. -/
theorem choice_iff
    (clean : ∀ a, A_lines a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (A : T B Ω expr) :
    From A_lines ⟨Ω, hs, admitted Policy.choose.term (saying A assumed)⟩ ↔
      CHNeeds (From A_lines) hs A := by
  refine ⟨fun h => ?_, ?_⟩
  · refine (h _ (ch_closed (D := From A_lines) (pageOf logicText).derivesBy_closed) ?_).2 localFacts A rfl
    intro ps q rule all
    refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), ch_other ?_⟩
    rcases rule with law | line
    · cases law; nofun
    · cases line with
      | line _ hit => exact clean _ hit
  · rintro ⟨n, u, rfl, el, r, hNe⟩
    exact ch_introduces (pageOf logicText).derivesBy_closed hNe

end CHClosed

/-- **Exact bidirectional specification of `Choice` (`Classical.choice`) at published
level order (`n = 1`)**. -/
theorem choice_published_iff {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (A : T (Names N) (params 1) expr) :
    Allows C .choose old (LevelTransport.publish (saying A assumed)) ↔
      CHNeeds (From (Issued old)) (Ordinary.context N 1) A := by
  rw [TelescopePublication.allows C, Ordinary.open_levels C,
    choice_iff Ordinary.issued_clear (Ordinary.context_clear 1)]

private theorem under_inj {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {s : Ty H V} {a b : T B Γ s}
    (h : under a = under b) : a = b := by
  have hInst := congrArg (fun z => Mettapedia.OSLF.Binding.inst z (prop : T B Γ expr)) h
  simpa [under, Mettapedia.OSLF.Binding.inst_weaken] using hInst

/-- `choiceType` is injective in both components `(n, u)`. -/
theorem choiceType_inj {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
    {n₁ n₂ : T B Ω head} {u₁ u₂ : T B Ω level}
    (eq : choiceType n₁ u₁ = choiceType n₂ u₂) :
    n₁ = n₂ ∧ u₁ = u₂ := by
  have stripPiBoth : ∀ {Γ : List (Ty H V)} {d₁ d₂ : T B Γ expr} {b₁ b₂ : T B (expr :: Γ) expr},
      field d₁ b₁ = field d₂ b₂ → d₁ = d₂ ∧ b₁ = b₂ := by
    intro _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
  have stripApp : ∀ {Γ : List (Ty H V)} {f₁ f₂ a₁ a₂ : T B Γ expr},
      appExpr f₁ a₁ = appExpr f₂ a₂ → f₁ = f₂ ∧ a₁ = a₂ := by
    intro _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
  have stripConst : ∀ {Γ : List (Ty H V)} {h₁ h₂ : T B Γ head},
      const h₁ = const h₂ → h₁ = h₂ := by
    intro _ _ _ h; cases h; rfl
  have stripMember : ∀ {Γ : List (Ty H V)} {h₁ h₂ : T B Γ head} {p₁ p₂ : T B Γ pos},
      member h₁ p₁ = member h₂ p₂ → h₁ = h₂ := by
    intro _ _ _ _ _ h; cases h; rfl
  have ⟨hSort, hInner⟩ := stripPiBoth eq
  have hU : u₁ = u₂ := by cases hSort; rfl
  have hNeApp := (stripPiBoth hInner).1
  have hN1 := stripMember (stripConst (stripApp hNeApp).1)
  exact ⟨under_inj hN1, hU⟩

/-- **Recovering the earlier `Nonempty` declaration literally from `Choice`**:
over any library `old`, admitting `Classical.choice.{u}` for `neSym` at published level
order forces `(neSym, s_ne) ∈ old` whose opening at `[.param 0]` is `nonemptyScheme u0 E r`. -/
theorem choice_recovers_nonempty {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (neSym : N)
    (yes : Allows C .choose old
      (LevelTransport.publish
        (saying (choiceType (atLevel (declared (nameConst neSym)) u0) u0) assumed))) :
    ∃ (E : T (Names N) (params 1) elimination) (r : T (Names N) (params 1) recTy) (s_ne : Files.Says N),
      (neSym, s_ne) ∈ old ∧
        HeadInstantiation.Opens (LevelFacts.read M 1) (HeadInstantiation.inContext (params 1) s_ne)
          [.param 0] (nonemptyScheme u0 E r) := by
  obtain ⟨n', u', hEqTy, E, r, hNe⟩ := (choice_published_iff C old _).mp yes
  obtain ⟨rfl, rfl⟩ := choiceType_inj hEqTy
  have hSpine : HeadLevels.fromOutside (LevelFacts.read M 1) neSym [.param 0].reverse =
      atLevel (declared (nameConst neSym)) u0 := spine_one_eq M neSym
  obtain ⟨s_ne, memNe, opensNe⟩ :=
    (PublicLicence.opened M C old neSym [.param 0]
      (fun u hu => by simp at hu; subst hu; decide) (nonemptyScheme u0 E r)).mp
      (hSpine.symm ▸ hNe)
  exact ⟨E, r, s_ne, memNe, opensNe⟩

/-- **Positive authored admission of `Classical.choice.{u}` from published `Nonempty.{u}` (`n = 1`)**:
whenever `old` contains `(neSym, LevelTransport.publish (nonemptyScheme u0 E r))`,
`TelescopePublication.original` derives `Allows C .choose old (LevelTransport.publish (saying choiceType assumed))`. -/
theorem choice_of_published_nonempty {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (neSym : N)
    (E : T (Names N) (params 1) elimination) (r : T (Names N) (params 1) recTy)
    (hasNe : (neSym, LevelTransport.publish (nonemptyScheme u0 E r)) ∈ old) :
    Allows C .choose old
      (LevelTransport.publish
        (saying (choiceType (atLevel (declared (nameConst neSym)) u0) u0) assumed)) := by
  rw [choice_published_iff]
  refine ⟨atLevel (declared (nameConst neSym)) u0, u0, rfl, E, r, ?_⟩
  have hSpine := spine_one_eq M neSym
  exact hSpine ▸ TelescopePublication.original C M (nonemptyScheme u0 E r) hasNe

/-- Cross-policy exclusion: `Policy.sealed`, `Policy.propext`, and `Policy.sound` ALL refuse
`choiceType` (and `Policy.choose` refuses `propextType` as well). -/
theorem policy_excludes_choice_assumption {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (n : T (Names N) (params 1) head) (u : T (Names N) (params 1) level) :
    (¬ Allows C .sealed old (LevelTransport.publish (saying (choiceType n u) assumed))) ∧
    (¬ Allows C .propext old (LevelTransport.publish (saying (choiceType n u) assumed))) ∧
    (¬ Allows C .sound old (LevelTransport.publish (saying (choiceType n u) assumed))) := by
  have stripPi : ∀ {Γ : List (Ty H Empty)} {d₁ d₂ : T (Names N) Γ expr}
      {b₁ b₂ : T (Names N) (expr :: Γ) expr},
      field d₁ b₁ = field d₂ b₂ → b₁ = b₂ := by
    intro _ _ _ _ _ h; cases h; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [TelescopePublication.allows C]
    exact Ordinary.no_sealed_assumption C
  · intro hProp
    rw [TelescopePublication.allows C, Ordinary.open_levels C,
      equalPropositions_iff Ordinary.issued_clear (Ordinary.context_clear 1)] at hProp
    obtain ⟨_, _, hEq, _, _⟩ := hProp
    -- `choiceType` has body `.var (.succ .zero)` after 2 Pis; `propextType` has a 3rd Pi:
    have hB := stripPi (stripPi hEq)
    cases hB
  · intro hSound
    rw [TelescopePublication.allows C, Ordinary.open_levels C,
      QuotientAdmission.equalClasses_iff Ordinary.issued_clear (Ordinary.context_clear 1)] at hSound
    obtain ⟨_, _, _, _, _, hEq, _, _⟩ := hSound
    have hB := stripPi (stripPi hEq)
    cases hB

/-- `Policy.choose` refuses `propextType` (even with `Eq` and `Iff` in the library). -/
theorem choose_excludes_propext {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (i e : T (Names N) (params 0) head) :
    ¬ Allows C .choose old (LevelTransport.publish (saying (PropextAdmission.propextType i e) assumed)) := by
  intro hCh
  rw [TelescopePublication.allows C, Ordinary.open_levels C,
    choice_iff Ordinary.issued_clear (Ordinary.context_clear 0)] at hCh
  obtain ⟨_, _, hEq, _, _, _⟩ := hCh
  have stripPi : ∀ {Γ : List (Ty H Empty)} {d₁ d₂ : T (Names N) Γ expr}
      {b₁ b₂ : T (Names N) (expr :: Γ) expr},
      field d₁ b₁ = field d₂ b₂ → b₁ = b₂ := by
    intro _ _ _ _ _ h; cases h; rfl
  have hB := stripPi (stripPi hEq)
  cases hB

end ChoiceInversion

/-! ## `HeaderArticle.first_header` on `Nonempty` in an authored article -/

section NonemptyFirstHeader

private theorem spells_parameter_inv {N : Type} {M : Places N} {D : ConstantTable.Table}
    {U : Nat} {v : VLevel} {t : Spec.Revision.Theory}
    {Ω Δ : List (Ty H Empty)} {Γ : List Spec.Expr}
    {a : T (Names N) Ω expr} {h : FormationSpine.Header (Names N) (expr :: Ω) Δ}
    {xs : List Spec.Expr}
    (hs : HeaderTelescope.Spells M D U v t Γ (.parameter a h) xs) :
    ∃ A xs', xs = A :: xs' ∧
      LocalSyntax.Reads D U Γ.length (HeaderContexts.atTerm M a) A ∧
      HeaderTelescope.Spells M D U v t (A :: Γ) h xs' := by
  cases hs with
  | parameter r _ tail => exact ⟨_, _, rfl, r, tail⟩

private theorem spells_former_inv {N : Type} {M : Places N} {D : ConstantTable.Table}
    {U : Nat} {v : VLevel} {t : Spec.Revision.Theory}
    {Ω Δ : List (Ty H Empty)} {Γ : List Spec.Expr}
    {a : T (Names N) Ω expr} {h : FormationSpine.Header (Names N) (expr :: Ω) Δ}
    {xs : List Spec.Expr}
    (hs : HeaderTelescope.Spells M D U v t Γ (.former a h) xs) :
    ∃ is u xs', xs = Spec.Expr.forallTel is (.sort u) :: xs' ∧
      LocalSyntax.Reads D U Γ.length (HeaderContexts.atTerm M a) (Spec.Expr.forallTel is (.sort u)) ∧
      HeaderTelescope.Spells M D U v t (Spec.Expr.forallTel is (.sort u) :: Γ) h xs' := by
  cases hs with
  | former r _ _ _ tail => exact ⟨_, _, _, rfl, r, tail⟩

private theorem spells_stop_inv {N : Type} {M : Places N} {D : ConstantTable.Table}
    {U : Nat} {v : VLevel} {t : Spec.Revision.Theory}
    {Ω : List (Ty H Empty)} {Γ : List Spec.Expr} {xs : List Spec.Expr}
    (hs : HeaderTelescope.Spells M D U v t Γ (.stop : FormationSpine.Header (Names N) Ω Ω) xs) :
    xs = [] := by
  cases hs
  rfl

/-- Applying `HeaderArticle.first_header` to an authored article whose first inductive
block is `LevelTransport.publish (nonemptyScheme u0 E r)` recovers the ordinary prefix
`Copies`, `Publication.Prefix`, and `Nonempty`'s exact header telescope
`[.sort (.param 0), .sort .zero]`. -/
theorem nonempty_first_header {N : Type} [DecidableEq N] (M : Places N)
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {refer : N → Name} {p : Policy} {start : Spec.Revision.Theory} {α : Spec.AxiomPolicy}
    {before rest : OriginalArticle.Steps N p} {neSym : N}
    {E : T (Names N) (params 1) elimination} {r : T (Names N) (params 1) recTy}
    (ready : Spec.OrdinaryProducts.Ready start)
    (unique : Function.Injective refer) (free : ∀ c, start.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ OriginalArticle.published before, Spec.isQuotFamily (refer c) = false)
    (ordinary : OriginalArticle.Ordinary M before)
    (run : Execution.Checks F p []
      (before ++ .publish neSym (LevelTransport.publish (nonemptyScheme u0 E r)) :: rest)) :
    ∃ cs D, OriginalArticle.Copies M refer α p ConstantTable.start start before cs D ∧
      Publication.Prefix M refer (after [] before) D (start.append cs) ∧
      (Spec.Revision.familyJ (start.append cs) .safe).TelWF 1 []
        [.sort (.param 0), .sort .zero] ∧
      HeaderContexts.Supports M D 1 [.sort .zero, .sort (.param 0)]
        (FormationSpine.enter (nonemptyHeader (N := N)) (Ordinary.context N 1)) := by
  have run' : Execution.Checks F p []
      (before ++ .publish neSym (HeaderArticle.block (zeroAt noSorts) E r
        (nonemptyHeader (N := N)) [nonemptyFamily]) :: rest) :=
    (congrArg (fun S => Execution.Checks F p [] (before ++ .publish neSym S :: rest))
      (nonemptyHeader_block_eq_scheme E r)).mpr run
  obtain ⟨cs, D, xs, v, copies, pref, _, _, hSpells, hTelWF, hSupp⟩ :=
    HeaderArticle.first_header M ready unique free compatible permitted ordinary run'
  obtain ⟨A0, xs1, rfl, r0, hS1⟩ := spells_parameter_inv hSpells
  have hA0 : A0 = Spec.Expr.sort (.param 0) :=
    r0.unique (LocalSyntax.Reads.sort (by decide : VLevel.WF 1 (.param 0)))
  subst hA0
  obtain ⟨is1, u1_f, xs2, rfl, r1, hS2⟩ := spells_former_inv hS1
  have hxs2 : xs2 = [] := spells_stop_inv hS2
  subst hxs2
  have hA1 : Spec.Expr.forallTel is1 (.sort u1_f) = Spec.Expr.sort .zero :=
    r1.unique (LocalSyntax.Reads.sort (by decide : VLevel.WF 1 .zero))
  rw [hA1] at hTelWF hSupp
  exact ⟨cs, D, copies, pref, hTelWF, hSupp⟩

end NonemptyFirstHeader

/-! ## Safe `Classical.choice` admission in `Spec.Revision` across both editions (`.v436` and `.v438`) -/

set_option smartUnfolding true

section SpecAdmission

open Revision

/-- `NonemptyInstalled` is monotone under environment extension. -/
theorem NonemptyInstalled.mono {E E' : Spec.Env} (h : NonemptyInstalled E) (hle : E.LE E') :
    NonemptyInstalled E' :=
  ⟨hle.lookup h.1, hle.lookup h.2⟩

/-- `Spec.canonicalChoiceType` is level-well-formed in `1` universe parameter. -/
theorem choiceType_levelWF : canonicalChoiceType.LevelWF 1 := by
  simp [canonicalChoiceType, Spec.Expr.LevelWF, VLevel.WF]

/-- **General typing of `canonicalChoiceType` in `Spec.Revision.Derives` across both editions**:
whenever `t` has `NonemptyInstalled t.env` (`isUnsafe = false`), `canonicalChoiceType` has type
`.sort (.imax (.succ (.param 0)) (.imax .zero (.param 0)))` in the empty context at safety `.safe`,
with no fuel bound and no erasure assumption. -/
theorem choiceType_typed {t : Revision.Theory} (hNe : NonemptyInstalled t.env) :
    Revision.Derives t 1 .safe [] canonicalChoiceType canonicalChoiceType
      (.sort (.imax (.succ (.param 0)) (.imax .zero (.param 0)))) := by
  have hNeVis : t.visible.lookup nonemptyName =
      some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false false) := by
    cases hRev : t.revision <;>
      simp [Revision.Theory.visible, Revision.visible, hRev, Env.hideProofs, ConstInfo.hideProof, hNe.1]
  have hAllowNe : constAllowed .safe
      (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false false) := by
    simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]
  have hu0 : VLevel.WF 1 (.param 0) := by decide
  have hNeWF : canonicalNonemptyType.LevelWF 1 := by
    simp [canonicalNonemptyType, Spec.Expr.LevelWF, VLevel.WF]
  unfold canonicalChoiceType
  refine .forallEDF (.sortDF hu0 hu0 (by rfl)) (.forallEDF ?_ ?_)
  · -- `Nonempty.{u} α : Prop` in `[α : Sort u]`
    let Γ1 : List Spec.LocalDecl := [.cdecl (.sort (.param 0))]
    have hNeC : Revision.Derives t 1 .safe Γ1 (.const nonemptyName [.param 0])
        (.const nonemptyName [.param 0]) (canonicalNonemptyType.instL [.param 0]) :=
      Revision.Derives.constDF hNeVis hAllowNe hNeWF
        (by simp [hu0]) (by simp [hu0]) rfl (.cons (by rfl) .nil)
    have hA : Revision.Derives t 1 .safe Γ1 (.bvar 0) (.bvar 0) (.sort (.param 0)) := by
      simpa [Γ1, Spec.Expr.lift, Spec.Expr.liftN] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γ1) .zeroC
    simpa [canonicalNonemptyType, Spec.Expr.instL, VLevel.inst, Spec.Expr.inst] using
      Revision.Derives.appDF hNeC hA
  · -- `α : Sort u` in `[h : Nonempty.{u} α, α : Sort u]`
    let Γ2 : List Spec.LocalDecl :=
      [.cdecl (.app (.const nonemptyName [.param 0]) (.bvar 0)), .cdecl (.sort (.param 0))]
    simpa [Γ2, Spec.Expr.lift, Spec.Expr.liftN] using
      Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γ2) (.succ .zeroC)

/-- **Complete `.v438` `Classical.choice` admission step** from `NonemptyInstalled`,
under any `AxiomPolicy` permitting `choiceName`. -/
theorem choice_step_v438 {t : Revision.Theory} {policy : AxiomPolicy}
    (ok : t.Valid) (hNe : NonemptyInstalled t.env)
    (fresh : t.env.lookup choiceName = none)
    (polAllows : axiomAllowed policy choiceName false) :
    let choiceInfo := ConstInfo.axiomInfo choiceName 1 canonicalChoiceType false
    Revision.Single policy t choiceInfo ∧
    Revision.Step policy t (t.append [choiceInfo]) ∧
    (t.append [choiceInfo]).Valid := by
  have hTy := choiceType_typed hNe
  have hCan : Revision.canonical t.revision t.env choiceName 1 canonicalChoiceType := by
    unfold Revision.canonical
    have hNeQ : choiceName ≠ quotSoundName := by simp [choiceName, quotSoundName]
    rw [ite_eq_right hNeQ]
    exact ⟨fun h => absurd h (by simp [choiceName, propextName]),
      fun _ => ⟨rfl, rfl, hNe⟩,
      fun h => absurd h hNeQ⟩
  have hSingle : Revision.Single policy t (.axiomInfo choiceName 1 canonicalChoiceType false) :=
    .assumption polAllows (fun _ => hCan) choiceType_levelWF hTy
  have hNotQ : isQuotFamily choiceName = false := by
    simp [isQuotFamily, choiceName, quotName, quotMkName, quotLiftName, quotIndName]
  have hStep : Revision.Step policy t (t.append [.axiomInfo choiceName 1 canonicalChoiceType false]) :=
    .single fresh hNotQ hSingle
  exact ⟨hSingle, hStep, (hStep.preserves ok).2⟩

/-- **Complete `.v436` `Classical.choice` admission step** from `NonemptyInstalled`,
under any `AxiomPolicy` permitting `choiceName`. -/
theorem choice_step_v436 {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs) (hNe : NonemptyInstalled E)
    (fresh : E.lookup choiceName = none)
    (polAllows : axiomAllowed policy choiceName false) :
    let choiceInfo := ConstInfo.axiomInfo choiceName 1 canonicalChoiceType false
    TypedDeclStep true pg policy (E, eqs) (E.extend choiceInfo, eqs) ∧
    EnvClosed (E.extend choiceInfo) eqs := by
  let tL := Revision.Theory.legacy pg E eqs
  have hTy := choiceType_typed (t := tL) hNe
  have hClosedVis : EnvClosed tL.visible tL.equations := by
    change EnvClosed E tL.equations
    rw [Revision.Theory.legacy_equations]
    exact closed
  have hTyped : TypedHasType true pg E eqs 1 .safe [] canonicalChoiceType
      (.sort (.imax (.succ (.param 0)) (.imax .zero (.param 0)))) := by
    have hF := hTy.forget (fun _ => hClosedVis)
    rwa [Revision.Theory.legacy_equations] at hF
  have hStd : StdAxiomCanonical E choiceName 1 canonicalChoiceType :=
    ⟨fun h => absurd h (by simp [choiceName, propextName]),
      fun _ => ⟨rfl, rfl, hNe⟩,
      fun h => absurd h (by simp [choiceName, quotSoundName])⟩
  have hStep : TypedDeclStep true pg policy (E, eqs)
      (E.extend (.axiomInfo choiceName 1 canonicalChoiceType false), eqs) :=
    .addAxiom choiceName 1 canonicalChoiceType false
      (.imax (.succ (.param 0)) (.imax .zero (.param 0))) fresh polAllows
      (fun _ => hStd) choiceType_levelWF hTyped
  have hClosed' : EnvClosed (E.extend (.axiomInfo choiceName 1 canonicalChoiceType false)) eqs :=
    closed.extend (by simp [ConstInfo.type, canonicalChoiceType, Spec.Expr.ClosedN]) (fun _ h => nomatch h)
  exact ⟨hStep, hClosed'⟩

/-- Concrete closed environment containing canonical `Nonempty` and `Nonempty.intro`
(used as a positive control witness for `choice_step_v436`). -/
def nonemptyEnv : Spec.Env :=
  (Env.empty.extend
    (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
      [nonemptyName] [nonemptyIntroName] false false false)).extend
    (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType nonemptyName 0 1 1 false)

theorem nonemptyEnv_installed : NonemptyInstalled nonemptyEnv := by
  refine ⟨?_, ?_⟩
  · simp [nonemptyEnv, Env.lookup_extend, ConstInfo.name, nonemptyName, nonemptyIntroName]
  · simp [nonemptyEnv, Env.lookup_extend, ConstInfo.name]

theorem nonemptyEnv_closed : EnvClosed nonemptyEnv (fun _ => False) := by
  have hEmpty : EnvClosed Env.empty (fun _ => False) :=
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => nomatch h)⟩
  exact (hEmpty.extend (by simp [ConstInfo.type, canonicalNonemptyType, Spec.Expr.ClosedN])
    (fun _ h => by simp [ConstInfo.deltaValue?] at h)).extend
    (by simp [ConstInfo.type, canonicalNonemptyIntroType, Spec.Expr.ClosedN])
    (fun _ h => by simp [ConstInfo.deltaValue?] at h)

theorem nonemptyEnv_fresh_choice : nonemptyEnv.lookup choiceName = none := by
  simp [nonemptyEnv, Env.lookup_extend, ConstInfo.name, choiceName, nonemptyName, nonemptyIntroName]
  rfl

end SpecAdmission

/-! ## End-to-end Authored-to-Spec `Classical.choice` Bridges -/

section EndToEndBridges

/-- **Authored-to-Spec `Choice` (`Classical.choice`) bridge (`.v438`)**:
given an authored `Policy.choose` admission of `choiceType` at published level order
(`n = 1`) over `old`, recovers `(neSym, s_ne) ∈ old` opening at `[.param 0]` to
`nonemptyScheme`, verifies `ExportOrder.turn 1` invariance and exact
`FieldIndices.Scope.write` agreement with `Spec.canonicalChoiceType`, and under explicit
symbol-layout and policy hypotheses derives `Revision.Step` and validity preservation in
`Spec.Revision`. -/
theorem choice_article_to_spec_v438 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (neSym : N)
    (yes : Allows C .choose old
      (LevelTransport.publish
        (saying (choiceType (atLevel (declared (nameConst neSym)) u0) u0) assumed)))
    {t : Revision.Theory} {policy : AxiomPolicy}
    (ok : t.Valid)
    (layoutNonempty :
      (∃ E r s_ne, (neSym, s_ne) ∈ old ∧
        HeadInstantiation.Opens (LevelFacts.read M 1)
          (HeadInstantiation.inContext (params 1) s_ne) [.param 0] (nonemptyScheme u0 E r)) →
      NonemptyInstalled t.env)
    (fresh : t.env.lookup choiceName = none)
    (polAllows : axiomAllowed policy choiceName false)
    (scope : FieldIndices.Scope (Names N) (params 1))
    (hScope : ChoiceScope scope (atLevel (declared (nameConst neSym)) u0) u0) :
    ExportOrder.turn 1 canonicalChoiceType = canonicalChoiceType ∧
    scope.write canonicalChoiceType =
      some (choiceType (atLevel (declared (nameConst neSym)) u0) u0) ∧
    Revision.Step policy t (t.append [.axiomInfo choiceName 1 canonicalChoiceType false]) ∧
    (t.append [.axiomInfo choiceName 1 canonicalChoiceType false]).Valid := by
  have hRec := choice_recovers_nonempty M C neSym yes
  have hNe := layoutNonempty hRec
  obtain ⟨_, hStep, hVal⟩ := choice_step_v438 ok hNe fresh polAllows
  exact ⟨turn_one_eq_self choiceType_levelWF, write_choiceType hScope, hStep, hVal⟩

/-- **Authored-to-Spec `Choice` (`Classical.choice`) bridge (`.v436`)**. -/
theorem choice_article_to_spec_v436 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (neSym : N)
    (yes : Allows C .choose old
      (LevelTransport.publish
        (saying (choiceType (atLevel (declared (nameConst neSym)) u0) u0) assumed)))
    {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs)
    (layoutNonempty :
      (∃ E_n r s_ne, (neSym, s_ne) ∈ old ∧
        HeadInstantiation.Opens (LevelFacts.read M 1)
          (HeadInstantiation.inContext (params 1) s_ne) [.param 0] (nonemptyScheme u0 E_n r)) →
      NonemptyInstalled E)
    (fresh : E.lookup choiceName = none)
    (polAllows : axiomAllowed policy choiceName false)
    (scope : FieldIndices.Scope (Names N) (params 1))
    (hScope : ChoiceScope scope (atLevel (declared (nameConst neSym)) u0) u0) :
    ExportOrder.turn 1 canonicalChoiceType = canonicalChoiceType ∧
    scope.write canonicalChoiceType =
      some (choiceType (atLevel (declared (nameConst neSym)) u0) u0) ∧
    TypedDeclStep true pg policy (E, eqs)
      (E.extend (.axiomInfo choiceName 1 canonicalChoiceType false), eqs) := by
  have hRec := choice_recovers_nonempty M C neSym yes
  have hNe := layoutNonempty hRec
  exact ⟨turn_one_eq_self choiceType_levelWF, write_choiceType hScope,
    (choice_step_v436 closed hNe fresh polAllows).1⟩

end EndToEndBridges

/-! ## Positive and refusal controls -/

section Controls

/-- Authored positive and refusal controls for `Choice`:
1. **Positive control**: a concrete 1-entry library containing published `Nonempty.{u}` (`n = 1`)
   admits `Classical.choice.{u}` under `Policy.choose`.
2. **Empty-library refusal**: the empty library refuses `Classical.choice.{u}`.
3. **Wrong inductive refusal**: a library containing `Eq` at `neSym` (instead of `Nonempty`)
   refuses `Classical.choice.{u}` under `Policy.choose`.
4. **Cross-policy refusals**: `Policy.sealed`, `Policy.propext`, and `Policy.sound` all refuse
   `Classical.choice.{u}` even when `Nonempty` is published.
5. **Forged statement refusal**: `∀ A : Sort u, A` is refused under `Policy.choose`. -/
theorem controls_authored {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    (neSym : N)
    (E : T (Names N) (params 1) elimination) (r : T (Names N) (params 1) recTy)
    (E₀ : T (Names N) [] elimination) (r₀ : T (Names N) [] recTy) :
    let nePublished : Files.Says N := LevelTransport.publish (nonemptyScheme u0 E r)
    let neLib : Library N := [(neSym, nePublished)]
    let stmt : Files.Says N :=
      LevelTransport.publish
        (saying (choiceType (atLevel (declared (nameConst neSym)) u0) u0) assumed)
    Allows C .choose neLib stmt ∧
    (¬ Allows C .choose ([] : Library N) stmt) ∧
    (¬ Allows C .choose [(neSym, eqScheme E₀ r₀)] stmt) ∧
    (¬ Allows C .sealed neLib stmt) ∧
    (¬ Allows C .propext neLib stmt) ∧
    (¬ Allows C .sound neLib stmt) ∧
    (¬ Allows C .choose neLib
      (LevelTransport.publish (saying (field (sortAt noSorts u0) (.var .zero)) assumed))) := by
  intro nePublished neLib stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact choice_of_published_nonempty M C neSym E r List.mem_cons_self
  · intro yes
    obtain ⟨_, _, _, mem, _⟩ := choice_recovers_nonempty M C neSym yes
    cases mem
  · intro yes
    obtain ⟨E', r', s_ne, mem, opens⟩ := choice_recovers_nonempty M C neSym yes
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    rcases mem with ⟨_, rfl⟩
    -- `eqScheme E₀ r₀ = ForLevels ^v. (Inductive 0 E₀ r₀ (eqBlock v))`;
    -- opening it at `[.param 0]` gives `eqBlock`, whose 2nd binder is `Parameter`, not `Former`:
    let e1 : T (Names N) (params 1) elimination := weaken (S := ParameterTerms Terms (Names N)) E₀
    let r1 : T (Names N) (params 1) recTy := weaken (S := ParameterTerms Terms (Names N)) r₀
    have hEqBody : LevelTransport.publish (n := 1) (declaration (zeroAt noSorts) e1 r1
        (QuotientAdmission.eqBlock u0)) = eqScheme E₀ r₀ := by
      unfold LevelTransport.publish
      rw [reverse_one_eq_id]
      rfl
    have hOpensEq := LevelTransport.original (n := 1) M (declaration (zeroAt noSorts) e1 r1
        (QuotientAdmission.eqBlock u0))
    rw [hEqBody] at hOpensEq
    have hSame := opens.functional hOpensEq
    have stripDecl : ∀ {l₁ l₂ : T (Names N) (params 1) level}
        {e₁ e₂ : T (Names N) (params 1) elimination} {r₁ r₂ : T (Names N) (params 1) recTy}
        {b₁ b₂ : T (Names N) (params 1) block},
        declaration l₁ e₁ r₁ b₁ = declaration l₂ e₂ r₂ b₂ → b₁ = b₂ := by
      intro _ _ _ _ _ _ _ _ h; cases h; rfl
    have stripParam : ∀ {a₁ a₂ : T (Names N) (params 1) expr}
        {b₁ b₂ : T (Names N) (expr :: params 1) block},
        paramAt noSorts a₁ b₁ = paramAt noSorts a₂ b₂ → b₁ = b₂ := by
      intro _ _ _ _ h; cases h; rfl
    have hBlk := stripParam (stripDecl hSame)
    cases hBlk
  · exact (policy_excludes_choice_assumption C neLib _ _).1
  · exact (policy_excludes_choice_assumption C neLib _ _).2.1
  · exact (policy_excludes_choice_assumption C neLib _ _).2.2
  · intro yes
    have hNeeds := (choice_published_iff C neLib
      (field (sortAt noSorts u0) (.var .zero) : T (Names N) (params 1) expr)).mp yes
    rcases hNeeds with ⟨_, _, hEq, _, _, _⟩
    have stripPi : ∀ {Γ : List (Ty H Empty)} {d₁ d₂ : T (Names N) Γ expr}
        {b₁ b₂ : T (Names N) (expr :: Γ) expr},
        field d₁ b₁ = field d₂ b₂ → b₁ = b₂ := by
      intro _ _ _ _ _ h; cases h; rfl
    have hBody := stripPi hEq
    cases hBody

/-- Specification positive and refusal controls for `Classical.choice` across both revisions:
1. **Positive concrete witness (`.v436`)**: `nonemptyEnv` admits `Classical.choice` under
   `AxiomPolicy.standard` via `choice_step_v436`.
2. **Positive concrete witness (`.v438`)**: any valid `.v438` theory with `NonemptyInstalled`
   and fresh `choiceName` admits `Classical.choice` under `AxiomPolicy.standard` via
   `choice_step_v438`.
3. **Missing `Nonempty` refusal**: `Env.empty` fails `Revision.canonical v Env.empty choiceName 1 canonicalChoiceType`.
4. **Unsafe `Nonempty` refusal**: an environment with `isUnsafe = true` on `Nonempty` fails
   `NonemptyInstalled` (and therefore fails `Revision.canonical`).
5. **Sealed policy refusal**: a sealed `AxiomPolicy` refuses `Classical.choice`.
6. **Wrong arity & forged type refusal**: both `U = 0` and `∀ α : Sort u, α` fail
   `Revision.canonical` on both `.v436` and `.v438`. -/
theorem controls_spec (v : Revision) (pg : ProjGuardPolicy) :
    (TypedDeclStep true pg .standard (nonemptyEnv, fun _ => False)
      (nonemptyEnv.extend (.axiomInfo choiceName 1 canonicalChoiceType false), fun _ => False)) ∧
    (∀ t : Revision.Theory, t.Valid → NonemptyInstalled t.env → t.env.lookup choiceName = none →
      Revision.Step .standard t (t.append [.axiomInfo choiceName 1 canonicalChoiceType false]) ∧
      (t.append [.axiomInfo choiceName 1 canonicalChoiceType false]).Valid) ∧
    (¬ Revision.canonical v Env.empty choiceName 1 canonicalChoiceType) ∧
    (∃ E_unsafe : Spec.Env,
      E_unsafe.lookup nonemptyName = some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
        [nonemptyName] [nonemptyIntroName] false false true) ∧
      ¬ NonemptyInstalled E_unsafe) ∧
    (∀ t : Revision.Theory,
      ¬ Revision.Single { allowUnsafe := false, allowPartial := false, allowedAxioms := some [] }
        t (.axiomInfo choiceName 1 canonicalChoiceType false)) ∧
    (¬ Revision.canonical v nonemptyEnv choiceName 0 canonicalChoiceType) ∧
    (¬ Revision.canonical v nonemptyEnv choiceName 1 (.forallE (.sort (.param 0)) (.bvar 0))) := by
  have hPolStd : axiomAllowed .standard choiceName false := by
    simp [axiomAllowed, isQuotFamily, choiceName, quotName, quotMkName, quotLiftName, quotIndName,
      AxiomPolicy.standard]
  have hNeQ : choiceName ≠ quotSoundName := by simp [choiceName, quotSoundName]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (choice_step_v436 nonemptyEnv_closed nonemptyEnv_installed nonemptyEnv_fresh_choice hPolStd).1
  · intro t ok hNe hFresh
    exact (choice_step_v438 ok hNe hFresh hPolStd).2
  · intro hCan
    rw [Revision.canonical, ite_eq_right hNeQ] at hCan
    have hLook := (hCan.2.1 rfl).2.2.1
    cases hLook
  · let E_unsafe : Spec.Env :=
      (Env.empty.extend
        (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
          [nonemptyName] [nonemptyIntroName] false false true)).extend
        (.ctorInfo nonemptyIntroName 1 canonicalNonemptyIntroType nonemptyName 0 1 1 true)
    have hLook : E_unsafe.lookup nonemptyName =
        some (.inductInfo nonemptyName 1 canonicalNonemptyType 1 0 0
          [nonemptyName] [nonemptyIntroName] false false true) := by
      simp [E_unsafe, Env.lookup_extend, ConstInfo.name, nonemptyName, nonemptyIntroName]
    refine ⟨E_unsafe, hLook, ?_⟩
    intro hInst
    have hEq := hLook.symm.trans hInst.1
    cases hEq
  · intro t hSingle
    cases hSingle with
    | assumption hPol _ _ _ =>
      have hMem := hPol.2.2
      simp at hMem
  · intro hCan
    rw [Revision.canonical, ite_eq_right hNeQ] at hCan
    have hU := (hCan.2.1 rfl).1
    cases hU
  · intro hCan
    rw [Revision.canonical, ite_eq_right hNeQ] at hCan
    have hTy := (hCan.2.1 rfl).2.1
    simp [canonicalChoiceType] at hTy

end Controls

end ChoiceAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
