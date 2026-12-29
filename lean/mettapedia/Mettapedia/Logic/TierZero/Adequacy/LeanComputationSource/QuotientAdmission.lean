module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientMembers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientReduction
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderArticle
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BinderOrder
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InductiveFiles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryFiles
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Quotient and `Quot.sound` admission from the authored Lean logic to the specification

This module bridges `DeclareQuotient` (`LeanQuotients.module`) and
`EqualClasses` (`LeanAxioms.module`, Lean's `Quot.sound`) at the actual
published level order across both kernel revisions (`Revision.v436` and
`Revision.v438`):

* **Literal rule extraction & sole-rule `Focus.Covers` inversions**:
  `declareQuotient_iff`, `declareQuotient_policy_independent`,
  `declareQuotient_published_iff`, `declareQuotient_recovers_eq`,
  `equalClasses_iff`, `equalClasses_published_iff`, and
  `equalClasses_for_published_quotient` on `reconstructed logicText`.
* **Authored `Eq` block alignment with `HeaderArticle.first_header`**:
  `eqBlock_eq_body`, `eqHeader_block_eq_scheme`, and `eq_first_header`
  connect the `Eq` scheme demanded by `DeclareQuotient` directly to
  `HeaderArticle.first_header`, uniquely recovering `Eq`'s level
  (`.zero`) and header telescope (`[.sort (.param 0), .bvar 0, .forallE (.bvar 1) (.sort .zero)]`).
* **Deriving `Ready`, `Installed`, `EqAllowedAt`, `RuleTyped`, `LawChecked`,
  and `Step.quotient` / `TypedDeclStep.addQuot` from an actual safe `Eq`
  declaration**: `SafeEqDecl`, `SafeEqDecl.of_eqEnvI`,
  `quotEqn_ruleTyped`, `quotEqn_lawChecked`, `quotient_step_v438`, and
  `quotient_step_v436`.
* **Typing `v.soundType` and admitting `Quot.sound` across both editions**:
  `soundType_levelWF`, `soundType_typed`, `quotSound_step_v438`, and
  `quotSound_step_v436`, together with the end-to-end authored-to-spec
  bridges (`declareQuotient_article_to_spec_v438`,
  `declareQuotient_article_to_spec_v436`, `equalClasses_article_to_spec_v438`,
  `equalClasses_article_to_spec_v436`).
* **Separating controls**: empty-library refusal of `DeclareQuotient`,
  policy refusal (`sealed` / `propext` / `choose`) and cross-edition refusal
  of `EqualClasses`, duplicate-quotient refusal, unsafe-`Eq` separation of
  `EqInstalled` from `EqAllowedAt t .safe`, and `Spec` axiom-policy controls.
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
open QuotientAgreement (edition tag answer)
open QuotientMembers (underN writtenUnder writtenUnder_replicate
  quotientAt memberAt constructorOfAt appExprAt piExprAt classSortAt
  quotientSchemeRaw quotientScheme quotHead classHead liftHead eqHead appExpr liftType soundType
  classSortAt_noSorts write_quotLiftType write_soundType liftMember_from)
open QuotientReduction (EqAllowedAt TelDomains QuotLiftArgs installed_visible_quot quotEqn_levelWF
  quotLiftRedex_typed)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety QuotKind)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace QuotientAdmission

/-! ## Authored `Eq` scheme, `DeclareQuotient`, and `EqualClasses` syntax -/

noncomputable section AuthoredSyntax
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

section
variable (τ : Parameter [] → Ty H V)

/-- Name constant `c : N` in the external-name frame `Names N`. -/
abbrev nameConst {N : Type} {Γ : List (Ty H Empty)} (c : N) : T (Names N) Γ name :=
  constant c

/-- The unique level variable in `params 1` (parameter 0, `u`). -/
abbrev u0 {N : Type} : T (Names N) (params 1) level :=
  .var (LevelTransport.variableAt 1 0 (by decide))

/-- The first level variable in `params 2` (parameter 0, `u`). -/
abbrev u2 {N : Type} : T (Names N) (params 2) level :=
  .var (LevelTransport.variableAt 2 0 (by decide))

/-- The second level variable in `params 2` (parameter 1, `v`). -/
abbrev v2 {N : Type} : T (Names N) (params 2) level :=
  .var (LevelTransport.variableAt 2 1 (by decide))

theorem level_read_param0_1 {N : Type} (M : Places N) :
    LevelFacts.read M 1 (.param 0) = (u0 : T (Names N) (params 1) level) :=
  (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
    (BinderOrder.level_read M (by decide : VLevel.WF 1 (.param 0)))

theorem level_read_param0_2 {N : Type} (M : Places N) :
    LevelFacts.read M 2 (.param 0) = (u2 : T (Names N) (params 2) level) :=
  (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
    (BinderOrder.level_read M (by decide : VLevel.WF 2 (.param 0)))

theorem level_read_param1_2 {N : Type} (M : Places N) :
    LevelFacts.read M 2 (.param 1) = (v2 : T (Names N) (params 2) level) :=
  (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
    (BinderOrder.level_read M (by decide : VLevel.WF 2 (.param 1)))

theorem spine_one_eq {N : Type} (M : Places N) (c : N) :
    HeadLevels.spine (LevelFacts.read M 1) c (VLevel.params 1) =
      atLevel (declared (nameConst c)) u0 := by
  have hP : VLevel.params 1 = [.param 0] := rfl
  rw [HeadLevels.spine, hP, List.reverse_singleton, HeadLevels.fromOutside,
    HeadLevels.fromOutside, level_read_param0_1]

theorem spine_two_first_eq {N : Type} (M : Places N) (c : N) :
    HeadLevels.spine (LevelFacts.read M 2) c [.param 0] =
      atLevel (declared (nameConst c)) u2 := by
  rw [HeadLevels.spine, List.reverse_singleton, HeadLevels.fromOutside,
    HeadLevels.fromOutside, level_read_param0_2]

theorem spine_two_both_eq {N : Type} (M : Places N) (c : N) :
    HeadLevels.spine (LevelFacts.read M 2) c (VLevel.params 2) =
      atLevel (atLevel (declared (nameConst c)) u2) v2 := by
  have hP : (VLevel.params 2).reverse = [.param 1, .param 0] := rfl
  rw [HeadLevels.spine, hP, HeadLevels.fromOutside, HeadLevels.fromOutside,
    HeadLevels.fromOutside, level_read_param0_2, level_read_param1_2]

/-- The `Eq` block body at level `v` as written in `LeanQuotients.module`:
`Parameter (Sort v) ^A. Parameter A ^a. Former (A -> Prop) ^J. Where (Constructor (J a) (Complete Done))`. -/
def eqBlockAt (v : T B Ω level) : T B Ω block :=
  paramAt τ (sortAt τ v)
    (paramAt τ (.var .zero)
      (formerAt τ (Returned.fieldAt τ (.var (.succ .zero)) (sortAt τ (zeroAt τ)))
        (whereAt τ (singleAt τ (appAt τ (.var .zero) (.var (.succ .zero)))))))

/-- `ForLevels ^v. (Inductive zero E r (eqBlock v))` as written in `DeclareQuotient`. -/
def eqSchemeAt (E : T B Ω elimination) (r : T B Ω recTy) : T B Ω scheme :=
  forLevelsAt τ (declarationAt τ (zeroAt τ)
    (weaken (S := ParameterTerms Terms B) E)
    (weaken (S := ParameterTerms Terms B) r)
    (eqBlockAt τ (.var .zero)))

end

/-- The `Eq` block body at level `v`. -/
abbrev eqBlock (v : T B Ω level) : T B Ω block := eqBlockAt noSorts v

/-- The `Eq` polymorphic inductive scheme demanded by `DeclareQuotient`. -/
abbrev eqScheme (E : T B Ω elimination) (r : T B Ω recTy) : T B Ω scheme :=
  eqSchemeAt noSorts E r

/-- `Eq`'s header telescope in `FormationSpine.Header` over `params 1`. -/
def eqHeader {N : Type} : FormationSpine.Header (Names N) (params 1) (expr :: expr :: expr :: params 1) :=
  .parameter (sortAt noSorts u0)
    (.parameter (.var .zero)
      (.former (field (.var (.succ .zero)) prop) .stop))

/-- `Eq`'s single family row (`Eq.refl : J a`) in `InductiveFiles.Family`. -/
def eqFamily {N : Type} : InductiveFiles.Family (Names N) (expr :: expr :: expr :: params 1) :=
  ⟨.zero, none, [.result [.var (.succ .zero)]]⟩

/-- `InductiveFiles.body eqHeader [eqFamily]` is literally `eqBlock (.var .zero)`. -/
theorem eqBlock_eq_body {N : Type} :
    InductiveFiles.body (eqHeader (N := N)) [eqFamily] = eqBlock (.var .zero) := rfl

/-- On a 1-parameter universe context, `LevelTransport.reverse 1` is the identity renaming. -/
theorem reverse_one_eq_id {N : Type} {s : Ty H Empty} (t : T (Names N) (params 1) s) :
    rename (LevelTransport.reverse 1) t = t := by
  have hId : LevelTransport.reverse (N := N) 1 = (fun _ x => x) := by
    funext s' x
    apply CommonABT.index_injective (S := ParameterTerms Terms (Names Empty))
    change LevelTransport.index (LevelTransport.reverse (N := N) 1 s' x) = LevelTransport.index x
    rw [LevelTransport.index_reverse]
    have hlt := LevelTransport.bound x
    omega
  rw [hId, rename_id]

/-- `HeaderArticle.block` for `Eq` at `params 1` equals `eqScheme` literally. -/
theorem eqHeader_block_eq_scheme {N : Type}
    (E : T (Names N) [] elimination) (r : T (Names N) [] recTy) :
    HeaderArticle.block (zeroAt noSorts)
      (weaken (S := ParameterTerms Terms (Names N)) E)
      (weaken (S := ParameterTerms Terms (Names N)) r)
      (eqHeader (N := N)) [eqFamily] = eqScheme E r := by
  unfold HeaderArticle.block LevelTransport.publish
  rw [reverse_one_eq_id, eqBlock_eq_body]
  rfl

/-- On `params 1`, `LevelTransport.publish` of a 1-universe scheme equals `forLevels`. -/
theorem publish_one_eq_forLevels {N : Type} (body : T (Names N) (params 1) scheme) :
    LevelTransport.publish body = forLevels body := by
  unfold LevelTransport.publish
  rw [reverse_one_eq_id]
  rfl

/-- `ExportOrder.turn 1` is the identity on expressions with at most 1 universe parameter. -/
theorem turn_one_eq_self {e : Spec.Expr} (h : e.LevelWF 1) : ExportOrder.turn 1 e = e := by
  have hLev : ∀ u : VLevel, u.WF 1 → u.inst (ExportOrder.reverse 1) = u := by
    intro u hu
    induction u with
    | zero => rfl
    | succ a iha => exact congrArg VLevel.succ (iha hu)
    | max a b iha ihb => exact congrArg₂ VLevel.max (iha hu.1) (ihb hu.2)
    | imax a b iha ihb => exact congrArg₂ VLevel.imax (iha hu.1) (ihb hu.2)
    | param n =>
      have hn : n = 0 := Nat.lt_one_iff.mp hu
      subst hn
      rfl
  unfold ExportOrder.turn
  induction e with
  | bvar | lit => rfl
  | sort u => exact congrArg Spec.Expr.sort (hLev u h)
  | const c us =>
    refine congrArg (Spec.Expr.const c) ?_
    induction us with
    | nil => rfl
    | cons u us ih =>
      exact congrArg₂ List.cons (hLev u (h u List.mem_cons_self))
        (ih (fun l ml => h l (List.mem_cons_of_mem _ ml)))
  | app f a ihf iha => exact congrArg₂ Spec.Expr.app (ihf h.1) (iha h.2)
  | lam a b iha ihb => exact congrArg₂ Spec.Expr.lam (iha h.1) (ihb h.2)
  | forallE a b iha ihb => exact congrArg₂ Spec.Expr.forallE (iha h.1) (ihb h.2)
  | letE a v b iha ihv ihb => rw [Spec.Expr.instL, iha h.1, ihv h.2.1, ihb h.2.2]
  | proj s n a iha => exact congrArg (Spec.Expr.proj s n) (iha h)

end AuthoredSyntax

/-! ## Literal rule extraction and `Focus.Covers` inversion for `DeclareQuotient` -/

section DeclareQuotientInversion

def dqSites : List Nat := evaluated% [names.idxOf "DeclareQuotient"]
def dqOtherSites : List Nat := evaluated%
  (["Axiom", "Definition", "Theorem", "Opaque", "Polymorphic",
    "Declare", "DeclareTexts", "DeclareEncoding", "DeclareRule",
    "EqualPropositions", "Choice", "EqualClasses"].map names.idxOf)
def quotientOpId : Nat := evaluated% (operationNames.idxOf "Quotient")

def dqElsewhere : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ _ (.cons _ (.node (.inl (.operation i _)) _) _)) =>
    !(i == quotientOpId)
  | _ => false

def dqSeparateAt : Nat → Bool := Focus.testAt dqElsewhere dqOtherSites
kernel_checks dqSeparate : dqSeparateAt below 12

theorem dqCovers : Focus.Covers (judgment% "admitted") dqSites dqOtherSites dqElsewhere where
  all := by kernel_reflexivity
  other := dqSeparate

theorem dqDistinct (t : SchemeTree) (h : dqElsewhere t = true) (ss : List SortCode) (vs : List Tree) :
    (secondOf (instanceOf ss vs 0 t)).bind operationOf ≠ some quotientOpId := by
  match t, h with
  | .node (.inl (.judgment j js)) (.cons n p (.cons m (.node (.inl (.operation i ls)) fs) rest)), h =>
    have root : (secondOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fs) rest))))).bind operationOf = some i :=
      by kernel_rfl
    rw [root]
    intro eq
    have ne : (!(i == quotientOpId)) = true := h
    simp [Option.some.inj eq] at ne

abbrev dqRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules dqSites

/-- Keep the scope of unknowns appearing only beneath the `ForLevels ^v.` binder. -/
def beneathLevel {selection : List (Scheme H ParametricDecode.Rule)} (inner : List String)
    (env : ParametricSource.Environment (withRules logicText selection) (Parameter [])) :
    ParametricSource.Environment (withRules logicText selection) (Parameter []) :=
  { env with captures := env.context.map fun (entry : String × Ty H (Parameter [])) =>
      if inner.contains entry.1 then (entry.1, ⟨[level], [level], List.suffix_rfl⟩)
      else (entry.1, ⟨[], [], List.suffix_rfl⟩) }

noncomputable def declareQuotientReading : Reading (withRules logicText dqRules) :=
  let E := beneathLevel (selection := dqRules) ["E", "r"] <| scope (names := [])
    [("p", policy), ("e", head), ("u", level), ("E", elimination), ("r", recTy), ("t", edition)]
  let p : T (unknowns E) [] policy := .op (.inr (.mk (0 : Fin 6))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 6))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 6))) .nil
  let el : T (unknowns E) [] elimination := .op (.inr (.mk (3 : Fin 6))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (4 : Fin 6))) .nil
  let t : T (unknowns E) [] edition := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E
    ([premise [] (sameLevel u u),
      premise [] (headSays e (eqScheme el r))],
      admitted p (quotientSchemeRaw e u t))

theorem declareQuotient_read :
    readings (withRules logicText dqRules) = .ok [declareQuotientReading] := by
  kernel_reflexivity

theorem declareQuotient_present :
    [declareQuotientReading] = (part (found logicText) dqSites).map (·.within dqRules) := by
  have inside : ∀ i ∈ dqSites, i < logicText.rules.length := by
    have ok : dqSites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  exact Except.ok.inj (declareQuotient_read.symm.trans (readings_part logic_coded.1 inside))

section DQClosed
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

private def six {P : Fin 6 → Type}
    (x0 : P 0) (x1 : P 1) (x2 : P 2) (x3 : P 3) (x4 : P 4) (x5 : P 5) : ∀ i, P i :=
  fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5

theorem declareQuotient_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given declareQuotientReading σ B Ω) :
    let p : T B Ω policy := kernel! θ (0 : Fin 6)
    let e : T B Ω head := kernel! θ (1 : Fin 6)
    let u : T B Ω level := kernel! θ (2 : Fin 6)
    let el : T B Ω elimination := kernel! θ (3 : Fin 6)
    let r : T B Ω recTy := kernel! θ (4 : Fin 6)
    let t : T B Ω edition := kernel! θ (5 : Fin 6)
    Goes C D hs declareQuotientReading σ θ ↔
      (D ⟨Ω, hs, sameLevel u u⟩ ∧ D ⟨Ω, hs, headSays e (eqScheme el r)⟩ →
        D ⟨Ω, hs, admitted p (quotientSchemeRaw e u t)⟩) := by
  intro p e u el r t
  refine imp_congr
    (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs, sameLevelAt (image σ) (written u) (written u)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written e)
        (forLevelsAt (image σ)
          (declarationAt (image σ) (zeroAt (image σ))
            (writtenBelow level el) (writtenBelow level r)
            (eqBlockAt (image σ) (.var .zero))))⟩)
      (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, writtenBelow_eq, writtenBelow_eq]; rfl)
  · exact .trans (b := Articles.admittedAt (image σ) (written p)
      (quotientAt (image σ) (written e) (written u) (written t)))
      (by kernel_rfl) (by rw [sorts_none (image σ), written_eq, written_eq, written_eq, written_eq])

/-- Exact premises of `DeclareQuotient`. -/
def DQNeeds (D : Query Judged B → Prop) (hs : Facts Judged B Ω)
    (e : T B Ω head) (u : T B Ω level) : Prop :=
  D ⟨Ω, hs, sameLevel u u⟩ ∧
  ∃ (el : T B Ω elimination) (r : T B Ω recTy), D ⟨Ω, hs, headSays e (eqScheme el r)⟩

def DQIntroduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} (p : T B Γ policy) {e u t},
    DQNeeds D hs e u → D ⟨Γ, hs, admitted p (quotientSchemeRaw e u t)⟩

variable (C) in
theorem dq_intro_iff :
    (∀ r ∈ part (found logicText) dqSites, r.Holds B C D) ↔ DQIntroduces D := by
  have within : (∀ r ∈ part (found logicText) dqSites, r.Holds B C D) ↔
      (∀ r ∈ [declareQuotientReading], r.Holds B C D) := by
    rw [declareQuotient_present, List.forall_mem_map]; rfl
  rw [within]
  simp only [List.mem_singleton, forall_eq]
  constructor
  · rintro pass Γ hs p e u t ⟨hu, el, r, hEq⟩
    exact (declareQuotient_use hs noSorts
      (six (kernel! p) (kernel! e) (kernel! u) (kernel! el) (kernel! r) (kernel! t))).mp
      (pass _ _ _ hs) ⟨hu, hEq⟩
  · intro step _ σ θ hs
    exact (declareQuotient_use hs σ θ).mpr fun ⟨hu, hEq⟩ => step _ ⟨hu, _, _, hEq⟩

theorem dq_introduces (d : (pageOf logicText).Closed B D) : DQIntroduces D := by
  obtain ⟨I⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B I D).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B I D).mpr d))).2
  intro Γ hs p e u t step
  exact (dq_intro_iff I).mp (fun r mem => known r (mem_of_part mem)) p step

def DQRecovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Ordinary.Clear a) →
    ∀ p e u t, q.conclusion = admitted p (quotientSchemeRaw e u t) → DQNeeds D q.hypotheses e u

omit [DecidableEq V] in
theorem dq_other {q : Query Judged B} (h : Ordinary.Clear q.conclusion) : DQRecovers D q :=
  fun _ _ _ _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem dq_closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ DQRecovers D q) := by
  obtain ⟨I⟩ := exists_interpretation B
  refine dqCovers.closed I d (fun mem hs => dq_other (hs _ mem) hs)
    (fun q apart => dq_other apart) ?_ ((dq_intro_iff I).mpr ?_)
  · intro t h ss vs q shap _ p e u ed eq
    apply False.elim
    apply dqDistinct t h ss vs
    rw [← shap, eq]
    kernel_rfl
  · rintro Γ hs p e u ed ⟨hu, el, r, hEq⟩
    have facts : DQNeeds D hs e u := ⟨hu.1, el, r, hEq.1⟩
    refine ⟨dq_introduces d p facts, fun _ _ _ _ _ same => ?_⟩
    cases same
    exact facts

variable {A_lines : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

/-- **Exact bidirectional (`↔`) inversion of `DeclareQuotient` in `reconstructed logicText`**:
admitting `Quotient e u t` under any policy `p` holds iff `u ≈ u` and `e` says the
polymorphic `Eq` inductive scheme (for some elimination mode `E` and recursion flag `r`). -/
theorem declareQuotient_iff
    (clean : ∀ a, A_lines a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (p : T B Ω policy) (e : T B Ω head) (u : T B Ω level) (t : T B Ω edition) :
    From A_lines ⟨Ω, hs, admitted p (quotientSchemeRaw e u t)⟩ ↔
      DQNeeds (From A_lines) hs e u := by
  refine ⟨fun h => ?_, dq_introduces (pageOf logicText).derivesBy_closed p⟩
  refine (h _ (dq_closed (D := From A_lines) (pageOf logicText).derivesBy_closed) ?_).2
    localFacts p e u t rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), dq_other ?_⟩
  rcases rule with law | line
  · cases law; nofun
  · cases line with
    | line _ hit => exact clean _ hit

/-- `DeclareQuotient` is independent of the admission policy `p`. -/
theorem declareQuotient_policy_independent
    (clean : ∀ a, A_lines a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (p q : T B Ω policy) (e : T B Ω head) (u : T B Ω level) (t : T B Ω edition) :
    From A_lines ⟨Ω, hs, admitted p (quotientSchemeRaw e u t)⟩ ↔
      From A_lines ⟨Ω, hs, admitted q (quotientSchemeRaw e u t)⟩ :=
  (declareQuotient_iff clean localFacts p e u t).trans
    (declareQuotient_iff clean localFacts q e u t).symm

end DQClosed

/-- **Exact bidirectional specification of `DeclareQuotient` at published level order**
(`TelescopePublication.publish` / `TelescopePublication.allows`) across both revisions. -/
theorem declareQuotient_published_iff {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (p : Policy) (old : Library N) (e : T (Names N) (params 1) head) (rev : Revision) :
    Allows C p old (LevelTransport.publish (quotientScheme e u0 rev)) ↔
      ∃ (el : T (Names N) (params 1) elimination) (r : T (Names N) (params 1) recTy),
        From (Issued old) ⟨params 1, Ordinary.context N 1, headSays e (eqScheme el r)⟩ := by
  rw [TelescopePublication.allows C, Ordinary.open_levels C,
    declareQuotient_iff Ordinary.issued_clear (Ordinary.context_clear 1)]
  constructor
  · exact fun ⟨_, h⟩ => h
  · intro h
    refine ⟨?_, h⟩
    exact (pageOf logicText).derivesBy_closed.hypothesis List.mem_cons_self

/-- **Recovering the earlier `Eq` declaration literally from `DeclareQuotient`**:
over any library `old`, admitting `Quotient (Declared eqSym) u rev` at published
level order forces `eqSym` to have been published earlier in `old` with the exact
polymorphic `Eq` scheme. -/
theorem declareQuotient_recovers_eq {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (p : Policy) (eqSym : N) (rev : Revision)
    (yes : Allows C p old (LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 rev))) :
    ∃ (el : T (Names N) (params 1) elimination) (r : T (Names N) (params 1) recTy) (s : Files.Says N),
      (eqSym, s) ∈ old ∧ HeadInstantiation.inContext (params 1) s = eqScheme el r := by
  obtain ⟨el, r, hEq⟩ := (declareQuotient_published_iff C p old _ rev).mp yes
  obtain ⟨s, mem, opens⟩ := (PublicLicence.opened M C old eqSym [] (fun _ h => nomatch h) (eqScheme el r)).mp hEq
  generalize hTarget : eqScheme el r = target at opens
  cases opens
  exact ⟨el, r, s, mem, hTarget.symm⟩

end DeclareQuotientInversion

/-! ## Literal rule extraction and `Focus.Covers` inversion for `EqualClasses` (`Quot.sound`) -/

section EqualClassesInversion

def ecSites : List Nat := evaluated% [names.idxOf "EqualClasses"]
def ecOtherSites : List Nat := evaluated%
  (["Axiom", "Definition", "Theorem", "Opaque", "Polymorphic",
    "Declare", "DeclareQuotient", "DeclareTexts", "DeclareEncoding", "DeclareRule",
    "EqualPropositions", "Choice"].map names.idxOf)
def soundPolicyId : Nat := evaluated% (operationNames.idxOf "Sound")

/-- Positive disjointness test: returns `true` only when the term is a concrete
operation node distinct from `forbidden` (so variables can never pass). -/
def isOtherOp (forbidden : Nat) : SchemeTree → Bool
  | .node (.inl (.operation k _)) _ => !(k == forbidden)
  | _ => false

/-- Every other `admitted` rule has either a scheme head distinct from `Says`,
a concrete policy distinct from `Sound`, or a concrete value distinct from `Assumed`. -/
def ecElsewhere : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ p (.cons _ (.node (.inl (.operation i _)) fields) _)) =>
    !(i == saysOperation) || isOtherOp soundPolicyId p ||
      match fields with
      | .cons _ _ (.cons _ v _) => isOtherOp Ordinary.assumedTag v
      | _ => false
  | _ => false

def ecSeparateAt : Nat → Bool := Focus.testAt ecElsewhere ecOtherSites
kernel_checks ecSeparate : ecSeparateAt below 12

theorem ecCovers : Focus.Covers (judgment% "admitted") ecSites ecOtherSites ecElsewhere where
  all := by kernel_reflexivity
  other := ecSeparate

/-- Focused predicate on an actual instantiated judgment: conclusion has policy `Sound`
and scheme `Says _ Assumed`. -/
def isSoundAssumption (t : Tree) : Bool :=
  ((firstOf t).bind operationOf).any (· == soundPolicyId) &&
  ((secondOf t).bind operationOf).any (· == saysOperation) &&
  (((secondOf t).bind secondOf).bind operationOf).any (· == Ordinary.assumedTag)

theorem isOtherOp_false {forbidden : Nat} {u : SchemeTree} (h : isOtherOp forbidden u = true)
    (ss : List SortCode) (vs : List Tree) (d : Nat) :
    (operationOf (instanceOf ss vs d u)).any (· == forbidden) = false := by
  match u, h with
  | .node (.inl (.operation k ls)) fs, h =>
    rw [UnseenValues.operation_instance, Option.any_some]
    exact (Bool.not_eq_true (k == forbidden)).mp (by simpa [isOtherOp] using h)

theorem ecMisses (t : SchemeTree) (h : ecElsewhere t = true) (ss : List SortCode) (vs : List Tree) :
    isSoundAssumption (instanceOf ss vs 0 t) = false := by
  match t, h with
  | .node (.inl (.judgment j js)) (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest)), h =>
    have hFirst : firstOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest)))) =
        some (instanceOf ss vs (0 + n) p) := by kernel_rfl
    have hSecOp : (secondOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest))))).bind operationOf =
        some i := by kernel_rfl
    unfold isSoundAssumption
    rw [hFirst, hSecOp, Option.bind_some, Option.any_some]
    unfold ecElsewhere at h
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | hVal
    · rcases Bool.or_eq_true _ _ |>.mp h1 with hNotSays | hNotSound
      · rw [Bool.not_eq_true'] at hNotSays
        rw [hNotSays, Bool.and_false, Bool.false_and]
      · rw [isOtherOp_false hNotSound, Bool.false_and, Bool.false_and]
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

abbrev ecRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules ecSites

noncomputable def equalClassesReading : Reading (withRules logicText ecRules) :=
  let E := scope (names := [])
    [("q", head), ("e", head), ("u", level), ("t", edition), ("v", level)]
  let q : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 5))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 5))) .nil
  let t : T (unknowns E) [] edition := .op (.inr (.mk (3 : Fin 5))) .nil
  let v : T (unknowns E) [] level := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E
    ([premise [] (headSays q (quotientSchemeRaw e u t)),
      premise [] (classSortAt noSorts t u v)],
      admitted Policy.sound.term (saying (soundType q e u v) assumed))

theorem equalClasses_read :
    readings (withRules logicText ecRules) = .ok [equalClassesReading] := by
  kernel_reflexivity

theorem equalClasses_present :
    [equalClassesReading] = (part (found logicText) ecSites).map (·.within ecRules) := by
  have inside : ∀ i ∈ ecSites, i < logicText.rules.length := by
    have ok : ecSites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  exact Except.ok.inj (equalClasses_read.symm.trans (readings_part logic_coded.1 inside))

section ECClosed
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

private def five {P : Fin 5 → Type}
    (x0 : P 0) (x1 : P 1) (x2 : P 2) (x3 : P 3) (x4 : P 4) : ∀ i, P i :=
  fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4

theorem equalClasses_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given equalClassesReading σ B Ω) :
    let q : T B Ω head := kernel! θ (0 : Fin 5)
    let e : T B Ω head := kernel! θ (1 : Fin 5)
    let u : T B Ω level := kernel! θ (2 : Fin 5)
    let t : T B Ω edition := kernel! θ (3 : Fin 5)
    let v : T B Ω level := kernel! θ (4 : Fin 5)
    Goes C D hs equalClassesReading σ θ ↔
      (D ⟨Ω, hs, headSays q (quotientSchemeRaw e u t)⟩ ∧ D ⟨Ω, hs, classSortAt noSorts t u v⟩ →
        D ⟨Ω, hs, admitted Policy.sound.term (saying (soundType q e u v) assumed)⟩) := by
  intro q e u t v
  refine imp_congr
    (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written q) (quotientAt (image σ) (written e) (written u) (written t))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, classSortAt (image σ) (written t) (written u) (written v)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := Articles.admittedAt (image σ) (Articles.policyAt (image σ) .sound)
      (sayingAt (image σ)
        (piExprAt (image σ) (sortAt (image σ) (written u))
          (piExprAt (image σ)
            (piExprAt (image σ) (.var .zero) (piExprAt (image σ) (.var (.succ .zero)) (sortAt (image σ) (zeroAt (image σ)))))
            (piExprAt (image σ) (.var (.succ .zero))
              (piExprAt (image σ) (.var (.succ (.succ .zero)))
                (piExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ) (.var (.succ (.succ .zero))) (.var (.succ .zero))) (.var .zero))
                  (appExprAt (image σ)
                    (appExprAt (image σ)
                      (appExprAt (image σ)
                        (constAt (image σ) (memberAt (image σ)
                          (atLevelAt (image σ) (writtenUnder (List.replicate 5 expr) e)
                            (writtenUnder (List.replicate 5 expr) v))
                          (InductiveAdmission.firstAt (image σ))))
                        (appExprAt (image σ) (appExprAt (image σ)
                          (constAt (image σ) (memberAt (image σ)
                            (writtenUnder (List.replicate 5 expr) q) (InductiveAdmission.firstAt (image σ))))
                          (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero))))))
                      (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ)
                        (constAt (image σ) (constructorOfAt (image σ)
                          (memberAt (image σ) (writtenUnder (List.replicate 5 expr) q)
                            (InductiveAdmission.firstAt (image σ)))
                          (InductiveAdmission.firstAt (image σ))))
                        (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero)))))
                        (.var (.succ (.succ .zero)))))
                    (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ)
                      (constAt (image σ) (constructorOfAt (image σ)
                        (memberAt (image σ) (writtenUnder (List.replicate 5 expr) q)
                          (InductiveAdmission.firstAt (image σ)))
                        (InductiveAdmission.firstAt (image σ))))
                      (.var (.succ (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ (.succ .zero)))))
                      (.var (.succ .zero)))))))))
        (assumedAt (image σ))))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, writtenUnder_replicate, writtenUnder_replicate,
        writtenUnder_replicate]; rfl)

/-- Exact premises of `EqualClasses` (`Quot.sound`). -/
def ECNeeds (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (A : T B Ω expr) : Prop :=
  ∃ (q e : T B Ω head) (u v : T B Ω level) (t : T B Ω edition),
    A = soundType q e u v ∧
    D ⟨Ω, hs, headSays q (quotientSchemeRaw e u t)⟩ ∧
    D ⟨Ω, hs, classSortAt noSorts t u v⟩

def ECIntroduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {q e u v t},
    D ⟨Γ, hs, headSays q (quotientSchemeRaw e u t)⟩ →
    D ⟨Γ, hs, classSortAt noSorts t u v⟩ →
    D ⟨Γ, hs, admitted Policy.sound.term (saying (soundType q e u v) assumed)⟩

variable (C) in
theorem ec_intro_iff :
    (∀ r ∈ part (found logicText) ecSites, r.Holds B C D) ↔ ECIntroduces D := by
  have within : (∀ r ∈ part (found logicText) ecSites, r.Holds B C D) ↔
      (∀ r ∈ [equalClassesReading], r.Holds B C D) := by
    rw [equalClasses_present, List.forall_mem_map]; rfl
  rw [within]
  simp only [List.mem_singleton, forall_eq]
  constructor
  · intro pass Γ hs q e u v t hQ hS
    exact (equalClasses_use hs noSorts
      (five (kernel! q) (kernel! e) (kernel! u) (kernel! t) (kernel! v))).mp
      (pass _ _ _ hs) ⟨hQ, hS⟩
  · intro step _ σ θ hs
    exact (equalClasses_use hs σ θ).mpr fun ⟨hQ, hS⟩ => step hQ hS

theorem ec_introduces (d : (pageOf logicText).Closed B D) : ECIntroduces D := by
  obtain ⟨I⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B I D).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B I D).mpr d))).2
  intro Γ hs q e u v t hQ hS
  exact (ec_intro_iff I).mp (fun r mem => known r (mem_of_part mem)) hQ hS

def ECRecovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Ordinary.Clear a) →
    ∀ A, q.conclusion = admitted Policy.sound.term (saying A assumed) → ECNeeds D q.hypotheses A

omit [DecidableEq V] in
theorem ec_other {q : Query Judged B} (h : Ordinary.Clear q.conclusion) : ECRecovers D q :=
  fun _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem ec_closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ ECRecovers D q) := by
  obtain ⟨I⟩ := exists_interpretation B
  refine ecCovers.closed I d (fun mem hs => ec_other (hs _ mem) hs)
    (fun q apart => ec_other apart) ?_ ((ec_intro_iff I).mpr ?_)
  · intro t h ss vs q shap _ A eq
    have hFalse := ecMisses t h ss vs
    rw [← shap, eq] at hFalse
    have hTrue : isSoundAssumption (shape LogicRange.numbers
        (plain (admitted Policy.sound.term (saying A assumed)))) = true := by
      unfold isSoundAssumption
      have h1 : (firstOf (shape LogicRange.numbers
          (plain (admitted Policy.sound.term (saying A assumed))))).bind operationOf =
          some soundPolicyId := by kernel_rfl
      have h2 : (secondOf (shape LogicRange.numbers
          (plain (admitted Policy.sound.term (saying A assumed))))).bind operationOf =
          some saysOperation := by kernel_rfl
      have h3 : ((secondOf (shape LogicRange.numbers
          (plain (admitted Policy.sound.term (saying A assumed))))).bind secondOf).bind operationOf =
          some Ordinary.assumedTag := by kernel_rfl
      rw [h1, h2, h3]; rfl
    exact False.elim (Bool.false_ne_true (hFalse.symm.trans hTrue))
  · intro Γ hs q e u v t hQ hS
    refine ⟨ec_introduces d hQ.1 hS.1, fun _ A same => ?_⟩
    cases same
    exact ⟨q, e, u, v, t, rfl, hQ.1, hS.1⟩

variable {A_lines : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

/-- **Exact bidirectional (`↔`) inversion of `EqualClasses` (`Quot.sound`) in
`reconstructed logicText`**: under `Policy.sound`, an assumption `Says A Assumed`
is admitted iff `A = soundType q e u v` for some declared quotient `q` with
`says(q, Quotient e u t)` and `classSort(t, u, v)`. -/
theorem equalClasses_iff
    (clean : ∀ a, A_lines a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (A : T B Ω expr) :
    From A_lines ⟨Ω, hs, admitted Policy.sound.term (saying A assumed)⟩ ↔
      ECNeeds (From A_lines) hs A := by
  refine ⟨fun h => ?_, fun ⟨q, e, u, v, t, eq, hQ, hS⟩ => eq ▸ ec_introduces (pageOf logicText).derivesBy_closed hQ hS⟩
  refine (h _ (ec_closed (D := From A_lines) (pageOf logicText).derivesBy_closed) ?_).2 localFacts A rfl
  intro ps q rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), ec_other ?_⟩
  rcases rule with law | line
  · cases law; nofun
  · cases line with
    | line _ hit => exact clean _ hit

end ECClosed

/-- **Exact bidirectional specification of `EqualClasses` (`Quot.sound`) at published level order**
(`TelescopePublication.publish` / `TelescopePublication.allows`). -/
theorem equalClasses_published_iff {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (A : T (Names N) (params 1) expr) :
    Allows C .sound old (LevelTransport.publish (saying A assumed)) ↔
      ECNeeds (From (Issued old)) (Ordinary.context N 1) A := by
  rw [TelescopePublication.allows C, Ordinary.open_levels C,
    equalClasses_iff Ordinary.issued_clear (Ordinary.context_clear 1)]

private theorem under_inj {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {s : Ty H V} {a b : T B Γ s}
    (h : under a = under b) : a = b := by
  have hInst := congrArg (fun z => Mettapedia.OSLF.Binding.inst z (prop : T B Γ expr)) h
  simpa [under, Mettapedia.OSLF.Binding.inst_weaken] using hInst

private theorem underN5_inj {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {s : Ty H V} {a b : T B Γ s}
    (h : underN 5 a = underN 5 b) : a = b :=
  under_inj (under_inj (under_inj (under_inj (under_inj h))))

/-- Helper: `soundType` is injective in all four components `(q, e, u, v)`. -/
theorem soundType_inj {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
    {q₁ q₂ e₁ e₂ : T B Ω head} {u₁ u₂ v₁ v₂ : T B Ω level}
    (eq : soundType q₁ e₁ u₁ v₁ = soundType q₂ e₂ u₂ v₂) :
    q₁ = q₂ ∧ e₁ = e₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have stripPiBoth : ∀ {Γ : List (Ty H V)} {d₁ d₂ : T B Γ expr} {b₁ b₂ : T B (expr :: Γ) expr},
      field d₁ b₁ = field d₂ b₂ → d₁ = d₂ ∧ b₁ = b₂ := by
    intro _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
  have stripPi : ∀ {Γ : List (Ty H V)} {d₁ d₂ : T B Γ expr} {b₁ b₂ : T B (expr :: Γ) expr},
      field d₁ b₁ = field d₂ b₂ → b₁ = b₂ :=
    fun h => (stripPiBoth h).2
  have ⟨hSort, hBody⟩ := stripPiBoth eq
  have hU : u₁ = u₂ := by cases hSort; rfl
  have stripApp : ∀ {Γ : List (Ty H V)} {f₁ f₂ a₁ a₂ : T B Γ expr},
      appExpr f₁ a₁ = appExpr f₂ a₂ → f₁ = f₂ ∧ a₁ = a₂ := by
    intro _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
  have stripConst : ∀ {Γ : List (Ty H V)} {h₁ h₂ : T B Γ head},
      const h₁ = const h₂ → h₁ = h₂ := by
    intro _ _ _ h; cases h; rfl
  have stripMember : ∀ {Γ : List (Ty H V)} {h₁ h₂ : T B Γ head} {p₁ p₂ : T B Γ pos},
      QuotientMembers.member h₁ p₁ = QuotientMembers.member h₂ p₂ → h₁ = h₂ := by
    intro _ _ _ _ _ h; cases h; rfl
  have stripAtLevel : ∀ {Γ : List (Ty H V)} {h₁ h₂ : T B Γ head} {l₁ l₂ : T B Γ level},
      atLevel h₁ l₁ = atLevel h₂ l₂ → h₁ = h₂ ∧ l₁ = l₂ := by
    intro _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
  have hEqApp := stripPi (stripPi (stripPi (stripPi hBody)))
  have hEqHeadAndQ := (stripApp (stripApp hEqApp).1).1
  have hEqHead := stripMember (stripConst (stripApp hEqHeadAndQ).1)
  have ⟨hE5, hV5⟩ := stripAtLevel hEqHead
  have hQ5 := stripMember (stripConst (stripApp (stripApp (stripApp hEqHeadAndQ).2).1).1)
  exact ⟨underN5_inj hQ5, underN5_inj hE5, hU, underN5_inj hV5⟩

/-- **Edition-locked bidirectional characterization of `Quot.sound` for a published quotient**:
when `old` is `Nodup` and publishes `qSym` with `LevelTransport.publish (quotientScheme e u0 rev)`,
`Allows C .sound old (LevelTransport.publish (saying (soundType (atLevel (declared (nameConst qSym)) u0) e u0 v) assumed))`
holds if and only if `v = QuotientAgreement.answer rev u0`. -/
theorem equalClasses_for_published_quotient {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (distinct : (old.map Prod.fst).Nodup)
    (qSym : N) (e : T (Names N) (params 1) head) (rev : Revision)
    (hasQuot : (qSym, LevelTransport.publish (quotientScheme e u0 rev)) ∈ old)
    (v : T (Names N) (params 1) level) :
    Allows C .sound old
      (LevelTransport.publish (saying (soundType (atLevel (declared (nameConst qSym)) u0) e u0 v) assumed)) ↔
      v = answer rev u0 := by
  rw [equalClasses_published_iff]
  have hCtxSep : ∀ j ∈ Ordinary.context N 1, QuotientAgreement.separate j := by
    intro j mem
    rcases List.mem_cons.mp mem with rfl | empty
    · change LogicRange.numbers.judgment (Sum.inl (judgment% "level")) ≠ QuotientAgreement.place
      decide +kernel
    · cases empty
  have hIssSep : ∀ j, Issued old j → QuotientAgreement.separate j := by
    rintro _ ⟨_, _, rfl⟩
    change LogicRange.numbers.judgment (Sum.inl (judgment% "issued")) ≠ QuotientAgreement.place
    decide +kernel
  have hSpine := spine_one_eq M qSym
  have hQDerived : From (Issued old) ⟨params 1, Ordinary.context N 1,
      headSays (atLevel (declared (nameConst qSym)) u0) (quotientScheme e u0 rev)⟩ :=
    hSpine ▸ TelescopePublication.original C M (quotientScheme e u0 rev) hasQuot
  constructor
  · rintro ⟨q', e', u', v', t', eqSound, hQ', hSort'⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := soundType_inj eqSound
    have hUnique := (TelescopePublication.unique C M (quotientScheme e u0 rev) hasQuot distinct _).mp
      (hSpine.symm ▸ hQ')
    cases hUnique
    have hSort'' : DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued old))
        ⟨params 1, Ordinary.context N 1, QuotientAgreement.asks rev u0 v⟩ := by
      rw [← classSortAt_noSorts]
      exact (from_iff C _).mp hSort'
    exact (QuotientAgreement.derives_iff noParameters M C hIssSep hCtxSep rev u0 v).mp hSort''
  · rintro rfl
    refine ⟨atLevel (declared (nameConst qSym)) u0, e, u0, answer rev u0, tag rev, rfl, hQDerived, ?_⟩
    have hSort := (QuotientAgreement.derives_iff noParameters M C hIssSep hCtxSep rev u0 (answer rev u0)).mpr rfl
    rw [← classSortAt_noSorts] at hSort
    exact (from_iff C _).mpr hSort

/-- Exact policy exclusion: under `Policy.sealed`, `Policy.propext`, or `Policy.choose`,
`soundType` cannot be admitted as an assumption via `EqualClasses` (or `Axiom`).
In fact, `Policy.sealed` refuses EVERY assumption (`Ordinary.no_sealed_assumption`). -/
theorem policy_excludes_sound_assumption {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (A : T (Names N) (params 1) expr) :
    ¬ Allows C .sealed old (LevelTransport.publish (saying A assumed)) := by
  rw [TelescopePublication.allows C]
  exact Ordinary.no_sealed_assumption C

end EqualClassesInversion

/-! ## `HeaderArticle.first_header` on `Eq` in an authored article -/

section EqFirstHeader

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
block is `eqScheme E r` recovers the ordinary prefix `Copies`, `Publication.Prefix`,
`Eq`'s exact result level (`v = .zero`), and `Eq`'s exact header telescope
`[.sort (.param 0), .bvar 0, .forallE (.bvar 1) (.sort .zero)]`. -/
theorem eq_first_header {N : Type} [DecidableEq N] (M : Places N)
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {refer : N → Name} {p : Policy} {start : Spec.Revision.Theory} {α : Spec.AxiomPolicy}
    {before rest : OriginalArticle.Steps N p} {eqSym : N}
    {E : T (Names N) [] elimination} {r : T (Names N) [] recTy}
    (ready : Spec.OrdinaryProducts.Ready start)
    (unique : Function.Injective refer) (free : ∀ c, start.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ OriginalArticle.published before, Spec.isQuotFamily (refer c) = false)
    (ordinary : OriginalArticle.Ordinary M before)
    (run : Execution.Checks F p [] (before ++ .publish eqSym (eqScheme E r) :: rest)) :
    ∃ cs D, OriginalArticle.Copies M refer α p ConstantTable.start start before cs D ∧
      Publication.Prefix M refer (after [] before) D (start.append cs) ∧
      (Spec.Revision.familyJ (start.append cs) .safe).TelWF 1 []
        [.sort (.param 0), .bvar 0, .forallE (.bvar 1) (.sort .zero)] ∧
      HeaderContexts.Supports M D 1 [.forallE (.bvar 1) (.sort .zero), .bvar 0, .sort (.param 0)]
        (FormationSpine.enter (eqHeader (N := N)) (Ordinary.context N 1)) := by
  let e1 : T (Names N) (params 1) elimination := weaken (S := ParameterTerms Terms (Names N)) E
  let r1 : T (Names N) (params 1) recTy := weaken (S := ParameterTerms Terms (Names N)) r
  have run' : Execution.Checks F p []
      (before ++ .publish eqSym (HeaderArticle.block (zeroAt noSorts) e1 r1 (eqHeader (N := N)) [eqFamily]) :: rest) :=
    (congrArg (fun S => Execution.Checks F p [] (before ++ .publish eqSym S :: rest))
      (eqHeader_block_eq_scheme E r)).mpr run
  obtain ⟨cs, D, xs, v, copies, pref, _, _, hSpells, hTelWF, hSupp⟩ :=
    HeaderArticle.first_header M ready unique free compatible permitted ordinary run'
  -- Uniquely identify `xs = [.sort (.param 0), .bvar 0, .forallE (.bvar 1) (.sort .zero)]`:
  obtain ⟨A0, xs1, rfl, r0, hS1⟩ := spells_parameter_inv hSpells
  have hA0 : A0 = Spec.Expr.sort (.param 0) :=
    r0.unique (LocalSyntax.Reads.sort (by decide : VLevel.WF 1 (.param 0)))
  subst hA0
  obtain ⟨A1, xs2, rfl, r1', hS2⟩ := spells_parameter_inv hS1
  have hA1 : A1 = Spec.Expr.bvar 0 :=
    r1'.unique (LocalSyntax.Reads.var Nat.zero_lt_one)
  subst hA1
  obtain ⟨is2, u2_f, xs3, rfl, r2, hS3⟩ := spells_former_inv hS2
  have hxs3 : xs3 = [] := spells_stop_inv hS3
  subst hxs3
  have hA2 : Spec.Expr.forallTel is2 (.sort u2_f) = Spec.Expr.forallE (.bvar 1) (.sort .zero) :=
    r2.unique (LocalSyntax.Reads.pi (LocalSyntax.Reads.var (i := 1) (Nat.lt_succ_self 1))
      (LocalSyntax.Reads.sort (by decide : VLevel.WF 1 .zero)))
  rw [hA2] at hTelWF hSupp
  exact ⟨cs, D, copies, pref, hTelWF, hSupp⟩

end EqFirstHeader

/-! ## Multi-parameter publication order (`n = 2`, `Quot.lift.{u, v}`) -/

section MultiParamPublication

/-- For `n = 2`, `ExportOrder.reverse 2` genuinely transposes the two universe parameters
`[.param 0, .param 1]` into `[.param 1, .param 0]`. -/
theorem export_reverse_two : ExportOrder.reverse 2 = [.param 1, .param 0] := rfl

/-- On `params 2`, `LevelTransport.reverse 2` transposes `u2` (slot 0) and `v2` (slot 1). -/
theorem reverse_two_u2 {N : Type} :
    rename (LevelTransport.reverse (N := N) 2) (u2 : T (Names N) (params 2) level) = v2 := rfl

theorem reverse_two_v2 {N : Type} :
    rename (LevelTransport.reverse (N := N) 2) (v2 : T (Names N) (params 2) level) = u2 := rfl

/-- Unlike 1-parameter declarations (`turn_one_eq_self`), `ExportOrder.turn 2` acts
non-trivially on `Spec.canonicalQuotLiftType`, swapping `u = .param 0` and `v = .param 1`. -/
theorem turn_two_canonicalQuotLiftType_ne :
    ExportOrder.turn 2 Spec.canonicalQuotLiftType ≠ Spec.canonicalQuotLiftType := by
  intro h
  have hDom : (ExportOrder.turn 2 Spec.canonicalQuotLiftType) = Spec.canonicalQuotLiftType := h
  simp [ExportOrder.turn, ExportOrder.reverse, VLevel.params, Spec.canonicalQuotLiftType,
    Spec.Expr.instL, VLevel.inst] at hDom

/-- Publishing a 2-universe scheme (`Quot.lift.{u, v}`) via `LevelTransport.publish`
transposes the two universe slots inside the published tree (`ExportOrder.turn 2`),
and reading back through `BinderOrder.read` / `BinderOrder.restore` commutes exactly
between declaration order (`e`) and publication order (`ExportOrder.turn 2 e`). -/
theorem lift_binder_order_commutes {N : Type} (M : Places N) {D : ConstantTable.Table}
    {x : T (Names N) (params 2) expr} {e : Spec.Expr} (wf : e.LevelWF 2) :
    LocalSyntax.Reads D 2 0 (HeaderContexts.atTerm M x) e ↔
      LocalSyntax.Reads D 2 0 (HeaderContexts.atTerm M (rename (LevelTransport.reverse 2) x))
        (ExportOrder.turn 2 e) :=
  ⟨BinderOrder.read M, fun h => by
    have hBack := BinderOrder.restore M h
    rwa [ExportOrder.twice wf] at hBack⟩

/-- Opening a published 1-parameter quotient `qSym` inside `params 2` at `[.param 0]`
and deriving `Quot.lift.{u, v}` via `LiftMember` produces the 2-parameter `liftType`
at declaration order `(u2, v2)`, matching `Spec.canonicalQuotLiftType` under `Scope.write`,
while opening a published 2-parameter `liftSym` at arbitrary well-formed levels `[lu, lv]`
via `TelescopePublication.at_arguments` delivers `LevelTransport.image` at `[lu, lv]`
(so slot 0 receives `lu` and slot 1 receives `lv`, never reversed). -/
theorem quotLift_params2_published_order {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (qSym eqSym liftSym : N) (rev : Revision)
    (hasQuot : (qSym, LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 rev)) ∈ old)
    (hasLift : (liftSym, LevelTransport.publish
      (saying (liftType (atLevel (declared (nameConst qSym)) u2) (declared (nameConst eqSym)) u2 v2) primitive)) ∈ old)
    (scope : FieldIndices.Scope (Names N) (params 2))
    (hScope : QuotientMembers.QuotientScope scope rev
      (atLevel (declared (nameConst qSym)) u2) (declared (nameConst eqSym)) u2 v2) :
    From (Issued old) ⟨params 2, Ordinary.context N 2,
      headSays (liftHead (atLevel (declared (nameConst qSym)) u2) v2)
        (saying (liftType (atLevel (declared (nameConst qSym)) u2) (declared (nameConst eqSym)) u2 v2) primitive)⟩ ∧
    scope.write Spec.canonicalQuotLiftType =
      some (liftType (atLevel (declared (nameConst qSym)) u2) (declared (nameConst eqSym)) u2 v2) ∧
    (∀ (k : Nat) (lu lv : VLevel), lu.WF k → lv.WF k →
      From (Issued old) ⟨params k, Ordinary.context N k,
        headSays (HeadLevels.spine (LevelFacts.read M k) liftSym [lu, lv])
          (LevelTransport.image (LevelFacts.read M k) [lu, lv]
            (saying (liftType (atLevel (declared (nameConst qSym)) u2) (declared (nameConst eqSym)) u2 v2) primitive))⟩ ∧
      LevelTransport.assignment (LevelFacts.read M k) [lu, lv] 2 level (LevelTransport.variableAt 2 0 (by decide)) =
        LevelFacts.read M k lu ∧
      LevelTransport.assignment (LevelFacts.read M k) [lu, lv] 2 level (LevelTransport.variableAt 2 1 (by decide)) =
        LevelFacts.read M k lv) := by
  have hQ2 : From (Issued old) ⟨params 2, Ordinary.context N 2,
      headSays (atLevel (declared (nameConst qSym)) u2)
        (quotientScheme (declared (nameConst eqSym)) u2 rev)⟩ := by
    have hAt := TelescopePublication.at_arguments (n := 2) C M
      (quotientScheme (declared (nameConst eqSym)) u0 rev) hasQuot [.param 0] rfl
      (fun u hu => by simp at hu; subst hu; decide)
    rw [spine_two_first_eq] at hAt
    have hImg : LevelTransport.image (LevelFacts.read M 2) [.param 0]
        (quotientScheme (declared (nameConst eqSym)) u0 rev) =
        quotientScheme (declared (nameConst eqSym)) u2 rev := by
      have hStep : LevelTransport.image (LevelFacts.read M 2) [.param 0]
          (quotientScheme (declared (nameConst eqSym)) u0 rev) =
          quotientScheme (declared (nameConst eqSym)) (LevelFacts.read M 2 (.param 0)) rev := by
        cases rev <;> rfl
      rw [hStep, level_read_param0_2]
    rwa [hImg] at hAt
  have hV2 : From (Issued old) ⟨params 2, Ordinary.context N 2, sameLevel v2 v2⟩ :=
    (pageOf logicText).derivesBy_closed.hypothesis (LevelFacts.inside N 2 (LevelTransport.variableAt 2 1 (by decide)))
  refine ⟨liftMember_from (Ordinary.context N 2) hQ2 hV2, write_quotLiftType hScope, ?_⟩
  intro k lu lv hlu hlv
  have hWF : ∀ u ∈ ([lu, lv] : List VLevel), u.WF k := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hlu
    · rcases List.mem_cons.mp hu' with rfl | empty
      · exact hlv
      · cases empty
  refine ⟨TelescopePublication.at_arguments C M _ hasLift [lu, lv] rfl hWF, ?_, ?_⟩
  · change LevelFacts.read M k (([lu, lv] : List VLevel)[0]?.getD .zero) = _
    rfl
  · change LevelFacts.read M k (([lu, lv] : List VLevel)[1]?.getD .zero) = _
    rfl

end MultiParamPublication

/-! ## Deriving `Ready`, `Installed`, `EqAllowedAt`, `RuleTyped`, `LawChecked`, and `Quot.sound` in `Spec.Revision` -/

set_option smartUnfolding true

section SpecAdmission

open Revision

/-- An actual earlier **safe** (`isUnsafe = false`) `Eq` inductive declaration present in `E`:
an inductive type `eqName` with 1 universe parameter, type `canonicalEqType`, one constructor
`ctorName` whose record has `0 < uvars` and `canonicalEqReflType`, and `isUnsafe = false`.
Unlike `Spec.EqInstalled`, this records `isUnsafe = false` from the actual safe declaration,
so `EqAllowedAt _ .safe` is derived rather than assumed. -/
def SafeEqDecl (E : Spec.Env) : Prop :=
  ∃ (nP nI nN : Nat) (all : List Name) (ctorName : Name) (isRec isRefl : Bool),
    E.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType nP nI nN all [ctorName] isRec isRefl false) ∧
    ∃ ctorInfo, E.lookup ctorName = some ctorInfo ∧
      0 < ctorInfo.uvars ∧ ctorInfo.type = canonicalEqReflType

/-- `Spec.eqEnvI` (produced by `Spec.admit_eq` from the empty environment) satisfies `SafeEqDecl`. -/
theorem SafeEqDecl.of_eqEnvI : SafeEqDecl Spec.eqEnvI :=
  ⟨2, 1, 0, [eqName], eqReflName, false, false, Spec.eqEnvI_lookup_eq,
    .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 false,
    Spec.eqEnvI_lookup_refl, Nat.zero_lt_one, rfl⟩

theorem SafeEqDecl.mono {E E' : Spec.Env} (h : SafeEqDecl E) (hle : E.LE E') : SafeEqDecl E' := by
  obtain ⟨nP, nI, nN, all, ctorName, isRec, isRefl, hEq, ci, hC, hU, hTy⟩ := h
  exact ⟨nP, nI, nN, all, ctorName, isRec, isRefl, hle.lookup hEq, ci, hle.lookup hC, hU, hTy⟩

/-- Derive `Spec.EqInstalled E` directly from `SafeEqDecl E`. -/
theorem SafeEqDecl.eqInstalled {E : Spec.Env} (h : SafeEqDecl E) : EqInstalled E := by
  obtain ⟨nP, nI, nN, all, ctorName, isRec, isRefl, hEq, ci, hC, hU, hTy⟩ := h
  exact ⟨nP, nI, nN, all, ctorName, isRec, isRefl, false, hEq, ci, hC, hU, hTy⟩

/-- Derive `v.Ready E` directly from `SafeEqDecl E`, `E.quotInit = false`, and freshness
of the four quotient constant names. -/
theorem SafeEqDecl.ready (v : Revision) {E : Spec.Env} (h : SafeEqDecl E)
    (uninit : E.quotInit = false)
    (fresh : ∀ ci ∈ v.quotientConstants, E.lookup ci.name = none) :
    v.Ready E :=
  ⟨uninit, h.eqInstalled, fresh⟩

/-- Derive `EqAllowedAt t s` for ANY `DefinitionSafety` `s` (including `.safe` and `.partial`)
directly from `SafeEqDecl t.env` (`isUnsafe = false`, preserved by `hideProof`). -/
theorem SafeEqDecl.eqAllowed {t : Revision.Theory} (h : SafeEqDecl t.env) (s : DefinitionSafety) :
    EqAllowedAt t s := by
  obtain ⟨nP, nI, nN, all, ctorName, isRec, isRefl, hEq, _⟩ := h
  intro ci hLook
  have hVis : t.visible.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType nP nI nN all [ctorName] isRec isRefl false) := by
    unfold Revision.Theory.visible Revision.visible
    cases t.revision with
    | v436 => exact hEq
    | v438 =>
      change (t.env.lookup eqName).map ConstInfo.hideProof = _
      rw [hEq]; rfl
  rw [hVis] at hLook
  injection hLook with hCi
  subst hCi
  simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]

/-- `SafeEqDecl` is preserved by `Revision.install` whenever `v.Ready E` holds. -/
theorem SafeEqDecl.install {v : Revision} {E : Spec.Env} (h : SafeEqDecl E) (ready : v.Ready E) :
    SafeEqDecl (v.install E) :=
  h.mono ready.grows

/-- `SafeEqDecl` yields `EqAllowedAt (Revision.quotientSignature t) s` and
`EqAllowedAt (Revision.addQuotient t) s` directly. -/
theorem SafeEqDecl.eqAllowed_quotientSignature {t : Revision.Theory}
    (h : SafeEqDecl t.env) (ready : t.revision.Ready t.env) (s : DefinitionSafety) :
    EqAllowedAt (Revision.quotientSignature t) s :=
  (h.install ready).eqAllowed s

theorem SafeEqDecl.eqAllowed_addQuotient {t : Revision.Theory}
    (h : SafeEqDecl t.env) (ready : t.revision.Ready t.env) (s : DefinitionSafety) :
    EqAllowedAt (Revision.addQuotient t) s :=
  (h.install ready).eqAllowed s

/-! ### Unconditional `.v438` `RuleTyped`, `LawChecked`, and `Step.quotient` -/

private theorem quotTel_domains_safe {t : Revision.Theory}
    (inst : t.revision.Installed t.env) (hEqSafe : EqAllowedAt t .safe) :
    TelDomains t 2 .safe [] quotTel (quotTel.reverse.map .cdecl) := by
  have hEqInst := (installed_visible_quot inst).2.2.2.2
  obtain ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, hEqVis, _⟩ := hEqInst
  have hEqWF : canonicalEqType.LevelWF 1 := by simp [canonicalEqType, Spec.Expr.LevelWF, VLevel.WF]
  have hu : VLevel.WF 2 (.param 0) := by decide
  have hv : VLevel.WF 2 (.param 1) := by decide
  simp only [quotTel, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
    List.singleton_append, List.map_cons, List.map_nil, List.map_append]
  refine .cons (.sortDF hu hu (by rfl)) ?_
  refine .cons (.forallEDF (.bvar .zeroC) (.forallEDF (.bvar (.succ .zeroC)) (.sortDF trivial trivial (by rfl)))) ?_
  refine .cons (.sortDF hv hv (by rfl)) ?_
  refine .cons (.forallEDF (.bvar (.succ (.succ .zeroC))) (.bvar (.succ .zeroC))) ?_
  refine .cons (u := .imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))
    (.forallEDF (.bvar (.succ (.succ (.succ .zeroC))))
      (.forallEDF (.bvar (.succ (.succ (.succ (.succ .zeroC)))))
        (.forallEDF ?_ ?_))) ?_
  · let Γrab : List Spec.LocalDecl :=
      [.cdecl (.bvar 4), .cdecl (.bvar 3), .cdecl (.forallE (.bvar 2) (.bvar 1)),
       .cdecl (.sort (.param 1)), .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))),
       .cdecl (.sort (.param 0))]
    have hR : Revision.Derives t 2 .safe Γrab (.bvar 4) (.bvar 4)
        (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) := by
      simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γrab)
          (.succ (.succ (.succ (.succ .zeroC))))
    have ha : Revision.Derives t 2 .safe Γrab (.bvar 1) (.bvar 1) (.bvar 5) := by
      simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γrab) (.succ .zeroC)
    have hb : Revision.Derives t 2 .safe Γrab (.bvar 0) (.bvar 0) (.bvar 5) := by
      simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γrab) .zeroC
    have hRa : Revision.Derives t 2 .safe Γrab (.app (.bvar 4) (.bvar 1)) (.app (.bvar 4) (.bvar 1))
        (.forallE (.bvar 5) (.sort .zero)) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hR ha
    simpa [Γrab, Spec.Expr.inst] using Revision.Derives.appDF hRa hb
  · let Γeq : List Spec.LocalDecl :=
      [.cdecl (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)),
       .cdecl (.bvar 4), .cdecl (.bvar 3), .cdecl (.forallE (.bvar 2) (.bvar 1)),
       .cdecl (.sort (.param 1)), .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))),
       .cdecl (.sort (.param 0))]
    have hEq0 : Revision.Derives t 2 .safe Γeq (.const eqName [.param 1]) (.const eqName [.param 1])
        (canonicalEqType.instL [.param 1]) :=
      .constDF hEqVis (hEqSafe _ hEqVis) hEqWF (by simp [hv]) (by simp [hv]) rfl (.cons (by rfl) .nil)
    have hB : Revision.Derives t 2 .safe Γeq (.bvar 4) (.bvar 4) (.sort (.param 1)) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γeq)
          (.succ (.succ (.succ (.succ .zeroC))))
    have hf : Revision.Derives t 2 .safe Γeq (.bvar 3) (.bvar 3) (.forallE (.bvar 6) (.bvar 5)) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γeq)
          (.succ (.succ (.succ .zeroC)))
    have ha : Revision.Derives t 2 .safe Γeq (.bvar 2) (.bvar 2) (.bvar 6) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γeq)
          (.succ (.succ .zeroC))
    have hb : Revision.Derives t 2 .safe Γeq (.bvar 1) (.bvar 1) (.bvar 6) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γeq) (.succ .zeroC)
    have hfa : Revision.Derives t 2 .safe Γeq (.app (.bvar 3) (.bvar 2)) (.app (.bvar 3) (.bvar 2)) (.bvar 4) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hf ha
    have hfb : Revision.Derives t 2 .safe Γeq (.app (.bvar 3) (.bvar 1)) (.app (.bvar 3) (.bvar 1)) (.bvar 4) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hf hb
    have hEq1 : Revision.Derives t 2 .safe Γeq (.app (.const eqName [.param 1]) (.bvar 4))
        (.app (.const eqName [.param 1]) (.bvar 4))
        (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
      simpa [canonicalEqType, Spec.Expr.instL, Spec.Expr.inst, Spec.Expr.instVar,
        Spec.Expr.liftN, Spec.Expr.liftN_bvar, VLevel.inst] using Revision.Derives.appDF hEq0 hB
    have hEq2 : Revision.Derives t 2 .safe Γeq
        (.app (.app (.const eqName [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
        (.app (.app (.const eqName [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
        (.forallE (.bvar 4) (.sort .zero)) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hEq1 hfa
    simpa [Γeq, Spec.Expr.inst] using Revision.Derives.appDF hEq2 hfb
  refine .cons (.bvar (.succ (.succ (.succ (.succ .zeroC))))) .nil

/-- **Unconditional `RuleTyped` for `Spec.quotEqn`**:
whenever `t` has `t.revision.Installed t.env` and `EqAllowedAt t .safe`,
both endpoints of `Spec.quotEqn` type-check at `quotEqn.type` in the empty context
at safety `.safe` across BOTH `Revision.v436` and `Revision.v438`. -/
theorem quotEqn_ruleTyped {t : Revision.Theory}
    (inst : t.revision.Installed t.env) (hEqSafe : EqAllowedAt t .safe) :
    Revision.Theory.RuleTyped t quotEqn := by
  have hTel := quotTel_domains_safe inst hEqSafe
  let Γtel : List Spec.LocalDecl := quotTel.reverse.map .cdecl
  have hArgs : QuotLiftArgs t 2 .safe Γtel (.param 0) (.param 1)
      (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0) := {
    hA := by
      have h := Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γtel)
        (by simp only [Γtel, quotTel, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.map_append]
            exact .succ (.succ (.succ (.succ (.succ .zeroC)))))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hR := by
      have h := Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γtel)
        (by simp only [Γtel, quotTel, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.map_append]
            exact .succ (.succ (.succ (.succ .zeroC))))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hB := by
      have h := Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γtel)
        (by simp only [Γtel, quotTel, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.map_append]
            exact .succ (.succ (.succ .zeroC)))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hf := by
      have h := Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γtel)
        (by simp only [Γtel, quotTel, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.map_append]
            exact .succ (.succ .zeroC))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hp := by
      have h := Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γtel)
        (by simp only [Γtel, quotTel, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.map_append]
            exact .succ .zeroC)
      simpa [QuotientReduction.specLiftInvType, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    ha := by
      have h := Revision.Derives.bvar (t := t) (U := 2) (safety := .safe) (Γ := Γtel)
        (by simp only [Γtel, quotTel, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc, List.singleton_append, List.map_cons, List.map_nil, List.map_append]
            exact .zeroC)
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h }
  have hLhs : Revision.Derives t 2 .safe Γtel quotLiftRedex quotLiftRedex (.bvar 3) := by
    simpa [quotLiftRedex, QuotientReduction.specLiftRedex, QuotientReduction.specLiftPartial,
      QuotientReduction.specClassApp] using
      quotLiftRedex_typed inst (by decide : VLevel.WF 2 (.param 0)) (by decide : VLevel.WF 2 (.param 1)) hArgs
  have hRhs : Revision.Derives t 2 .safe Γtel (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
    simpa [Spec.Expr.inst_lift_self] using Revision.Derives.appDF hArgs.hf hArgs.ha
  exact {
    levels := quotEqn_levelWF
    left := hTel.lam hLhs
    right := hTel.lam hRhs }

/-- **Unconditional `.v438` `LawChecked` for `Spec.quotEqn`**:
derived directly from `SafeEqDecl t.env`, `t.revision = .v438`, `t.env.quotInit = false`,
and fresh quotient constant names. -/
theorem quotEqn_lawChecked {t : Revision.Theory}
    (hRev : t.revision = .v438) (hEq : SafeEqDecl t.env)
    (uninit : t.env.quotInit = false)
    (fresh : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none) :
    Revision.Theory.LawChecked (Revision.quotientSignature t) .quotient quotEqn := by
  have ready : t.revision.Ready t.env := hEq.ready t.revision uninit fresh
  have inst : (Revision.quotientSignature t).revision.Installed (Revision.quotientSignature t).env :=
    ready.installed
  exact {
    toRuleTyped := quotEqn_ruleTyped inst (hEq.eqAllowed_quotientSignature ready .safe)
    enabled := ⟨hRev, inst, rfl⟩ }

/-- **Complete `.v438` quotient admission step from an actual safe `Eq` declaration**:
derives `Ready`, `Installed`, `EqAllowedAt _ .safe`, `LawChecked`, `Revision.Step.quotient`
(for ANY `policy : AxiomPolicy`), and `(addQuotient t).Valid` + `(addQuotient t).equations quotEqn`. -/
theorem quotient_step_v438 {t : Revision.Theory}
    (ok : t.Valid) (hEq : SafeEqDecl t.env)
    (uninit : t.env.quotInit = false)
    (fresh : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none) :
    t.revision.Ready t.env ∧
    (Revision.addQuotient t).revision.Installed (Revision.addQuotient t).env ∧
    EqAllowedAt (Revision.addQuotient t) .safe ∧
    Revision.Theory.LawChecked (Revision.quotientSignature t) .quotient quotEqn ∧
    (∀ policy, Revision.Step policy t (Revision.addQuotient t)) ∧
    (Revision.addQuotient t).Valid ∧
    (Revision.addQuotient t).equations quotEqn := by
  have ready := hEq.ready t.revision uninit fresh
  have checked := quotEqn_lawChecked ok.revision hEq uninit fresh
  have step : ∀ policy, Revision.Step policy t (Revision.addQuotient t) :=
    fun _ => .quotient ready checked
  have valid : (Revision.addQuotient t).Valid := ((step AxiomPolicy.standard).preserves ok).2
  have inst : (Revision.addQuotient t).revision.Installed (Revision.addQuotient t).env :=
    ready.installed
  have eqQ : (Revision.addQuotient t).equations quotEqn :=
    ⟨.quotient, .inr ⟨rfl, List.mem_cons_self⟩, ok.revision, inst, rfl⟩
  exact ⟨ready, inst, hEq.eqAllowed_addQuotient ready .safe, checked, step, valid, eqQ⟩

/-- **Complete `.v436` quotient admission step from an actual safe `Eq` declaration**:
derives `Revision.Ready .v436 E`, `TypedDeclStep.addQuot`, `EnvClosed`, `Installed`, and
`EqAllowedAt _ .safe`. -/
theorem quotient_step_v436 {ext : Bool} {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs) (hEq : SafeEqDecl E)
    (uninit : E.quotInit = false)
    (fresh : ∀ ci ∈ Revision.v436.quotientConstants, E.lookup ci.name = none) :
    let E' := Revision.install .v436 E
    let eqs' := fun df => eqs df ∨ df = quotEqn
    Revision.Ready .v436 E ∧
    Revision.Installed .v436 E' ∧
    TypedDeclStep ext pg policy (E, eqs) (E', eqs') ∧
    EnvClosed E' eqs' ∧
    EqAllowedAt (Revision.Theory.legacy pg E' eqs') .safe := by
  have ready : Revision.Ready .v436 E := hEq.ready .v436 uninit fresh
  exact ⟨ready, ready.installed, ready.legacy_step eqs,
    Revision.installed_closed .v436 E closed, (hEq.install ready).eqAllowed .safe⟩

/-! ### Typing `v.soundType` and admitting `Quot.sound` across both editions -/

/-- `v.soundType` is level-well-formed in `1` universe parameter on both revisions. -/
theorem soundType_levelWF (v : Revision) : v.soundType.LevelWF 1 := by
  cases v <;> simp [Revision.soundType, Revision.quotSort, Spec.Expr.forallTel,
    Spec.Expr.LevelWF, VLevel.WF]

/-- **General typing of `t.revision.soundType` in `Spec.Revision.Derives` across both editions**:
whenever `t` has `t.revision.Installed t.env` and `EqAllowedAt t .safe`, `t.revision.soundType`
has type `.sort _` in the empty context at safety `.safe`. -/
theorem soundType_typed {t : Revision.Theory}
    (inst : t.revision.Installed t.env) (hEqSafe : EqAllowedAt t .safe) :
    ∃ u : VLevel, Revision.Derives t 1 .safe [] t.revision.soundType t.revision.soundType (.sort u) := by
  have hVis := installed_visible_quot inst
  have hQVis := hVis.1
  have hMkVis := hVis.2.1
  obtain ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, hEqVis, _⟩ := hVis.2.2.2.2
  have hu0 : VLevel.WF 1 (.param 0) := by decide
  have hQSortWF : VLevel.WF 1 (t.revision.quotSort (.param 0)) := by
    cases t.revision <;> simp [Revision.quotSort, VLevel.WF]
  have hQWF : t.revision.quotientType.LevelWF 1 := by
    cases t.revision <;> simp [Revision.quotientType, Revision.quotSort, Spec.Expr.LevelWF, VLevel.WF]
  have hMkWF : canonicalQuotMkType.LevelWF 1 := by
    simp [canonicalQuotMkType, Spec.Expr.LevelWF, VLevel.WF]
  have hEqWF : canonicalEqType.LevelWF 1 := by
    simp [canonicalEqType, Spec.Expr.LevelWF, VLevel.WF]
  unfold Revision.soundType
  simp only [Spec.Expr.forallTel]
  -- 5 nested `forallE` binders: α, r, a, b, h
  refine ⟨.imax (.succ (.param 0))
      (.imax (.imax (.param 0) (.imax (.param 0) (.succ .zero)))
        (.imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))),
    .forallEDF (.sortDF hu0 hu0 (by rfl))
      (.forallEDF (.forallEDF (.bvar .zeroC) (.forallEDF (.bvar (.succ .zeroC)) (.sortDF trivial trivial (by rfl))))
        (.forallEDF (.bvar (.succ .zeroC))
          (.forallEDF (.bvar (.succ (.succ .zeroC)))
            (.forallEDF ?_ ?_))))⟩
  · -- `r a b : Prop`
    let Γrab : List Spec.LocalDecl :=
      [.cdecl (.bvar 2), .cdecl (.bvar 1),
       .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))),
       .cdecl (.sort (.param 0))]
    have hR : Revision.Derives t 1 .safe Γrab (.bvar 2) (.bvar 2)
        (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
      simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γrab) (.succ (.succ .zeroC))
    have ha : Revision.Derives t 1 .safe Γrab (.bvar 1) (.bvar 1) (.bvar 3) := by
      simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γrab) (.succ .zeroC)
    have hb : Revision.Derives t 1 .safe Γrab (.bvar 0) (.bvar 0) (.bvar 3) := by
      simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γrab) .zeroC
    have hRa : Revision.Derives t 1 .safe Γrab (.app (.bvar 2) (.bvar 1)) (.app (.bvar 2) (.bvar 1))
        (.forallE (.bvar 3) (.sort .zero)) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hR ha
    simpa [Γrab, Spec.Expr.inst] using Revision.Derives.appDF hRa hb
  · -- `Eq.{quotSort u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b) : Prop`
    let Γs : List Spec.LocalDecl :=
      [.cdecl (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)),
       .cdecl (.bvar 2), .cdecl (.bvar 1),
       .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))),
       .cdecl (.sort (.param 0))]
    have hA : Revision.Derives t 1 .safe Γs (.bvar 4) (.bvar 4) (.sort (.param 0)) := by
      simpa [Γs, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γs)
          (.succ (.succ (.succ (.succ .zeroC))))
    have hR : Revision.Derives t 1 .safe Γs (.bvar 3) (.bvar 3)
        (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
      simpa [Γs, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γs)
          (.succ (.succ (.succ .zeroC)))
    have ha : Revision.Derives t 1 .safe Γs (.bvar 2) (.bvar 2) (.bvar 4) := by
      simpa [Γs, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γs) (.succ (.succ .zeroC))
    have hb : Revision.Derives t 1 .safe Γs (.bvar 1) (.bvar 1) (.bvar 4) := by
      simpa [Γs, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := 1) (safety := .safe) (Γ := Γs) (.succ .zeroC)
    -- `Quot.{param 0} α r : Sort (t.revision.quotSort (param 0))`
    have hQ0 : Revision.Derives t 1 .safe Γs (.const quotName [.param 0]) (.const quotName [.param 0])
        (t.revision.quotientType.instL [.param 0]) :=
      .constDF hQVis (by simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]) hQWF
        (by simp [hu0]) (by simp [hu0]) rfl (.cons (by rfl) .nil)
    have hQ1 := Revision.Derives.appDF
      (by simpa [Revision.quotientType, Spec.Expr.instL, Revision.quotSort_inst, VLevel.inst] using hQ0) hA
    have hQ2 : Revision.Derives t 1 .safe Γs
        (.app (.app (.const quotName [.param 0]) (.bvar 4)) (.bvar 3))
        (.app (.app (.const quotName [.param 0]) (.bvar 4)) (.bvar 3))
        (.sort (t.revision.quotSort (.param 0))) := by
      have hQ1' : Revision.Derives t 1 .safe Γs
          (.app (.const quotName [.param 0]) (.bvar 4)) (.app (.const quotName [.param 0]) (.bvar 4))
          (.forallE (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero)))
            (.sort (t.revision.quotSort (.param 0)))) := by
        simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using hQ1
      simpa [Spec.Expr.inst] using Revision.Derives.appDF hQ1' hR
    -- `Quot.mk.{param 0} α r : α → Quot.{param 0} α r`
    have hMk0 : Revision.Derives t 1 .safe Γs (.const quotMkName [.param 0]) (.const quotMkName [.param 0])
        (canonicalQuotMkType.instL [.param 0]) :=
      .constDF hMkVis (by simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]) hMkWF
        (by simp [hu0]) (by simp [hu0]) rfl (.cons (by rfl) .nil)
    have hMk1 := Revision.Derives.appDF
      (by simpa [canonicalQuotMkType, Spec.Expr.instL, VLevel.inst] using hMk0) hA
    have hMk2 : Revision.Derives t 1 .safe Γs
        (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3))
        (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3))
        (.forallE (.bvar 4) (.app (.app (.const quotName [.param 0]) (.bvar 5)) (.bvar 4))) := by
      have hMk1' : Revision.Derives t 1 .safe Γs
          (.app (.const quotMkName [.param 0]) (.bvar 4)) (.app (.const quotMkName [.param 0]) (.bvar 4))
          (.forallE (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero)))
            (.forallE (.bvar 5) (.app (.app (.const quotName [.param 0]) (.bvar 6)) (.bvar 1)))) := by
        simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using hMk1
      simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.appDF hMk1' hR
    have hMka : Revision.Derives t 1 .safe Γs
        (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 2))
        (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 2))
        (.app (.app (.const quotName [.param 0]) (.bvar 4)) (.bvar 3)) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hMk2 ha
    have hMkb : Revision.Derives t 1 .safe Γs
        (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 1))
        (.app (.app (.app (.const quotMkName [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 1))
        (.app (.app (.const quotName [.param 0]) (.bvar 4)) (.bvar 3)) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hMk2 hb
    -- `Eq.{quotSort (param 0)} (Quot α r) (Quot.mk α r a) (Quot.mk α r b) : Prop`
    have hEq0 : Revision.Derives t 1 .safe Γs
        (.const eqName [t.revision.quotSort (.param 0)]) (.const eqName [t.revision.quotSort (.param 0)])
        (canonicalEqType.instL [t.revision.quotSort (.param 0)]) :=
      .constDF hEqVis (hEqSafe _ hEqVis) hEqWF (by simp [hQSortWF]) (by simp [hQSortWF]) rfl
        (.cons (by rfl) .nil)
    have hEq1 := Revision.Derives.appDF
      (by simpa [canonicalEqType, Spec.Expr.instL, VLevel.inst] using hEq0) hQ2
    have hEq2 := Revision.Derives.appDF
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN_zero] using hEq1) hMka
    have hEq3 := Revision.Derives.appDF
      (by simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN_zero, Spec.Expr.inst_lift_self] using hEq2) hMkb
    simpa [Γs, Spec.Expr.inst] using hEq3

/-- **Complete `.v438` `Quot.sound` admission step** directly after quotient installation,
under any `AxiomPolicy` allowing `quotSoundName` (`axiomAllowed policy quotSoundName false`). -/
theorem quotSound_step_v438 {t : Revision.Theory} {policy : AxiomPolicy}
    (ok : t.Valid) (hEq : SafeEqDecl t.env)
    (uninit : t.env.quotInit = false)
    (freshQ : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none)
    (freshSound : (Revision.addQuotient t).env.lookup quotSoundName = none)
    (polAllows : axiomAllowed policy quotSoundName false) :
    let tQ := Revision.addQuotient t
    let soundInfo := ConstInfo.axiomInfo quotSoundName 1 (Revision.v438.soundType) false
    Revision.Single policy tQ soundInfo ∧
    Revision.Step policy tQ (tQ.append [soundInfo]) ∧
    (tQ.append [soundInfo]).Valid := by
  obtain ⟨_, hInst, hEqSafe, _, _, hValidQ, _⟩ := quotient_step_v438 ok hEq uninit freshQ
  have hRevQ : (Revision.addQuotient t).revision = .v438 := ok.revision
  obtain ⟨u, hTy⟩ := soundType_typed hInst hEqSafe
  rw [hRevQ] at hTy hInst
  have hSingle : Revision.Single policy (Revision.addQuotient t)
      (.axiomInfo quotSoundName 1 (Revision.v438.soundType) false) :=
    .assumption polAllows
      (fun _ => by
        rw [Revision.canonical, ite_eq_left rfl, hRevQ]
        exact ⟨rfl, rfl, hInst⟩)
      (soundType_levelWF .v438) hTy
  have hNotQ : isQuotFamily quotSoundName = false := by
    simp [isQuotFamily, quotSoundName, quotName, quotMkName, quotLiftName, quotIndName]
  have hStep : Revision.Step policy (Revision.addQuotient t)
      ((Revision.addQuotient t).append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]) :=
    .single freshSound hNotQ hSingle
  exact ⟨hSingle, hStep, (hStep.preserves hValidQ).2⟩

/-- **Complete `.v436` `Quot.sound` admission step** directly after quotient installation,
under any `AxiomPolicy` allowing `quotSoundName` (`axiomAllowed policy quotSoundName false`). -/
theorem quotSound_step_v436 {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs) (hEq : SafeEqDecl E)
    (uninit : E.quotInit = false)
    (freshQ : ∀ ci ∈ Revision.v436.quotientConstants, E.lookup ci.name = none)
    (freshSound : (Revision.install .v436 E).lookup quotSoundName = none)
    (polAllows : axiomAllowed policy quotSoundName false) :
    let E' := Revision.install .v436 E
    let eqs' := fun df => eqs df ∨ df = quotEqn
    let soundInfo := ConstInfo.axiomInfo quotSoundName 1 (Revision.v436.soundType) false
    TypedDeclStep true pg policy (E', eqs') (E'.extend soundInfo, eqs') := by
  obtain ⟨_, hInst, _, hClosed', hEqSafe⟩ :=
    quotient_step_v436 (ext := true) (pg := pg) (policy := policy) closed hEq uninit freshQ
  let tL := Revision.Theory.legacy pg (Revision.install .v436 E) (fun df => eqs df ∨ df = quotEqn)
  obtain ⟨u, hTy⟩ := soundType_typed (t := tL) hInst hEqSafe
  have hClosedVis : EnvClosed tL.visible tL.equations := by
    change EnvClosed (Revision.install .v436 E) tL.equations
    rw [Revision.Theory.legacy_equations]
    exact hClosed'
  have hTyped : TypedHasType true pg (Revision.install .v436 E) (fun df => eqs df ∨ df = quotEqn)
      1 .safe [] (Revision.v436.soundType) (.sort u) := by
    have hF := hTy.forget (fun _ => hClosedVis)
    rwa [Revision.Theory.legacy_equations] at hF
  exact .addAxiom quotSoundName 1 (Revision.v436.soundType) false u freshSound polAllows
    (fun _ => (Revision.legacy_sound_iff _ _ _).mp ⟨rfl, rfl, hInst⟩)
    (soundType_levelWF .v436) hTyped

end SpecAdmission

/-! ## End-to-end Authored-to-Spec Admission Bridges (with explicit layout hypotheses) -/

section EndToEndBridges

/-- **Authored-to-Spec `DeclareQuotient` bridge (`.v438`)**:
given a published `DeclareQuotient` admission in the authored logic over a library `old`
and an honest symbol-layout hypothesis linking the earlier published `Eq` declaration
`(eqSym, s) ∈ old` to a safe `Eq` declaration `SafeEqDecl t.env` in a valid `.v438` theory `t`
with fresh quotient names, derives `(eqSym, s) ∈ old` with `s = eqScheme`, `Ready`,
`Installed`, `EqAllowedAt _ .safe`, `LawChecked`, `Step.quotient`, and `(addQuotient t).Valid`. -/
theorem declareQuotient_article_to_spec_v438 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} {p : Policy} {eqSym : N}
    (yes : Allows C p old (LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 .v438)))
    {t : Revision.Theory} (ok : t.Valid)
    (layoutEq : (∃ el r s, (eqSym, s) ∈ old ∧ HeadInstantiation.inContext (params 1) s = eqScheme el r) →
      SafeEqDecl t.env)
    (uninit : t.env.quotInit = false)
    (fresh : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none) :
    (∃ el r s, (eqSym, s) ∈ old ∧ HeadInstantiation.inContext (params 1) s = eqScheme el r) ∧
    t.revision.Ready t.env ∧
    (Revision.addQuotient t).revision.Installed (Revision.addQuotient t).env ∧
    EqAllowedAt (Revision.addQuotient t) .safe ∧
    Revision.Theory.LawChecked (Revision.quotientSignature t) .quotient quotEqn ∧
    (∀ policy, Revision.Step policy t (Revision.addQuotient t)) ∧
    (Revision.addQuotient t).Valid := by
  have hRec := declareQuotient_recovers_eq M C p eqSym .v438 yes
  have hSafeEq := layoutEq hRec
  obtain ⟨rdy, inst, eqA, lc, stp, val, _⟩ := quotient_step_v438 ok hSafeEq uninit fresh
  exact ⟨hRec, rdy, inst, eqA, lc, stp, val⟩

/-- **Authored-to-Spec `DeclareQuotient` bridge (`.v436`)** at published level order. -/
theorem declareQuotient_article_to_spec_v436 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} {p : Policy} {eqSym : N}
    (yes : Allows C p old (LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 .v436)))
    {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs)
    (layoutEq : (∃ el r s, (eqSym, s) ∈ old ∧ HeadInstantiation.inContext (params 1) s = eqScheme el r) →
      SafeEqDecl E)
    (uninit : E.quotInit = false)
    (fresh : ∀ ci ∈ Revision.v436.quotientConstants, E.lookup ci.name = none) :
    (∃ el r s, (eqSym, s) ∈ old ∧ HeadInstantiation.inContext (params 1) s = eqScheme el r) ∧
    Revision.Ready .v436 E ∧
    TypedDeclStep true pg policy (E, eqs) (Revision.install .v436 E, fun df => eqs df ∨ df = quotEqn) ∧
    EqAllowedAt (Revision.Theory.legacy pg (Revision.install .v436 E) (fun df => eqs df ∨ df = quotEqn)) .safe := by
  have hRec := declareQuotient_recovers_eq M C p eqSym .v436 yes
  have hSafeEq := layoutEq hRec
  obtain ⟨rdy, _, stp, _, eqA⟩ := quotient_step_v436 (ext := true) (pg := pg) (policy := policy) closed hSafeEq uninit fresh
  exact ⟨hRec, rdy, stp, eqA⟩

/-- **Authored-to-Spec `EqualClasses` (`Quot.sound`) bridge (`.v438`)**:
given a published `Quot.sound` assumption under `Policy.sound` over a `Nodup` library `old`
containing the `.v438` quotient `qSym`, recovers the exact edition-matched `soundType`,
verifies exact `FieldIndices.Scope.write` agreement with `Revision.v438.soundType`
(invariant under `ExportOrder.turn 1`), and derives `Revision.Single` and `Revision.Step`
for `Quot.sound` in `Spec.Revision`. -/
theorem equalClasses_article_to_spec_v438 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (distinct : (old.map Prod.fst).Nodup)
    (qSym : N) (e : T (Names N) (params 1) head) (v : T (Names N) (params 1) level)
    (hasQuot : (qSym, LevelTransport.publish (quotientScheme e u0 .v438)) ∈ old)
    (yes : Allows C .sound old
      (LevelTransport.publish (saying (soundType (atLevel (declared (nameConst qSym)) u0) e u0 v) assumed)))
    {t : Revision.Theory} {policy : AxiomPolicy}
    (ok : t.Valid) (hEq : SafeEqDecl t.env)
    (uninit : t.env.quotInit = false)
    (freshQ : ∀ ci ∈ t.revision.quotientConstants, t.env.lookup ci.name = none)
    (freshSound : (Revision.addQuotient t).env.lookup quotSoundName = none)
    (polAllows : axiomAllowed policy quotSoundName false)
    (scope : FieldIndices.Scope (Names N) (params 1))
    (hScope : QuotientMembers.QuotientScope scope .v438
      (atLevel (declared (nameConst qSym)) u0) e u0 u0)
    (hEqQuot : scope.constantAt eqName [Revision.v438.quotSort (.param 0)] =
      eqHead e (answer .v438 u0)) :
    v = answer .v438 u0 ∧
    ExportOrder.turn 1 (Revision.v438.soundType) = Revision.v438.soundType ∧
    scope.write (Revision.v438.soundType) =
      some (soundType (atLevel (declared (nameConst qSym)) u0) e u0 v) ∧
    Revision.Step policy (Revision.addQuotient t)
      ((Revision.addQuotient t).append [.axiomInfo quotSoundName 1 (Revision.v438.soundType) false]) := by
  have hv : v = answer .v438 u0 :=
    (equalClasses_for_published_quotient M C distinct qSym e .v438 hasQuot v).mp yes
  subst hv
  refine ⟨rfl, turn_one_eq_self (soundType_levelWF .v438), write_soundType hScope hEqQuot, ?_⟩
  exact (quotSound_step_v438 ok hEq uninit freshQ freshSound polAllows).2.1

/-- **Authored-to-Spec `EqualClasses` (`Quot.sound`) bridge (`.v436`)** at published level order. -/
theorem equalClasses_article_to_spec_v436 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (distinct : (old.map Prod.fst).Nodup)
    (qSym : N) (e : T (Names N) (params 1) head) (v : T (Names N) (params 1) level)
    (hasQuot : (qSym, LevelTransport.publish (quotientScheme e u0 .v436)) ∈ old)
    (yes : Allows C .sound old
      (LevelTransport.publish (saying (soundType (atLevel (declared (nameConst qSym)) u0) e u0 v) assumed)))
    {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs) (hEq : SafeEqDecl E)
    (uninit : E.quotInit = false)
    (freshQ : ∀ ci ∈ Revision.v436.quotientConstants, E.lookup ci.name = none)
    (freshSound : (Revision.install .v436 E).lookup quotSoundName = none)
    (polAllows : axiomAllowed policy quotSoundName false)
    (scope : FieldIndices.Scope (Names N) (params 1))
    (hScope : QuotientMembers.QuotientScope scope .v436
      (atLevel (declared (nameConst qSym)) u0) e u0 u0)
    (hEqQuot : scope.constantAt eqName [Revision.v436.quotSort (.param 0)] =
      eqHead e (answer .v436 u0)) :
    v = answer .v436 u0 ∧
    ExportOrder.turn 1 (Revision.v436.soundType) = Revision.v436.soundType ∧
    scope.write (Revision.v436.soundType) =
      some (soundType (atLevel (declared (nameConst qSym)) u0) e u0 v) ∧
    TypedDeclStep true pg policy
      (Revision.install .v436 E, fun df => eqs df ∨ df = quotEqn)
      ((Revision.install .v436 E).extend (.axiomInfo quotSoundName 1 (Revision.v436.soundType) false),
        fun df => eqs df ∨ df = quotEqn) := by
  have hv : v = answer .v436 u0 :=
    (equalClasses_for_published_quotient M C distinct qSym e .v436 hasQuot v).mp yes
  subst hv
  refine ⟨rfl, turn_one_eq_self (soundType_levelWF .v436), write_soundType hScope hEqQuot, ?_⟩
  exact quotSound_step_v436 closed hEq uninit freshQ freshSound polAllows

end EndToEndBridges

/-! ## Separating controls -/

set_option smartUnfolding true

section Controls

/-- 1. **No `Eq` in empty library**: `DeclareQuotient` is refused in the empty library,
even under `Policy.open`.
2. **Policy refusal**: `Policy.sealed` refuses `Quot.sound` as an assumption.
3. **Cross-edition refusal**: under `Policy.sound` with a `.v438` quotient published,
the `.v436` `soundType` (at universe `.zero` instead of `max 1 .zero`, using `u0`
vs `answer .v438 u0`) is refused, and vice versa. -/
theorem controls_authored {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    (eqSym qSym : N) (rev : Revision) :
    (¬ Allows C .open ([] : Library N)
      (LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 rev))) ∧
    (¬ Allows C .sealed [(qSym, LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 .v438))]
      (LevelTransport.publish (saying
        (soundType (atLevel (declared (nameConst qSym)) u0)
          (declared (nameConst eqSym)) u0 (answer .v438 u0)) assumed))) ∧
    (¬ Allows C .sound [(qSym, LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 .v438))]
      (LevelTransport.publish (saying
        (soundType (atLevel (declared (nameConst qSym)) u0)
          (declared (nameConst eqSym)) u0 (answer .v436 u0)) assumed))) ∧
    (¬ Allows C .sound [(qSym, LevelTransport.publish (quotientScheme (declared (nameConst eqSym)) u0 .v436))]
      (LevelTransport.publish (saying
        (soundType (atLevel (declared (nameConst qSym)) u0)
          (declared (nameConst eqSym)) u0 (answer .v438 u0)) assumed))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro yes
    obtain ⟨_, _, _, mem, _⟩ := declareQuotient_recovers_eq M C .open eqSym rev yes
    cases mem
  · exact policy_excludes_sound_assumption C _ _
  · intro yes
    have hEq := (equalClasses_for_published_quotient M C (old := [(qSym, _)])
      (List.nodup_singleton qSym) qSym
      (declared (nameConst eqSym)) .v438 List.mem_cons_self (answer .v436 u0)).mp yes
    cases hEq
  · intro yes
    have hEq := (equalClasses_for_published_quotient M C (old := [(qSym, _)])
      (List.nodup_singleton qSym) qSym
      (declared (nameConst eqSym)) .v436 List.mem_cons_self (answer .v438 u0)).mp yes
    cases hEq

/-- 1. **Duplicate quotient refusal**: once `v.install E` runs, `v.Ready (v.install E)` fails.
2. **Unsafe `Eq` separation**: an `Eq` declaration with `isUnsafe = true` satisfies
`Spec.EqInstalled` yet FAILS `EqAllowedAt _ .safe` — proving why `SafeEqDecl` is strictly
stronger than `EqInstalled` and genuinely needed for safe typing of `quotEqn` and `soundType`.
3. **Sealed `Spec` axiom policy refuses `Quot.sound`**, and standard `Spec` axiom policy
on `.v438` refuses `.v436.soundType`. -/
theorem controls_spec (v : Revision) (E : Spec.Env) (pg : ProjGuardPolicy) :
    (¬ v.Ready (v.install E)) ∧
    (∃ E_unsafe : Spec.Env,
      EqInstalled E_unsafe ∧
      ¬ EqAllowedAt (Revision.Theory.legacy pg E_unsafe (fun _ => False)) .safe) ∧
    (∀ t : Revision.Theory,
      ¬ Revision.Single { allowUnsafe := false, allowPartial := false, allowedAxioms := some [] }
        t (.axiomInfo quotSoundName 1 v.soundType false)) ∧
    (∀ E' : Spec.Env, ¬ Revision.canonical .v438 E' quotSoundName 1 (Revision.v436.soundType)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hReady
    have h := hReady.1
    simp [Revision.install] at h
  · let E_unsafe : Spec.Env :=
      (Env.empty.extend (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false true)).extend
        (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 true)
    have hLookEq : E_unsafe.lookup eqName =
        some (.inductInfo eqName 1 canonicalEqType 2 1 0 [eqName] [eqReflName] false false true) := by
      simp [E_unsafe, Env.lookup_extend, ConstInfo.name, eqName, eqReflName]
    have hLookRefl : E_unsafe.lookup eqReflName =
        some (.ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 true) := by
      simp [E_unsafe, Env.lookup_extend, ConstInfo.name]
    refine ⟨E_unsafe, ⟨2, 1, 0, [eqName], eqReflName, false, false, true, hLookEq,
      .ctorInfo eqReflName 1 canonicalEqReflType eqName 0 2 0 true, hLookRefl, Nat.zero_lt_one, rfl⟩, ?_⟩
    intro hSafe
    have hAllow := hSafe _ hLookEq
    simp [constAllowed, ConstInfo.isUnsafe] at hAllow
  · intro t hSingle
    cases hSingle with
    | assumption hPol _ _ _ =>
      have hMem := hPol.2.2
      simp at hMem
  · intro E' hCan
    rw [Revision.canonical, ite_eq_left rfl] at hCan
    have hTy := hCan.2.1
    simp [Revision.soundType, Revision.quotSort, Spec.Expr.forallTel] at hTy

end Controls

end QuotientAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
