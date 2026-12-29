module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientAdmission
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Propositional extensionality (`EqualPropositions` / `propext`) from the authored Lean logic to the specification

This module bridges `EqualPropositions` (`LeanAxioms.module`, Lean's `propext`)
through the actual authored admission rules, earlier environment premises (`Iff`
at universe arity `0` and `Eq` at original universe arity `1`, instantiated at
level `1`), original universe ordering (`n = 0` for `propext` and `Iff`, `n = 1`
for `Eq`), and safe policy admission steps across both kernel revisions
(`Revision.v436` and `Revision.v438`), together with positive and refusal controls:

* **Literal rule extraction & sole-rule `Focus.Covers` inversion**:
  `equalPropositions_read`, `epCovers`, `epMisses`, `equalPropositions_iff`,
  `equalPropositions_published_iff`, `propextType_inj`,
  `equalPropositions_recovers_premises`, and
  `equalPropositions_of_published_eq_iff` on `reconstructed logicText`.
* **Authored `Iff` block alignment with `HeaderArticle.first_header`**:
  `iffBlock_eq_body`, `iffHeader_block_eq_scheme`, and `iff_first_header`
  connect the `Iff` scheme demanded by `EqualPropositions` directly to
  `HeaderArticle.first_header`, uniquely recovering `Iff`'s header telescope
  `[.sort .zero, .sort .zero, .sort .zero]`.
* **Original universe ordering & `FieldIndices.Scope.write` agreement**:
  `reverse_zero_eq_id`, `publish_zero_eq_self`, `turn_zero_eq_self`, and
  `write_propextType`.
* **Safe specification admission across both editions (`Spec.Revision`)**:
  `IffInstalled.iffAllowed`, `propextType_levelWF`, unconditional
  `propextType_typed` in `Spec.Revision.Derives` (no fuel, no erasure
  requirement), `propext_step_v438`, `propext_step_v436`,
  `SafeEqDecl.of_stdAxioms`, and the end-to-end authored-to-spec bridges
  `propext_article_to_spec_v438` and `propext_article_to_spec_v436`.
* **Positive and refusal controls**: `controls_authored` (positive admission from
  published `Eq` and `Iff`; refusal on missing `Iff`, missing `Eq`, wrong policy
  `sealed`/`sound`, and forged statement `∀ P : Prop, P`) and `controls_spec`
  (positive `StdAxioms.env` admission on both `.v436` and `.v438`; refusal on
  missing `Iff`, unsafe `Eq`, sealed policy, wrong universe arity `U = 1`, and
  forged statement on both revisions).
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
open ConstructorLookup (pos first eta)
open AppliedFamily (appAt field)
open Elimination (under block paramAt formerAt whereAt singleAt markedAt oneAt)
open EquationPermission (elimination)
open DeclaredFeatures (recTy)
open InductiveAdmission (declaration declarationAt)
open Ordinary (From from_iff params)
open DeclarationOrder (Library Allows after)
open Files (Names Issued)
open QuotientMembers (underN pushN pushN_universeAt pushN_constantAt
  writtenUnder writtenUnder_replicate
  memberAt appExprAt piExprAt appExpr member)
open QuotientReduction (EqAllowedAt)
open QuotientAdmission (nameConst u0 eqBlockAt eqBlock eqScheme
  isOtherOp isOtherOp_false SafeEqDecl equalClasses_published_iff)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace PropextAdmission

/-! ## Authored `Iff`, `Eq.{1}`, and `propext` syntax -/

noncomputable section AuthoredSyntax
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

section
variable (τ : Parameter [] → Ty H V)

/-- The `Iff` block body as written in `EqualPropositions`:
`Parameter Prop ^P. Parameter Prop ^Q. Former Prop ^J.
Where (Structure w (Constructor ((P → Q) → (Q → P) → J) (Complete Done)))`. -/
def iffBlockAt (w : T B (List.replicate 3 expr ++ Ω) eta) : T B Ω block :=
  paramAt τ (sortAt τ (zeroAt τ))
    (paramAt τ (sortAt τ (zeroAt τ))
      (formerAt τ (sortAt τ (zeroAt τ))
        (whereAt τ (markedAt τ w
          (singleAt τ
            (Returned.fieldAt τ
              (Returned.fieldAt τ (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
              (Returned.fieldAt τ
                (Returned.fieldAt τ (.var (.succ (.succ .zero)))
                  (.var (.succ (.succ (.succ (.succ .zero))))))
                (.var (.succ (.succ .zero))))))))))

/-- `Inductive zero D s (iffBlock w)` as written in `EqualPropositions`. -/
def iffSchemeAt (w : T B Ω eta) (D : T B Ω elimination) (s : T B Ω recTy) : T B Ω scheme :=
  declarationAt τ (zeroAt τ) D s (iffBlockAt τ (underN 3 w))

/-- `Inductive zero E r (eqBlock (succ zero))` as written in `EqualPropositions` (`Eq.{1}`). -/
def eqAtOneSchemeAt (E : T B Ω elimination) (r : T B Ω recTy) : T B Ω scheme :=
  declarationAt τ (zeroAt τ) E r (eqBlockAt τ (oneAt τ))

/-- `Π (P Q : Prop), Iff P Q → Eq.{1} Prop P Q`, the authored statement of `propext`. -/
def propextTypeAt (i e : T B Ω head) : T B Ω expr :=
  piExprAt τ (sortAt τ (zeroAt τ))
    (piExprAt τ (sortAt τ (zeroAt τ))
      (piExprAt τ
        (appExprAt τ
          (appExprAt τ
            (constAt τ (memberAt τ (underN 2 i) (InductiveAdmission.firstAt τ)))
            (.var (.succ .zero)))
          (.var .zero))
        (appExprAt τ
          (appExprAt τ
            (appExprAt τ
              (constAt τ (memberAt τ (underN 3 e) (InductiveAdmission.firstAt τ)))
              (sortAt τ (zeroAt τ)))
            (.var (.succ (.succ .zero))))
          (.var (.succ .zero)))))

end

/-- The `Iff` block body with structure mark `w`. -/
abbrev iffBlock (w : T B (List.replicate 3 expr ++ Ω) eta) : T B Ω block :=
  iffBlockAt noSorts w

/-- The `Iff` inductive scheme demanded by `EqualPropositions`. -/
abbrev iffScheme (w : T B Ω eta) (D : T B Ω elimination) (s : T B Ω recTy) : T B Ω scheme :=
  iffSchemeAt noSorts w D s

/-- The `Eq.{1}` inductive scheme demanded by `EqualPropositions`. -/
abbrev eqAtOneScheme (E : T B Ω elimination) (r : T B Ω recTy) : T B Ω scheme :=
  eqAtOneSchemeAt noSorts E r

/-- The authored statement of `propext`. -/
abbrev propextType (i e : T B Ω head) : T B Ω expr :=
  propextTypeAt noSorts i e

/-- `Iff`'s header telescope in `FormationSpine.Header` over `params 0`. -/
def iffHeader {N : Type} : FormationSpine.Header (Names N) (params 0) (expr :: expr :: expr :: params 0) :=
  .parameter prop (.parameter prop (.former prop .stop))

/-- `Iff`'s single family row (`Iff.intro : (P → Q) → (Q → P) → J`) in `InductiveFiles.Family`. -/
def iffFamily {N : Type} (etaFlag : Bool) : InductiveFiles.Family (Names N) (expr :: expr :: expr :: params 0) :=
  ⟨.zero, some etaFlag,
    [.add (field (.var (.succ (.succ .zero))) (.var (.succ (.succ .zero))))
      (.add (field (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ (.succ .zero))))))
        (.result []))]⟩

/-- `InductiveFiles.body iffHeader [iffFamily etaFlag]` is literally `iffBlock (ConstructorLookup.flag etaFlag)`. -/
theorem iffBlock_eq_body {N : Type} (etaFlag : Bool) :
    InductiveFiles.body (iffHeader (N := N)) [iffFamily etaFlag] =
      iffBlock (ConstructorLookup.flag etaFlag) := rfl

/-- On a 0-parameter universe context, `LevelTransport.reverse 0` is the identity renaming. -/
theorem reverse_zero_eq_id {N : Type} {s : Ty H Empty} (t : T (Names N) (params 0) s) :
    rename (LevelTransport.reverse 0) t = t := by
  have hId : LevelTransport.reverse (N := N) 0 = (fun _ x => x) := by
    funext s' x
    cases x
  rw [hId, rename_id]

/-- On `params 0`, `LevelTransport.publish` is the identity. -/
theorem publish_zero_eq_self {N : Type} (body : T (Names N) (params 0) scheme) :
    LevelTransport.publish body = body := by
  unfold LevelTransport.publish
  rw [reverse_zero_eq_id]
  rfl

/-- `HeaderArticle.block` for `Iff` at `params 0` equals `iffScheme (ConstructorLookup.flag etaFlag)` literally. -/
theorem iffHeader_block_eq_scheme {N : Type} (etaFlag : Bool)
    (D : T (Names N) [] elimination) (s : T (Names N) [] recTy) :
    HeaderArticle.block (zeroAt noSorts) D s (iffHeader (N := N)) [iffFamily etaFlag] =
      iffScheme (ConstructorLookup.flag etaFlag) D s := by
  unfold HeaderArticle.block
  rw [publish_zero_eq_self, iffBlock_eq_body]
  cases etaFlag <;> rfl

/-- `ExportOrder.turn 0` is the identity on expressions with 0 universe parameters. -/
theorem turn_zero_eq_self {e : Spec.Expr} (h : e.LevelWF 0) : ExportOrder.turn 0 e = e := by
  have hLev : ∀ u : VLevel, u.WF 0 → u.inst (ExportOrder.reverse 0) = u := by
    intro u hu
    induction u with
    | zero => rfl
    | succ a iha => exact congrArg VLevel.succ (iha hu)
    | max a b iha ihb => exact congrArg₂ VLevel.max (iha hu.1) (ihb hu.2)
    | imax a b iha ihb => exact congrArg₂ VLevel.imax (iha hu.1) (ihb hu.2)
    | param n => exact False.elim (Nat.not_lt_zero n hu)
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

/-! ## Exact `FieldIndices.Scope.write` agreement with `Spec.canonicalPropextType` -/

section WriteAgreement
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- A `FieldIndices.Scope` interpreting `.zero`, `Iff`, and `Eq.{1}`. -/
structure PropextScope (env : FieldIndices.Scope B Ω) (i e : T B Ω head) : Prop where
  zero : env.universeAt .zero = zeroAt noSorts
  iffConst : env.constantAt iffName [] = member i first
  eqAtOne : env.constantAt eqName [.succ .zero] = member e first

private theorem underN_zeroAt (n : Nat) :
    underN n (zeroAt noSorts : T B Ω level) = zeroAt noSorts := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

private theorem underN_member_first (n : Nat) (h : T B Ω head) :
    underN n (member h first) = member (underN n h) first := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg under ih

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

/-- `propext`: exact `FieldIndices.Scope.write` agreement with `Spec.canonicalPropextType`. -/
theorem write_propextType {env : FieldIndices.Scope B Ω} {i e : T B Ω head}
    (sc : PropextScope env i e) :
    env.write canonicalPropextType = some (propextType i e) := by
  refine write_forall _ (write_sort _ sc.zero)
    (write_forall _ (write_sort _ ?_)
      (write_forall _ (write_app _ (write_app _ (write_const _ ?_) rfl) rfl)
        (write_app _ (write_app _ (write_app _ (write_const _ ?_) (write_sort _ ?_)) rfl) rfl)))
  · change (pushN 1 env).universeAt .zero = zeroAt noSorts
    rw [pushN_universeAt, sc.zero, underN_zeroAt]
  · change (pushN 2 env).constantAt iffName [] = member (underN 2 i) first
    rw [pushN_constantAt, sc.iffConst, underN_member_first]
  · change (pushN 3 env).constantAt eqName [.succ .zero] = member (underN 3 e) first
    rw [pushN_constantAt, sc.eqAtOne, underN_member_first]
  · change (pushN 3 env).universeAt .zero = zeroAt noSorts
    rw [pushN_universeAt, sc.zero, underN_zeroAt]

end WriteAgreement

/-! ## Literal rule extraction and `Focus.Covers` inversion for `EqualPropositions` -/

section EqualPropositionsInversion

def epSites : List Nat := evaluated% [names.idxOf "EqualPropositions"]
def epOtherSites : List Nat := evaluated%
  (["Axiom", "Definition", "Theorem", "Opaque", "Polymorphic",
    "Declare", "DeclareQuotient", "DeclareTexts", "DeclareEncoding", "DeclareRule",
    "Choice", "EqualClasses"].map names.idxOf)
def propextPolicyId : Nat := evaluated% (operationNames.idxOf "Propext")

/-- Positive disjointness test across the 12 other `admitted` rules:
either the scheme head is concrete and not `Says`, or the policy is concrete
and not `Propext`, or the value is concrete and not `Assumed`. -/
def epElsewhere : SchemeTree → Bool
  | .node (.inl (.judgment _ _)) (.cons _ p (.cons _ (.node (.inl (.operation i _)) fields) _)) =>
    !(i == saysOperation) || isOtherOp propextPolicyId p ||
      match fields with
      | .cons _ _ (.cons _ v _) => isOtherOp Ordinary.assumedTag v
      | _ => false
  | _ => false

def epSeparateAt : Nat → Bool := Focus.testAt epElsewhere epOtherSites
kernel_checks epSeparate : epSeparateAt below 12

theorem epCovers : Focus.Covers (judgment% "admitted") epSites epOtherSites epElsewhere where
  all := by kernel_reflexivity
  other := epSeparate

/-- Focused predicate on an instantiated judgment: policy `Propext` and scheme `Says _ Assumed`. -/
def isPropextAssumption (t : Tree) : Bool :=
  ((firstOf t).bind operationOf).any (· == propextPolicyId) &&
  ((secondOf t).bind operationOf).any (· == saysOperation) &&
  (((secondOf t).bind secondOf).bind operationOf).any (· == Ordinary.assumedTag)

theorem epMisses (t : SchemeTree) (h : epElsewhere t = true) (ss : List SortCode) (vs : List Tree) :
    isPropextAssumption (instanceOf ss vs 0 t) = false := by
  match t, h with
  | .node (.inl (.judgment j js)) (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest)), h =>
    have hFirst : firstOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest)))) =
        some (instanceOf ss vs (0 + n) p) := by kernel_rfl
    have hSecOp : (secondOf (instanceOf ss vs 0 (.node (.inl (.judgment j js))
        (.cons n p (.cons m (.node (.inl (.operation i ls)) fields) rest))))).bind operationOf =
        some i := by kernel_rfl
    unfold isPropextAssumption
    rw [hFirst, hSecOp, Option.bind_some, Option.any_some]
    unfold epElsewhere at h
    rcases Bool.or_eq_true _ _ |>.mp h with h1 | hVal
    · rcases Bool.or_eq_true _ _ |>.mp h1 with hNotSays | hNotPropext
      · rw [Bool.not_eq_true'] at hNotSays
        rw [hNotSays, Bool.and_false, Bool.false_and]
      · rw [isOtherOp_false hNotPropext, Bool.false_and, Bool.false_and]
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

abbrev epRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules epSites

/-- Keep the scope of unknowns appearing only beneath the 3 expression binders of `Iff`. -/
def beneathThreeExpr {selection : List (Scheme H ParametricDecode.Rule)} (inner : List String)
    (env : ParametricSource.Environment (withRules logicText selection) (Parameter [])) :
    ParametricSource.Environment (withRules logicText selection) (Parameter []) :=
  { env with captures := env.context.map fun (entry : String × Ty H (Parameter [])) =>
      if inner.contains entry.1 then (entry.1, ⟨List.replicate 3 expr, List.replicate 3 expr, List.suffix_rfl⟩)
      else (entry.1, ⟨[], [], List.suffix_rfl⟩) }

noncomputable def equalPropositionsReading : Reading (withRules logicText epRules) :=
  let E := beneathThreeExpr (selection := epRules) ["w"] <| scope (names := [])
    [("i", head), ("w", eta), ("D", elimination), ("s", recTy),
     ("e", head), ("E", elimination), ("r", recTy)]
  let i : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let w : T (unknowns E) [] eta := .op (.inr (.mk (1 : Fin 7))) .nil
  let D : T (unknowns E) [] elimination := .op (.inr (.mk (2 : Fin 7))) .nil
  let s : T (unknowns E) [] recTy := .op (.inr (.mk (3 : Fin 7))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (4 : Fin 7))) .nil
  let el : T (unknowns E) [] elimination := .op (.inr (.mk (5 : Fin 7))) .nil
  let r : T (unknowns E) [] recTy := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E
    ([premise [] (headSays i (iffScheme w D s)),
      premise [] (headSays e (eqAtOneScheme el r))],
      admitted Policy.propext.term (saying (propextType i e) assumed))

theorem equalPropositions_read :
    readings (withRules logicText epRules) = .ok [equalPropositionsReading] := by
  kernel_reflexivity

theorem equalPropositions_present :
    [equalPropositionsReading] = (part (found logicText) epSites).map (·.within epRules) := by
  have inside : ∀ i ∈ epSites, i < logicText.rules.length := by
    have ok : epSites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  exact Except.ok.inj (equalPropositions_read.symm.trans (readings_part logic_coded.1 inside))

section EPClosed
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

private def seven {P : Fin 7 → Type}
    (x0 : P 0) (x1 : P 1) (x2 : P 2) (x3 : P 3) (x4 : P 4) (x5 : P 5) (x6 : P 6) : ∀ i, P i :=
  fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | 6 => x6

theorem equalPropositions_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given equalPropositionsReading σ B Ω) :
    let i : T B Ω head := kernel! θ (0 : Fin 7)
    let w : T B Ω eta := kernel! θ (1 : Fin 7)
    let D_e : T B Ω elimination := kernel! θ (2 : Fin 7)
    let s : T B Ω recTy := kernel! θ (3 : Fin 7)
    let e : T B Ω head := kernel! θ (4 : Fin 7)
    let el : T B Ω elimination := kernel! θ (5 : Fin 7)
    let r : T B Ω recTy := kernel! θ (6 : Fin 7)
    Goes C D hs equalPropositionsReading σ θ ↔
      (D ⟨Ω, hs, headSays i (iffScheme w D_e s)⟩ ∧ D ⟨Ω, hs, headSays e (eqAtOneScheme el r)⟩ →
        D ⟨Ω, hs, admitted Policy.propext.term (saying (propextType i e) assumed)⟩) := by
  intro i w D_e s e el r
  refine imp_congr
    (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written i)
        (declarationAt (image σ) (zeroAt (image σ)) (written D_e) (written s)
          (iffBlockAt (image σ) (writtenUnder (List.replicate 3 expr) w)))⟩)
      (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq,
        writtenUnder_replicate]; rfl)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written e) (eqAtOneSchemeAt (image σ) (written el) (written r))⟩)
      (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := Articles.admittedAt (image σ) (Articles.policyAt (image σ) .propext)
      (sayingAt (image σ)
        (piExprAt (image σ) (sortAt (image σ) (zeroAt (image σ)))
          (piExprAt (image σ) (sortAt (image σ) (zeroAt (image σ)))
            (piExprAt (image σ)
              (appExprAt (image σ)
                (appExprAt (image σ)
                  (constAt (image σ) (memberAt (image σ) (writtenUnder (List.replicate 2 expr) i)
                    (InductiveAdmission.firstAt (image σ))))
                  (.var (.succ .zero)))
                (.var .zero))
              (appExprAt (image σ)
                (appExprAt (image σ)
                  (appExprAt (image σ)
                    (constAt (image σ) (memberAt (image σ) (writtenUnder (List.replicate 3 expr) e)
                      (InductiveAdmission.firstAt (image σ))))
                    (sortAt (image σ) (zeroAt (image σ))))
                  (.var (.succ (.succ .zero))))
                (.var (.succ .zero))))))
        (assumedAt (image σ))))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenUnder_replicate, writtenUnder_replicate]; rfl)

/-- Exact premises of `EqualPropositions` (`propext`). -/
def EPNeeds (D : Query Judged B → Prop) (hs : Facts Judged B Ω) (A : T B Ω expr) : Prop :=
  ∃ (i e : T B Ω head),
    A = propextType i e ∧
    (∃ (w : T B Ω eta) (D_e : T B Ω elimination) (s : T B Ω recTy),
      D ⟨Ω, hs, headSays i (iffScheme w D_e s)⟩) ∧
    (∃ (el : T B Ω elimination) (r : T B Ω recTy),
      D ⟨Ω, hs, headSays e (eqAtOneScheme el r)⟩)

def EPIntroduces (D : Query Judged B → Prop) : Prop :=
  ∀ {Γ} {hs : Facts Judged B Γ} {i w D_e s e el r},
    D ⟨Γ, hs, headSays i (iffScheme w D_e s)⟩ →
    D ⟨Γ, hs, headSays e (eqAtOneScheme el r)⟩ →
    D ⟨Γ, hs, admitted Policy.propext.term (saying (propextType i e) assumed)⟩

variable (C) in
theorem ep_intro_iff :
    (∀ r ∈ part (found logicText) epSites, r.Holds B C D) ↔ EPIntroduces D := by
  have within : (∀ r ∈ part (found logicText) epSites, r.Holds B C D) ↔
      (∀ r ∈ [equalPropositionsReading], r.Holds B C D) := by
    rw [equalPropositions_present, List.forall_mem_map]; rfl
  rw [within]
  simp only [List.mem_singleton, forall_eq]
  constructor
  · intro pass Γ hs i w D_e s e el r hIff hEq
    exact (equalPropositions_use hs noSorts
      (seven (kernel! i) (kernel! w) (kernel! D_e) (kernel! s) (kernel! e) (kernel! el) (kernel! r))).mp
      (pass _ _ _ hs) ⟨hIff, hEq⟩
  · intro step _ σ θ hs
    exact (equalPropositions_use hs σ θ).mpr fun ⟨hIff, hEq⟩ => step hIff hEq

theorem ep_introduces (d : (pageOf logicText).Closed B D) : EPIntroduces D := by
  obtain ⟨I⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B I D).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B I D).mpr d))).2
  intro Γ hs i w D_e s e el r hIff hEq
  exact (ep_intro_iff I).mp (fun r mem => known r (mem_of_part mem)) hIff hEq

def EPRecovers (D : Query Judged B → Prop) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Ordinary.Clear a) →
    ∀ A, q.conclusion = admitted Policy.propext.term (saying A assumed) → EPNeeds D q.hypotheses A

omit [DecidableEq V] in
theorem ep_other {q : Query Judged B} (h : Ordinary.Clear q.conclusion) : EPRecovers D q :=
  fun _ _ same => False.elim (h (congrArg (fun u => u.head.index) same))

theorem ep_closed (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ EPRecovers D q) := by
  obtain ⟨I⟩ := exists_interpretation B
  refine epCovers.closed I d (fun mem hs => ep_other (hs _ mem) hs)
    (fun q apart => ep_other apart) ?_ ((ep_intro_iff I).mpr ?_)
  · intro t h ss vs q shap _ A eq
    have hFalse := epMisses t h ss vs
    rw [← shap, eq] at hFalse
    have hTrue : isPropextAssumption (shape LogicRange.numbers
        (plain (admitted Policy.propext.term (saying A assumed)))) = true := by
      unfold isPropextAssumption
      have h1 : (firstOf (shape LogicRange.numbers
          (plain (admitted Policy.propext.term (saying A assumed))))).bind operationOf =
          some propextPolicyId := by kernel_rfl
      have h2 : (secondOf (shape LogicRange.numbers
          (plain (admitted Policy.propext.term (saying A assumed))))).bind operationOf =
          some saysOperation := by kernel_rfl
      have h3 : ((secondOf (shape LogicRange.numbers
          (plain (admitted Policy.propext.term (saying A assumed))))).bind secondOf).bind operationOf =
          some Ordinary.assumedTag := by kernel_rfl
      rw [h1, h2, h3]; rfl
    exact False.elim (Bool.false_ne_true (hFalse.symm.trans hTrue))
  · intro Γ hs i w D_e s e el r hIff hEq
    refine ⟨ep_introduces d hIff.1 hEq.1, fun _ A same => ?_⟩
    cases same
    exact ⟨i, e, rfl, ⟨w, D_e, s, hIff.1⟩, ⟨el, r, hEq.1⟩⟩

variable {A_lines : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}

/-- **Exact bidirectional (`↔`) inversion of `EqualPropositions` (`propext`) in
`reconstructed logicText`**: under `Policy.propext`, an assumption `Says A Assumed`
is admitted iff `A = propextType i e` for heads `i` saying `Iff` and `e` saying `Eq.{1}`. -/
theorem equalPropositions_iff
    (clean : ∀ a, A_lines a → Ordinary.Clear a) (localFacts : ∀ a ∈ hs, Ordinary.Clear a)
    (A : T B Ω expr) :
    From A_lines ⟨Ω, hs, admitted Policy.propext.term (saying A assumed)⟩ ↔
      EPNeeds (From A_lines) hs A := by
  refine ⟨fun h => ?_, ?_⟩
  · refine (h _ (ep_closed (D := From A_lines) (pageOf logicText).derivesBy_closed) ?_).2 localFacts A rfl
    intro ps q rule all
    refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1), ep_other ?_⟩
    rcases rule with law | line
    · cases law; nofun
    · cases line with
      | line _ hit => exact clean _ hit
  · rintro ⟨i, e, rfl, ⟨w, D_e, s, hIff⟩, ⟨el, r, hEq⟩⟩
    exact ep_introduces (pageOf logicText).derivesBy_closed hIff hEq

end EPClosed

/-- **Exact bidirectional specification of `EqualPropositions` (`propext`) at published
level order (`n = 0`)**. -/
theorem equalPropositions_published_iff {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (A : T (Names N) (params 0) expr) :
    Allows C .propext old (LevelTransport.publish (saying A assumed)) ↔
      EPNeeds (From (Issued old)) (Ordinary.context N 0) A := by
  rw [TelescopePublication.allows C, Ordinary.open_levels C,
    equalPropositions_iff Ordinary.issued_clear (Ordinary.context_clear 0)]

private theorem under_inj {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {s : Ty H V} {a b : T B Γ s}
    (h : under a = under b) : a = b := by
  have hInst := congrArg (fun z => Mettapedia.OSLF.Binding.inst z (prop : T B Γ expr)) h
  simpa [under, Mettapedia.OSLF.Binding.inst_weaken] using hInst

private theorem underN2_inj {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {s : Ty H V} {a b : T B Γ s}
    (h : underN 2 a = underN 2 b) : a = b :=
  under_inj (under_inj h)

private theorem underN3_inj {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {s : Ty H V} {a b : T B Γ s}
    (h : underN 3 a = underN 3 b) : a = b :=
  under_inj (under_inj (under_inj h))

/-- `propextType` is injective in both head components `(i, e)`. -/
theorem propextType_inj {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
    {i₁ i₂ e₁ e₂ : T B Ω head}
    (eq : propextType i₁ e₁ = propextType i₂ e₂) :
    i₁ = i₂ ∧ e₁ = e₂ := by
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
  have hQ := (stripPiBoth eq).2
  have ⟨hIffApp, hEqApp⟩ := stripPiBoth (stripPiBoth hQ).2
  have hI2 := stripMember (stripConst (stripApp (stripApp hIffApp).1).1)
  have hE3 := stripMember (stripConst (stripApp (stripApp (stripApp hEqApp).1).1).1)
  exact ⟨underN2_inj hI2, underN3_inj hE3⟩

theorem level_read_one_0 {N : Type} (M : Places N) :
    LevelFacts.read M 0 (.succ .zero) = (oneAt noSorts : T (Names N) (params 0) level) :=
  (coding (A := Names N) LogicRange.numbers noParameters M).tree_injective
    (BinderOrder.level_read M (by decide : VLevel.WF 0 (.succ .zero)))

theorem spine_zero_one_eq {N : Type} (M : Places N) (c : N) :
    HeadLevels.spine (LevelFacts.read M 0) c [.succ .zero] =
      atLevel (declared (nameConst c)) (oneAt noSorts) := by
  rw [HeadLevels.spine, List.reverse_singleton, HeadLevels.fromOutside,
    HeadLevels.fromOutside, level_read_one_0]

/-- **Recovering both earlier environment declarations (`Iff` at `n = 0` and `Eq` opened at level `1`)
literally from `EqualPropositions`**:
over any library `old`, admitting `propext` for `iffSym` and `eqSym` at level `1`
forces BOTH `(iffSym, s_iff) ∈ old` with `s_iff = iffScheme w D s` AND `(eqSym, s_eq) ∈ old`
whose opening at `[.succ .zero]` is `eqAtOneScheme E r`. -/
theorem equalPropositions_recovers_premises {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (iffSym eqSym : N)
    (yes : Allows C .propext old
      (LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed))) :
    (∃ (w : T (Names N) [] eta) (D : T (Names N) [] elimination) (s : T (Names N) [] recTy)
        (s_iff : Files.Says N),
      (iffSym, s_iff) ∈ old ∧ HeadInstantiation.inContext (params 0) s_iff = iffScheme w D s) ∧
    (∃ (E : T (Names N) [] elimination) (r : T (Names N) [] recTy) (s_eq : Files.Says N),
      (eqSym, s_eq) ∈ old ∧
        HeadInstantiation.Opens (LevelFacts.read M 0) (HeadInstantiation.inContext (params 0) s_eq)
          [.succ .zero] (eqAtOneScheme E r)) := by
  obtain ⟨i', e', hEqTy, ⟨w, D_e, s, hIff⟩, ⟨el, r, hEq⟩⟩ :=
    (equalPropositions_published_iff C old _).mp yes
  obtain ⟨rfl, rfl⟩ := propextType_inj hEqTy
  constructor
  · obtain ⟨s_iff, memIff, opensIff⟩ :=
      (PublicLicence.opened M C old iffSym [] (fun _ h => nomatch h) (iffScheme w D_e s)).mp hIff
    generalize hT : iffScheme w D_e s = target at opensIff
    cases opensIff
    exact ⟨w, D_e, s, s_iff, memIff, hT.symm⟩
  · have hSpine : HeadLevels.fromOutside (LevelFacts.read M 0) eqSym [.succ .zero].reverse =
        atLevel (declared (nameConst eqSym)) (oneAt noSorts) := spine_zero_one_eq M eqSym
    obtain ⟨s_eq, memEq, opensEq⟩ :=
      (PublicLicence.opened M C old eqSym [.succ .zero]
        (fun u hu => by simp at hu; subst hu; decide) (eqAtOneScheme el r)).mp (hSpine.symm ▸ hEq)
    exact ⟨el, r, s_eq, memEq, opensEq⟩

/-- **Positive authored admission of `propext` from published `Iff` (`n = 0`) and `Eq` (`n = 1`)**:
whenever `old` contains `(iffSym, LevelTransport.publish (n := 0) (iffScheme w D s))` and
`(eqSym, LevelTransport.publish (n := 1) (declaration (zeroAt noSorts) (weaken E) (weaken r) (eqBlock u0)))`
(i.e. `Eq` at its original 1-universe publication order), opening `Eq` at `[.succ .zero]` via
`TelescopePublication.at_arguments` derives `Allows C .propext old (saying propextType assumed)`. -/
theorem equalPropositions_of_published_eq_iff {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (iffSym eqSym : N)
    (w : T (Names N) (params 0) eta) (D : T (Names N) (params 0) elimination) (s : T (Names N) (params 0) recTy)
    (E : T (Names N) [] elimination) (r : T (Names N) [] recTy)
    (hasIff : (iffSym, LevelTransport.publish (n := 0) (iffScheme w D s)) ∈ old)
    (hasEq : (eqSym, LevelTransport.publish (n := 1) (declaration (zeroAt noSorts)
      (weaken (S := ParameterTerms Terms (Names N)) E : T (Names N) (params 1) elimination)
      (weaken (S := ParameterTerms Terms (Names N)) r : T (Names N) (params 1) recTy)
      (eqBlock u0))) ∈ old) :
    Allows C .propext old
      (LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed)) := by
  rw [equalPropositions_published_iff]
  refine ⟨declared (nameConst iffSym), atLevel (declared (nameConst eqSym)) (oneAt noSorts), rfl, ?_, ?_⟩
  · refine ⟨w, D, s, ?_⟩
    exact TelescopePublication.original C M (iffScheme w D s) hasIff
  · refine ⟨E, r, ?_⟩
    let e1 : T (Names N) (params 1) elimination := weaken (S := ParameterTerms Terms (Names N)) E
    let r1 : T (Names N) (params 1) recTy := weaken (S := ParameterTerms Terms (Names N)) r
    have hAt := TelescopePublication.at_arguments (n := 0) C M
      (declaration (zeroAt noSorts) e1 r1 (eqBlock u0))
      hasEq [.succ .zero] rfl (fun u hu => by simp at hu; subst hu; decide)
    rw [spine_zero_one_eq] at hAt
    have hImg : LevelTransport.image (LevelFacts.read M 0) [.succ .zero]
        (declaration (zeroAt noSorts) e1 r1 (eqBlock u0)) = eqAtOneScheme E r := by
      have hStep : LevelTransport.image (LevelFacts.read M 0) [.succ .zero]
          (declaration (zeroAt noSorts) e1 r1 (eqBlock u0)) =
          declaration (zeroAt noSorts)
            (Mettapedia.OSLF.Binding.bind (LevelTransport.assignment (LevelFacts.read M 0) [.succ .zero] 1) e1)
            (Mettapedia.OSLF.Binding.bind (LevelTransport.assignment (LevelFacts.read M 0) [.succ .zero] 1) r1)
            (eqBlock (LevelFacts.read M 0 (.succ .zero))) := rfl
      rw [hStep, level_read_one_0]
      have hE : Mettapedia.OSLF.Binding.bind (LevelTransport.assignment (LevelFacts.read M 0) [.succ .zero] 1) e1 = E := by
        dsimp only [e1]; unfold weaken
        rw [Mettapedia.OSLF.Binding.bind_rename]
        exact (congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ E) (by funext _ v; cases v)).trans
          ((Mettapedia.OSLF.Binding.bind_var_eq_rename _ _).trans (Mettapedia.OSLF.Binding.rename_id E))
      have hR : Mettapedia.OSLF.Binding.bind (LevelTransport.assignment (LevelFacts.read M 0) [.succ .zero] 1) r1 = r := by
        dsimp only [r1]; unfold weaken
        rw [Mettapedia.OSLF.Binding.bind_rename]
        exact (congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ r) (by funext _ v; cases v)).trans
          ((Mettapedia.OSLF.Binding.bind_var_eq_rename _ _).trans (Mettapedia.OSLF.Binding.rename_id r))
      rw [hE, hR]
      rfl
    rwa [hImg] at hAt

/-- Policy exclusion: `Policy.sealed` and `Policy.sound` both refuse `propextType`. -/
theorem policy_excludes_propext_assumption {N : Type} (C : GuardedPremises.Interpretation (Names N))
    (old : Library N) (i e : T (Names N) (params 0) head) :
    (¬ Allows C .sealed old (LevelTransport.publish (saying (propextType i e) assumed))) ∧
    (¬ Allows C .sound old (LevelTransport.publish (saying (propextType i e) assumed))) := by
  constructor
  · rw [TelescopePublication.allows C]
    exact Ordinary.no_sealed_assumption C
  · intro hSound
    rw [TelescopePublication.allows C, Ordinary.open_levels C,
      QuotientAdmission.equalClasses_iff Ordinary.issued_clear (Ordinary.context_clear 0)] at hSound
    obtain ⟨_, _, _, _, _, hEq, _, _⟩ := hSound
    -- `propextType` has second domain `Sort 0`, while `soundType` has second domain `A → A → Prop`:
    have stripPiBoth : ∀ {Γ : List (Ty H Empty)} {d₁ d₂ : T (Names N) Γ expr} {b₁ b₂ : T (Names N) (expr :: Γ) expr},
        field d₁ b₁ = field d₂ b₂ → d₁ = d₂ ∧ b₁ = b₂ := by
      intro _ _ _ _ _ h; cases h; exact ⟨rfl, rfl⟩
    have hDom2 := (stripPiBoth (stripPiBoth hEq).2).1
    cases hDom2

end EqualPropositionsInversion

/-! ## `HeaderArticle.first_header` on `Iff` in an authored article -/

section IffFirstHeader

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
block is `iffScheme (ConstructorLookup.flag etaFlag) D_e s` recovers the ordinary prefix
`Copies`, `Publication.Prefix`, and `Iff`'s exact header telescope
`[.sort .zero, .sort .zero, .sort .zero]`. -/
theorem iff_first_header {N : Type} [DecidableEq N] (M : Places N)
    {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}
    {refer : N → Name} {p : Policy} {start : Spec.Revision.Theory} {α : Spec.AxiomPolicy}
    {before rest : OriginalArticle.Steps N p} {iffSym : N} {etaFlag : Bool}
    {D_e : T (Names N) (params 0) elimination} {s : T (Names N) (params 0) recTy}
    (ready : Spec.OrdinaryProducts.Ready start)
    (unique : Function.Injective refer) (free : ∀ c, start.env.lookup (refer c) = none)
    (compatible : p = .open → α.allowedAxioms = none)
    (permitted : ∀ c ∈ OriginalArticle.published before, Spec.isQuotFamily (refer c) = false)
    (ordinary : OriginalArticle.Ordinary M before)
    (run : Execution.Checks F p []
      (before ++ .publish iffSym (iffScheme (ConstructorLookup.flag etaFlag) D_e s) :: rest)) :
    ∃ cs D, OriginalArticle.Copies M refer α p ConstantTable.start start before cs D ∧
      Publication.Prefix M refer (after [] before) D (start.append cs) ∧
      (Spec.Revision.familyJ (start.append cs) .safe).TelWF 0 []
        [.sort .zero, .sort .zero, .sort .zero] ∧
      HeaderContexts.Supports M D 0 [.sort .zero, .sort .zero, .sort .zero]
        (FormationSpine.enter (iffHeader (N := N)) (Ordinary.context N 0)) := by
  have run' : Execution.Checks F p []
      (before ++ .publish iffSym (HeaderArticle.block (U := 0) (zeroAt noSorts) D_e s
        (iffHeader (N := N)) [iffFamily etaFlag]) :: rest) :=
    (congrArg (fun S => Execution.Checks F p [] (before ++ .publish iffSym S :: rest))
      (iffHeader_block_eq_scheme etaFlag D_e s)).mpr run
  obtain ⟨cs, D, xs, v, copies, pref, _, _, hSpells, hTelWF, hSupp⟩ :=
    HeaderArticle.first_header M ready unique free compatible permitted ordinary run'
  obtain ⟨A0, xs1, rfl, r0, hS1⟩ := spells_parameter_inv hSpells
  have hA0 : A0 = Spec.Expr.sort .zero :=
    r0.unique (LocalSyntax.Reads.sort (by decide : VLevel.WF 0 .zero))
  subst hA0
  obtain ⟨A1, xs2, rfl, r1, hS2⟩ := spells_parameter_inv hS1
  have hA1 : A1 = Spec.Expr.sort .zero :=
    r1.unique (LocalSyntax.Reads.sort (by decide : VLevel.WF 0 .zero))
  subst hA1
  obtain ⟨is2, u2_f, xs3, rfl, r2, hS3⟩ := spells_former_inv hS2
  have hxs3 : xs3 = [] := spells_stop_inv hS3
  subst hxs3
  have hA2 : Spec.Expr.forallTel is2 (.sort u2_f) = Spec.Expr.sort .zero :=
    r2.unique (LocalSyntax.Reads.sort (by decide : VLevel.WF 0 .zero))
  rw [hA2] at hTelWF hSupp
  exact ⟨cs, D, copies, pref, hTelWF, hSupp⟩

end IffFirstHeader

/-! ## Safe `propext` admission in `Spec.Revision` across both editions (`.v436` and `.v438`) -/

set_option smartUnfolding true

section SpecAdmission

open Revision

/-- `SafeEqDecl` holds in `Spec.StdAxioms.env` (the environment built from `Env.empty` by
admitting `Eq` and then `Iff`). -/
theorem SafeEqDecl.of_stdAxioms : SafeEqDecl StdAxioms.env :=
  SafeEqDecl.of_eqEnvI.mono (Env.LE.foldl_extend StdAxioms.iff_fresh StdAxioms.iff_nodup)

/-- `Spec.canonicalPropextType` is level-well-formed in `0` universe parameters. -/
theorem propextType_levelWF : canonicalPropextType.LevelWF 0 := by
  simp [canonicalPropextType, Spec.Expr.LevelWF, VLevel.WF]

/-- **General typing of `canonicalPropextType` in `Spec.Revision.Derives` across both editions**:
whenever `t` has `SafeEqDecl t.env` and `IffInstalled t.env` (neither unsafe),
`canonicalPropextType` has type `.sort .zero` (`Prop`) in the empty context at safety `.safe`,
with no fuel bound and no erasure assumption. -/
theorem propextType_typed {t : Revision.Theory}
    (hEq : SafeEqDecl t.env) (hIff : IffInstalled t.env) :
    Revision.Derives t 0 .safe [] canonicalPropextType canonicalPropextType
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero)))) := by
  obtain ⟨nP, nI, nN, all, c, isRec, isRefl, hEqLook, _⟩ := hEq
  have hEqVis : t.visible.lookup eqName =
      some (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl false) := by
    cases hRev : t.revision <;>
      simp [Revision.Theory.visible, Revision.visible, hRev, Env.hideProofs, ConstInfo.hideProof, hEqLook]
  have hIffVis : t.visible.lookup iffName =
      some (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName] false false false) := by
    cases hRev : t.revision <;>
      simp [Revision.Theory.visible, Revision.visible, hRev, Env.hideProofs, ConstInfo.hideProof, hIff.1]
  have hAllowEq : constAllowed .safe
      (.inductInfo eqName 1 canonicalEqType nP nI nN all [c] isRec isRefl false) := by
    simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]
  have hAllowIff : constAllowed .safe
      (.inductInfo iffName 0 canonicalIffType 2 0 0 [iffName] [iffIntroName] false false false) := by
    simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]
  have hEqWF : canonicalEqType.LevelWF 1 := by
    simp [canonicalEqType, Spec.Expr.LevelWF, VLevel.WF]
  have hIffWF : canonicalIffType.LevelWF 0 := by
    simp [canonicalIffType, Spec.Expr.LevelWF, VLevel.WF]
  unfold canonicalPropextType
  refine .forallEDF (.sortDF trivial trivial (by rfl))
    (.forallEDF (.sortDF trivial trivial (by rfl))
      (.forallEDF ?_ ?_))
  · -- `Iff P Q : Prop` in `[Q : Prop, P : Prop]`
    let Γ2 : List Spec.LocalDecl := [.cdecl (.sort .zero), .cdecl (.sort .zero)]
    have hIffC : Revision.Derives t 0 .safe Γ2 (.const iffName []) (.const iffName [])
        canonicalIffType := by
      simpa [ConstInfo.type, canonicalIffType, Spec.Expr.instL, VLevel.inst] using
        Revision.Derives.constDF (t := t) (U := 0) (safety := .safe) (Γ := Γ2)
          hIffVis hAllowIff hIffWF (by simp) (by simp) rfl .nil
    have hP : Revision.Derives t 0 .safe Γ2 (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [Γ2, Spec.Expr.lift, Spec.Expr.liftN] using
        Revision.Derives.bvar (t := t) (U := 0) (safety := .safe) (Γ := Γ2) (.succ .zeroC)
    have hQ : Revision.Derives t 0 .safe Γ2 (.bvar 0) (.bvar 0) (.sort .zero) := by
      simpa [Γ2, Spec.Expr.lift, Spec.Expr.liftN] using
        Revision.Derives.bvar (t := t) (U := 0) (safety := .safe) (Γ := Γ2) .zeroC
    have hIffP : Revision.Derives t 0 .safe Γ2 (.app (.const iffName []) (.bvar 1))
        (.app (.const iffName []) (.bvar 1)) (.forallE (.sort .zero) (.sort .zero)) := by
      simpa [canonicalIffType, Spec.Expr.inst] using Revision.Derives.appDF hIffC hP
    simpa [Spec.Expr.inst] using Revision.Derives.appDF hIffP hQ
  · -- `Eq.{1} Prop P Q : Prop` in `[h : Iff P Q, Q : Prop, P : Prop]`
    let Γ3 : List Spec.LocalDecl :=
      [.cdecl (.app (.app (.const iffName []) (.bvar 1)) (.bvar 0)),
       .cdecl (.sort .zero), .cdecl (.sort .zero)]
    have hEqC : Revision.Derives t 0 .safe Γ3 (.const eqName [.succ .zero]) (.const eqName [.succ .zero])
        (canonicalEqType.instL [.succ .zero]) :=
      Revision.Derives.constDF hEqVis hAllowEq hEqWF
        (by simp [VLevel.WF]) (by simp [VLevel.WF]) rfl (.cons (by rfl) .nil)
    have hProp : Revision.Derives t 0 .safe Γ3 (.sort .zero) (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (by rfl)
    have hP : Revision.Derives t 0 .safe Γ3 (.bvar 2) (.bvar 2) (.sort .zero) := by
      simpa [Γ3, Spec.Expr.lift, Spec.Expr.liftN] using
        Revision.Derives.bvar (t := t) (U := 0) (safety := .safe) (Γ := Γ3) (.succ (.succ .zeroC))
    have hQ : Revision.Derives t 0 .safe Γ3 (.bvar 1) (.bvar 1) (.sort .zero) := by
      simpa [Γ3, Spec.Expr.lift, Spec.Expr.liftN] using
        Revision.Derives.bvar (t := t) (U := 0) (safety := .safe) (Γ := Γ3) (.succ .zeroC)
    have hEq1 : Revision.Derives t 0 .safe Γ3
        (.app (.const eqName [.succ .zero]) (.sort .zero))
        (.app (.const eqName [.succ .zero]) (.sort .zero))
        (.forallE (.sort .zero) (.forallE (.sort .zero) (.sort .zero))) := by
      simpa [canonicalEqType, Spec.Expr.instL, VLevel.inst, Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN] using
        Revision.Derives.appDF hEqC hProp
    have hEq2 : Revision.Derives t 0 .safe Γ3
        (.app (.app (.const eqName [.succ .zero]) (.sort .zero)) (.bvar 2))
        (.app (.app (.const eqName [.succ .zero]) (.sort .zero)) (.bvar 2))
        (.forallE (.sort .zero) (.sort .zero)) := by
      simpa [Spec.Expr.inst] using Revision.Derives.appDF hEq1 hP
    simpa [Spec.Expr.inst] using Revision.Derives.appDF hEq2 hQ

/-- **Complete `.v438` `propext` admission step** from an actual safe `Eq` declaration
and `IffInstalled`, under any `AxiomPolicy` permitting `propextName`. -/
theorem propext_step_v438 {t : Revision.Theory} {policy : AxiomPolicy}
    (ok : t.Valid) (hEq : SafeEqDecl t.env) (hIff : IffInstalled t.env)
    (fresh : t.env.lookup propextName = none)
    (polAllows : axiomAllowed policy propextName false) :
    let propextInfo := ConstInfo.axiomInfo propextName 0 canonicalPropextType false
    Revision.Single policy t propextInfo ∧
    Revision.Step policy t (t.append [propextInfo]) ∧
    (t.append [propextInfo]).Valid := by
  have hTy := propextType_typed hEq hIff
  have hCan : Revision.canonical t.revision t.env propextName 0 canonicalPropextType := by
    unfold Revision.canonical
    have hNe : propextName ≠ quotSoundName := by simp [propextName, quotSoundName]
    rw [ite_eq_right hNe]
    exact ⟨fun _ => ⟨rfl, rfl, hEq.eqInstalled, hIff⟩,
      fun h => absurd h (by simp [propextName, choiceName]),
      fun h => absurd h hNe⟩
  have hSingle : Revision.Single policy t (.axiomInfo propextName 0 canonicalPropextType false) :=
    .assumption polAllows (fun _ => hCan) propextType_levelWF hTy
  have hNotQ : isQuotFamily propextName = false := by
    simp [isQuotFamily, propextName, quotName, quotMkName, quotLiftName, quotIndName]
  have hStep : Revision.Step policy t (t.append [.axiomInfo propextName 0 canonicalPropextType false]) :=
    .single fresh hNotQ hSingle
  exact ⟨hSingle, hStep, (hStep.preserves ok).2⟩

/-- **Complete `.v436` `propext` admission step** from an actual safe `Eq` declaration
and `IffInstalled`, under any `AxiomPolicy` permitting `propextName`. -/
theorem propext_step_v436 {pg : ProjGuardPolicy} {policy : AxiomPolicy}
    {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs) (hEq : SafeEqDecl E) (hIff : IffInstalled E)
    (fresh : E.lookup propextName = none)
    (polAllows : axiomAllowed policy propextName false) :
    let propextInfo := ConstInfo.axiomInfo propextName 0 canonicalPropextType false
    TypedDeclStep true pg policy (E, eqs) (E.extend propextInfo, eqs) ∧
    EnvClosed (E.extend propextInfo) eqs := by
  let tL := Revision.Theory.legacy pg E eqs
  have hTy := propextType_typed (t := tL) hEq hIff
  have hClosedVis : EnvClosed tL.visible tL.equations := by
    change EnvClosed E tL.equations
    rw [Revision.Theory.legacy_equations]
    exact closed
  have hTyped : TypedHasType true pg E eqs 0 .safe [] canonicalPropextType
      (.sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero)))) := by
    have hF := hTy.forget (fun _ => hClosedVis)
    rwa [Revision.Theory.legacy_equations] at hF
  have hStd : StdAxiomCanonical E propextName 0 canonicalPropextType :=
    ⟨fun _ => ⟨rfl, rfl, hEq.eqInstalled, hIff⟩,
      fun h => absurd h (by simp [propextName, choiceName]),
      fun h => absurd h (by simp [propextName, quotSoundName])⟩
  have hStep : TypedDeclStep true pg policy (E, eqs)
      (E.extend (.axiomInfo propextName 0 canonicalPropextType false), eqs) :=
    .addAxiom propextName 0 canonicalPropextType false
      (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero))) fresh polAllows
      (fun _ => hStd) propextType_levelWF hTyped
  have hClosed' : EnvClosed (E.extend (.axiomInfo propextName 0 canonicalPropextType false)) eqs :=
    closed.extend (by simp [ConstInfo.type, canonicalPropextType, Spec.Expr.ClosedN]) (fun _ h => nomatch h)
  exact ⟨hStep, hClosed'⟩

end SpecAdmission

/-! ## End-to-end Authored-to-Spec `propext` Bridges -/

section EndToEndBridges

/-- **Authored-to-Spec `EqualPropositions` (`propext`) bridge (`.v438`)**:
given an authored `Policy.propext` admission of `propextType` over `old`, recovers both
earlier library entries (`Iff` at `n = 0` and `Eq` opened at `[.succ .zero]`), verifies
`ExportOrder.turn 0` invariance and exact `FieldIndices.Scope.write` agreement with
`Spec.canonicalPropextType`, and under explicit symbol-layout and policy hypotheses
derives `Revision.Step` and validity preservation in `Spec.Revision`. -/
theorem propext_article_to_spec_v438 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (iffSym eqSym : N)
    (yes : Allows C .propext old
      (LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed)))
    {t : Revision.Theory} {policy : AxiomPolicy}
    (ok : t.Valid)
    (layoutPremises :
      ((∃ w D s s_iff, (iffSym, s_iff) ∈ old ∧
          HeadInstantiation.inContext (params 0) s_iff = iffScheme w D s) ∧
       (∃ E r s_eq, (eqSym, s_eq) ∈ old ∧
          HeadInstantiation.Opens (LevelFacts.read M 0)
            (HeadInstantiation.inContext (params 0) s_eq) [.succ .zero] (eqAtOneScheme E r))) →
      SafeEqDecl t.env ∧ IffInstalled t.env)
    (fresh : t.env.lookup propextName = none)
    (polAllows : axiomAllowed policy propextName false)
    (scope : FieldIndices.Scope (Names N) (params 0))
    (hScope : PropextScope scope (declared (nameConst iffSym))
      (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) :
    ExportOrder.turn 0 canonicalPropextType = canonicalPropextType ∧
    scope.write canonicalPropextType =
      some (propextType (declared (nameConst iffSym))
        (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) ∧
    Revision.Step policy t (t.append [.axiomInfo propextName 0 canonicalPropextType false]) ∧
    (t.append [.axiomInfo propextName 0 canonicalPropextType false]).Valid := by
  have hRec := equalPropositions_recovers_premises M C iffSym eqSym yes
  obtain ⟨hEq, hIff⟩ := layoutPremises hRec
  obtain ⟨_, hStep, hVal⟩ := propext_step_v438 ok hEq hIff fresh polAllows
  exact ⟨turn_zero_eq_self propextType_levelWF, write_propextType hScope, hStep, hVal⟩

/-- **Authored-to-Spec `EqualPropositions` (`propext`) bridge (`.v436`)**. -/
theorem propext_article_to_spec_v436 {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    {old : Library N} (iffSym eqSym : N)
    (yes : Allows C .propext old
      (LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed)))
    {pg : ProjGuardPolicy} {policy : AxiomPolicy} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (closed : EnvClosed E eqs)
    (layoutPremises :
      ((∃ w D s s_iff, (iffSym, s_iff) ∈ old ∧
          HeadInstantiation.inContext (params 0) s_iff = iffScheme w D s) ∧
       (∃ E_e r s_eq, (eqSym, s_eq) ∈ old ∧
          HeadInstantiation.Opens (LevelFacts.read M 0)
            (HeadInstantiation.inContext (params 0) s_eq) [.succ .zero] (eqAtOneScheme E_e r))) →
      SafeEqDecl E ∧ IffInstalled E)
    (fresh : E.lookup propextName = none)
    (polAllows : axiomAllowed policy propextName false)
    (scope : FieldIndices.Scope (Names N) (params 0))
    (hScope : PropextScope scope (declared (nameConst iffSym))
      (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) :
    ExportOrder.turn 0 canonicalPropextType = canonicalPropextType ∧
    scope.write canonicalPropextType =
      some (propextType (declared (nameConst iffSym))
        (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) ∧
    TypedDeclStep true pg policy (E, eqs)
      (E.extend (.axiomInfo propextName 0 canonicalPropextType false), eqs) := by
  have hRec := equalPropositions_recovers_premises M C iffSym eqSym yes
  obtain ⟨hEq, hIff⟩ := layoutPremises hRec
  exact ⟨turn_zero_eq_self propextType_levelWF, write_propextType hScope,
    (propext_step_v436 closed hEq hIff fresh polAllows).1⟩

end EndToEndBridges

/-! ## Positive and refusal controls -/

section Controls

/-- Authored positive and refusal controls for `EqualPropositions`:
1. **Positive control**: a concrete 2-entry library containing published `Eq` (`n = 1`) and
   `Iff` (`n = 0`) admits `propext` under `Policy.propext`.
2. **Missing `Iff` refusal**: a library containing only `Eq` refuses `propext`.
3. **Missing `Eq` refusal**: a library containing only `Iff` refuses `propext`.
4. **Policy refusal**: both `Policy.sealed` and `Policy.sound` refuse `propext` even when
   both `Eq` and `Iff` are published.
5. **Forged statement refusal**: `∀ P : Prop, P` is refused under `Policy.propext` even when
   both `Eq` and `Iff` are published. -/
theorem controls_authored {N : Type} [DecidableEq N] (M : Places N)
    (C : GuardedPremises.Interpretation (Names N))
    (iffSym eqSym : N) (hne : iffSym ≠ eqSym)
    (w : T (Names N) (params 0) eta) (D : T (Names N) (params 0) elimination) (s : T (Names N) (params 0) recTy)
    (E : T (Names N) [] elimination) (r : T (Names N) [] recTy) :
    let eqPublished : Files.Says N :=
      LevelTransport.publish (n := 1) (declaration (zeroAt noSorts)
        (weaken (S := ParameterTerms Terms (Names N)) E : T (Names N) (params 1) elimination)
        (weaken (S := ParameterTerms Terms (Names N)) r : T (Names N) (params 1) recTy)
        (eqBlock u0))
    let iffPublished : Files.Says N := LevelTransport.publish (n := 0) (iffScheme w D s)
    let fullLib : Library N := [(iffSym, iffPublished), (eqSym, eqPublished)]
    let stmt : Files.Says N :=
      LevelTransport.publish (n := 0)
        (saying (propextType (declared (nameConst iffSym))
          (atLevel (declared (nameConst eqSym)) (oneAt noSorts))) assumed)
    Allows C .propext fullLib stmt ∧
    (¬ Allows C .propext [(eqSym, eqPublished)] stmt) ∧
    (¬ Allows C .propext [(iffSym, iffPublished)] stmt) ∧
    (¬ Allows C .sealed fullLib stmt) ∧
    (¬ Allows C .sound fullLib stmt) ∧
    (¬ Allows C .propext fullLib
      (LevelTransport.publish (n := 0) (saying (field prop (.var .zero)) assumed))) := by
  intro eqPublished iffPublished fullLib stmt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact equalPropositions_of_published_eq_iff M C iffSym eqSym w D s E r
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro yes
    have hIff := (equalPropositions_recovers_premises M C iffSym eqSym yes).1
    obtain ⟨_, _, _, _, mem, _⟩ := hIff
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    exact hne mem.1
  · intro yes
    have hEq := (equalPropositions_recovers_premises M C iffSym eqSym yes).2
    obtain ⟨_, _, _, mem, _⟩ := hEq
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    exact hne mem.1.symm
  · exact (policy_excludes_propext_assumption C fullLib _ _).1
  · exact (policy_excludes_propext_assumption C fullLib _ _).2
  · intro yes
    have hNeeds := (equalPropositions_published_iff C fullLib
      (field prop (.var .zero) : T (Names N) (params 0) expr)).mp yes
    rcases hNeeds with ⟨_, _, hEq, _, _⟩
    have stripPi : ∀ {Γ : List (Ty H Empty)} {d₁ d₂ : T (Names N) Γ expr}
        {b₁ b₂ : T (Names N) (expr :: Γ) expr},
        field d₁ b₁ = field d₂ b₂ → b₁ = b₂ := by
      intro _ _ _ _ _ h; cases h; rfl
    have hBody := stripPi hEq
    cases hBody

/-- Specification positive and refusal controls for `propext` across both revisions:
1. **Positive concrete witness (`.v436`)**: `StdAxioms.env` admits `propext` under
   `AxiomPolicy.standard` via `propext_step_v436`.
2. **Positive concrete witness (`.v438`)**: any valid `.v438` theory built on `StdAxioms.env`
   admits `propext` under `AxiomPolicy.standard` via `propext_step_v438`.
3. **Missing `Iff` refusal**: `Spec.eqEnvI` (which has `Eq` but no `Iff`) fails
   `Revision.canonical v Spec.eqEnvI propextName 0 canonicalPropextType` on both revisions.
4. **Sealed policy refusal**: a sealed `AxiomPolicy` refuses `propext` on both revisions.
5. **Wrong arity & forged type refusal**: both `U = 1` and `∀ P : Prop, P` fail
   `Revision.canonical` on both `.v436` and `.v438`. -/
theorem controls_spec (v : Revision) (pg : ProjGuardPolicy) :
    (TypedDeclStep true pg .standard (StdAxioms.env, StdAxioms.eqs)
      (StdAxioms.env.extend (.axiomInfo propextName 0 canonicalPropextType false), StdAxioms.eqs)) ∧
    (∀ t : Revision.Theory, t.Valid → t.env = StdAxioms.env →
      Revision.Step .standard t (t.append [.axiomInfo propextName 0 canonicalPropextType false]) ∧
      (t.append [.axiomInfo propextName 0 canonicalPropextType false]).Valid) ∧
    (¬ Revision.canonical v Spec.eqEnvI propextName 0 canonicalPropextType) ∧
    (∀ t : Revision.Theory,
      ¬ Revision.Single { allowUnsafe := false, allowPartial := false, allowedAxioms := some [] }
        t (.axiomInfo propextName 0 canonicalPropextType false)) ∧
    (¬ Revision.canonical v StdAxioms.env propextName 1 canonicalPropextType) ∧
    (¬ Revision.canonical v StdAxioms.env propextName 0 (.forallE (.sort .zero) (.bvar 0))) := by
  have hPolStd : axiomAllowed .standard propextName false := by
    simp [axiomAllowed, isQuotFamily, propextName, quotName, quotMkName, quotLiftName, quotIndName,
      AxiomPolicy.standard]
  have hNeQ : propextName ≠ quotSoundName := by simp [propextName, quotSoundName]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact StdAxioms.admit_propext true pg
  · intro t ok hEnv
    have hEq : SafeEqDecl t.env := hEnv ▸ SafeEqDecl.of_stdAxioms
    have hIff : IffInstalled t.env := hEnv ▸ StdAxioms.iffInstalled
    have hFresh : t.env.lookup propextName = none := hEnv ▸ StdAxioms.env_lookup_propext
    exact (propext_step_v438 ok hEq hIff hFresh hPolStd).2
  · intro hCan
    rw [Revision.canonical, ite_eq_right hNeQ] at hCan
    have hIffLook := (hCan.1 rfl).2.2.2.1
    have hNone : Spec.eqEnvI.lookup iffName = none := by
      rw [Spec.eqEnvI, Env.lookup_foldl_extend_of_not_mem]
      · rfl
      · rw [Spec.eq_names]; simp [iffName, eqName, eqReflName, Lean4Lean.recName]
    rw [hNone] at hIffLook
    cases hIffLook
  · intro t hSingle
    cases hSingle with
    | assumption hPol _ _ _ =>
      have hMem := hPol.2.2
      simp at hMem
  · intro hCan
    rw [Revision.canonical, ite_eq_right hNeQ] at hCan
    have hU := (hCan.1 rfl).1
    cases hU
  · intro hCan
    rw [Revision.canonical, ite_eq_right hNeQ] at hCan
    have hTy := (hCan.1 rfl).2.1
    simp [canonicalPropextType] at hTy

end Controls

end PropextAdmission
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
