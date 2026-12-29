module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.QuotientMembers
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeShift
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstantInformation
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory
public import Mettapedia.Languages.Lean.Spec.Versions.ContextAction
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Quotient computation in the authored Lean logic and the specification

This module bridges `LiftOfClass` in `LeanQuotients.module` to the
authorized computation equation `Spec.quotEqn` across both kernel
revisions (`Revision.v436` and `Revision.v438`).

* `liftOfClass_read`, `liftOfClass_from`, `liftOfClass_derives`:
  extracts the literal `LiftOfClass` rule from `logicText` and proves
  its availability on `reconstructed logicText` across both editions.
* `write_quotEqn`, `write_specLiftRedex`: exact `FieldIndices.Scope.write`
  agreement between the closed six-lambda equation `Spec.quotEqn`, its
  instantiated redex/contractum, and the syntax of `LiftOfClass`.
* `open_lamTel`, `quotient_reduction_derives`: proves generally in
  `Spec.Revision.Derives` that whenever `t.equations Spec.quotEqn` and
  `t.revision.Installed t.env` hold in a closed theory `t`, any six
  well-typed arguments `(A, R, B, f, p, a)` at well-formed levels
  `u, v` derive both the partial-application typing premise of
  `LiftOfClass` and its reduction `Quot.lift A R B f p (Quot.mk A R a) ≡ f a : B`.
* `addQuotient_reduces`, `legacy_quotient_reduces`: instantiates this
  bridge on both `Revision.v438` (`addQuotient`) and `Revision.v436`
  (`Theory.legacy` after `Ready.legacy_step`).
* `liftOfClass_of_spine_inversion`: isolates the exact open premise
  obligation (`LiftSpineInversion`) needed to apply the six-argument
  `Spec.quotEqn` from `LiftOfClass`'s bundled partial-application
  premise alone.
* `controls`: proves separating controls for pre-registration
  constants-only signatures (`quotientSignature`), disabled origins,
  ordinary-library obstruction of `LiftOfClass`, and syntactic
  redex/non-redex separation.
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

open UnseenValues (expr level head value saying primitive declared atLevel const
  headSays convert convertAt constAt saysAt)
open scoped UnseenValues
open ConstructorLookup (pos first)
open AppliedFamily (appAt field)
open Elimination (under)
open Ordinary (From from_iff)
open QuotientAgreement (edition tag)
open QuotientMembers (underN pushN writtenUnder writtenUnder_replicate pushN_universeAt pushN_constantAt
  quotientAt memberAt constructorOfAt recursorAt appExprAt piExprAt
  quotientSchemeRaw quotientScheme quotHead classHead liftHead eqHead appExpr relType
  QuotientScope canonicalScope)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety QuotKind)
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec

namespace QuotientReduction

/-! ## Authored syntax and literal `LiftOfClass` reading in `logicText` -/

noncomputable section AuthoredSyntax
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- `Quot.lift A R B f p` in the authored logic. -/
def liftPartial (h : T B Ω head) (v : T B Ω level) (A R B' f p : T B Ω expr) : T B Ω expr :=
  appExpr (appExpr (appExpr (appExpr (appExpr (const (liftHead h v)) A) R) B') f) p

/-- `Π (_ : Quot A R), B` in the authored logic. -/
def liftDomain (h : T B Ω head) (A R B' : T B Ω expr) : T B Ω expr :=
  field (appExpr (appExpr (const (quotHead h)) A) R) (under B')

/-- `Quot.mk A R a` in the authored logic. -/
def classApp (h : T B Ω head) (A R a : T B Ω expr) : T B Ω expr :=
  appExpr (appExpr (appExpr (const (classHead h)) A) R) a

/-- `Quot.lift A R B f p (Quot.mk A R a)` in the authored logic. -/
def liftRedex (h : T B Ω head) (v : T B Ω level) (A R B' f p a : T B Ω expr) : T B Ω expr :=
  appExpr (liftPartial h v A R B' f p) (classApp h A R a)

end AuthoredSyntax

def liftPositions : List Nat := evaluated% (["LiftOfClass"].map names.idxOf)
abbrev liftRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules liftPositions

noncomputable def liftOfClassReading : Reading (withRules logicText liftRules) :=
  let E := scope (names := [])
    [("h", head), ("e", head), ("u", level), ("v", level),
     ("A", expr), ("R", expr), ("B", expr), ("f", expr), ("p", expr), ("a", expr), ("t", edition)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 11))) .nil
  let e : T (unknowns E) [] head := .op (.inr (.mk (1 : Fin 11))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 11))) .nil
  let v : T (unknowns E) [] level := .op (.inr (.mk (3 : Fin 11))) .nil
  let A : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 11))) .nil
  let R : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 11))) .nil
  let B' : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 11))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 11))) .nil
  let p : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 11))) .nil
  let a : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 11))) .nil
  let t : T (unknowns E) [] edition := .op (.inr (.mk (10 : Fin 11))) .nil
  .mk [] E
    ([premise [] (headSays h (quotientSchemeRaw e u t)),
      premise [] (convert a a A),
      premise [] (convert (liftPartial h v A R B' f p) (liftPartial h v A R B' f p) (liftDomain h A R B'))],
      convert (liftRedex h v A R B' f p a) (appExpr f a) B')

theorem liftOfClass_read : readings (withRules logicText liftRules) = .ok [liftOfClassReading] := by
  kernel_reflexivity

theorem liftOfClass_present :
    [liftOfClassReading] = (part (found logicText) liftPositions).map (·.within liftRules) := by
  have inside : ∀ i ∈ liftPositions, i < logicText.rules.length := by
    have ok : liftPositions.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp ok i mem)
  exact Except.ok.inj (liftOfClass_read.symm.trans (readings_part logic_coded.1 inside))

section AuthoredUses
variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

private def eleven {P : Fin 11 → Type}
    (x0 : P 0) (x1 : P 1) (x2 : P 2) (x3 : P 3) (x4 : P 4) (x5 : P 5)
    (x6 : P 6) (x7 : P 7) (x8 : P 8) (x9 : P 9) (x10 : P 10) : ∀ i, P i :=
  fun | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
      | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10

theorem liftOfClass_holds (holds : ∀ r ∈ found logicText, r.Holds B C D) :
    liftOfClassReading.Holds (d := withRules logicText liftRules) B C D := by
  have all : ∀ r ∈ [liftOfClassReading], r.Holds (d := withRules logicText liftRules) B C D := by
    rw [liftOfClass_present]
    exact List.forall_mem_map.mpr fun r mem => holds r (mem_of_part mem)
  exact all liftOfClassReading List.mem_cons_self

theorem liftOfClass_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given liftOfClassReading σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 11)
    let e : T B Ω head := kernel! θ (1 : Fin 11)
    let u : T B Ω level := kernel! θ (2 : Fin 11)
    let v : T B Ω level := kernel! θ (3 : Fin 11)
    let A : T B Ω expr := kernel! θ (4 : Fin 11)
    let R : T B Ω expr := kernel! θ (5 : Fin 11)
    let B' : T B Ω expr := kernel! θ (6 : Fin 11)
    let f : T B Ω expr := kernel! θ (7 : Fin 11)
    let p : T B Ω expr := kernel! θ (8 : Fin 11)
    let a : T B Ω expr := kernel! θ (9 : Fin 11)
    let t : T B Ω edition := kernel! θ (10 : Fin 11)
    Goes C D hs liftOfClassReading σ θ ↔
      (D ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩ ∧
       D ⟨Ω, hs, convert a a A⟩ ∧
       D ⟨Ω, hs, convert (liftPartial h v A R B' f p) (liftPartial h v A R B' f p) (liftDomain h A R B')⟩ →
        D ⟨Ω, hs, convert (liftRedex h v A R B' f p a) (appExpr f a) B'⟩) := by
  intro h e u v A R B' f p a t
  refine imp_congr
    (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      saysAt (image σ) (written h) (quotientAt (image σ) (written e) (written u) (written t))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs, convertAt (image σ) (written a) (written a) (written A)⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq])
  · exact .trans (b := ⟨Ω, writtenHyps hs,
      convertAt (image σ)
        (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ)
          (constAt (image σ) (recursorAt (image σ) (memberAt (image σ) (written h)
            (InductiveAdmission.firstAt (image σ))) (written v)))
          (written A)) (written R)) (written B')) (written f)) (written p))
        (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ)
          (constAt (image σ) (recursorAt (image σ) (memberAt (image σ) (written h)
            (InductiveAdmission.firstAt (image σ))) (written v)))
          (written A)) (written R)) (written B')) (written f)) (written p))
        (piExprAt (image σ)
          (appExprAt (image σ) (appExprAt (image σ)
            (constAt (image σ) (memberAt (image σ) (written h) (InductiveAdmission.firstAt (image σ))))
            (written A)) (written R))
          (writtenBelow expr B'))⟩)
      (by kernel_rfl)
      (by rw [sorts_none (image σ), writtenHyps_eq, written_eq, written_eq, written_eq, written_eq,
        written_eq, written_eq, written_eq, writtenBelow_eq]; rfl)
  · exact .trans (b := convertAt (image σ)
      (appExprAt (image σ)
        (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ)
          (constAt (image σ) (recursorAt (image σ) (memberAt (image σ) (written h)
            (InductiveAdmission.firstAt (image σ))) (written v)))
          (written A)) (written R)) (written B')) (written f)) (written p))
        (appExprAt (image σ) (appExprAt (image σ) (appExprAt (image σ)
          (constAt (image σ) (constructorOfAt (image σ) (memberAt (image σ) (written h)
            (InductiveAdmission.firstAt (image σ))) (InductiveAdmission.firstAt (image σ))))
          (written A)) (written R)) (written a)))
      (appExprAt (image σ) (written f) (written a))
      (written B'))
      (by kernel_rfl)
      (by rw [sorts_none (image σ), written_eq, written_eq, written_eq, written_eq, written_eq,
        written_eq, written_eq, written_eq]; rfl)

/-- `LiftOfClass` is available in `From A` for any edition `t`. -/
theorem liftOfClass_from {A_lines : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h e : T B Ω head} {u v : T B Ω level} {A R B' f p a : T B Ω expr} {t : T B Ω edition}
    (said : From A_lines ⟨Ω, hs, headSays h (quotientSchemeRaw e u t)⟩)
    (arg : From A_lines ⟨Ω, hs, convert a a A⟩)
    (lift : From A_lines ⟨Ω, hs, convert (liftPartial h v A R B' f p) (liftPartial h v A R B' f p)
      (liftDomain h A R B')⟩) :
    From A_lines ⟨Ω, hs, convert (liftRedex h v A R B' f p a) (appExpr f a) B'⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have d : (pageOf logicText).Closed B (From A_lines) := (pageOf logicText).derivesBy_closed
  have all := ((closed_iff_readings (readings_found logic_coded.1) B I (From A_lines)).mp
    ((closedOf_split _ I (ofClaims_of_fits fits_logic) (From A_lines)).mp
      (((pageOf logicText).closed_logic B I (From A_lines)).mpr d))).2
  have r := liftOfClass_holds (C := I) all
  exact (liftOfClass_use (C := I) hs noSorts
    (eleven (kernel! h) (kernel! e) (kernel! u) (kernel! v)
      (kernel! A) (kernel! R) (kernel! B') (kernel! f) (kernel! p) (kernel! a) (kernel! t))).mp
    (r _ _ _ hs) ⟨said, arg, lift⟩

/-- `LiftOfClass` is available in `DerivesWith (reconstructed logicText)` for both
`Revision.v436` and `Revision.v438`. -/
theorem liftOfClass_derives (C : GuardedPremises.Interpretation B)
    {A_lines : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h e : T B Ω head} {u v : T B Ω level} {A R B' f p a : T B Ω expr} (rev : Revision)
    (said : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A_lines)
      ⟨Ω, hs, headSays h (quotientScheme e u rev)⟩)
    (arg : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A_lines)
      ⟨Ω, hs, convert a a A⟩)
    (lift : DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A_lines)
      ⟨Ω, hs, convert (liftPartial h v A R B' f p) (liftPartial h v A R B' f p) (liftDomain h A R B')⟩) :
    DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A_lines)
      ⟨Ω, hs, convert (liftRedex h v A R B' f p a) (appExpr f a) B'⟩ :=
  (from_iff C _).mp (liftOfClass_from ((from_iff C _).mpr said) ((from_iff C _).mpr arg) ((from_iff C _).mpr lift))

end AuthoredUses

/-! ## Specification redex terms and exact `FieldIndices.Scope.write` agreement -/

set_option smartUnfolding true

section SpecSyntax

/-- `Quot.lift.{u, v} A R B f p` in `Spec.Expr`. -/
def specLiftPartial (u v : VLevel) (A R B f p : Spec.Expr) : Spec.Expr :=
  .app (.app (.app (.app (.app (.const quotLiftName [u, v]) A) R) B) f) p

/-- `Π (_ : Quot.{u} A R), B.lift` in `Spec.Expr`. -/
def specLiftDomain (u : VLevel) (A R B : Spec.Expr) : Spec.Expr :=
  .forallE (.app (.app (.const quotName [u]) A) R) B.lift

/-- `Quot.mk.{u} A R a` in `Spec.Expr`. -/
def specClassApp (u : VLevel) (A R a : Spec.Expr) : Spec.Expr :=
  .app (.app (.app (.const quotMkName [u]) A) R) a

/-- `Quot.lift.{u, v} A R B f p (Quot.mk.{u} A R a)` in `Spec.Expr`. -/
def specLiftRedex (u v : VLevel) (A R B f p a : Spec.Expr) : Spec.Expr :=
  .app (specLiftPartial u v A R B f p) (specClassApp u A R a)

/-- The 5th telescope domain of `Spec.quotEqn` instantiated at `(v, A, R, B, f)`:
`∀ (a : A) (b : A.lift), R.liftN 2 a b → Eq.{v} (B.liftN 3) (f.liftN 3 a) (f.liftN 3 b)`. -/
def specLiftInvType (v : VLevel) (A R B f : Spec.Expr) : Spec.Expr :=
  .forallE A
    (.forallE A.lift
      (.forallE (.app (.app (R.liftN 2) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const eqName [v]) (B.liftN 3))
          (.app (f.liftN 3) (.bvar 2)))
          (.app (f.liftN 3) (.bvar 1)))))

/-- Simultaneous instantiation of `quotLiftRedex.instL [u, v]` at `[A, R, B, f, p, a]`
equals `specLiftRedex u v A R B f p a`. -/
theorem quotLiftRedex_substAll (u v : VLevel) (A R B f p a : Spec.Expr) :
    (quotLiftRedex.instL [u, v]).substAll [a, p, f, B, R, A] 0 =
      specLiftRedex u v A R B f p a := by
  simp [quotLiftRedex, specLiftRedex, specLiftPartial, specClassApp,
    Spec.Expr.instL, Spec.Expr.substAll, VLevel.inst]

/-- Simultaneous instantiation of the RHS body `(.app (.bvar 2) (.bvar 0))` at `[A, R, B, f, p, a]`
equals `.app f a`. -/
theorem quotRhsBody_substAll (u v : VLevel) (A R B f p a : Spec.Expr) :
    ((Spec.Expr.app (.bvar 2) (.bvar 0)).instL [u, v]).substAll [a, p, f, B, R, A] 0 =
      .app f a := by
  simp [Spec.Expr.instL, Spec.Expr.substAll]

/-- Simultaneous instantiation of the result type `.bvar 3` at `[A, R, B, f, p, a]`
equals `B`. -/
theorem quotTypeBody_substAll (u v : VLevel) (A R B f p a : Spec.Expr) :
    ((Spec.Expr.bvar 3).instL [u, v]).substAll [a, p, f, B, R, A] 0 = B := by
  simp [Spec.Expr.instL, Spec.Expr.substAll]

section ScopeWrite
set_option smartUnfolding false
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

private theorem write_app' {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {f a : Spec.Expr} {x y : T B Γ expr}
    (hf : env.write f = some x) (ha : env.write a = some y) :
    env.write (.app f a) = some (appExpr x y) := by
  rw [FieldIndices.Scope.write, hf, ha]; rfl

private theorem write_const' {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {c : _root_.Lean.Name} {us : List VLevel} {h : T B Γ head}
    (hc : env.constantAt c us = h) :
    env.write (.const c us) = some (const h) := by
  rw [FieldIndices.Scope.write, hc]

private theorem write_forall' {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {a b : Spec.Expr} {x : T B Γ expr} {y : T B (expr :: Γ) expr}
    (ha : env.write a = some x) (hb : env.push.write b = some y) :
    env.write (.forallE a b) = some (field x y) := by
  rw [FieldIndices.Scope.write, ha, hb]; rfl

private theorem write_liftN_one {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {e : Spec.Expr} {t : T B Γ expr}
    (h : env.write e = some t) : env.push.write e.lift = some (under t) := by
  change env.push.write (e.liftN 1 0) = some (under t)
  rw [ScopeShift.push_write, h]; rfl

private theorem write_lam' {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {a b : Spec.Expr} {x : T B Γ expr} {y : T B (expr :: Γ) expr}
    (ha : env.write a = some x) (hb : env.push.write b = some y) :
    env.write (.lam a b) = some (FieldIndices.Scope.lam x y) := by
  rw [FieldIndices.Scope.write, ha, hb]; rfl

private theorem write_sort' {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ)
    {u : VLevel} {l : T B Γ level} (hu : env.universeAt u = l) :
    env.write (.sort u) = some (UnseenValues.sortAt noSorts l) := by
  rw [FieldIndices.Scope.write, hu]

private theorem write_var0 {Γ : List (Ty H V)} (env : FieldIndices.Scope B Γ) :
    env.push.write (.bvar 0) = some (.var .zero) := rfl

/-- Closed six-lambda LHS of `Spec.quotEqn` written in the authored binding signature. -/
noncomputable def authoredQuotEqnLhs (h e : T B Ω head) (u v : T B Ω level) : T B Ω expr :=
  FieldIndices.Scope.lam (UnseenValues.sortAt noSorts u)
    (FieldIndices.Scope.lam relType
      (FieldIndices.Scope.lam (UnseenValues.sortAt noSorts (underN 2 v))
        (FieldIndices.Scope.lam (field (.var (.succ (.succ .zero))) (.var (.succ .zero)))
          (FieldIndices.Scope.lam
            (field (.var (.succ (.succ (.succ .zero))))
              (field (.var (.succ (.succ (.succ (.succ .zero)))))
                (field (appExpr (appExpr (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) (.var .zero))
                  (appExpr (appExpr (appExpr (const (eqHead (underN 7 e) (underN 7 v)))
                    (.var (.succ (.succ (.succ (.succ .zero))))))
                    (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))))
                    (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))))))
            (FieldIndices.Scope.lam (.var (.succ (.succ (.succ (.succ .zero)))))
              (liftRedex (underN 6 h) (underN 6 v)
                (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
                (.var (.succ (.succ (.succ (.succ .zero)))))
                (.var (.succ (.succ (.succ .zero))))
                (.var (.succ (.succ .zero)))
                (.var (.succ .zero))
                (.var .zero)))))))

/-- Closed six-lambda RHS of `Spec.quotEqn` written in the authored binding signature. -/
noncomputable def authoredQuotEqnRhs (e : T B Ω head) (u v : T B Ω level) : T B Ω expr :=
  FieldIndices.Scope.lam (UnseenValues.sortAt noSorts u)
    (FieldIndices.Scope.lam relType
      (FieldIndices.Scope.lam (UnseenValues.sortAt noSorts (underN 2 v))
        (FieldIndices.Scope.lam (field (.var (.succ (.succ .zero))) (.var (.succ .zero)))
          (FieldIndices.Scope.lam
            (field (.var (.succ (.succ (.succ .zero))))
              (field (.var (.succ (.succ (.succ (.succ .zero)))))
                (field (appExpr (appExpr (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) (.var .zero))
                  (appExpr (appExpr (appExpr (const (eqHead (underN 7 e) (underN 7 v)))
                    (.var (.succ (.succ (.succ (.succ .zero))))))
                    (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))))
                    (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))))))
            (FieldIndices.Scope.lam (.var (.succ (.succ (.succ (.succ .zero)))))
              (appExpr (.var (.succ (.succ .zero))) (.var .zero)))))))

/-- Closed six-product type of `Spec.quotEqn` written in the authored binding signature. -/
noncomputable def authoredQuotEqnType (e : T B Ω head) (u v : T B Ω level) : T B Ω expr :=
  field (UnseenValues.sortAt noSorts u)
    (field relType
      (field (UnseenValues.sortAt noSorts (underN 2 v))
        (field (field (.var (.succ (.succ .zero))) (.var (.succ .zero)))
          (field
            (field (.var (.succ (.succ (.succ .zero))))
              (field (.var (.succ (.succ (.succ (.succ .zero)))))
                (field (appExpr (appExpr (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) (.var .zero))
                  (appExpr (appExpr (appExpr (const (eqHead (underN 7 e) (underN 7 v)))
                    (.var (.succ (.succ (.succ (.succ .zero))))))
                    (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))))
                    (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))))))
            (field (.var (.succ (.succ (.succ (.succ .zero)))))
              (.var (.succ (.succ (.succ .zero)))))))))

/-- Exact `FieldIndices.Scope.write` agreement for the closed six-lambda equation
`Spec.quotEqn` (`lhs`, `rhs`, `type`) under any scope mapping `.param 0 ↦ u`,
`.param 1 ↦ v`, `.zero ↦ zero`, `Quot.mk.{param 0}`, `Quot.lift.{param 0, param 1}`,
and `Eq.{param 1}`. -/
theorem write_quotEqn {env : FieldIndices.Scope B Ω} {h e : T B Ω head} {u v : T B Ω level}
    (hu : env.universeAt (.param 0) = u)
    (hv : env.universeAt (.param 1) = v)
    (hZero : env.universeAt .zero = UnseenValues.zeroAt noSorts)
    (hEq : env.constantAt eqName [.param 1] = eqHead e v)
    (hMk : env.constantAt quotMkName [.param 0] = classHead h)
    (hLift : env.constantAt quotLiftName [.param 0, .param 1] = liftHead h v) :
    env.write quotEqn.lhs = some (authoredQuotEqnLhs h e u v) ∧
    env.write quotEqn.rhs = some (authoredQuotEqnRhs e u v) ∧
    env.write quotEqn.type = some (authoredQuotEqnType e u v) := by
  have wD0 : env.write (.sort (.param 0)) = some (UnseenValues.sortAt noSorts u) :=
    write_sort' env hu
  have wD1 : env.push.write (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) =
      some relType := by
    refine write_forall' env.push rfl (write_forall' env.push.push rfl ?_)
    have hZ3 : env.push.push.push.universeAt .zero = UnseenValues.zeroAt noSorts := by
      change (pushN 3 env).universeAt .zero = _
      rw [pushN_universeAt, hZero]; rfl
    exact write_sort' env.push.push.push hZ3
  have wD2 : env.push.push.write (.sort (.param 1)) =
      some (UnseenValues.sortAt noSorts (underN 2 v)) := by
    refine write_sort' env.push.push ?_
    change (pushN 2 env).universeAt (.param 1) = _
    rw [pushN_universeAt, hv]
  have wD3 : env.push.push.push.write (.forallE (.bvar 2) (.bvar 1)) =
      some (field (.var (.succ (.succ .zero))) (.var (.succ .zero))) :=
    write_forall' env.push.push.push rfl rfl
  have hEq7 : env.push.push.push.push.push.push.push.constantAt eqName [.param 1] =
      eqHead (underN 7 e) (underN 7 v) := by
    change (pushN 7 env).constantAt eqName [.param 1] = _
    rw [pushN_constantAt, hEq]; rfl
  have wD4 : env.push.push.push.push.write
      (.forallE (.bvar 3)
        (.forallE (.bvar 4)
          (.forallE (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
            (.app (.app (.app (.const eqName [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
              (.app (.bvar 3) (.bvar 1)))))) =
      some (field (.var (.succ (.succ (.succ .zero))))
        (field (.var (.succ (.succ (.succ (.succ .zero)))))
          (field (appExpr (appExpr (.var (.succ (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) (.var .zero))
            (appExpr (appExpr (appExpr (const (eqHead (underN 7 e) (underN 7 v)))
              (.var (.succ (.succ (.succ (.succ .zero))))))
              (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))))
              (appExpr (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))))))) :=
    write_forall' _ rfl (write_forall' _ rfl (write_forall' _
      (write_app' _ (write_app' _ rfl rfl) rfl)
      (write_app' _ (write_app' _ (write_app' _ (write_const' _ hEq7) rfl)
        (write_app' _ rfl rfl)) (write_app' _ rfl rfl))))
  have hMk6 : env.push.push.push.push.push.push.constantAt quotMkName [.param 0] =
      classHead (underN 6 h) := by
    change (pushN 6 env).constantAt quotMkName [.param 0] = _
    rw [pushN_constantAt, hMk]; rfl
  have hLift6 : env.push.push.push.push.push.push.constantAt quotLiftName [.param 0, .param 1] =
      liftHead (underN 6 h) (underN 6 v) := by
    change (pushN 6 env).constantAt quotLiftName [.param 0, .param 1] = _
    rw [pushN_constantAt, hLift]; rfl
  have wLhsBody : env.push.push.push.push.push.push.write quotLiftRedex =
      some (liftRedex (underN 6 h) (underN 6 v)
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ .zero)))))
        (.var (.succ (.succ (.succ .zero))))
        (.var (.succ (.succ .zero)))
        (.var (.succ .zero))
        (.var .zero)) :=
    write_app' _
      (write_app' _ (write_app' _ (write_app' _ (write_app' _ (write_app' _
        (write_const' _ hLift6) rfl) rfl) rfl) rfl) rfl)
      (write_app' _ (write_app' _ (write_app' _ (write_const' _ hMk6) rfl) rfl) rfl)
  refine ⟨?_, ?_, ?_⟩
  · exact write_lam' _ wD0 (write_lam' _ wD1 (write_lam' _ wD2 (write_lam' _ wD3
      (write_lam' _ wD4 (write_lam' _ rfl wLhsBody)))))
  · exact write_lam' _ wD0 (write_lam' _ wD1 (write_lam' _ wD2 (write_lam' _ wD3
      (write_lam' _ wD4 (write_lam' _ rfl (write_app' _ rfl rfl))))))
  · exact write_forall' _ wD0 (write_forall' _ wD1 (write_forall' _ wD2 (write_forall' _ wD3
      (write_forall' _ wD4 (write_forall' _ rfl rfl)))))

/-- Under any `FieldIndices.Scope` realizing the quotient heads at `(u₀, v₀)`,
the instantiated `Spec.quotEqn` redex, partial lift, class application, and RHS
write literally to the terms in `LiftOfClass`. -/
theorem write_specLiftRedex {env : FieldIndices.Scope B Ω} {h : T B Ω head} {v : T B Ω level}
    {u₀ v₀ : VLevel}
    (hQuot : env.constantAt quotName [u₀] = quotHead h)
    (hMk : env.constantAt quotMkName [u₀] = classHead h)
    (hLift : env.constantAt quotLiftName [u₀, v₀] = liftHead h v)
    {A₀ R₀ B₀ f₀ p₀ a₀ : Spec.Expr} {A R B' f p a : T B Ω expr}
    (wA : env.write A₀ = some A) (wR : env.write R₀ = some R) (wB : env.write B₀ = some B')
    (wf : env.write f₀ = some f) (wp : env.write p₀ = some p) (wa : env.write a₀ = some a) :
    env.write (specLiftPartial u₀ v₀ A₀ R₀ B₀ f₀ p₀) = some (liftPartial h v A R B' f p) ∧
    env.write (specClassApp u₀ A₀ R₀ a₀) = some (classApp h A R a) ∧
    env.write (specLiftRedex u₀ v₀ A₀ R₀ B₀ f₀ p₀ a₀) = some (liftRedex h v A R B' f p a) ∧
    env.write (.app f₀ a₀) = some (appExpr f a) ∧
    env.write (specLiftDomain u₀ A₀ R₀ B₀) = some (liftDomain h A R B') := by
  have wP : env.write (specLiftPartial u₀ v₀ A₀ R₀ B₀ f₀ p₀) = some (liftPartial h v A R B' f p) :=
    write_app' env (write_app' env (write_app' env (write_app' env (write_app' env
      (write_const' env hLift) wA) wR) wB) wf) wp
  have wC : env.write (specClassApp u₀ A₀ R₀ a₀) = some (classApp h A R a) :=
    write_app' env (write_app' env (write_app' env (write_const' env hMk) wA) wR) wa
  refine ⟨wP, wC, write_app' env wP wC, write_app' env wf wa, ?_⟩
  exact write_forall' env (write_app' env (write_app' env (write_const' env hQuot) wA) wR)
    (write_liftN_one env wB)

end ScopeWrite

end SpecSyntax

/-! ## General telescope instantiation and quotient reduction in `Spec.Revision.Derives` -/

section RevisionBridge

open Revision

/-- `Spec.quotEqn` is level-well-formed in 2 universe parameters. -/
theorem quotEqn_levelWF :
    quotEqn.lhs.LevelWF 2 ∧ quotEqn.rhs.LevelWF 2 ∧ quotEqn.type.LevelWF 2 := by
  simp [quotEqn, quotTel, quotLiftRedex, Spec.Expr.lamTel, Spec.Expr.forallTel,
    Spec.Expr.LevelWF, VLevel.WF]

/-- `Spec.quotEqn` is safe (`isUnsafe = false`), hence allowed at every `DefinitionSafety`. -/
theorem quotEqn_allowed (safety : DefinitionSafety) : eqAllowed safety quotEqn := by
  simp [eqAllowed, quotEqn]

/-- `Revision.Installed` exposes all four quotient constants and `Eq` in `t.visible`,
on both `Revision.v436` and `Revision.v438` (`hideProof` leaves `.quotInfo` and
`.inductInfo` unchanged). -/
theorem installed_visible_quot {t : Revision.Theory} (inst : t.revision.Installed t.env) :
    t.visible.lookup quotName = some (.quotInfo quotName 1 t.revision.quotientType .type) ∧
    t.visible.lookup quotMkName = some (.quotInfo quotMkName 1 canonicalQuotMkType .ctor) ∧
    t.visible.lookup quotLiftName = some (.quotInfo quotLiftName 2 canonicalQuotLiftType .lift) ∧
    t.visible.lookup quotIndName = some (.quotInfo quotIndName 1 canonicalQuotIndType .ind) ∧
    EqInstalled t.visible := by
  have vis_eq : ∀ {n : _root_.Lean.Name} {ci : ConstInfo},
      t.env.lookup n = some ci → ci.hideProof = ci → t.visible.lookup n = some ci := by
    intro n ci h hHide
    unfold Revision.Theory.visible Revision.visible
    cases t.revision with
    | v436 => exact h
    | v438 =>
      change (t.env.lookup n).map ConstInfo.hideProof = some ci
      rw [h, Option.map_some, hHide]
  have hQ := inst.2.2 _ List.mem_cons_self
  have hMk := inst.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hLift := inst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hInd := inst.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨vis_eq hQ rfl, vis_eq hMk rfl, vis_eq hLift rfl, vis_eq hInd rfl, ?_⟩
  cases hrev : t.revision with
  | v436 =>
    unfold Revision.Theory.visible Revision.visible
    rw [hrev]
    exact inst.2.1
  | v438 =>
    obtain ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, hEq, ci, hC, hU, hTy⟩ := inst.2.1
    refine ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, vis_eq hEq rfl, ci.hideProof, ?_, ?_, ?_⟩
    · unfold Revision.Theory.visible Revision.visible
      rw [hrev]
      change (t.env.lookup c).map ConstInfo.hideProof = some ci.hideProof
      rw [hC]; rfl
    · cases ci <;> exact hU
    · cases ci <;> exact hTy

/-- Single beta-reduction step for an equality between two lambdas in `Spec.Revision.Derives`. -/
theorem betaStep {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {D b₁ b₂ C a : Spec.Expr}
    (heq : Revision.Derives t U s Γ (.lam D b₁) (.lam D b₂) (.forallE D C))
    (hb₁ : Revision.Derives t U s (.cdecl D :: Γ) b₁ b₁ C)
    (hb₂ : Revision.Derives t U s (.cdecl D :: Γ) b₂ b₂ C)
    (ha : Revision.Derives t U s Γ a a D) :
    Revision.Derives t U s Γ (b₁.inst a) (b₂.inst a) (C.inst a) :=
  (Revision.Derives.symm (Revision.Derives.beta hb₁ ha)).trans
    ((Revision.Derives.appDF heq ha).trans (Revision.Derives.beta hb₂ ha))

/-- Well-formed domain telescope in `Spec.Revision.Derives`. -/
inductive TelDomains (t : Revision.Theory) (U : Nat) (s : DefinitionSafety) :
    List Spec.LocalDecl → List Spec.Expr → List Spec.LocalDecl → Prop
  | nil {Γ} : TelDomains t U s Γ [] Γ
  | cons {Γ Δ A Ds u} :
      Revision.Derives t U s Γ A A (.sort u) →
      TelDomains t U s (.cdecl A :: Γ) Ds Δ →
      TelDomains t U s Γ (A :: Ds) Δ

/-- Typed argument sequence matching a dependent domain telescope in `Spec.Revision.Derives`. -/
inductive TelArgs (t : Revision.Theory) (U : Nat) (s : DefinitionSafety)
    (Γ : List Spec.LocalDecl) : List Spec.Expr → List Spec.Expr → Prop
  | nil : TelArgs t U s Γ [] []
  | cons {A Ds a as} :
      Revision.Derives t U s Γ a a A →
      TelArgs t U s Γ (Spec.Expr.instTel a 0 Ds) as →
      TelArgs t U s Γ (A :: Ds) (a :: as)

theorem TelDomains.lam {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ Δ : List Spec.LocalDecl} {Ds : List Spec.Expr} {b₁ b₂ T : Spec.Expr}
    (hd : TelDomains t U s Γ Ds Δ) (hb : Revision.Derives t U s Δ b₁ b₂ T) :
    Revision.Derives t U s Γ (Spec.Expr.lamTel Ds b₁) (Spec.Expr.lamTel Ds b₂) (Spec.Expr.forallTel Ds T) := by
  induction hd with
  | nil => exact hb
  | cons hA _ ih => exact .lamDF hA (ih hb)

private theorem TelDomains.supplyAux {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    (closed : EnvClosed t.visible t.equations)
    {base Γ₁ Γ₂ Δ₁ : List Spec.LocalDecl} {D a : Spec.Expr} {k : Nat} {Ds : List Spec.Expr}
    (ha : Revision.Derives t U s base a a D)
    (W : Spec.InstCtx base (.cdecl D) a k Γ₁ Γ₂)
    (hd : TelDomains t U s Γ₁ Ds Δ₁) :
    ∃ Δ₂, Spec.InstCtx base (.cdecl D) a (k + Ds.length) Δ₁ Δ₂ ∧
      TelDomains t U s Γ₂ (Spec.Expr.instTel a k Ds) Δ₂ := by
  induction hd generalizing k Γ₂ with
  | nil => exact ⟨Γ₂, by simpa using W, .nil⟩
  | @cons Γ₁ Δ₁ A Ds u hA rest ih =>
    have hA' : Revision.Derives t U s Γ₂ (A.inst a k) (A.inst a k) (.sort u) :=
      hA.supply closed (d := .cdecl D) ha W
    obtain ⟨Δ₂, W', rest'⟩ := ih W.succ
    refine ⟨Δ₂, ?_, .cons hA' rest'⟩
    rw [List.length_cons, show k + (Ds.length + 1) = k + 1 + Ds.length by omega]
    exact W'

private theorem lamTel_inst (Ds : List Spec.Expr) (b a : Spec.Expr) (k : Nat) :
    (Spec.Expr.lamTel Ds b).inst a k = Spec.Expr.lamTel (Spec.Expr.instTel a k Ds) (b.inst a (k + Ds.length)) := by
  induction Ds generalizing k with
  | nil => rfl
  | cons D Ds ih =>
    simp only [Spec.Expr.lamTel, Spec.Expr.inst, Spec.Expr.instTel, ih, List.length_cons]
    rw [show k + (Ds.length + 1) = k + 1 + Ds.length by omega]

private theorem forallTel_inst (Ds : List Spec.Expr) (b a : Spec.Expr) (k : Nat) :
    (Spec.Expr.forallTel Ds b).inst a k = Spec.Expr.forallTel (Spec.Expr.instTel a k Ds) (b.inst a (k + Ds.length)) := by
  induction Ds generalizing k with
  | nil => rfl
  | cons D Ds ih =>
    simp only [Spec.Expr.forallTel, Spec.Expr.inst, Spec.Expr.instTel, ih, List.length_cons]
    rw [show k + (Ds.length + 1) = k + 1 + Ds.length by omega]

private theorem instTel_length (a : Spec.Expr) (k : Nat) (Ds : List Spec.Expr) :
    (Spec.Expr.instTel a k Ds).length = Ds.length := by
  induction Ds generalizing k with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih (k + 1))

private theorem inst_liftN_zero (e x : Spec.Expr) (n j : Nat) (h : j ≤ n) :
    (e.liftN (n + 1)).inst x j = e.liftN n :=
  Spec.Expr.inst_liftN_gap e x n 0 j (Nat.zero_le _) (by omega)

private theorem TelArgs.length_eq {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {Ds as : List Spec.Expr}
    (h : TelArgs t U s Γ Ds as) : Ds.length = as.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih =>
    rw [instTel_length] at ih
    exact congrArg Nat.succ ih

/-- **General telescope elimination for closed equations in `Spec.Revision.Derives`**:
given an equality between two closed/open `lamTel` terms, well-formed domains, typed
bodies, and a sequence of typed arguments, derives the instantiated equality of the
two bodies at the instantiated result type in any local context `Γ` (including `ldecl`s). -/
theorem open_lamTel {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    (closed : EnvClosed t.visible t.equations)
    {Γ Δ : List Spec.LocalDecl} {Ds as : List Spec.Expr} {b₁ b₂ T : Spec.Expr}
    (hd : TelDomains t U s Γ Ds Δ)
    (hb₁ : Revision.Derives t U s Δ b₁ b₁ T)
    (hb₂ : Revision.Derives t U s Δ b₂ b₂ T)
    (heq : Revision.Derives t U s Γ (Spec.Expr.lamTel Ds b₁) (Spec.Expr.lamTel Ds b₂) (Spec.Expr.forallTel Ds T))
    (hargs : TelArgs t U s Γ Ds as) :
    Revision.Derives t U s Γ (Spec.Expr.substArgs b₁ as) (Spec.Expr.substArgs b₂ as) (Spec.Expr.substArgs T as) := by
  induction hargs generalizing Δ b₁ b₂ T with
  | nil =>
    cases hd
    exact heq
  | @cons A Ds a as ha rest ih =>
    cases hd with
    | cons _ hdRest =>
      have step := betaStep heq (hdRest.lam hb₁) (hdRest.lam hb₂) ha
      rw [lamTel_inst, lamTel_inst, forallTel_inst, Nat.zero_add] at step
      obtain ⟨Δ', W, hd'⟩ := hdRest.supplyAux closed ha .zero
      rw [Nat.zero_add] at W
      have hb₁' := hb₁.supply closed (d := .cdecl A) ha W
      have hb₂' := hb₂.supply closed (d := .cdecl A) ha W
      have hLen : Ds.length = as.length := by
        simpa [instTel_length] using rest.length_eq
      rw [Spec.Expr.substArgs, Spec.Expr.substArgs, Spec.Expr.substArgs, ← hLen]
      exact ih hd' hb₁' hb₂' step

/-- The six typed arguments to `Spec.quotEqn` at levels `(u, v)` in context `Γ`. -/
structure QuotLiftArgs (t : Revision.Theory) (U : Nat) (s : DefinitionSafety)
    (Γ : List Spec.LocalDecl) (u v : VLevel) (A R B f p a : Spec.Expr) : Prop where
  hA : Revision.Derives t U s Γ A A (.sort u)
  hR : Revision.Derives t U s Γ R R (.forallE A (.forallE A.lift (.sort .zero)))
  hB : Revision.Derives t U s Γ B B (.sort v)
  hf : Revision.Derives t U s Γ f f (.forallE A B.lift)
  hp : Revision.Derives t U s Γ p p (specLiftInvType v A R B f)
  ha : Revision.Derives t U s Γ a a A

/-- Typing of `Quot.lift.{u, v} A R B f p : Π (_ : Quot.{u} A R), B.lift`
(premise 3 of `LiftOfClass`) directly in `Spec.Revision.Derives`. -/
theorem quotLiftPartial_typed {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {u v : VLevel} {A R B f p a : Spec.Expr}
    (inst : t.revision.Installed t.env) (hu : u.WF U) (hv : v.WF U)
    (args : QuotLiftArgs t U s Γ u v A R B f p a) :
    Revision.Derives t U s Γ (specLiftPartial u v A R B f p) (specLiftPartial u v A R B f p)
      (specLiftDomain u A R B) := by
  have hLiftVis := (installed_visible_quot inst).2.2.1
  have hLiftWF : canonicalQuotLiftType.LevelWF 2 := by
    simp [canonicalQuotLiftType, Spec.Expr.LevelWF, VLevel.WF]
  have h0 : Revision.Derives t U s Γ (.const quotLiftName [u, v]) (.const quotLiftName [u, v])
      (canonicalQuotLiftType.instL [u, v]) :=
    .constDF hLiftVis (by simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]) hLiftWF
      (by simp [hu, hv]) (by simp [hu, hv]) rfl (.cons (by rfl) (.cons (by rfl) .nil))
  have h1 := Revision.Derives.appDF h0 args.hA
  have h2 := Revision.Derives.appDF (by
    simpa [canonicalQuotLiftType, Spec.Expr.instL, Spec.Expr.inst, Spec.Expr.instVar,
      Spec.Expr.liftN_zero, VLevel.inst] using h1) args.hR
  have h3 := Revision.Derives.appDF (by
    simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN_zero,
      inst_liftN_zero] using h2) args.hB
  have h4 := Revision.Derives.appDF (by
    simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN_zero,
      inst_liftN_zero, Spec.Expr.inst_lift_self] using h3) args.hf
  have h5 := Revision.Derives.appDF (by
    simpa [specLiftInvType, Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN_zero,
      inst_liftN_zero, Spec.Expr.inst_lift_self] using h4) args.hp
  simpa [specLiftPartial, specLiftDomain, Spec.Expr.inst, Spec.Expr.instVar,
    Spec.Expr.liftN_zero, inst_liftN_zero, Spec.Expr.inst_lift_self] using h5

/-- Typing of `Quot.mk.{u} A R a : Quot.{u} A R` directly in `Spec.Revision.Derives`. -/
theorem quotClass_typed {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {u v : VLevel} {A R B f p a : Spec.Expr}
    (inst : t.revision.Installed t.env) (hu : u.WF U)
    (args : QuotLiftArgs t U s Γ u v A R B f p a) :
    Revision.Derives t U s Γ (specClassApp u A R a) (specClassApp u A R a)
      (.app (.app (.const quotName [u]) A) R) := by
  have hMkVis := (installed_visible_quot inst).2.1
  have hMkWF : canonicalQuotMkType.LevelWF 1 := by
    simp [canonicalQuotMkType, Spec.Expr.LevelWF, VLevel.WF]
  have h0 : Revision.Derives t U s Γ (.const quotMkName [u]) (.const quotMkName [u])
      (canonicalQuotMkType.instL [u]) :=
    .constDF hMkVis (by simp [constAllowed, ConstInfo.isUnsafe, ConstInfo.isPartial]) hMkWF
      (by simp [hu]) (by simp [hu]) rfl (.cons (by rfl) .nil)
  have h1 := Revision.Derives.appDF h0 args.hA
  have h2 := Revision.Derives.appDF (by
    simpa [canonicalQuotMkType, Spec.Expr.instL, Spec.Expr.inst, Spec.Expr.instVar,
      Spec.Expr.liftN_zero, VLevel.inst] using h1) args.hR
  have h3 := Revision.Derives.appDF (by
    simpa [Spec.Expr.inst, Spec.Expr.instVar, Spec.Expr.liftN_zero,
      inst_liftN_zero, Spec.Expr.inst_lift_self] using h2) args.ha
  simpa [specClassApp, Spec.Expr.inst, Spec.Expr.instVar,
    Spec.Expr.liftN_zero, inst_liftN_zero, Spec.Expr.inst_lift_self] using h3

/-- Typing of the quotient redex `Quot.lift.{u, v} A R B f p (Quot.mk.{u} A R a) : B`. -/
theorem quotLiftRedex_typed {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {u v : VLevel} {A R B f p a : Spec.Expr}
    (inst : t.revision.Installed t.env) (hu : u.WF U) (hv : v.WF U)
    (args : QuotLiftArgs t U s Γ u v A R B f p a) :
    Revision.Derives t U s Γ (specLiftRedex u v A R B f p a) (specLiftRedex u v A R B f p a) B := by
  have h := Revision.Derives.appDF (quotLiftPartial_typed inst hu hv args) (quotClass_typed inst hu args)
  simpa [specLiftRedex, Spec.Expr.inst_lift_self] using h

/-- Safety precondition on `Eq`: satisfied vacuously at `DefinitionSafety.unsafe`,
and whenever `Eq` is registered as safe (`isUnsafe = false`) at `.safe`/`.partial`. -/
def EqAllowedAt (t : Revision.Theory) (s : DefinitionSafety) : Prop :=
  ∀ ci, t.visible.lookup eqName = some ci → constAllowed s ci

theorem eqAllowedAt_unsafe (t : Revision.Theory) : EqAllowedAt t .unsafe :=
  fun _ _ => by simp [constAllowed]

private theorem quotTel_domains {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {u v : VLevel}
    (inst : t.revision.Installed t.env) (hEqSafe : EqAllowedAt t s) (hu : u.WF U) (hv : v.WF U) :
    TelDomains t U s Γ (quotTel.map (·.instL [u, v]))
      ((quotTel.map (·.instL [u, v])).reverse.map .cdecl ++ Γ) := by
  have hEqInst := (installed_visible_quot inst).2.2.2.2
  obtain ⟨nP, nI, nN, all, c, isRec, isRefl, isUnsafe, hEqVis, _⟩ := hEqInst
  have hEqWF : canonicalEqType.LevelWF 1 := by simp [canonicalEqType, Spec.Expr.LevelWF, VLevel.WF]
  simp only [quotTel, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc, List.singleton_append, List.map_append,
    Spec.Expr.instL, VLevel.inst]
  -- D0: Sort u : Sort (succ u)
  refine .cons (.sortDF hu hu (by rfl)) ?_
  -- D1: (a : A) -> (b : A) -> Prop : Sort (imax u (imax u 1))
  refine .cons (.forallEDF (.bvar .zeroC) (.forallEDF (.bvar (.succ .zeroC)) (.sortDF trivial trivial (by rfl)))) ?_
  -- D2: Sort v : Sort (succ v)
  refine .cons (.sortDF hv hv (by rfl)) ?_
  -- D3: (a : A) -> B : Sort (imax u v)
  refine .cons (.forallEDF (.bvar (.succ (.succ .zeroC))) (.bvar (.succ .zeroC))) ?_
  -- D4: ∀ a b : A, R a b → Eq.{v} B (f a) (f b) : Sort ...
  refine .cons (u := .imax u (.imax u (.imax .zero .zero)))
    (.forallEDF (.bvar (.succ (.succ (.succ .zeroC))))
      (.forallEDF (.bvar (.succ (.succ (.succ (.succ .zeroC)))))
        (.forallEDF ?_ ?_))) ?_
  · -- R a b : Prop
    let Γrab : List Spec.LocalDecl :=
      .cdecl (.bvar 4) :: .cdecl (.bvar 3) :: .cdecl (.forallE (.bvar 2) (.bvar 1)) ::
      .cdecl (.sort v) :: .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) ::
      .cdecl (.sort u) :: Γ
    have hRa : Revision.Derives t U s Γrab (.app (.bvar 4) (.bvar 1)) (.app (.bvar 4) (.bvar 1))
        (.forallE (.bvar 5) (.sort .zero)) := by
      have hR := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γrab)
        (.succ (.succ (.succ (.succ .zeroC))))
      have ha := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γrab)
        (.succ .zeroC)
      have hR' : Revision.Derives t U s Γrab (.bvar 4) (.bvar 4)
          (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) := by
        simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using hR
      have ha' : Revision.Derives t U s Γrab (.bvar 1) (.bvar 1) (.bvar 5) := by
        simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using ha
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hR' ha'
    have hb := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γrab) .zeroC
    have hb' : Revision.Derives t U s Γrab (.bvar 0) (.bvar 0) (.bvar 5) := by
      simpa [Γrab, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using hb
    simpa [Γrab, Spec.Expr.inst] using Revision.Derives.appDF hRa hb'
  · -- Eq.{v} B (f a) (f b) : Prop
    let Γeq : List Spec.LocalDecl :=
      .cdecl (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)) ::
      .cdecl (.bvar 4) :: .cdecl (.bvar 3) :: .cdecl (.forallE (.bvar 2) (.bvar 1)) ::
      .cdecl (.sort v) :: .cdecl (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) ::
      .cdecl (.sort u) :: Γ
    have hEq0 : Revision.Derives t U s Γeq (.const eqName [v]) (.const eqName [v])
        (canonicalEqType.instL [v]) :=
      .constDF hEqVis (hEqSafe _ hEqVis) hEqWF (by simp [hv]) (by simp [hv]) rfl (.cons (by rfl) .nil)
    have hB : Revision.Derives t U s Γeq (.bvar 4) (.bvar 4) (.sort v) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γeq)
          (.succ (.succ (.succ (.succ .zeroC))))
    have hf : Revision.Derives t U s Γeq (.bvar 3) (.bvar 3) (.forallE (.bvar 6) (.bvar 5)) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γeq)
          (.succ (.succ (.succ .zeroC)))
    have ha : Revision.Derives t U s Γeq (.bvar 2) (.bvar 2) (.bvar 6) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γeq)
          (.succ (.succ .zeroC))
    have hb : Revision.Derives t U s Γeq (.bvar 1) (.bvar 1) (.bvar 6) := by
      simpa [Γeq, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using
        Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γeq)
          (.succ .zeroC)
    have hfa : Revision.Derives t U s Γeq (.app (.bvar 3) (.bvar 2)) (.app (.bvar 3) (.bvar 2)) (.bvar 4) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hf ha
    have hfb : Revision.Derives t U s Γeq (.app (.bvar 3) (.bvar 1)) (.app (.bvar 3) (.bvar 1)) (.bvar 4) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hf hb
    have hEq1 : Revision.Derives t U s Γeq (.app (.const eqName [v]) (.bvar 4)) (.app (.const eqName [v]) (.bvar 4))
        (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
      simpa [canonicalEqType, Spec.Expr.instL, Spec.Expr.inst, Spec.Expr.instVar,
        Spec.Expr.liftN, Spec.Expr.liftN_bvar, VLevel.inst] using
        Revision.Derives.appDF hEq0 hB
    have hEq2 : Revision.Derives t U s Γeq
        (.app (.app (.const eqName [v]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
        (.app (.app (.const eqName [v]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
        (.forallE (.bvar 4) (.sort .zero)) := by
      simpa [Spec.Expr.inst, Spec.Expr.instVar] using Revision.Derives.appDF hEq1 hfa
    simpa [Γeq, Spec.Expr.inst] using Revision.Derives.appDF hEq2 hfb
  -- D5: A : Sort u
  refine .cons (.bvar (.succ (.succ (.succ (.succ .zeroC))))) .nil

/-- **Main Quotient Reduction Soundness Theorem in `Spec.Revision.Derives`**:
whenever `t` is a closed theory with `t.revision.Installed t.env` (where `Eq` is
allowed at `safety`) and `t.equations Spec.quotEqn`, any six well-typed arguments
`(A, R, B, f, p, a)` at well-formed levels `u, v` derive both:
1. the partial-application typing premise of `LiftOfClass`, and
2. `Quot.lift.{u, v} A R B f p (Quot.mk.{u} A R a) ≡ f a : B`.
Holds uniformly across both `Revision.v436` and `Revision.v438` and for arbitrary
local contexts `Γ`. -/
theorem quotient_reduction_derives {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {u v : VLevel} {A R B f p a : Spec.Expr}
    (closed : EnvClosed t.visible t.equations)
    (inst : t.revision.Installed t.env)
    (hEqSafe : EqAllowedAt t s)
    (eqQuot : t.equations quotEqn)
    (hu : u.WF U) (hv : v.WF U)
    (args : QuotLiftArgs t U s Γ u v A R B f p a) :
    Revision.Derives t U s Γ (specLiftPartial u v A R B f p) (specLiftPartial u v A R B f p)
      (specLiftDomain u A R B) ∧
    Revision.Derives t U s Γ (specLiftRedex u v A R B f p a) (.app f a) B := by
  refine ⟨quotLiftPartial_typed inst hu hv args, ?_⟩
  have hExtra : Revision.Derives t U s Γ (quotEqn.lhs.instL [u, v]) (quotEqn.rhs.instL [u, v])
      (quotEqn.type.instL [u, v]) :=
    .extra eqQuot (quotEqn_allowed s) quotEqn_levelWF.1 quotEqn_levelWF.2.1 quotEqn_levelWF.2.2
      (by simp [hu, hv]) rfl
  have hTel := quotTel_domains (Γ := Γ) (s := s) inst hEqSafe hu hv
  let Γtel : List Spec.LocalDecl :=
    (quotTel.map (·.instL [u, v])).reverse.map .cdecl ++ Γ
  have hArgsCtx : QuotLiftArgs t U s Γtel u v
      (.bvar 5) (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0) := {
    hA := by
      have h := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γtel)
        (by
          simp only [Γtel, quotTel, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.map_append,
            Spec.Expr.instL, VLevel.inst]
          exact .succ (.succ (.succ (.succ (.succ .zeroC)))))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hR := by
      have h := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γtel)
        (by
          simp only [Γtel, quotTel, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.map_append,
            Spec.Expr.instL, VLevel.inst]
          exact .succ (.succ (.succ (.succ .zeroC))))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hB := by
      have h := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γtel)
        (by
          simp only [Γtel, quotTel, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.map_append,
            Spec.Expr.instL, VLevel.inst]
          exact .succ (.succ (.succ .zeroC)))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hf := by
      have h := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γtel)
        (by
          simp only [Γtel, quotTel, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.map_append,
            Spec.Expr.instL, VLevel.inst]
          exact .succ (.succ .zeroC))
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    hp := by
      have h := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γtel)
        (by
          simp only [Γtel, quotTel, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.map_append,
            Spec.Expr.instL, VLevel.inst]
          exact .succ .zeroC)
      simpa [specLiftInvType, Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h
    ha := by
      have h := Revision.Derives.bvar (t := t) (U := U) (safety := s) (Γ := Γtel)
        (by
          simp only [Γtel, quotTel, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.map_append,
            Spec.Expr.instL, VLevel.inst]
          exact .zeroC)
      simpa [Spec.Expr.lift, Spec.Expr.liftN, Spec.Expr.liftN_bvar] using h }
  have hLhsBody : Revision.Derives t U s Γtel
      (quotLiftRedex.instL [u, v]) (quotLiftRedex.instL [u, v]) (.bvar 3) := by
    simpa [quotLiftRedex, specLiftRedex, specLiftPartial, specClassApp, Spec.Expr.instL, VLevel.inst] using
      quotLiftRedex_typed inst hu hv hArgsCtx
  have hRhsBody : Revision.Derives t U s Γtel
      (.app (.bvar 2) (.bvar 0)) (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
    simpa [Spec.Expr.inst_lift_self] using Revision.Derives.appDF hArgsCtx.hf hArgsCtx.ha
  have hTelArgs : TelArgs t U s Γ (quotTel.map (·.instL [u, v])) [A, R, B, f, p, a] := by
    simp only [quotTel, List.map_cons, List.map_nil, Spec.Expr.instL, VLevel.inst]
    refine .cons args.hA ?_
    simp only [Spec.Expr.instTel, Spec.Expr.inst, Spec.Expr.instVar]
    refine .cons (by simpa [Spec.Expr.liftN_zero] using args.hR) ?_
    simp only [Spec.Expr.instTel, Spec.Expr.inst]
    refine .cons (by simpa using args.hB) ?_
    simp only [Spec.Expr.instTel, Spec.Expr.inst]
    refine .cons (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_liftN_zero, Spec.Expr.inst_lift_self,
      Spec.Expr.liftN_zero] using args.hf) ?_
    simp only [Spec.Expr.instTel, Spec.Expr.inst]
    refine .cons (by simpa [specLiftInvType, Spec.Expr.inst, Spec.Expr.instVar, inst_liftN_zero,
      Spec.Expr.inst_lift_self, Spec.Expr.liftN_zero] using args.hp) ?_
    simp only [Spec.Expr.instTel]
    exact .cons (by simpa [Spec.Expr.inst, Spec.Expr.instVar, inst_liftN_zero,
      Spec.Expr.inst_lift_self, Spec.Expr.liftN_zero] using args.ha) .nil
  have hOpened := open_lamTel closed hTel hLhsBody hRhsBody
    (by simpa [quotEqn, Spec.Expr.instL_lamTel, Spec.Expr.instL_forallTel, Spec.Expr.instL] using hExtra)
    hTelArgs
  have hLhsEq : (quotLiftRedex.instL [u, v]).substArgs [A, R, B, f, p, a] = specLiftRedex u v A R B f p a := by
    rw [← Spec.Expr.liftN_zero (quotLiftRedex.instL [u, v]) [A, R, B, f, p, a].length,
      ← Spec.Expr.substAll_eq_substArgs [A, R, B, f, p, a] 0]
    simpa [List.reverse_cons, List.reverse_nil] using quotLiftRedex_substAll u v A R B f p a
  have hRhsEq : (Spec.Expr.app (.bvar 2) (.bvar 0)).substArgs [A, R, B, f, p, a] = .app f a := by
    rw [← Spec.Expr.liftN_zero (.app (.bvar 2) (.bvar 0)) [A, R, B, f, p, a].length,
      ← Spec.Expr.substAll_eq_substArgs [A, R, B, f, p, a] 0]
    simpa [List.reverse_cons, List.reverse_nil, Spec.Expr.instL] using quotRhsBody_substAll u v A R B f p a
  have hTyEq : (Spec.Expr.bvar 3).substArgs [A, R, B, f, p, a] = B := by
    rw [← Spec.Expr.liftN_zero (.bvar 3) [A, R, B, f, p, a].length,
      ← Spec.Expr.substAll_eq_substArgs [A, R, B, f, p, a] 0]
    simpa [List.reverse_cons, List.reverse_nil, Spec.Expr.instL] using quotTypeBody_substAll u v A R B f p a
  rw [hLhsEq, hRhsEq, hTyEq] at hOpened
  exact hOpened

/-- **Both-edition instantiation (`Revision.v438`)**: after `Step.quotient` installs
`addQuotient t` on any valid `.v438` theory `t`, `Spec.quotEqn` is authorized and
`quotient_reduction_derives` holds. -/
theorem addQuotient_reduces {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {u v : VLevel} {A R B f p a : Spec.Expr}
    (ok : t.Valid) (ready : t.revision.Ready t.env)
    (hEqSafe : EqAllowedAt (Revision.addQuotient t) s)
    (checked : Revision.Theory.LawChecked (Revision.quotientSignature t) .quotient quotEqn)
    (hu : u.WF U) (hv : v.WF U)
    (args : QuotLiftArgs (Revision.addQuotient t) U s Γ u v A R B f p a) :
    Revision.Derives (Revision.addQuotient t) U s Γ (specLiftRedex u v A R B f p a) (.app f a) B := by
  have hValid : (Revision.addQuotient t).Valid :=
    (Revision.quotientValid ok ready).register (by simpa using checked)
  have hInst : (Revision.addQuotient t).revision.Installed (Revision.addQuotient t).env :=
    ready.installed
  have hEq : (Revision.addQuotient t).equations quotEqn :=
    ⟨.quotient, .inr ⟨rfl, List.mem_cons_self⟩, ok.revision, hInst, rfl⟩
  exact (quotient_reduction_derives hValid.hidden hInst hEqSafe hEq hu hv args).2

/-- **Both-edition instantiation (`Revision.v436`)**: after `Ready.legacy_step` installs
`Revision.install .v436 E` with `fun df => eqs df ∨ df = quotEqn`, `Spec.quotEqn` is
authorized and `quotient_reduction_derives` holds. -/
theorem legacy_quotient_reduces {pg : ProjGuardPolicy} {E : Spec.Env} {eqs : Spec.Equation → Prop}
    {U : Nat} {s : DefinitionSafety} {Γ : List Spec.LocalDecl} {u v : VLevel}
    {A R B f p a : Spec.Expr}
    (closed : EnvClosed E eqs) (ready : Revision.Ready .v436 E)
    (hEqSafe : EqAllowedAt
      (Revision.Theory.legacy pg (Revision.install .v436 E) (fun df => eqs df ∨ df = quotEqn)) s)
    (hu : u.WF U) (hv : v.WF U)
    (args : QuotLiftArgs
      (Revision.Theory.legacy pg (Revision.install .v436 E) (fun df => eqs df ∨ df = quotEqn))
      U s Γ u v A R B f p a) :
    Revision.Derives
      (Revision.Theory.legacy pg (Revision.install .v436 E) (fun df => eqs df ∨ df = quotEqn))
      U s Γ (specLiftRedex u v A R B f p a) (.app f a) B := by
  let t := Revision.Theory.legacy pg (Revision.install .v436 E) (fun df => eqs df ∨ df = quotEqn)
  have hClosed : EnvClosed t.visible t.equations := by
    change EnvClosed (Revision.install .v436 E) t.equations
    rw [Revision.Theory.legacy_equations]
    exact Revision.installed_closed .v436 E closed
  have hInst : t.revision.Installed t.env := ready.installed
  have hEq : t.equations quotEqn := ⟨.legacy, ⟨rfl, .inr rfl⟩, rfl⟩
  exact (quotient_reduction_derives hClosed hInst hEqSafe hEq hu hv args).2

/-! ## Exact spine-inversion boundary for `LiftOfClass` -/

/-- The exact application-spine inversion obligation separating `LiftOfClass`'s
single bundled partial-application premise
`Quot.lift A R B f p ≡ Quot.lift A R B f p : Π (_ : Quot A R), B`
from the six typed telescope arguments required to apply closed `Spec.quotEqn`. -/
def LiftSpineInversion (t : Revision.Theory) (U : Nat) (s : DefinitionSafety)
    (Γ : List Spec.LocalDecl) (u v : VLevel) (A R B f p : Spec.Expr) : Prop :=
  Revision.Derives t U s Γ (specLiftPartial u v A R B f p) (specLiftPartial u v A R B f p)
    (specLiftDomain u A R B) →
    u.WF U ∧ v.WF U ∧
    Revision.Derives t U s Γ A A (.sort u) ∧
    Revision.Derives t U s Γ R R (.forallE A (.forallE A.lift (.sort .zero))) ∧
    Revision.Derives t U s Γ B B (.sort v) ∧
    Revision.Derives t U s Γ f f (.forallE A B.lift) ∧
    Revision.Derives t U s Γ p p (specLiftInvType v A R B f)

/-- Given `LiftSpineInversion`, `LiftOfClass`'s two equality premises directly
justify `Quot.lift A R B f p (Quot.mk A R a) ≡ f a : B` in `Spec.Revision.Derives`. -/
theorem liftOfClass_of_spine_inversion {t : Revision.Theory} {U : Nat} {s : DefinitionSafety}
    {Γ : List Spec.LocalDecl} {u v : VLevel} {A R B f p a : Spec.Expr}
    (closed : EnvClosed t.visible t.equations)
    (inst : t.revision.Installed t.env)
    (hEqSafe : EqAllowedAt t s)
    (eqQuot : t.equations quotEqn)
    (inv : LiftSpineInversion t U s Γ u v A R B f p)
    (ha : Revision.Derives t U s Γ a a A)
    (hLift : Revision.Derives t U s Γ (specLiftPartial u v A R B f p) (specLiftPartial u v A R B f p)
      (specLiftDomain u A R B)) :
    Revision.Derives t U s Γ (specLiftRedex u v A R B f p a) (.app f a) B := by
  obtain ⟨hu, hv, hA, hR, hB, hf, hp⟩ := inv hLift
  exact (quotient_reduction_derives closed inst hEqSafe eqQuot hu hv ⟨hA, hR, hB, hf, hp, ha⟩).2

end RevisionBridge

/-! ## Separating controls -/

section Controls

/-- 1. **Pre-registration / constants-only separation**: installing the four
quotient constants in `quotientSignature t` does NOT authorize `Spec.quotEqn`
before `.quotient` registration.
2. **Disabled origin separation**: registering `quotEqn` under `Origin.quotient`
on `.v436`, or on `.v438` without `Installed`, does NOT enable `quotEqn`.
3. **Ordinary-library obstruction**: `LiftOfClass` is obstructed by
`ConstantInformation.obstructed`, so it cannot fire in an ordinary library.
4. **Redex / non-redex syntactic separation**: `specLiftRedex` cannot match a
bare variable argument or a wrong-constructor (`Eq.refl`) argument. -/
theorem controls {t : Revision.Theory} (ok : t.Valid) (noPrior : ¬ t.equations quotEqn)
    (pg : ProjGuardPolicy) (E : Spec.Env) (u v : VLevel) (A R B f p a : Spec.Expr) :
    (¬ (Revision.quotientSignature t).equations quotEqn) ∧
    (¬ (Revision.Theory.legacy pg E (fun _ => False)).enabled quotEqn .quotient) ∧
    (∀ (tUninst : Revision.Theory), tUninst.revision = .v438 → ¬ tUninst.revision.Installed tUninst.env →
      ¬ tUninst.enabled quotEqn .quotient) ∧
    (ConstantInformation.obstructed (evaluated% (codeOf "LiftOfClass")) = true) ∧
    (specLiftRedex u v A R B f p a ≠ .app (specLiftPartial u v A R B f p) a) ∧
    (specLiftRedex u v A R B f p a ≠ .app (specLiftPartial u v A R B f p) (.app (.app (.const eqReflName [u]) A) a)) := by
  refine ⟨?_, ?_, ?_, by kernel_reflexivity, ?_, ?_⟩
  · rintro ⟨o, reg, _⟩
    exact noPrior ⟨o, reg, ok.active reg⟩
  · intro h
    cases h.1
  · intro tUninst _ hNotInst hEn
    exact hNotInst hEn.2.1
  · intro eq
    injection eq with _ h
    have hs := congrArg sizeOf h
    simp [specClassApp] at hs
  · intro eq
    simp [specLiftRedex, specClassApp, quotMkName, eqReflName] at eq

end Controls

end QuotientReduction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
