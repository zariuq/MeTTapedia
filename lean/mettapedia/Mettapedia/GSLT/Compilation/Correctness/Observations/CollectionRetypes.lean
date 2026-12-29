module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.PathImages
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ChangesOfDisplay
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.SigmaConversionBoundary
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Sharp boundary of `Program.Retypes` for collection-bearing GSLT theories

This module characterizes exactly when `IndCompiler.Contextual.Program.Retypes`
holds and when it fails in the presence of collection displays (`HashBag`,
`HashSet`, `Vec`) and carrier algebras (`algebra?`).

## Main results

1. **Exact characterization of unrestricted `Program.Retypes`**
   (`retypes_iff_related_eq_conv_on_typed`):
   Because `ParameterizedPiSigmaId` includes primitive intensional identity types
   `Tm.id A x y` and `Tm.refl x` under empty root computation, unrestricted
   `P.Retypes` holds if and only if `Motion.Display.Related P.root` collapses to
   definitional conversion `Conv` on all well-typed pairs of terms at every type.
2. **Universal negative boundary**:
   - Any program declaring standard `HashBag` profiles fails `P.Retypes`
     (`not_retypes_of_hashBag`).
   - Any program declaring standard `HashSet` profiles fails `P.Retypes`
     (`not_retypes_of_hashSet`).
   - Any program with a non-convertible well-typed carrier algebra reduction
     fails `P.Retypes` (`not_retypes_of_carrier_collapse`).
3. **Sharp unrestricted positive boundary for `Vec`-only plain theories**
   (`retypes_of_plain_noBagSet`):
   Strictly generalizing `PathImages.retypes_of_plain`, every plain program
   (`plainTerms P.root`) without `HashBag` or `HashSet` literal constructors
   satisfies unrestricted `P.Retypes` — including theories with `Vec`.
4. **Sharp fragment-scoped positive boundary for plain `HashBag`/`HashSet`
   theories**:
   - `BagSetLitFree` and `BagSetFreeNormalizable` (terms convertible under pure
     `Tower.rules` computation to a term free of `HashBag`/`HashSet` literal
     constructors, while permitting `HashBag`/`HashSet`/`Vec` type formers and
     `Vec` literals).
   - One-sided display collapse (`related_to_conv_of_bagSetFreeNormalizable`):
     on any plain theory, if `Related T x y` and `BagSetFreeNormalizable x`,
     then `Conv x y` and `BagSetFreeNormalizable y`.
   - Fragment-scoped retyping (`RetypesOn P BagSetFreeNormalizable`,
     `retypesOn_bagSetFreeNormalizable`, `exchange_of_bagSetFreeNormalizable`)
     and full recovery of downstream display theorems without global `P.Retypes`:
     `displayGraph_equiv_iff_sourceEquiv_of_bagSetFreeNormalizable`,
     `alternatives_around_of_bagSetFreeNormalizable`, and
     `steady_display_of_bagSetFreeNormalizable`.
5. **Concrete compiled controls**:
   - On all five `Controls.FlatGrowth` programs (`baseProgram`, `idleProgram`,
     `sharedProgram`, `looseProgram`, `looseIdleProgram`):
     * `¬ (prog v).Retypes`, witnessed both in the empty context `.nil` (by
       independent `HashSet` and `HashBag` identity-type counterexamples) and by
       an `Id`-free open-context dependent-family counterexample
       (`F : HashBag(T) → Type_0`);
     * positive `RetypesOn (prog v) BagSetFreeNormalizable`, `displayGraph`
       collapse on every authored sort fiber (`T`, `HashBag(T)`, `HashSet(T)`,
       `Vec(T)`), and a concrete collection-bearing type-redex retyping witness.
   - `VecControls.plainProgram`: a compiled `Vec`-bearing plain program satisfying
     global `P.Retypes` (outside `PathImages.retypes_of_plain`).
   - `VecControls.unitAlgebraProgram`: a compiled `Vec`-only program with a carrier
     unit algebra failing both global `P.Retypes` and
     `RetypesOn _ BagSetFreeNormalizable`, showing `plainTerms` is necessary even
     on `BagSetLitFree` types.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Observations.CollectionRetypes

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.ConversionCoherence
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.AlgebraicParallel
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.EmptyRootConversion
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
open Mettapedia.GSLT.Compilation.Correctness.Observations.ConservativeGrowth
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Motion (Query Endpoint AtPoint)
open Motion.Display (Related plainTerms compared)
open ConstructorNames (collTy collLit collNil collCons collTyName collNilName collConsName collOf?)
open ConstantExpansion (constantNames expand)
open Relation (EqvGen ReflTransGen)

/-! ## Section 1: Empty-root `Id` conversion boundary, `refl`/`var` generation, and normal forms -/

section EmptyRootBoundary

variable {Head : Type} {R : Rules Head} {n : Nat}

private theorem stepStar_to_conv {x y : Tm Head n} (h : StepStar R x y) :
    Conv R.headEq x y R.computation := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact .trans _ _ _ ih (.rel _ _ step)

private theorem id_step_decomp (empty : R.computation = RootComputation.empty)
    {A a b t : Tm Head n} (step : Step R.headEq (.id A a b) t R.computation) :
    ∃ A' a' b', t = .id A' a' b' ∧ StepStar R A A' ∧ StepStar R a a' ∧ StepStar R b b' := by
  cases step with
  | root eq => rw [empty] at eq; exact eq.elim
  | congIdTy h => exact ⟨_, _, _, rfl, .tail .refl h, .refl, .refl⟩
  | congIdLeft h => exact ⟨_, _, _, rfl, .refl, .tail .refl h, .refl⟩
  | congIdRight h => exact ⟨_, _, _, rfl, .refl, .refl, .tail .refl h⟩

theorem id_stepStar_decomp (empty : R.computation = RootComputation.empty)
    {A a b t : Tm Head n} (steps : StepStar R (.id A a b) t) :
    ∃ A' a' b', t = .id A' a' b' ∧ StepStar R A A' ∧ StepStar R a a' ∧ StepStar R b b' := by
  induction steps with
  | refl => exact ⟨_, _, _, rfl, .refl, .refl, .refl⟩
  | tail _ final ih =>
    obtain ⟨A', a', b', rfl, hA, ha, hb⟩ := ih
    obtain ⟨A'', a'', b'', rfl, hA', ha', hb'⟩ := id_step_decomp empty final
    exact ⟨_, _, _, rfl, hA.trans hA', ha.trans ha', hb.trans hb'⟩

private theorem head_stepStar_shape (empty : R.computation = RootComputation.empty)
    {h : Head} {t : Tm Head n} (steps : StepStar R (.head h) t) :
    ∃ h', t = .head h' := by
  induction steps with
  | refl => exact ⟨h, rfl⟩
  | tail _ final ih =>
    obtain ⟨h', rfl⟩ := ih
    cases final with
    | head _ => exact ⟨_, rfl⟩
    | root eq => rw [empty] at eq; exact eq.elim

/-- Identity types are separated from universe heads under empty root computation. -/
theorem not_conv_id_head (empty : R.computation = RootComputation.empty)
    (sym : Std.Symm R.headEq) {A a b : Tm Head n} {h : Head} :
    ¬ Conv R.headEq (.id A a b) (.head h) R.computation := by
  intro hconv
  obtain ⟨w, hleft, hright⟩ := EmptyRootConversion.churchRosser R empty sym hconv
  obtain ⟨_, _, _, hw1, _, _, _⟩ := id_stepStar_decomp empty hleft
  obtain ⟨_, hw2⟩ := head_stepStar_shape empty hright
  cases hw1.symm.trans hw2

/-- Identity conversion is componentwise injective under empty root computation. -/
theorem id_components_of_conv (empty : R.computation = RootComputation.empty)
    (sym : Std.Symm R.headEq) {A₁ a₁ b₁ A₂ a₂ b₂ : Tm Head n}
    (hconv : Conv R.headEq (.id A₁ a₁ b₁) (.id A₂ a₂ b₂) R.computation) :
    Conv R.headEq A₁ A₂ R.computation ∧
    Conv R.headEq a₁ a₂ R.computation ∧
    Conv R.headEq b₁ b₂ R.computation := by
  obtain ⟨w, hleft, hright⟩ := EmptyRootConversion.churchRosser R empty sym hconv
  obtain ⟨A', a', b', hw1, hA1, ha1, hb1⟩ := id_stepStar_decomp empty hleft
  obtain ⟨A'', a'', b'', hw2, hA2, ha2, hb2⟩ := id_stepStar_decomp empty hright
  obtain ⟨rfl, rfl, rfl⟩ := Tm.id.inj (hw1.symm.trans hw2)
  exact ⟨.trans _ _ _ (stepStar_to_conv hA1) (.symm _ _ (stepStar_to_conv hA2)),
    .trans _ _ _ (stepStar_to_conv ha1) (.symm _ _ (stepStar_to_conv ha2)),
    .trans _ _ _ (stepStar_to_conv hb1) (.symm _ _ (stepStar_to_conv hb2))⟩

private theorem refl_typing_generation_aux {Γ : Ctx Head n} {t T : Tm Head n}
    (ht : FormationSensitive.Typing R Γ t T) :
    ∀ {x : Tm Head n}, t = .refl x →
      ∃ A, FormationSensitive.Typing R Γ x A ∧ TypeAdjustment R (.id A x x) T := by
  induction ht with
  | reflIntro hx _ =>
    intro x eq
    cases eq
    exact ⟨_, hx, .refl _⟩
  | cumul _ hord ih =>
    intro x eq
    obtain ⟨A, hx, hadj⟩ := ih eq
    exact ⟨A, hx, .trans hadj (.cumulative hord)⟩
  | conv _ _ _ hconv ih _ =>
    intro x eq
    obtain ⟨A, hx, hadj⟩ := ih eq
    exact ⟨A, hx, .trans hadj (.conversion hconv)⟩
  | _ => intro _ eq; cases eq

/-- Generation for `Tm.refl` under formation-sensitive typing. -/
theorem refl_typing_generation {Γ : Ctx Head n} {x T : Tm Head n}
    (ht : FormationSensitive.Typing R Γ (.refl x) T) :
    ∃ A, FormationSensitive.Typing R Γ x A ∧ TypeAdjustment R (.id A x x) T :=
  refl_typing_generation_aux ht rfl

/-- Typing `refl x : Id A y z` under empty root computation forces `x` to be
convertible to both `y` and `z`. -/
theorem refl_id_conv_endpoints (empty : R.computation = RootComputation.empty)
    (sym : Std.Symm R.headEq) {Γ : Ctx Head n} {A x y z : Tm Head n}
    (ht : FormationSensitive.Typing R Γ (.refl x) (.id A y z)) :
    Conv R.headEq x y R.computation ∧ Conv R.headEq x z R.computation := by
  obtain ⟨A', _, hadj⟩ := refl_typing_generation ht
  have hconv := hadj.toConvOfSourceDisjointHeads (fun _ => not_conv_id_head empty sym)
  exact (id_components_of_conv empty sym hconv).2

private theorem var_typing_generation_aux {Γ : Ctx Head n} {t T : Tm Head n}
    (ht : FormationSensitive.Typing R Γ t T) :
    ∀ {i : Fin n}, t = .var i → TypeAdjustment R (Ctx.lookup Γ i) T := by
  induction ht with
  | var j =>
    intro i eq
    cases eq
    exact .refl _
  | cumul _ hord ih =>
    intro i eq
    exact .trans (ih eq) (.cumulative hord)
  | conv _ _ _ hconv ih _ =>
    intro i eq
    exact .trans (ih eq) (.conversion hconv)
  | _ => intro _ eq; cases eq

/-- Generation for variables under formation-sensitive typing. -/
theorem var_typing_generation {Γ : Ctx Head n} {i : Fin n} {T : Tm Head n}
    (ht : FormationSensitive.Typing R Γ (.var i) T) :
    TypeAdjustment R (Ctx.lookup Γ i) T :=
  var_typing_generation_aux ht rfl

/-- A term is in `NormalForm` for `Tower.rules` if it admits no one-step
`StepCore` reduction. -/
def NormalForm {n : Nat} (t : Term n) : Prop :=
  ∀ t', ¬ StepCore Tower.rules.computation Tower.rules.headEq t t'

theorem normalForm_stepStar_eq {n : Nat} {t u : Term n}
    (ht : NormalForm t) (h : StepStar Tower.rules t u) : u = t := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact False.elim (ht _ (ih ▸ step))

/-- Convertible normal forms under `Tower.rules` are syntactically identical. -/
theorem normalForm_conv_eq {n : Nat} {x y : Term n}
    (hx : NormalForm x) (hy : NormalForm y)
    (hconv : Conv Tower.rules.headEq x y Tower.rules.computation) : x = y := by
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  exact (normalForm_stepStar_eq hx hl).symm.trans (normalForm_stepStar_eq hy hr)

/-- A non-head normal form is never convertible to any universe/ground head. -/
theorem normalForm_not_conv_head {n : Nat} {x : Term n} {h : Tower.Head}
    (hx : NormalForm x) (hnh : ∀ h', x ≠ .head h') :
    ¬ Conv Tower.rules.headEq x (.head h) Tower.rules.computation := by
  intro hconv
  obtain ⟨w, hl, hr⟩ := EmptyRootConversion.churchRosser Tower.rules rfl LevelTower.headEq_symmetric hconv
  have hwx := normalForm_stepStar_eq hx hl
  obtain ⟨h', hwh⟩ := head_stepStar_shape (R := Tower.rules) rfl hr
  exact hnh h' (hwx.symm.trans hwh)

theorem normalForm_var {n : Nat} (i : Fin n) : NormalForm (.var i) := by
  intro t' h; cases h with | root e => exact e.elim

theorem normalForm_const {n : Nat} (c : DeclName) : NormalForm (n := n) (.const c) := by
  intro t' h; cases h with | root e => exact e.elim

theorem normalForm_app {n : Nat} {f a : Term n}
    (hf : NormalForm f) (ha : NormalForm a) (hnl : ∀ b, f ≠ .lam b) :
    NormalForm (.app f a) := by
  intro t' h
  cases h with
  | betaPi b _ => exact hnl b rfl
  | congAppFun h' => exact hf _ h'
  | congAppArg h' => exact ha _ h'
  | root e => exact e.elim

theorem normalForm_collLit {n : Nat} (k : CollType) {a : Term n} {xs : List (Term n)}
    (ha : NormalForm a) (hxs : ∀ x ∈ xs, NormalForm x) :
    NormalForm (collLit k a xs) := by
  induction xs with
  | nil =>
    exact normalForm_app (normalForm_const (collNilName k)) ha (fun _ h => nomatch h)
  | cons x xs ih =>
    have hx := hxs x List.mem_cons_self
    have hrest := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have h1 := normalForm_app (normalForm_const (collConsName k)) ha (fun _ h => nomatch h)
    have h2 := normalForm_app h1 hx (fun _ h => nomatch h)
    exact normalForm_app h2 hrest (fun _ h => nomatch h)

end EmptyRootBoundary

/-! ## Section 2: Exact characterization of unrestricted `Program.Retypes` and negative boundary -/

section Characterization

/-- Display equivalence propagates into the diagonal of an identity type via
β-expansion `(λ z. Id A z z) x` and `(λ z. Id A z z) y`. -/
theorem related_id_diag {T : Motion.Theory} {n : Nat} (A : Term n) {x y : Term n}
    (hrel : Related T x y) :
    Related T (.id A x x) (.id A y y) := by
  let F : Term n := .lam (.id (rename wk A) (.var 0) (.var 0))
  have hbeta (z : Term n) :
      Conv Tower.rules.headEq (.app F z) (.id A z z) Tower.rules.computation := by
    have hstep := StepCore.betaPi (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (.id (rename wk A) (.var 0) (.var 0)) z
    have heq : inst0 z (.id (rename wk A) (.var 0) (.var 0)) = .id A z z := by
      change Tm.id (inst0 z (rename wk A)) (inst0 z (.var 0)) (inst0 z (.var 0)) = _
      rw [inst0_rename_wk, inst0_var_zero]
    rw [heq] at hstep
    exact .rel _ _ hstep
  exact .trans (.symm (.computation (hbeta x)))
    (.trans (.app (.same F) hrel) (.computation (hbeta y)))

/-- Any pair of well-typed terms of a common type that are display-related yet
not convertible refutes unrestricted `P.Retypes`. -/
theorem not_retypes_of_related_nonconvertible {P : Program} {n : Nat} {Γ : Context n}
    {A x y : Term n}
    (hΓ : FormationSensitive.ContextFormation (rules P.root.entry) Γ)
    (hx : FormationSensitive.Typing (rules P.root.entry) Γ x A)
    (hy : FormationSensitive.Typing (rules P.root.entry) Γ y A)
    (hrel : Related P.root x y)
    (hnc : ¬ Conv Tower.rules.headEq x y Tower.rules.computation) :
    ¬ P.Retypes := by
  intro hretypes
  obtain ⟨u, hu, hA⟩ := hx.regularity (DependentFormation.regular P.root.entry.registration) hΓ
  have hIdX : FormationSensitive.Typing (rules P.root.entry) Γ (.id A x x) (.head u) :=
    .idForm hA hu hx hx
  have hIdY : FormationSensitive.Typing (rules P.root.entry) Γ (.id A y y) (.head u) :=
    .idForm hA hu hy hy
  have ha : AtPoint P.root ⟨n, Γ, [], ⟨.id A x x, .refl x⟩⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc hΓ hIdX hu, ⟨hΓ, .reflIntro hx⟩⟩
  have hb : AtPoint P.root ⟨n, Γ, [], ⟨.id A y y, .refl y⟩⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc hΓ hIdY hu, ⟨hΓ, .reflIntro hy⟩⟩
  obtain ⟨fuel, hcomp⟩ := Motion.Display.related_iff.mp (related_id_diag (T := P.root) A hrel)
  have hret : AtPoint P.root ⟨n, Γ, [], ⟨.id A y y, .refl x⟩⟩ := hretypes ha hb hcomp
  have htyped : FormationSensitive.Typing (rules P.root.entry) Γ (.refl x) (.id A y y) :=
    (IndCompiler.Contextual.formed_iff.mp hret).2.2.typing
  have hconv := (refl_id_conv_endpoints (R := rules P.root.entry) rfl
    LevelTower.headEq_symmetric htyped).1
  exact hnc hconv

/-- **Exact characterization of unrestricted `Program.Retypes`:**
a contextual program satisfies `P.Retypes` if and only if `Motion.Display.Related P.root`
collapses to definitional conversion `Conv` on all well-typed pairs of terms of
every common type. -/
theorem retypes_iff_related_eq_conv_on_typed (P : Program) :
    P.Retypes ↔
      ∀ {n : Nat} {Γ : Context n} {A x y : Term n},
        FormationSensitive.ContextFormation (rules P.root.entry) Γ →
        FormationSensitive.Typing (rules P.root.entry) Γ x A →
        FormationSensitive.Typing (rules P.root.entry) Γ y A →
        Related P.root x y →
        Conv Tower.rules.headEq x y Tower.rules.computation := by
  constructor
  · intro hretypes n Γ A x y hΓ hx hy hrel
    by_contra hnc
    exact not_retypes_of_related_nonconvertible hΓ hx hy hrel hnc hretypes
  · intro hcollapse
    refine Program.retypes_of_conversion ?_
    intro n Γ hs ks a b fuel one two same
    obtain ⟨⟨hrel⟩, _⟩ := Option.isSome_iff_exists.mp same
    have haJ := (IndCompiler.Contextual.formed_iff.mp one).2.2
    have hbJ := (IndCompiler.Contextual.formed_iff.mp two).2.2
    obtain ⟨u₁, hu₁, ha_ty⟩ := haJ.regularity (DependentFormation.regular P.root.entry.registration)
    obtain ⟨u₂, hu₂, hb_ty⟩ := hbJ.regularity (DependentFormation.regular P.root.entry.registration)
    cases hu₁ with
    | sort l₁ =>
      cases hu₂ with
      | sort l₂ =>
        have hle₁ : (rules P.root.entry).cumulative (.sort l₁) (.sort (.max l₁ l₂)) :=
          fun v => by simp only [Mettapedia.TypeTheory.UniverseLevel.LevelExpr.eval]; exact le_max_left _ _
        have hle₂ : (rules P.root.entry).cumulative (.sort l₂) (.sort (.max l₁ l₂)) :=
          fun v => by simp only [Mettapedia.TypeTheory.UniverseLevel.LevelExpr.eval]; exact le_max_right _ _
        exact hcollapse haJ.context (ha_ty.typing.cumul hle₁) (hb_ty.typing.cumul hle₂) hrel

/-- A program declares the standard collection type, nil, and cons profiles for `k`. -/
def HasStandardColl (P : Program) (k : CollType) : Prop :=
  (rules P.root.entry).constantType (collTyName k) =
    some (.pi (.head (.sort Tower.zero)) (.head (.sort Tower.zero))) ∧
  (rules P.root.entry).constantType (collNilName k) =
    some (.pi (.head (.sort Tower.zero)) (collTy k (.var 0))) ∧
  (rules P.root.entry).constantType (collConsName k) =
    some (.pi (.head (.sort Tower.zero))
      (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2)))))

private theorem typing_collTyName_of_standard {P : Program} {k : CollType}
    (hc : HasStandardColl P k) :
    FormationSensitive.Typing (rules P.root.entry) .nil (.const (collTyName k))
      (.pi (.head (.sort Tower.zero)) (.head (.sort Tower.zero))) :=
  .const hc.1
    (.piForm (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

private theorem typing_collNilName_of_standard {P : Program} {k : CollType}
    (hc : HasStandardColl P k) :
    FormationSensitive.Typing (rules P.root.entry) .nil (.const (collNilName k))
      (.pi (.head (.sort Tower.zero)) (collTy k (.var 0))) := by
  have hty := typing_collTyName_of_standard hc
  have hbody : FormationSensitive.Typing (rules P.root.entry)
      (.snoc .nil (.head (.sort Tower.zero))) (collTy k (.var 0)) (.head (.sort Tower.zero)) :=
    .appElim hty.weaken (.var 0)
  exact .const hc.2.1
    (.piForm (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      hbody (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

private theorem typing_collConsName_of_standard {P : Program} {k : CollType}
    (hc : HasStandardColl P k) :
    FormationSensitive.Typing (rules P.root.entry) .nil (.const (collConsName k))
      (.pi (.head (.sort Tower.zero))
        (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2))))) := by
  let R := rules P.root.entry
  have hty := typing_collTyName_of_standard hc
  have hc1 : FormationSensitive.Typing R (.snoc .nil (.head (.sort Tower.zero)))
      (collTy k (.var 0)) (.head (.sort Tower.zero)) :=
    .appElim hty.weaken (.var 0)
  have hc2 : FormationSensitive.Typing R
      (.snoc (.snoc .nil (.head (.sort Tower.zero))) (.var 0))
      (collTy k (.var 1)) (.head (.sort Tower.zero)) := hc1.weaken
  have hc3 : FormationSensitive.Typing R
      (.snoc (.snoc (.snoc .nil (.head (.sort Tower.zero))) (.var 0)) (collTy k (.var 1)))
      (collTy k (.var 2)) (.head (.sort Tower.zero)) := hc2.weaken
  have hpi3 : FormationSensitive.Typing R
      (.snoc (.snoc .nil (.head (.sort Tower.zero))) (.var 0))
      (.pi (collTy k (.var 1)) (collTy k (.var 2)))
      (.head (.sort (.max Tower.zero Tower.zero))) :=
    .piForm hc2 (LevelTower.IsUniverse.sort _) hc3 (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hpi2 : FormationSensitive.Typing R (.snoc .nil (.head (.sort Tower.zero)))
      (.pi (.var 0) (.pi (collTy k (.var 1)) (collTy k (.var 2))))
      (.head (.sort (.max Tower.zero (.max Tower.zero Tower.zero)))) :=
    .piForm (.var 0) (LevelTower.IsUniverse.sort _) hpi3 (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  exact .const hc.2.2
    (.piForm (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      hpi2 (LevelTower.IsUniverse.sort _) (LevelTower.Join.sorts _ _))
    (LevelTower.IsUniverse.sort _)

/-- Every program declaring the standard `HashBag` profiles fails unrestricted `P.Retypes`. -/
theorem not_retypes_of_hashBag {P : Program} (hc : HasStandardColl P .hashBag) :
    ¬ P.Retypes := by
  let R := rules P.root.entry
  let Γ₁ : Context 1 := .snoc .nil (.head (.sort Tower.zero))
  let Γ₂ : Context 2 := .snoc Γ₁ (.var 0)
  let Γ₃ : Context 3 := .snoc Γ₂ (.var 1)
  have hΓ₁ : FormationSensitive.ContextFormation R Γ₁ :=
    .snoc .nil (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
  have hΓ₂ : FormationSensitive.ContextFormation R Γ₂ :=
    .snoc hΓ₁ (.var 0) (LevelTower.IsUniverse.sort _)
  have hΓ₃ : FormationSensitive.ContextFormation R Γ₃ :=
    .snoc hΓ₂ (.var 1) (LevelTower.IsUniverse.sort _)
  have hA : FormationSensitive.Typing R Γ₃ (.var 2) (.head (.sort Tower.zero)) := .var 2
  have hx : FormationSensitive.Typing R Γ₃ (.var 1) (.var 2) := .var 1
  have hy : FormationSensitive.Typing R Γ₃ (.var 0) (.var 2) := .var 0
  have hNilName : FormationSensitive.Typing R Γ₃ (.const (collNilName .hashBag))
      (.pi (.head (.sort Tower.zero)) (collTy .hashBag (.var 0))) :=
    ((typing_collNilName_of_standard hc).weaken.weaken).weaken
  have hConsName : FormationSensitive.Typing R Γ₃ (.const (collConsName .hashBag))
      (.pi (.head (.sort Tower.zero))
        (.pi (.var 0) (.pi (collTy .hashBag (.var 1)) (collTy .hashBag (.var 2))))) :=
    ((typing_collConsName_of_standard hc).weaken.weaken).weaken
  have hNil : FormationSensitive.Typing R Γ₃ (collNil .hashBag (.var 2))
      (collTy .hashBag (.var 2)) :=
    .appElim hNilName hA
  have hConsAtA : FormationSensitive.Typing R Γ₃ (.app (.const (collConsName .hashBag)) (.var 2))
      (.pi (.var 2) (.pi (collTy .hashBag (.var 3)) (collTy .hashBag (.var 4)))) :=
    .appElim hConsName hA
  have hCons {e rest : Term 3}
      (he : FormationSensitive.Typing R Γ₃ e (.var 2))
      (hrest : FormationSensitive.Typing R Γ₃ rest (collTy .hashBag (.var 2))) :
      FormationSensitive.Typing R Γ₃ (collCons .hashBag (.var 2) e rest)
        (collTy .hashBag (.var 2)) :=
    .appElim (.appElim hConsAtA he) hrest
  let b₁ : Term 3 := collLit .hashBag (.var 2) [.var 1, .var 0]
  let b₂ : Term 3 := collLit .hashBag (.var 2) [.var 0, .var 1]
  have hb₁ : FormationSensitive.Typing R Γ₃ b₁ (collTy .hashBag (.var 2)) :=
    hCons hx (hCons hy hNil)
  have hb₂ : FormationSensitive.Typing R Γ₃ b₂ (collTy .hashBag (.var 2)) :=
    hCons hy (hCons hx hNil)
  have hrel : Related P.root b₁ b₂ :=
    .bag (.var 2) (List.Perm.swap (.var 0 : Term 3) (.var 1 : Term 3) [])
  have hnf₁ : NormalForm b₁ := normalForm_collLit .hashBag (normalForm_var 2)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> exact normalForm_var _)
  have hnf₂ : NormalForm b₂ := normalForm_collLit .hashBag (normalForm_var 2)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> exact normalForm_var _)
  have hnc : ¬ Conv Tower.rules.headEq b₁ b₂ Tower.rules.computation := by
    intro hconv
    have heq := normalForm_conv_eq hnf₁ hnf₂ hconv
    simp [b₁, b₂, collLit, collCons, collNil] at heq
  exact not_retypes_of_related_nonconvertible hΓ₃ hb₁ hb₂ hrel hnc

/-- Every program declaring the standard `HashSet` profiles fails unrestricted `P.Retypes`. -/
theorem not_retypes_of_hashSet {P : Program} (hc : HasStandardColl P .hashSet) :
    ¬ P.Retypes := by
  let R := rules P.root.entry
  let Γ₁ : Context 1 := .snoc .nil (.head (.sort Tower.zero))
  let Γ₂ : Context 2 := .snoc Γ₁ (.var 0)
  have hΓ₁ : FormationSensitive.ContextFormation R Γ₁ :=
    .snoc .nil (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
  have hΓ₂ : FormationSensitive.ContextFormation R Γ₂ :=
    .snoc hΓ₁ (.var 0) (LevelTower.IsUniverse.sort _)
  have hA : FormationSensitive.Typing R Γ₂ (.var 1) (.head (.sort Tower.zero)) := .var 1
  have hx : FormationSensitive.Typing R Γ₂ (.var 0) (.var 1) := .var 0
  have hNilName : FormationSensitive.Typing R Γ₂ (.const (collNilName .hashSet))
      (.pi (.head (.sort Tower.zero)) (collTy .hashSet (.var 0))) :=
    (typing_collNilName_of_standard hc).weaken.weaken
  have hConsName : FormationSensitive.Typing R Γ₂ (.const (collConsName .hashSet))
      (.pi (.head (.sort Tower.zero))
        (.pi (.var 0) (.pi (collTy .hashSet (.var 1)) (collTy .hashSet (.var 2))))) :=
    (typing_collConsName_of_standard hc).weaken.weaken
  have hNil : FormationSensitive.Typing R Γ₂ (collNil .hashSet (.var 1))
      (collTy .hashSet (.var 1)) :=
    .appElim hNilName hA
  have hConsAtA : FormationSensitive.Typing R Γ₂ (.app (.const (collConsName .hashSet)) (.var 1))
      (.pi (.var 1) (.pi (collTy .hashSet (.var 2)) (collTy .hashSet (.var 3)))) :=
    .appElim hConsName hA
  have hCons {e rest : Term 2}
      (he : FormationSensitive.Typing R Γ₂ e (.var 1))
      (hrest : FormationSensitive.Typing R Γ₂ rest (collTy .hashSet (.var 1))) :
      FormationSensitive.Typing R Γ₂ (collCons .hashSet (.var 1) e rest)
        (collTy .hashSet (.var 1)) :=
    .appElim (.appElim hConsAtA he) hrest
  let s₁ : Term 2 := collLit .hashSet (.var 1) [.var 0]
  let s₂ : Term 2 := collLit .hashSet (.var 1) [.var 0, .var 0]
  have hs₁ : FormationSensitive.Typing R Γ₂ s₁ (collTy .hashSet (.var 1)) := hCons hx hNil
  have hs₂ : FormationSensitive.Typing R Γ₂ s₂ (collTy .hashSet (.var 1)) := hCons hx (hCons hx hNil)
  have hrel : Related P.root s₁ s₂ := .set (.var 1) (by intro z; simp)
  have hnf₁ : NormalForm s₁ := normalForm_collLit .hashSet (normalForm_var 1)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz; exact normalForm_var 0)
  have hnf₂ : NormalForm s₂ := normalForm_collLit .hashSet (normalForm_var 1)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> exact normalForm_var 0)
  have hnc : ¬ Conv Tower.rules.headEq s₁ s₂ Tower.rules.computation := by
    intro hconv
    have heq := normalForm_conv_eq hnf₁ hnf₂ hconv
    simp [s₁, s₂, collLit, collCons, collNil] at heq
  exact not_retypes_of_related_nonconvertible hΓ₂ hs₁ hs₂ hrel hnc

/-- Any well-typed carrier algebra reduction whose source and target are not
definitionally convertible refutes unrestricted `P.Retypes` (even in a `Vec`-only
theory with no `HashBag` or `HashSet`). -/
theorem not_retypes_of_carrier_collapse {P : Program} {n : Nat} {Γ : Context n}
    {r : GrammarRule} {A x z : Term n}
    (hmem : r ∈ Motion.Display.declared P.root)
    (hred : Motion.Display.reduceCarrier P.root r x = some z)
    (hΓ : FormationSensitive.ContextFormation (rules P.root.entry) Γ)
    (hx : FormationSensitive.Typing (rules P.root.entry) Γ x A)
    (hz : FormationSensitive.Typing (rules P.root.entry) Γ z A)
    (hnc : ¬ Conv Tower.rules.headEq x z Tower.rules.computation) :
    ¬ P.Retypes :=
  not_retypes_of_related_nonconvertible hΓ hx hz (.collapse hmem hred (.same z)) hnc

end Characterization

/-! ## Section 3: Unrestricted `Program.Retypes` for plain theories without `HashBag`/`HashSet` -/

section PlainNoBagSet

/-- The four equational collection literal constructors (`CollNil`/`CollCons` for
`HashBag` and `HashSet`). Collection type formers (`Coll.*`) and `Vec` constructors
are not equational display heads. -/
def isBagSetHead (c : DeclName) : Bool :=
  c == collNilName .hashBag || c == collConsName .hashBag ||
  c == collNilName .hashSet || c == collConsName .hashSet

theorem isBagSetHead_collNil_hashBag : isBagSetHead (collNilName .hashBag) = true := by decide
theorem isBagSetHead_collCons_hashBag : isBagSetHead (collConsName .hashBag) = true := by decide
theorem isBagSetHead_collNil_hashSet : isBagSetHead (collNilName .hashSet) = true := by decide
theorem isBagSetHead_collCons_hashSet : isBagSetHead (collConsName .hashSet) = true := by decide
theorem isBagSetHead_collNil_vec : isBagSetHead (collNilName .vec) = false := by decide
theorem isBagSetHead_collCons_vec : isBagSetHead (collConsName .vec) = false := by decide
theorem isBagSetHead_collTy (k : CollType) : isBagSetHead (collTyName k) = false := by
  cases k <;> decide

/-- Constant expansion that forgets only `HashBag` and `HashSet` literal members,
leaving `Vec` literals and all other constants untouched. -/
def forgetBagSet (bodies : ConstantExpansion.Bodies Tower.Head) :
    ConstantExpansion.Bodies Tower.Head :=
  fun c =>
    if c == collNilName .hashBag || c == collNilName .hashSet then
      .lam (.head (.sort Tower.zero))
    else if c == collConsName .hashBag || c == collConsName .hashSet then
      .lam (.lam (.lam (.head (.sort Tower.zero))))
    else bodies c

private theorem literal_forgets_bagSet {n : Nat}
    (bodies : ConstantExpansion.Bodies Tower.Head) (k : CollType)
    (hk : k = .hashBag ∨ k = .hashSet) (a : Term n) (xs : List (Term n)) :
    Conv Tower.rules.headEq (expand (forgetBagSet bodies) (collLit k a xs))
      (.head (.sort Tower.zero)) Tower.rules.computation := by
  induction xs with
  | nil =>
    have hbody : forgetBagSet bodies (collNilName k) = .lam (.head (.sort Tower.zero)) := by
      rcases hk with rfl | rfl <;> simp [forgetBagSet]
    change Conv _ (.app (liftClosed (forgetBagSet bodies (collNilName k)))
      (expand (forgetBagSet bodies) a)) _ _
    rw [hbody]
    exact .rel _ _ (.betaPi _ _)
  | cons x xs _ =>
    have hbody : forgetBagSet bodies (collConsName k) =
        .lam (.lam (.lam (.head (.sort Tower.zero)))) := by
      rcases hk with rfl | rfl <;> simp [forgetBagSet, collConsName, collNilName,
        ConstructorNames.collTag]
    change Conv _ (.app (.app (.app (liftClosed (forgetBagSet bodies (collConsName k)))
      (expand (forgetBagSet bodies) a)) (expand (forgetBagSet bodies) x))
      (expand (forgetBagSet bodies) (collLit k a xs))) _ _
    rw [hbody]
    refine .trans _ _ _
      (Conv.congApp (Conv.congApp (.rel _ _ (.betaPi _ _)) (.refl _)) (.refl _)) ?_
    refine .trans _ _ _ (Conv.congApp (.rel _ _ (.betaPi _ _)) (.refl _)) ?_
    exact .rel _ _ (.betaPi _ _)

/-- On any plain theory, forgetting only `HashBag` and `HashSet` literal members
turns `Motion.Display.Related` into definitional conversion `Conv`. -/
theorem related_forgets_bagSet {T : Motion.Theory} (bodies : ConstantExpansion.Bodies Tower.Head)
    (plain : plainTerms T) {n : Nat} {x y : Term n} (h : Related T x y) :
    Conv Tower.rules.headEq (expand (forgetBagSet bodies) x) (expand (forgetBagSet bodies) y)
      Tower.rules.computation := by
  induction h with
  | computation h =>
    exact ConstantExpansion.conv_expand (source := Tower.rules.computation) _ (fun bad => bad.elim) h
  | same => exact .refl _
  | trans _ _ first second => exact .trans _ _ _ first second
  | symm _ ih => exact .symm _ _ ih
  | app _ _ hf hx => exact Conv.congApp hf hx
  | lam _ ih => exact Conv.congLam ih
  | bag a _ =>
    exact .trans _ _ _ (literal_forgets_bagSet bodies .hashBag (.inl rfl) a _)
      (.symm _ _ (literal_forgets_bagSet bodies .hashBag (.inl rfl) a _))
  | set a _ =>
    exact .trans _ _ _ (literal_forgets_bagSet bodies .hashSet (.inr rfl) a _)
      (.symm _ _ (literal_forgets_bagSet bodies .hashSet (.inr rfl) a _))
  | collapse source one => simp [Motion.Display.no_reduction plain source] at one

/-- Strictly generalizing `PathImages.retypes_of_plain`: every plain program whose
signature omits `HashBag` and `HashSet` literal constructors satisfies unrestricted
`P.Retypes`, even when `Vec` is declared. -/
theorem retypes_of_plain_noBagSet {P : Program} (plain : plainTerms P.root)
    (noBagSet : ∀ c, isBagSetHead c = true → (rules P.root.entry).constantType c = none) :
    P.Retypes := by
  refine Program.retypes_of_conversion ?_
  intro n Γ hs ks a b fuel one two same
  have fixed {t u : Term n} (typed : FormationSensitive.Typing (rules P.root.entry) Γ t u) :
      expand (forgetBagSet fun c => .const c) t = t := by
    refine typed.expand_eq_of_declared_constants _ fun c known => ?_
    have hnot : isBagSetHead c = false := by
      cases hc : isBagSetHead c with
      | false => rfl
      | true => exact absurd (noBagSet c hc) known
    have h1 : (c == collNilName .hashBag || c == collNilName .hashSet) = false := by
      simp only [isBagSetHead, Bool.or_eq_false_iff] at hnot
      simp [hnot]
    have h2 : (c == collConsName .hashBag || c == collConsName .hashSet) = false := by
      simp only [isBagSetHead, Bool.or_eq_false_iff] at hnot
      simp [hnot]
    simp [forgetBagSet, h1, h2]
  obtain ⟨⟨hrel⟩, _⟩ := Option.isSome_iff_exists.mp same
  have hconv := related_forgets_bagSet (fun c => .const c) plain hrel
  obtain ⟨_, _, hleft⟩ := ((formed_iff.mp one).2.2).regularity
    (DependentFormation.regular P.root.entry.registration)
  obtain ⟨_, _, hright⟩ := ((formed_iff.mp two).2.2).regularity
    (DependentFormation.regular P.root.entry.registration)
  rwa [fixed hleft.typing, fixed hright.typing] at hconv

end PlainNoBagSet

/-! ## Section 4: Positive sharp boundary for plain `HashBag`/`HashSet` theories -/

section PositiveBoundary

/-- A term is syntactically free of `HashBag` and `HashSet` literal constructors
(`CollNil`/`CollCons` for `HashBag`/`HashSet`). Collection type formers `Coll.*`
and `Vec` constructors remain permitted. -/
def BagSetLitFree {n : Nat} (t : Term n) : Prop :=
  ∀ c ∈ constantNames t, isBagSetHead c = false

/-- A term is `BagSetFreeNormalizable` when it is convertible under pure
`Tower.rules` computation to a `BagSetLitFree` term. -/
def BagSetFreeNormalizable {n : Nat} (t : Term n) : Prop :=
  ∃ t', Conv Tower.rules.headEq t t' Tower.rules.computation ∧ BagSetLitFree t'

theorem bagSetLitFree_var {n : Nat} (i : Fin n) : BagSetLitFree (.var i) :=
  fun _ h => absurd h List.not_mem_nil

theorem bagSetLitFree_head {n : Nat} (h : Tower.Head) : BagSetLitFree (n := n) (.head h) :=
  fun _ hm => absurd hm List.not_mem_nil

theorem bagSetLitFree_const {n : Nat} {c : DeclName} (hc : isBagSetHead c = false) :
    BagSetLitFree (n := n) (.const c) := by
  intro d hd
  simp only [constantNames, List.mem_singleton] at hd
  exact hd ▸ hc

theorem bagSetLitFree_pi {n : Nat} {A : Term n} {B : Term (n + 1)}
    (hA : BagSetLitFree A) (hB : BagSetLitFree B) : BagSetLitFree (.pi A B) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hA c h
  · exact hB c h

theorem bagSetLitFree_sigma {n : Nat} {A : Term n} {B : Term (n + 1)}
    (hA : BagSetLitFree A) (hB : BagSetLitFree B) : BagSetLitFree (.sigma A B) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hA c h
  · exact hB c h

theorem bagSetLitFree_id {n : Nat} {A a b : Term n}
    (hA : BagSetLitFree A) (ha : BagSetLitFree a) (hb : BagSetLitFree b) :
    BagSetLitFree (.id A a b) := by
  intro c hc
  rcases List.mem_append.mp hc with hab | h
  · rcases List.mem_append.mp hab with h1 | h2
    · exact hA c h1
    · exact ha c h2
  · exact hb c h

theorem bagSetLitFree_lam {n : Nat} {b : Term (n + 1)} (hb : BagSetLitFree b) :
    BagSetLitFree (.lam b) := hb

theorem bagSetLitFree_app {n : Nat} {f a : Term n}
    (hf : BagSetLitFree f) (ha : BagSetLitFree a) : BagSetLitFree (.app f a) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hf c h
  · exact ha c h

theorem bagSetLitFree_pair {n : Nat} {a b : Term n}
    (ha : BagSetLitFree a) (hb : BagSetLitFree b) : BagSetLitFree (.pair a b) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

theorem bagSetLitFree_fst {n : Nat} {p : Term n} (hp : BagSetLitFree p) :
    BagSetLitFree (.fst p) := hp

theorem bagSetLitFree_snd {n : Nat} {p : Term n} (hp : BagSetLitFree p) :
    BagSetLitFree (.snd p) := hp

theorem bagSetLitFree_refl {n : Nat} {a : Term n} (ha : BagSetLitFree a) :
    BagSetLitFree (.refl a) := ha

theorem bagSetLitFree_collTy {n : Nat} (k : CollType) {A : Term n} (hA : BagSetLitFree A) :
    BagSetLitFree (collTy k A) :=
  bagSetLitFree_app (bagSetLitFree_const (isBagSetHead_collTy k)) hA

theorem bagSetLitFree_collLit_vec {n : Nat} {A : Term n} {xs : List (Term n)}
    (hA : BagSetLitFree A) (hxs : ∀ x ∈ xs, BagSetLitFree x) :
    BagSetLitFree (collLit .vec A xs) := by
  induction xs with
  | nil =>
    exact bagSetLitFree_app (bagSetLitFree_const isBagSetHead_collNil_vec) hA
  | cons x xs ih =>
    exact bagSetLitFree_app
      (bagSetLitFree_app
        (bagSetLitFree_app (bagSetLitFree_const isBagSetHead_collCons_vec) hA)
        (hxs x List.mem_cons_self))
      (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))

theorem bagSetFreeNormalizable_of_free {n : Nat} {t : Term n} (h : BagSetLitFree t) :
    BagSetFreeNormalizable t :=
  ⟨t, .refl _, h⟩

theorem bagSetFreeNormalizable_of_conv {n : Nat} {s t : Term n}
    (hconv : Conv Tower.rules.headEq s t Tower.rules.computation)
    (ht : BagSetFreeNormalizable t) :
    BagSetFreeNormalizable s := by
  obtain ⟨t', htt', hfree⟩ := ht
  exact ⟨t', .trans _ _ _ hconv htt', hfree⟩

/-- A vacuous β-redex `(λ _. ty) u` in type position stays `BagSetFreeNormalizable`
even when the discarded argument `u` is a `HashBag` or `HashSet` literal. -/
theorem bagSetFreeNormalizable_beta_vacuous {n : Nat} {ty u : Term n}
    (hty : BagSetFreeNormalizable ty) :
    BagSetFreeNormalizable (.app (.lam (rename wk ty)) u) := by
  have hbeta : Conv Tower.rules.headEq (.app (.lam (rename wk ty)) u) ty Tower.rules.computation := by
    have hstep := StepCore.betaPi (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (rename wk ty) u
    rw [inst0_rename_wk] at hstep
    exact .rel _ _ hstep
  exact bagSetFreeNormalizable_of_conv hbeta hty

private theorem collNilName_mem_collLit {n : Nat} (k : CollType) (a : Term n) (xs : List (Term n)) :
    collNilName k ∈ constantNames (collLit k a xs) := by
  induction xs with
  | nil =>
    change collNilName k ∈ constantNames (.app (.const (collNilName k)) a)
    simp [constantNames]
  | cons x xs ih =>
    change collNilName k ∈ constantNames
      (.app (.app (.app (.const (collConsName k)) a) x) (collLit k a xs))
    exact List.mem_append_right _ ih

private theorem not_bagSetLitFree_collLit {n : Nat} (k : CollType)
    (hk : k = .hashBag ∨ k = .hashSet) (a : Term n) (xs : List (Term n)) :
    ¬ BagSetLitFree (collLit k a xs) := by
  intro hfree
  have hmem := collNilName_mem_collLit k a xs
  have hfalse := hfree (collNilName k) hmem
  rcases hk with rfl | rfl
  · rw [isBagSetHead_collNil_hashBag] at hfalse; cases hfalse
  · rw [isBagSetHead_collNil_hashSet] at hfalse; cases hfalse

/-- `CollEq` is the identity relation on `BagSetLitFree` terms. -/
theorem collEq_eq_of_bagSetLitFree {n : Nat} {x y : Term n} (h : CollEq x y) :
    (BagSetLitFree x → x = y) ∧ (BagSetLitFree y → x = y) := by
  induction h with
  | same => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | symm _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
  | trans _ _ ih₁ ih₂ =>
    refine ⟨fun hx => ?_, fun hz => ?_⟩
    · have hxy := ih₁.1 hx
      exact hxy.trans (ih₂.1 (hxy ▸ hx))
    · have hyz := ih₂.2 hz
      exact (ih₁.2 (hyz.symm ▸ hz)).trans hyz
  | pi _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.1 h1, ih₂.1 h2]
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.2 h1, ih₂.2 h2]
  | sigma _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.1 h1, ih₂.1 h2]
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.2 h1, ih₂.2 h2]
  | id _ _ _ ih₁ ih₂ ih₃ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ (List.mem_append_left _ hc))
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ (List.mem_append_right _ hc))
      have h3 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.1 h1, ih₂.1 h2, ih₃.1 h3]
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ (List.mem_append_left _ hc))
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ (List.mem_append_right _ hc))
      have h3 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.2 h1, ih₂.2 h2, ih₃.2 h3]
  | lam _ ih =>
    exact ⟨fun h => congrArg Tm.lam (ih.1 h), fun h => congrArg Tm.lam (ih.2 h)⟩
  | app _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.1 h1, ih₂.1 h2]
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.2 h1, ih₂.2 h2]
  | pair _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.1 h1, ih₂.1 h2]
    · have h1 : BagSetLitFree _ := fun c hc => h c (List.mem_append_left _ hc)
      have h2 : BagSetLitFree _ := fun c hc => h c (List.mem_append_right _ hc)
      rw [ih₁.2 h1, ih₂.2 h2]
  | fst _ ih => exact ⟨fun h => congrArg Tm.fst (ih.1 h), fun h => congrArg Tm.fst (ih.2 h)⟩
  | snd _ ih => exact ⟨fun h => congrArg Tm.snd (ih.1 h), fun h => congrArg Tm.snd (ih.2 h)⟩
  | refl _ ih => exact ⟨fun h => congrArg Tm.refl (ih.1 h), fun h => congrArg Tm.refl (ih.2 h)⟩
  | bag a _ =>
    exact ⟨fun h => False.elim (not_bagSetLitFree_collLit .hashBag (.inl rfl) a _ h),
      fun h => False.elim (not_bagSetLitFree_collLit .hashBag (.inl rfl) a _ h)⟩
  | set a _ =>
    exact ⟨fun h => False.elim (not_bagSetLitFree_collLit .hashSet (.inr rfl) a _ h),
      fun h => False.elim (not_bagSetLitFree_collLit .hashSet (.inr rfl) a _ h)⟩

/-- Parallel reduction under empty root computation preserves `BagSetLitFree`. -/
theorem parRed_preserves_bagSetLitFree : ∀ {n : Nat} {x y : Term n},
    ParRed Tower.rules.headEq noSchemas x y → BagSetLitFree x → BagSetLitFree y
  | _, _, _, .var _, hx => hx
  | _, _, _, .const _, hx => hx
  | _, _, _, .head _, hx => hx
  | _, _, _, .headRel _, _ => bagSetLitFree_head _
  | _, _, _, .pi h₁ h₂, hx =>
    bagSetLitFree_pi
      (parRed_preserves_bagSetLitFree h₁ (fun c hc => hx c (List.mem_append_left _ hc)))
      (parRed_preserves_bagSetLitFree h₂ (fun c hc => hx c (List.mem_append_right _ hc)))
  | _, _, _, .sigma h₁ h₂, hx =>
    bagSetLitFree_sigma
      (parRed_preserves_bagSetLitFree h₁ (fun c hc => hx c (List.mem_append_left _ hc)))
      (parRed_preserves_bagSetLitFree h₂ (fun c hc => hx c (List.mem_append_right _ hc)))
  | _, _, _, .id h₁ h₂ h₃, hx =>
    bagSetLitFree_id
      (parRed_preserves_bagSetLitFree h₁
        (fun c hc => hx c (List.mem_append_left _ (List.mem_append_left _ hc))))
      (parRed_preserves_bagSetLitFree h₂
        (fun c hc => hx c (List.mem_append_left _ (List.mem_append_right _ hc))))
      (parRed_preserves_bagSetLitFree h₃
        (fun c hc => hx c (List.mem_append_right _ hc)))
  | _, _, _, .lam h, hx => bagSetLitFree_lam (parRed_preserves_bagSetLitFree h hx)
  | _, _, _, .app h₁ h₂, hx =>
    bagSetLitFree_app
      (parRed_preserves_bagSetLitFree h₁ (fun c hc => hx c (List.mem_append_left _ hc)))
      (parRed_preserves_bagSetLitFree h₂ (fun c hc => hx c (List.mem_append_right _ hc)))
  | _, _, _, .pair h₁ h₂, hx =>
    bagSetLitFree_pair
      (parRed_preserves_bagSetLitFree h₁ (fun c hc => hx c (List.mem_append_left _ hc)))
      (parRed_preserves_bagSetLitFree h₂ (fun c hc => hx c (List.mem_append_right _ hc)))
  | _, _, _, .fst h, hx => bagSetLitFree_fst (parRed_preserves_bagSetLitFree h hx)
  | _, _, _, .snd h, hx => bagSetLitFree_snd (parRed_preserves_bagSetLitFree h hx)
  | _, _, _, .refl h, hx => bagSetLitFree_refl (parRed_preserves_bagSetLitFree h hx)
  | _, _, _, .betaPi hb ha, hx => by
    have hb' := parRed_preserves_bagSetLitFree hb (fun c hc => hx c (List.mem_append_left _ hc))
    have ha' := parRed_preserves_bagSetLitFree ha (fun c hc => hx c (List.mem_append_right _ hc))
    intro c hc
    rcases constantNames_inst0 _ _ c hc with h1 | h2
    · exact hb' c h1
    · exact ha' c h2
  | _, _, _, .betaSigmaFst h₁ _, hx =>
    parRed_preserves_bagSetLitFree h₁ (fun c hc => hx c (List.mem_append_left _ hc))
  | _, _, _, .betaSigmaSnd _ h₂, hx =>
    parRed_preserves_bagSetLitFree h₂ (fun c hc => hx c (List.mem_append_right _ hc))
  | _, _, _, .algebraic bad _ _ _, _ => bad.elim

private theorem conv_congFst {n : Nat} {p p' : Term n}
    (h : Conv Tower.rules.headEq p p' Tower.rules.computation) :
    Conv Tower.rules.headEq (.fst p) (.fst p') Tower.rules.computation := by
  induction h with
  | rel _ _ s => exact .rel _ _ (.congFst s)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem conv_congSnd {n : Nat} {p p' : Term n}
    (h : Conv Tower.rules.headEq p p' Tower.rules.computation) :
    Conv Tower.rules.headEq (.snd p) (.snd p') Tower.rules.computation := by
  induction h with
  | rel _ _ s => exact .rel _ _ (.congSnd s)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem conv_congRefl {n : Nat} {a a' : Term n}
    (h : Conv Tower.rules.headEq a a' Tower.rules.computation) :
    Conv Tower.rules.headEq (.refl a) (.refl a') Tower.rules.computation := by
  induction h with
  | rel _ _ s => exact .rel _ _ (.congRefl s)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem parRed_to_conv : ∀ {n : Nat} {x y : Term n},
    ParRed Tower.rules.headEq noSchemas x y →
    Conv Tower.rules.headEq x y Tower.rules.computation
  | _, _, _, .var _ => .refl _
  | _, _, _, .const _ => .refl _
  | _, _, _, .head _ => .refl _
  | _, _, _, .headRel heq => .rel _ _ (.head heq)
  | _, _, _, .pi h₁ h₂ => Conv.congPi (parRed_to_conv h₁) (parRed_to_conv h₂)
  | _, _, _, .sigma h₁ h₂ => Conv.congSigma (parRed_to_conv h₁) (parRed_to_conv h₂)
  | _, _, _, .id h₁ h₂ h₃ =>
    Conv.congId (parRed_to_conv h₁) (parRed_to_conv h₂) (parRed_to_conv h₃)
  | _, _, _, .lam h => Conv.congLam (parRed_to_conv h)
  | _, _, _, .app h₁ h₂ => Conv.congApp (parRed_to_conv h₁) (parRed_to_conv h₂)
  | _, _, _, .pair h₁ h₂ => Conv.congPair (parRed_to_conv h₁) (parRed_to_conv h₂)
  | _, _, _, .fst h => conv_congFst (parRed_to_conv h)
  | _, _, _, .snd h => conv_congSnd (parRed_to_conv h)
  | _, _, _, .refl h => conv_congRefl (parRed_to_conv h)
  | _, _, _, .betaPi hb ha =>
    .trans _ _ _ (Conv.congApp (Conv.congLam (parRed_to_conv hb)) (parRed_to_conv ha))
      (.rel _ _ (.betaPi _ _))
  | _, _, _, .betaSigmaFst h₁ h₂ =>
    .trans _ _ _ (conv_congFst (Conv.congPair (parRed_to_conv h₁) (parRed_to_conv h₂)))
      (.rel _ _ (.betaSigmaFst _ _))
  | _, _, _, .betaSigmaSnd h₁ h₂ =>
    .trans _ _ _ (conv_congSnd (Conv.congPair (parRed_to_conv h₁) (parRed_to_conv h₂)))
      (.rel _ _ (.betaSigmaSnd _ _))
  | _, _, _, .algebraic bad _ _ _ => bad.elim

theorem conv_developN {n : Nat} (k : Nat) (t : Term n) :
    Conv Tower.rules.headEq t (develop^[k] t) Tower.rules.computation := by
  induction k generalizing t with
  | zero => exact .refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : Conv Tower.rules.headEq t (develop t) Tower.rules.computation :=
      parRed_to_conv (par_develop LevelTower.headEq_symmetric (par_refl t))
    exact .trans _ _ _ h1 (ih (develop t))

theorem stepModStar_of_bagSetLitFree {n : Nat} {x y : Term n}
    (hx : BagSetLitFree x) (h : ReflTransGen StepMod x y) :
    Conv Tower.rules.headEq x y Tower.rules.computation ∧ BagSetLitFree y := by
  induction h with
  | refl => exact ⟨.refl _, hx⟩
  | tail _ hstep ih =>
    obtain ⟨hconv, hmid⟩ := ih
    obtain ⟨s', t', hss', hpar, ht't⟩ := hstep
    obtain rfl : _ = s' := (collEq_eq_of_bagSetLitFree hss').1 hmid
    have ht'free : BagSetLitFree t' := parRed_preserves_bagSetLitFree hpar hmid
    obtain rfl : t' = _ := (collEq_eq_of_bagSetLitFree ht't).1 ht'free
    exact ⟨.trans _ _ _ hconv (parRed_to_conv hpar), ht'free⟩

/-- **One-sided display collapse theorem:** on any plain theory, whenever
`Related T x y` holds and `x` is `BagSetFreeNormalizable`, `x` and `y` are already
definitionally convertible (`Conv`) and `y` is also `BagSetFreeNormalizable`. -/
theorem related_to_conv_of_bagSetFreeNormalizable {T : Motion.Theory}
    (hplain : plainTerms T) {n : Nat} {x y : Term n}
    (hrel : Related T x y) (hx : BagSetFreeNormalizable x) :
    Conv Tower.rules.headEq x y Tower.rules.computation ∧ BagSetFreeNormalizable y := by
  obtain ⟨x', hxx', hfree⟩ := hx
  have hrel' : Related T x' y := .trans (.symm (.computation hxx')) hrel
  obtain ⟨w, hxw, hyw⟩ := related_churchRosser hplain hrel'
  obtain ⟨hconv_xw, hw_free⟩ := stepModStar_of_bagSetLitFree hfree hxw
  obtain ⟨k, hk⟩ := reflTransGen_to_stepModN hyw
  have hw_dev := stepModN_le_developN k hk
  obtain ⟨hconv_wdev, hdev_free⟩ := stepModStar_of_bagSetLitFree hw_free hw_dev
  have hconv_ydev := conv_developN k y
  refine ⟨.trans _ _ _ hxx' (.trans _ _ _ hconv_xw
    (.trans _ _ _ hconv_wdev (.symm _ _ hconv_ydev))),
    ⟨develop^[k] y, hconv_ydev, hdev_free⟩⟩

/-- Symmetric right-sided form of `related_to_conv_of_bagSetFreeNormalizable`. -/
theorem related_to_conv_of_bagSetFreeNormalizable_right {T : Motion.Theory}
    (hplain : plainTerms T) {n : Nat} {x y : Term n}
    (hrel : Related T x y) (hy : BagSetFreeNormalizable y) :
    Conv Tower.rules.headEq x y Tower.rules.computation ∧ BagSetFreeNormalizable x := by
  obtain ⟨hconv, hx⟩ := related_to_conv_of_bagSetFreeNormalizable hplain (.symm hrel) hy
  exact ⟨.symm _ _ hconv, hx⟩

/-- Retyping a formed endpoint along a definitional conversion of its sort. -/
theorem atPoint_retype_of_conv {P : Program} {n : Nat} {Γ : Context n}
    {hs ks : List (Call P.root.judgments n)} {a b : Endpoint n}
    (one : AtPoint P.root ⟨n, Γ, hs, a⟩) (two : AtPoint P.root ⟨n, Γ, ks, b⟩)
    (hconv : Conv Tower.rules.headEq a.type b.type Tower.rules.computation) :
    AtPoint P.root ⟨n, Γ, ks, ⟨b.type, a.value⟩⟩ := by
  obtain ⟨_, _, hterm⟩ := formed_iff.mp one
  obtain ⟨hfacts, hscope, hb⟩ := formed_iff.mp two
  obtain ⟨u, hu, hsort⟩ := hb.regularity (DependentFormation.regular P.root.entry.registration)
  exact formed_iff.mpr ⟨hfacts, hscope, hterm.context, .conv hterm.typing hsort.typing hu hconv⟩

/-- Fragment-scoped retyping predicate: retyping holds whenever at least one of the
two compared endpoint types lies in `S`. -/
def RetypesOn (P : Program) (S : ∀ {n : Nat}, Term n → Prop) : Prop :=
  ∀ {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)} {a b : Endpoint n}
    {fuel : Nat},
    (S a.type ∨ S b.type) →
    AtPoint P.root ⟨n, Γ, hs, a⟩ →
    AtPoint P.root ⟨n, Γ, ks, b⟩ →
    (compared P.root fuel a.type b.type).isSome →
      AtPoint P.root ⟨n, Γ, ks, ⟨b.type, a.value⟩⟩

/-- Every plain contextual program (including theories with `HashBag`, `HashSet`,
and `Vec`) satisfies `RetypesOn P BagSetFreeNormalizable`. -/
theorem retypesOn_bagSetFreeNormalizable {P : Program} (hplain : plainTerms P.root) :
    RetypesOn P BagSetFreeNormalizable := by
  intro n Γ hs ks a b fuel hside one two same
  obtain ⟨⟨hrel⟩, _⟩ := Option.isSome_iff_exists.mp same
  have hconv : Conv Tower.rules.headEq a.type b.type Tower.rules.computation := by
    rcases hside with ha | hb
    · exact (related_to_conv_of_bagSetFreeNormalizable hplain hrel ha).1
    · exact (related_to_conv_of_bagSetFreeNormalizable_right hplain hrel hb).1
  exact atPoint_retype_of_conv one two hconv

/-- Direct `Related`-based sort exchange on `BagSetFreeNormalizable` endpoints,
recovering `Program.Alternatives.exchange` without global `P.Retypes`. -/
theorem exchange_of_bagSetFreeNormalizable {P : Program} (hplain : plainTerms P.root)
    {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)} {a b : Endpoint n}
    (hside : BagSetFreeNormalizable a.type ∨ BagSetFreeNormalizable b.type)
    (asks : Related P.root a.type b.type)
    (first : AtPoint P.root ⟨n, Γ, hs, a⟩) (last : AtPoint P.root ⟨n, Γ, ks, b⟩) :
    AtPoint P.root ⟨n, Γ, ks, ⟨b.type, a.value⟩⟩ := by
  obtain ⟨_, ok⟩ := Motion.Display.related_iff.mp asks
  exact retypesOn_bagSetFreeNormalizable hplain hside first last ok

/-- **Fiberwise collapse of `displayGraph` without global `P.Retypes`:**
for any plain program `P` (including `HashBag`/`HashSet` theories), on every fiber
whose endpoint type is `BagSetFreeNormalizable`, `(displayGraph P).Equiv` coincides
identically with `P.sourceGraph.Equiv`. -/
theorem displayGraph_equiv_iff_sourceEquiv_of_bagSetFreeNormalizable
    {P : Program} (hplain : plainTerms P.root)
    {x y : P.State}
    (hx_norm : BagSetFreeNormalizable x.val.endpoint.type)
    (hd : x.val.depth = y.val.depth)
    (hctx : HEq x.val.context y.val.context)
    (hass : HEq x.val.assumptions y.val.assumptions)
    (hty : HEq x.val.endpoint.type y.val.endpoint.type) :
    (displayGraph P).Equiv x y ↔ P.sourceGraph.Equiv x y := by
  refine ⟨?_, sourceEquiv_to_displayEquiv⟩
  let S : P.State → P.State → Prop := fun u v =>
    (BagSetFreeNormalizable u.val.endpoint.type → BagSetFreeNormalizable v.val.endpoint.type) ∧
    (BagSetFreeNormalizable v.val.endpoint.type → BagSetFreeNormalizable u.val.endpoint.type) ∧
    (BagSetFreeNormalizable u.val.endpoint.type →
      ∃ (n : Nat) (Γ : Context n) (hs ks : List (Call P.root.judgments n))
        (a b : Endpoint n) (hu : AtPoint P.root ⟨n, Γ, hs, a⟩),
        u = ⟨⟨n, Γ, hs, a⟩, hu⟩ ∧ v.val = ⟨n, Γ, ks, b⟩ ∧
        (∀ c, c ∈ hs ↔ c ∈ ks) ∧ Related P.root a.type b.type ∧
        ∃ (hb' : AtPoint P.root ⟨n, Γ, hs, ⟨a.type, b.value⟩⟩),
          P.sourceGraph.Equiv ⟨⟨n, Γ, hs, a⟩, hu⟩ ⟨⟨n, Γ, hs, ⟨a.type, b.value⟩⟩, hb'⟩)
  have hS_refl : ∀ u : P.State, S u u := by
    rintro ⟨⟨n, Γ, hs, a⟩, hu⟩
    exact ⟨id, id, fun _ =>
      ⟨n, Γ, hs, hs, a, a, hu, rfl, rfl, fun _ => Iff.rfl, .same _, hu, .refl _⟩⟩
  have hS_symm : ∀ {u v : P.State}, S u v → S v u := by
    rintro u ⟨pv, hv⟩ ⟨huv, hvu, hbody⟩
    refine ⟨hvu, huv, fun hv_norm => ?_⟩
    have hu_norm : BagSetFreeNormalizable u.val.endpoint.type := hvu hv_norm
    obtain ⟨n, Γ, hs, ks, a, b, hu, rfl, h2, facts, hty_ab, hb', heq⟩ := hbody hu_norm
    dsimp only at h2
    subst h2
    have ha' : AtPoint P.root ⟨n, Γ, ks, ⟨b.type, a.value⟩⟩ :=
      exchange_of_bagSetFreeNormalizable hplain (.inl hu_norm) hty_ab hu hv
    have heq' : P.sourceGraph.Equiv ⟨⟨n, Γ, ks, ⟨b.type, a.value⟩⟩, ha'⟩
        ⟨⟨n, Γ, ks, b⟩, hv⟩ :=
      Program.Alternatives.equation (P := P) (a := a) (b := ⟨a.type, b.value⟩)
        (c := ⟨b.type, a.value⟩) (d := b) facts
        ⟨hty_ab, .same _⟩ ⟨hty_ab, .same _⟩ rfl rfl heq
    exact ⟨n, Γ, ks, hs, b, a, hv, rfl, rfl, fun c => (facts c).symm, .symm hty_ab, ha',
      .symm _ _ heq'⟩
  have hS_trans : ∀ {u v w : P.State}, S u v → S v w → S u w := by
    rintro u v ⟨pw, hw⟩ ⟨huv, hvu, hbody₁⟩ ⟨hvw, hwv, hbody₂⟩
    refine ⟨fun h => hvw (huv h), fun h => hvu (hwv h), fun hu_norm => ?_⟩
    have hv_norm : BagSetFreeNormalizable v.val.endpoint.type := huv hu_norm
    obtain ⟨n, Γ, hs, ks, a, b, hu, rfl, h2, facts₁, hty₁, hb', heq₁⟩ := hbody₁ hu_norm
    obtain ⟨n', Γ', ks', ls, b', c, hv, rfl, h4, facts₂, hty₂, hc', heq₂⟩ := hbody₂ hv_norm
    dsimp only at h2 h4
    subst h4
    cases h2.symm
    have hc'' : AtPoint P.root ⟨n, Γ, hs, ⟨a.type, c.value⟩⟩ :=
      exchange_of_bagSetFreeNormalizable hplain (.inr hu_norm) (.symm (.trans hty₁ hty₂)) hw hu
    have heq₂' : P.sourceGraph.Equiv ⟨⟨n, Γ, hs, ⟨a.type, b.value⟩⟩, hb'⟩
        ⟨⟨n, Γ, hs, ⟨a.type, c.value⟩⟩, hc''⟩ :=
      Program.Alternatives.equation (P := P) (a := b) (b := ⟨b.type, c.value⟩)
        (c := ⟨a.type, b.value⟩) (d := ⟨a.type, c.value⟩) (fun d => (facts₁ d).symm)
        ⟨.symm hty₁, .same _⟩ ⟨.symm hty₁, .same _⟩ rfl rfl heq₂
    exact ⟨n, Γ, hs, ls, a, c, hu, rfl, rfl, fun d => (facts₁ d).trans (facts₂ d),
      .trans hty₁ hty₂, hc'', .trans _ _ _ heq₁ heq₂'⟩
  intro hdisp
  have hSxy : S x y := by
    clear hx_norm hd hctx hass hty
    change EqvGen _ x y at hdisp
    induction hdisp with
    | rel u v huv =>
      rcases huv with heq | hpr
      · obtain ⟨d, c, ha, ht⟩ := P.same_sort heq
        rcases u with ⟨⟨n, Γ, hs, ⟨tu, vu⟩⟩, hu⟩
        rcases v with ⟨⟨m, Δ, ks, ⟨tv, vv⟩⟩, hv⟩
        dsimp only at d
        subst d
        obtain rfl := eq_of_heq c
        obtain rfl := eq_of_heq ha
        obtain rfl := eq_of_heq ht
        exact ⟨id, id, fun _ =>
          ⟨n, Γ, hs, hs, ⟨tu, vu⟩, ⟨tu, vv⟩, hu, rfl, rfl, fun _ => Iff.rfl, .same _, hv, heq⟩⟩
      · obtain ⟨n, Γ, hs, ks, a, b, h1, h2, facts, hty_ab, hval_ab⟩ := hpr
        rcases u with ⟨pu, hu⟩
        rcases v with ⟨pv, hv⟩
        dsimp only at h1 h2
        subst h1; subst h2
        refine ⟨fun ha => (related_to_conv_of_bagSetFreeNormalizable hplain hty_ab ha).2,
          fun hb => (related_to_conv_of_bagSetFreeNormalizable_right hplain hty_ab hb).2,
          fun ha => ?_⟩
        have hb' : AtPoint P.root ⟨n, Γ, hs, ⟨a.type, b.value⟩⟩ :=
          exchange_of_bagSetFreeNormalizable hplain (.inr ha) (.symm hty_ab) hv hu
        refine ⟨n, Γ, hs, ks, a, b, hu, rfl, rfl, facts, hty_ab, hb', ?_⟩
        exact pointRelated_equiv ⟨n, Γ, hs, a.type, a.value, b.value, rfl, rfl, hval_ab⟩
    | refl u => exact hS_refl u
    | symm _ _ _ ih => exact hS_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact hS_trans ih₁ ih₂
  obtain ⟨n, Γ, hs, ks, ⟨ta, va⟩, ⟨tb, vb⟩, hx, rfl, h2, _, _, hb', heq⟩ := hSxy.2.2 hx_norm
  rcases y with ⟨py, hy⟩
  dsimp only at h2 hd hctx hass hty
  subst h2
  obtain rfl : hs = ks := eq_of_heq hass
  obtain rfl : ta = tb := eq_of_heq hty
  simpa using heq

/-- Recovery of `Program.Alternatives.around` on `BagSetFreeNormalizable` endpoints
without global `P.Retypes`. -/
theorem alternatives_around_of_bagSetFreeNormalizable {P : Program} (hplain : plainTerms P.root)
    {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a b c d : Endpoint n}
    {ha : AtPoint P.root ⟨n, Γ, hs, a⟩} {hb : AtPoint P.root ⟨n, Γ, hs, b⟩}
    {hc : AtPoint P.root ⟨n, Γ, ks, c⟩} {hd : AtPoint P.root ⟨n, Γ, ks, d⟩}
    (hleft : BagSetFreeNormalizable a.type ∨ BagSetFreeNormalizable c.type)
    (hright : BagSetFreeNormalizable b.type ∨ BagSetFreeNormalizable d.type)
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (left : Program.Alternatives P a c) (right : Program.Alternatives P b d)
    (go : Program.Framed (P := P) ⟨_, ha⟩ ⟨_, hb⟩) :
    Program.Framed (P := P) ⟨_, hc⟩ ⟨_, hd⟩ := by
  rintro ⟨s, source⟩ ⟨t, target⟩ before after
  obtain ⟨x, es⟩ := Program.Level.of_conversion (.symm _ _ before)
  obtain ⟨y, et⟩ := Program.Level.of_conversion after
  change s = ⟨_, Γ, ks, ⟨c.type, x⟩⟩ at es
  change t = ⟨_, Γ, ks, ⟨d.type, y⟩⟩ at et
  subst s t
  have x' : AtPoint P.root ⟨n, Γ, hs, ⟨a.type, x⟩⟩ :=
    exchange_of_bagSetFreeNormalizable (a := ⟨c.type, x⟩) hplain hleft.symm left.symm.type source ha
  have y' : AtPoint P.root ⟨n, Γ, hs, ⟨b.type, y⟩⟩ :=
    exchange_of_bagSetFreeNormalizable (a := ⟨d.type, y⟩) hplain hright.symm right.symm.type target hb
  have f : ∀ q, q ∈ ks ↔ q ∈ hs := fun q => (facts q).symm
  have l : P.sourceGraph.Equiv ⟨_, x'⟩ ⟨_, ha⟩ :=
    Program.Alternatives.equation (a := ⟨c.type, x⟩) (c := ⟨a.type, x⟩) f
      ⟨left.symm.type, .same _⟩ left.symm rfl rfl before
  have r : P.sourceGraph.Equiv ⟨_, hb⟩ ⟨_, y'⟩ :=
    Program.Alternatives.equation (b := ⟨d.type, y⟩) (d := ⟨b.type, y⟩) f
      right.symm ⟨right.symm.type, .same _⟩ rfl rfl after
  exact Program.Alternatives.action (a := ⟨a.type, x⟩) (b := ⟨b.type, y⟩) facts
    ⟨left.type, .same _⟩ ⟨right.type, .same _⟩ (go l r)

private theorem retyped_displayed {P : Program} {n fuel : Nat} {T U : Term n}
    (types : (compared P.root fuel T U).isSome) (v : Term n) :
    P.Displayed fuel ⟨T, v⟩ ⟨U, v⟩ := by
  cases fuel with
  | zero => cases types
  | succ k => exact ⟨types, Motion.Display.compared_same k _⟩

private theorem within_display_of_bagSetFreeNormalizable {P : Program} (hplain : plainTerms P.root)
    {n fuel : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a c : Endpoint n} {ha : AtPoint P.root ⟨n, Γ, hs, a⟩}
    (hside : BagSetFreeNormalizable a.type ∨ BagSetFreeNormalizable c.type)
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (types : (compared P.root fuel a.type c.type).isSome)
    (hc : AtPoint P.root ⟨n, Γ, ks, c⟩) {z : P.State} (run : P.Within ⟨_, ha⟩ z) :
    ∃ v, z.val = ⟨n, Γ, hs, ⟨a.type, v⟩⟩ ∧
      ∀ one two, P.Within ⟨⟨n, Γ, ks, ⟨c.type, a.value⟩⟩, one⟩
        ⟨⟨n, Γ, ks, ⟨c.type, v⟩⟩, two⟩ := by
  induction run with
  | refl => exact ⟨a.value, rfl, fun _ _ => .refl⟩
  | @tail y z _ last ih =>
    obtain ⟨v, here, run⟩ := ih
    obtain ⟨link, w, there⟩ := last
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz⟩ := z
    obtain rfl : y = _ := here
    obtain rfl : z = _ := there
    refine ⟨w, rfl, fun one two =>
      (run one (retypesOn_bagSetFreeNormalizable (a := ⟨a.type, v⟩) hplain hside hy hc types)).tail
        ⟨?_, w, rfl⟩⟩
    exact link.imp
      (Program.conversion_display facts (retyped_displayed types v) (retyped_displayed types w) rfl rfl)
      (Program.edge_display facts (retyped_displayed types v) (retyped_displayed types w))

/-- Recovery of `Program.steady_display` on `BagSetFreeNormalizable` endpoints
without global `P.Retypes`. -/
theorem steady_display_of_bagSetFreeNormalizable {P : Program} (hplain : plainTerms P.root)
    {n left right : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
    {a b c d : Endpoint n}
    {ha : AtPoint P.root ⟨n, Γ, hs, a⟩} {hb : AtPoint P.root ⟨n, Γ, hs, b⟩}
    {hc : AtPoint P.root ⟨n, Γ, ks, c⟩} {hd : AtPoint P.root ⟨n, Γ, ks, d⟩}
    (hleft : BagSetFreeNormalizable a.type ∨ BagSetFreeNormalizable c.type)
    (hright : BagSetFreeNormalizable b.type ∨ BagSetFreeNormalizable d.type)
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (first : P.Displayed left a c) (last : P.Displayed right b d)
    (go : (Program.Reading.steady P).step ⟨_, ha⟩ ⟨_, hb⟩) :
    (Program.Reading.steady P).step ⟨_, hc⟩ ⟨_, hd⟩ := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, before, move, after⟩ := go
  obtain ⟨u, here, opening⟩ :=
    within_display_of_bagSetFreeNormalizable hplain hleft facts first.1 hc before
  obtain rfl : x = _ := here
  obtain ⟨v, there⟩ := (Program.Within.level after).symm
  obtain rfl : y = ⟨n, Γ, hs, ⟨b.type, v⟩⟩ := there
  obtain ⟨w, same, closing⟩ :=
    within_display_of_bagSetFreeNormalizable (a := ⟨b.type, v⟩) hplain hright facts last.1 hd after
  obtain rfl : b.value = w :=
    congrArg Endpoint.value (show b = ⟨b.type, w⟩ by simpa using same)
  have start : AtPoint P.root ⟨n, Γ, ks, ⟨c.type, a.value⟩⟩ :=
    retypesOn_bagSetFreeNormalizable hplain hleft ha hc first.1
  have finish : AtPoint P.root ⟨n, Γ, ks, ⟨d.type, b.value⟩⟩ :=
    retypesOn_bagSetFreeNormalizable hplain hright hb hd last.1
  have turn : AtPoint P.root ⟨n, Γ, ks, ⟨c.type, u⟩⟩ :=
    retypesOn_bagSetFreeNormalizable (a := ⟨a.type, u⟩) hplain hleft hx hc first.1
  have next : AtPoint P.root ⟨n, Γ, ks, ⟨d.type, v⟩⟩ :=
    retypesOn_bagSetFreeNormalizable (a := ⟨b.type, v⟩) hplain hright hy hd last.1
  have mid : AtPoint P.root ⟨n, Γ, ks, ⟨b.type, v⟩⟩ := Program.relist hy hd
  have one : P.Displayed left ⟨c.type, a.value⟩ c := ⟨(first.self c).1, first.2⟩
  have two : P.Displayed right ⟨d.type, b.value⟩ d := ⟨(last.self d).1, last.2⟩
  refine ⟨⟨_, turn⟩, ⟨_, next⟩,
    (Program.Within.of_conversion (one.conversion (ha := start) rfl)).trans (opening start turn),
    ?_,
    (closing next finish).trans
      (Program.Within.of_conversion (.symm _ _ (two.conversion (ha := finish) rfl)))⟩
  exact Program.edge_display (ha := turn) (hb := mid) (fun _ => Iff.rfl)
    ((retyped_displayed last.1 v).self _) (retyped_displayed last.1 v)
    (Program.edge_display facts (retyped_displayed first.1 u)
      ((retyped_displayed first.1 u).self _) move)

end PositiveBoundary

/-! ## Section 5: Concrete `FlatGrowth` controls (both sides of the sharp boundary) -/

section FlatGrowthControls

open Controls.FlatGrowth (Variant prog baseProgram idleProgram sharedProgram looseProgram
  looseIdleProgram tmT tmA tmBag plain)

set_option maxRecDepth 100000 in
theorem flatGrowth_hasStandardColl (v : Variant) (k : CollType) :
    HasStandardColl (prog v) k := by
  refine ⟨?_, ?_, ?_⟩ <;> (cases v <;> cases k <;> kernel_reflexivity)

/-- Unrestricted `Retypes` fails on every `FlatGrowth` program variant. -/
theorem flatGrowth_not_retypes (v : Variant) : ¬ (prog v).Retypes :=
  not_retypes_of_hashBag (flatGrowth_hasStandardColl v .hashBag)

theorem flatGrowth_base_not_retypes : ¬ baseProgram.Retypes := flatGrowth_not_retypes .base
theorem flatGrowth_idle_not_retypes : ¬ idleProgram.Retypes := flatGrowth_not_retypes .idle
theorem flatGrowth_shared_not_retypes : ¬ sharedProgram.Retypes := flatGrowth_not_retypes .shared
theorem flatGrowth_loose_not_retypes : ¬ looseProgram.Retypes := flatGrowth_not_retypes .loose
theorem flatGrowth_looseIdle_not_retypes : ¬ looseIdleProgram.Retypes :=
  flatGrowth_not_retypes .looseIdle

private theorem flatGrowth_typing_T (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil tmT (.head (.sort Tower.zero)) := by
  have hc : (rules (prog v).root.entry).constantType `T = some (.head (.sort Tower.zero)) := by
    cases v <;> kernel_reflexivity
  exact .const hc (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)

private theorem flatGrowth_typing_A (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil tmA tmT := by
  have hc : (rules (prog v).root.entry).constantType `A = some tmT := by
    cases v <;> kernel_reflexivity
  exact .const hc (flatGrowth_typing_T v) (LevelTower.IsUniverse.sort _)

private theorem flatGrowth_typing_collTy_T (v : Variant) (k : CollType) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (collTy k tmT)
      (.head (.sort Tower.zero)) :=
  .appElim (typing_collTyName_of_standard (flatGrowth_hasStandardColl v k)) (flatGrowth_typing_T v)

private theorem flatGrowth_typing_collNil_T (v : Variant) (k : CollType) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (collNil k tmT) (collTy k tmT) :=
  .appElim (typing_collNilName_of_standard (flatGrowth_hasStandardColl v k)) (flatGrowth_typing_T v)

private theorem flatGrowth_typing_collCons_T (v : Variant) (k : CollType) {e rest : Term 0}
    (he : FormationSensitive.Typing (rules (prog v).root.entry) .nil e tmT)
    (hrest : FormationSensitive.Typing (rules (prog v).root.entry) .nil rest (collTy k tmT)) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil (collCons k tmT e rest)
      (collTy k tmT) :=
  .appElim (.appElim (.appElim (typing_collConsName_of_standard (flatGrowth_hasStandardColl v k))
    (flatGrowth_typing_T v)) he) hrest

private theorem flatGrowth_typing_Bag_nil (v : Variant) :
    FormationSensitive.Typing (rules (prog v).root.entry) .nil
      (tmBag (collNil .hashBag tmT)) tmT := by
  have hc : (rules (prog v).root.entry).constantType `Bag =
      some (.pi (collTy .hashBag tmT) tmT) := by
    cases v <;> kernel_reflexivity
  have hpi : FormationSensitive.Typing (rules (prog v).root.entry) .nil
      (.pi (collTy .hashBag tmT) tmT) (.head (.sort (.max Tower.zero Tower.zero))) :=
    .piForm (flatGrowth_typing_collTy_T v .hashBag) (LevelTower.IsUniverse.sort _)
      (flatGrowth_typing_T v).weaken (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  exact .appElim (.const hc hpi (LevelTower.IsUniverse.sort _))
    (flatGrowth_typing_collNil_T v .hashBag)

/-- Explicit closed-context (depth `0`, context `.nil`, assumptions `[]`) counterexample
on every `FlatGrowth` variant via `HashSet` deduplication:
`Id (HashSet T) {A} {A}` and `Id (HashSet T) {A, A} {A, A}` are display-related
(and their `refl` states are `DisplayPointRelated` and `(displayGraph (prog v)).Equiv`),
yet `refl {A}` does not retype to `Id (HashSet T) {A, A} {A, A}`. -/
theorem flatGrowth_closed_hashSet_counterexample (v : Variant) :
    let s₁ : Term 0 := collLit .hashSet tmT [tmA]
    let s₂ : Term 0 := collLit .hashSet tmT [tmA, tmA]
    let a : Endpoint 0 := ⟨.id (collTy .hashSet tmT) s₁ s₁, .refl s₁⟩
    let b : Endpoint 0 := ⟨.id (collTy .hashSet tmT) s₂ s₂, .refl s₂⟩
    ∃ (ha : AtPoint (prog v).root ⟨0, .nil, [], a⟩)
      (hb : AtPoint (prog v).root ⟨0, .nil, [], b⟩)
      (fuel : Nat),
      (compared (prog v).root fuel a.type b.type).isSome ∧
      DisplayPointRelated (prog v) ⟨_, ha⟩ ⟨_, hb⟩ ∧
      (displayGraph (prog v)).Equiv ⟨_, ha⟩ ⟨_, hb⟩ ∧
      ¬ AtPoint (prog v).root ⟨0, .nil, [], ⟨b.type, a.value⟩⟩ := by
  intro s₁ s₂ a b
  have hs₁ := flatGrowth_typing_collCons_T v .hashSet (flatGrowth_typing_A v)
    (flatGrowth_typing_collNil_T v .hashSet)
  have hs₂ := flatGrowth_typing_collCons_T v .hashSet (flatGrowth_typing_A v) hs₁
  have hTy := flatGrowth_typing_collTy_T v .hashSet
  have hId₁ : FormationSensitive.Typing (rules (prog v).root.entry) .nil a.type
      (.head (.sort Tower.zero)) := .idForm hTy (LevelTower.IsUniverse.sort _) hs₁ hs₁
  have hId₂ : FormationSensitive.Typing (rules (prog v).root.entry) .nil b.type
      (.head (.sort Tower.zero)) := .idForm hTy (LevelTower.IsUniverse.sort _) hs₂ hs₂
  have ha : AtPoint (prog v).root ⟨0, .nil, [], a⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hId₁ (LevelTower.IsUniverse.sort _), ⟨.nil, .reflIntro hs₁⟩⟩
  have hb : AtPoint (prog v).root ⟨0, .nil, [], b⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hId₂ (LevelTower.IsUniverse.sort _), ⟨.nil, .reflIntro hs₂⟩⟩
  have hrelS : Related (prog v).root s₁ s₂ := .set tmT (by intro z; simp)
  have hrelTy : Related (prog v).root a.type b.type := related_id_diag (collTy .hashSet tmT) hrelS
  have hrelVal : Related (prog v).root a.value b.value := by
    let G : Term 0 := .lam (.refl (.var 0))
    have hbG (z : Term 0) :
        Conv Tower.rules.headEq (.app G z) (.refl z) Tower.rules.computation := by
      have hstep := StepCore.betaPi (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
        (.refl (.var 0)) z
      simpa only [inst0, subst, inst0_var_zero, subst0_zero] using (Relation.EqvGen.rel _ _ hstep)
    exact .trans (.symm (.computation (hbG s₁)))
      (.trans (.app (.same G) hrelS) (.computation (hbG s₂)))
  obtain ⟨fuel, hcomp⟩ := Motion.Display.related_iff.mp hrelTy
  have hdpr : DisplayPointRelated (prog v) ⟨_, ha⟩ ⟨_, hb⟩ :=
    ⟨0, .nil, [], [], a, b, rfl, rfl, fun _ => Iff.rfl, hrelTy, hrelVal⟩
  refine ⟨ha, hb, fuel, hcomp, hdpr, displayPointRelated_to_displayEquiv hdpr, ?_⟩
  intro hbad
  have htyped := (IndCompiler.Contextual.formed_iff.mp hbad).2.2.typing
  have hconv := (refl_id_conv_endpoints (R := rules (prog v).root.entry) rfl
    LevelTower.headEq_symmetric htyped).1
  have hnf₁ : NormalForm s₁ := normalForm_collLit .hashSet (normalForm_const `T)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz; exact normalForm_const `A)
  have hnf₂ : NormalForm s₂ := normalForm_collLit .hashSet (normalForm_const `T)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> exact normalForm_const `A)
  have heq := normalForm_conv_eq hnf₁ hnf₂ hconv
  simp [s₁, s₂, collLit, collCons, collNil] at heq

/-- Explicit closed-context (depth `0`, context `.nil`, assumptions `[]`) counterexample
on every `FlatGrowth` variant via `HashBag` permutation:
`Id (HashBag T) {A, Bag{}} {A, Bag{}}` and `Id (HashBag T) {Bag{}, A} {Bag{}, A}`. -/
theorem flatGrowth_closed_hashBag_counterexample (v : Variant) :
    let e₂ : Term 0 := tmBag (collNil .hashBag tmT)
    let b₁ : Term 0 := collLit .hashBag tmT [tmA, e₂]
    let b₂ : Term 0 := collLit .hashBag tmT [e₂, tmA]
    let a : Endpoint 0 := ⟨.id (collTy .hashBag tmT) b₁ b₁, .refl b₁⟩
    let b : Endpoint 0 := ⟨.id (collTy .hashBag tmT) b₂ b₂, .refl b₂⟩
    AtPoint (prog v).root ⟨0, .nil, [], a⟩ ∧
    AtPoint (prog v).root ⟨0, .nil, [], b⟩ ∧
    (∃ fuel, (compared (prog v).root fuel a.type b.type).isSome) ∧
    ¬ AtPoint (prog v).root ⟨0, .nil, [], ⟨b.type, a.value⟩⟩ := by
  intro e₂ b₁ b₂ a b
  have hA := flatGrowth_typing_A v
  have he₂ := flatGrowth_typing_Bag_nil v
  have hNil := flatGrowth_typing_collNil_T v .hashBag
  have hb₁ := flatGrowth_typing_collCons_T v .hashBag hA
    (flatGrowth_typing_collCons_T v .hashBag he₂ hNil)
  have hb₂ := flatGrowth_typing_collCons_T v .hashBag he₂
    (flatGrowth_typing_collCons_T v .hashBag hA hNil)
  have hTy := flatGrowth_typing_collTy_T v .hashBag
  have hId₁ : FormationSensitive.Typing (rules (prog v).root.entry) .nil a.type
      (.head (.sort Tower.zero)) := .idForm hTy (LevelTower.IsUniverse.sort _) hb₁ hb₁
  have hId₂ : FormationSensitive.Typing (rules (prog v).root.entry) .nil b.type
      (.head (.sort Tower.zero)) := .idForm hTy (LevelTower.IsUniverse.sort _) hb₂ hb₂
  have ha : AtPoint (prog v).root ⟨0, .nil, [], a⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hId₁ (LevelTower.IsUniverse.sort _), ⟨.nil, .reflIntro hb₁⟩⟩
  have hb : AtPoint (prog v).root ⟨0, .nil, [], b⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hId₂ (LevelTower.IsUniverse.sort _), ⟨.nil, .reflIntro hb₂⟩⟩
  have hrelB : Related (prog v).root b₁ b₂ := .bag tmT (List.Perm.swap e₂ tmA [])
  obtain ⟨fuel, hcomp⟩ := Motion.Display.related_iff.mp (related_id_diag (collTy .hashBag tmT) hrelB)
  refine ⟨ha, hb, ⟨fuel, hcomp⟩, ?_⟩
  intro hbad
  have htyped := (IndCompiler.Contextual.formed_iff.mp hbad).2.2.typing
  have hconv := (refl_id_conv_endpoints (R := rules (prog v).root.entry) rfl
    LevelTower.headEq_symmetric htyped).1
  have hnf_e₂ : NormalForm e₂ :=
    normalForm_app (normalForm_const `Bag)
      (normalForm_collLit .hashBag (normalForm_const `T) (fun _ h => absurd h List.not_mem_nil))
      (fun _ h => nomatch h)
  have hnf₁ : NormalForm b₁ := normalForm_collLit .hashBag (normalForm_const `T)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact normalForm_const `A
        · exact hnf_e₂)
  have hnf₂ : NormalForm b₂ := normalForm_collLit .hashBag (normalForm_const `T)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hnf_e₂
        · exact normalForm_const `A)
  have heq := normalForm_conv_eq hnf₁ hnf₂ hconv
  simp [b₁, b₂, e₂, tmA, tmBag, collLit, collCons, collNil] at heq

/-- **`Id`-free open-context counterexample on every `FlatGrowth` variant:**
even with zero occurrences of `Tm.id` or `Tm.refl` anywhere in the context, types,
or terms, a context-bound family `F : HashBag(T) → Type_0` applied to permuted bags
`{A, Bag{}}` and `{Bag{}, A}` refutes retyping (`p : F {A, Bag{}}` cannot be retyped
to `F {Bag{}, A}`). This shows that ruling out `Tm.id` alone is insufficient;
`BagSetFreeNormalizable` captures the genuine boundary. -/
theorem flatGrowth_idFree_family_counterexample (v : Variant) :
    let b₁ : Term 3 := collLit .hashBag tmT [tmA, tmBag (collNil .hashBag tmT)]
    let b₂ : Term 3 := collLit .hashBag tmT [tmBag (collNil .hashBag tmT), tmA]
    let Γ₁ : Context 1 := .snoc .nil (.pi (collTy .hashBag tmT) (.head (.sort Tower.zero)))
    let Γ₂ : Context 2 := .snoc Γ₁ (.app (.var 0) (collLit .hashBag tmT [tmA, tmBag (collNil .hashBag tmT)]))
    let Γ₃ : Context 3 := .snoc Γ₂ (.app (.var 1) (collLit .hashBag tmT [tmBag (collNil .hashBag tmT), tmA]))
    let a : Endpoint 3 := ⟨.app (.var 2) b₁, .var 1⟩
    let b : Endpoint 3 := ⟨.app (.var 2) b₂, .var 0⟩
    AtPoint (prog v).root ⟨3, Γ₃, [], a⟩ ∧
    AtPoint (prog v).root ⟨3, Γ₃, [], b⟩ ∧
    (∃ fuel, (compared (prog v).root fuel a.type b.type).isSome) ∧
    ¬ AtPoint (prog v).root ⟨3, Γ₃, [], ⟨b.type, a.value⟩⟩ := by
  intro b₁ b₂ Γ₁ Γ₂ Γ₃ a b
  let e₂0 : Term 0 := tmBag (collNil .hashBag tmT)
  let R := rules (prog v).root.entry
  have hFty : FormationSensitive.Typing R .nil
      (.pi (collTy .hashBag tmT) (.head (.sort Tower.zero)))
      (.head (.sort (.max Tower.zero (.succ Tower.zero)))) :=
    .piForm (flatGrowth_typing_collTy_T v .hashBag) (LevelTower.IsUniverse.sort _)
      (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hΓ₁ : FormationSensitive.ContextFormation R Γ₁ :=
    .snoc .nil hFty (LevelTower.IsUniverse.sort _)
  have hb₁0 : FormationSensitive.Typing R .nil
      (collLit .hashBag tmT [tmA, e₂0]) (collTy .hashBag tmT) :=
    flatGrowth_typing_collCons_T v .hashBag (flatGrowth_typing_A v)
      (flatGrowth_typing_collCons_T v .hashBag (flatGrowth_typing_Bag_nil v)
        (flatGrowth_typing_collNil_T v .hashBag))
  have hb₂0 : FormationSensitive.Typing R .nil
      (collLit .hashBag tmT [e₂0, tmA]) (collTy .hashBag tmT) :=
    flatGrowth_typing_collCons_T v .hashBag (flatGrowth_typing_Bag_nil v)
      (flatGrowth_typing_collCons_T v .hashBag (flatGrowth_typing_A v)
        (flatGrowth_typing_collNil_T v .hashBag))
  have hFb₁_1 : FormationSensitive.Typing R Γ₁
      (.app (.var 0) (collLit .hashBag tmT [tmA, tmBag (collNil .hashBag tmT)]))
      (.head (.sort Tower.zero)) := by
    have h1 := hb₁0.weaken (extension := .pi (collTy .hashBag tmT) (.head (.sort Tower.zero)))
    exact .appElim (.var 0) h1
  have hΓ₂ : FormationSensitive.ContextFormation R Γ₂ :=
    .snoc hΓ₁ hFb₁_1 (LevelTower.IsUniverse.sort _)
  have hFb₂_2 : FormationSensitive.Typing R Γ₂
      (.app (.var 1) (collLit .hashBag tmT [tmBag (collNil .hashBag tmT), tmA]))
      (.head (.sort Tower.zero)) := by
    have h2 := (hb₂0.weaken (extension := .pi (collTy .hashBag tmT) (.head (.sort Tower.zero)))).weaken
      (extension := .app (.var 0) (collLit .hashBag tmT [tmA, tmBag (collNil .hashBag tmT)]))
    exact .appElim (.var 1) h2
  have hΓ₃ : FormationSensitive.ContextFormation R Γ₃ :=
    .snoc hΓ₂ hFb₂_2 (LevelTower.IsUniverse.sort _)
  have hFa : FormationSensitive.Typing R Γ₃ a.type (.head (.sort Tower.zero)) :=
    hFb₁_1.weaken.weaken
  have hFb : FormationSensitive.Typing R Γ₃ b.type (.head (.sort Tower.zero)) :=
    hFb₂_2.weaken
  have ha : AtPoint (prog v).root ⟨3, Γ₃, [], a⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc hΓ₃ hFa (LevelTower.IsUniverse.sort _), ⟨hΓ₃, .var 1⟩⟩
  have hb : AtPoint (prog v).root ⟨3, Γ₃, [], b⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc hΓ₃ hFb (LevelTower.IsUniverse.sort _), ⟨hΓ₃, .var 0⟩⟩
  have hrelTy : Related (prog v).root a.type b.type :=
    .app (.same (.var 2)) (.bag tmT (List.Perm.swap (tmBag (collNil .hashBag tmT)) tmA []))
  obtain ⟨fuel, hcomp⟩ := Motion.Display.related_iff.mp hrelTy
  refine ⟨ha, hb, ⟨fuel, hcomp⟩, ?_⟩
  intro hbad
  have htyped : FormationSensitive.Typing R Γ₃ (.var 1) b.type :=
    (IndCompiler.Contextual.formed_iff.mp hbad).2.2.typing
  have hadj : TypeAdjustment R a.type b.type := var_typing_generation htyped
  have hnf_e₂ : NormalForm (n := 3) (tmBag (collNil .hashBag tmT)) :=
    normalForm_app (normalForm_const `Bag)
      (normalForm_collLit .hashBag (normalForm_const `T) (fun _ h => absurd h List.not_mem_nil))
      (fun _ h => nomatch h)
  have hnf_b₁ : NormalForm b₁ := normalForm_collLit .hashBag (normalForm_const `T)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact normalForm_const `A
        · exact hnf_e₂)
  have hnf_b₂ : NormalForm b₂ := normalForm_collLit .hashBag (normalForm_const `T)
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hnf_e₂
        · exact normalForm_const `A)
  have hnf_a : NormalForm a.type := normalForm_app (normalForm_var 2) hnf_b₁ (fun _ h => nomatch h)
  have hnf_b : NormalForm b.type := normalForm_app (normalForm_var 2) hnf_b₂ (fun _ h => nomatch h)
  have hconv : Conv Tower.rules.headEq a.type b.type Tower.rules.computation :=
    hadj.toConvOfSourceDisjointHeads (fun _ => normalForm_not_conv_head hnf_a (fun _ h => nomatch h))
  have heq := normalForm_conv_eq hnf_a hnf_b hconv
  simp [a, b, b₁, b₂, tmA, tmBag, collLit, collCons, collNil] at heq

/-- Positive fragment-scoped retyping holds on every `FlatGrowth` variant. -/
theorem flatGrowth_retypesOn_bagSetFreeNormalizable (v : Variant) :
    RetypesOn (prog v) BagSetFreeNormalizable :=
  retypesOn_bagSetFreeNormalizable (plain v)

theorem flatGrowth_bagSetLitFree_T {n : Nat} : BagSetLitFree (n := n) tmT :=
  bagSetLitFree_const (by decide)

theorem flatGrowth_bagSetLitFree_collTy_T {n : Nat} (k : CollType) :
    BagSetLitFree (n := n) (collTy k tmT) :=
  bagSetLitFree_collTy k flatGrowth_bagSetLitFree_T

/-- On every `FlatGrowth` variant, `(displayGraph (prog v)).Equiv` collapses to
`(prog v).sourceGraph.Equiv` on every `BagSetFreeNormalizable` fiber (including
`T`, `HashBag(T)`, `HashSet(T)`, `Vec(T)`, and all non-collection-dependent arrow/Π/Σ
fibers), even though unrestricted `(prog v).Retypes` is false. -/
theorem flatGrowth_displayGraph_equiv_iff_sourceEquiv (v : Variant)
    {x y : (prog v).State}
    (hx : BagSetFreeNormalizable x.val.endpoint.type)
    (hd : x.val.depth = y.val.depth)
    (hctx : HEq x.val.context y.val.context)
    (hass : HEq x.val.assumptions y.val.assumptions)
    (hty : HEq x.val.endpoint.type y.val.endpoint.type) :
    (displayGraph (prog v)).Equiv x y ↔ (prog v).sourceGraph.Equiv x y :=
  displayGraph_equiv_iff_sourceEquiv_of_bagSetFreeNormalizable (plain v) hx hd hctx hass hty

/-- Concrete positive retyping witness on every `FlatGrowth` variant with a
`HashBag` literal inside a type-level β-redex: neither `ty₁` nor `ty₂` is
`BagSetLitFree`, yet both are `BagSetFreeNormalizable`, and
`⟨(λ _ . T) {A, Bag{}}, A⟩` retypes cleanly to `⟨(λ _ . T) {Bag{}, A}, A⟩`
via `flatGrowth_retypesOn_bagSetFreeNormalizable` (seeded by the distinct
endpoint `⟨ty₂, Bag{}⟩`). -/
theorem flatGrowth_positive_typeRedex_retypes (v : Variant) :
    let e₂ : Term 0 := tmBag (collNil .hashBag tmT)
    let b₁ : Term 0 := collLit .hashBag tmT [tmA, e₂]
    let b₂ : Term 0 := collLit .hashBag tmT [e₂, tmA]
    let ty₁ : Term 0 := .app (.lam (rename wk tmT)) b₁
    let ty₂ : Term 0 := .app (.lam (rename wk tmT)) b₂
    AtPoint (prog v).root ⟨0, .nil, [], ⟨ty₁, tmA⟩⟩ ∧
    AtPoint (prog v).root ⟨0, .nil, [], ⟨ty₂, tmA⟩⟩ ∧
    (∃ fuel, (compared (prog v).root fuel ty₁ ty₂).isSome) ∧
    ¬ BagSetLitFree ty₁ ∧ ¬ BagSetLitFree ty₂ ∧
    BagSetFreeNormalizable ty₁ ∧ BagSetFreeNormalizable ty₂ := by
  intro e₂ b₁ b₂ ty₁ ty₂
  have hT := flatGrowth_typing_T v
  have hA := flatGrowth_typing_A v
  have he₂ := flatGrowth_typing_Bag_nil v
  have hNil := flatGrowth_typing_collNil_T v .hashBag
  have hb₁ := flatGrowth_typing_collCons_T v .hashBag hA
    (flatGrowth_typing_collCons_T v .hashBag he₂ hNil)
  have hb₂ := flatGrowth_typing_collCons_T v .hashBag he₂
    (flatGrowth_typing_collCons_T v .hashBag hA hNil)
  have hPi : FormationSensitive.Typing (rules (prog v).root.entry) .nil
      (.pi (collTy .hashBag tmT) (.head (.sort Tower.zero)))
      (.head (.sort (.max Tower.zero (.succ Tower.zero)))) :=
    .piForm (flatGrowth_typing_collTy_T v .hashBag) (LevelTower.IsUniverse.sort _)
      (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hLam : FormationSensitive.Typing (rules (prog v).root.entry) .nil
      (.lam (rename wk tmT)) (.pi (collTy .hashBag tmT) (.head (.sort Tower.zero))) :=
    .lamIntro hPi (LevelTower.IsUniverse.sort _) hT.weaken
  have hty₁ : FormationSensitive.Typing (rules (prog v).root.entry) .nil ty₁
      (.head (.sort Tower.zero)) := .appElim hLam hb₁
  have hty₂ : FormationSensitive.Typing (rules (prog v).root.entry) .nil ty₂
      (.head (.sort Tower.zero)) := .appElim hLam hb₂
  have hbeta (u : Term 0) :
      Conv Tower.rules.headEq (.app (.lam (rename wk tmT)) u) tmT Tower.rules.computation := by
    have hstep := StepCore.betaPi (root := Tower.rules.computation) (headEq := Tower.rules.headEq)
      (rename wk tmT) u
    rw [inst0_rename_wk] at hstep
    exact .rel _ _ hstep
  have h1 : AtPoint (prog v).root ⟨0, .nil, [], ⟨ty₁, tmA⟩⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hty₁ (LevelTower.IsUniverse.sort _),
      ⟨.nil, .conv hA hty₁ (LevelTower.IsUniverse.sort _) (.symm _ _ (hbeta b₁))⟩⟩
  have hnorm₁ : BagSetFreeNormalizable ty₁ :=
    bagSetFreeNormalizable_beta_vacuous (bagSetFreeNormalizable_of_free flatGrowth_bagSetLitFree_T)
  have hnorm₂ : BagSetFreeNormalizable ty₂ :=
    bagSetFreeNormalizable_beta_vacuous (bagSetFreeNormalizable_of_free flatGrowth_bagSetLitFree_T)
  have hnotfree₁ : ¬ BagSetLitFree ty₁ := by
    intro hfree
    have hmem : collConsName .hashBag ∈ constantNames ty₁ := by
      simp [ty₁, b₁, collLit, collCons, constantNames]
    have hfalse := hfree _ hmem
    rw [isBagSetHead_collCons_hashBag] at hfalse
    exact Bool.noConfusion hfalse
  have hnotfree₂ : ¬ BagSetLitFree ty₂ := by
    intro hfree
    have hmem : collConsName .hashBag ∈ constantNames ty₂ := by
      simp [ty₂, b₂, collLit, collCons, constantNames]
    have hfalse := hfree _ hmem
    rw [isBagSetHead_collCons_hashBag] at hfalse
    exact Bool.noConfusion hfalse
  have hrel : Related (prog v).root ty₁ ty₂ :=
    .app (.same (.lam (rename wk tmT))) (.bag tmT (List.Perm.swap e₂ tmA []))
  obtain ⟨fuel, hcomp⟩ := Motion.Display.related_iff.mp hrel
  have h2_seed : AtPoint (prog v).root ⟨0, .nil, [], ⟨ty₂, e₂⟩⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hty₂ (LevelTower.IsUniverse.sort _),
      ⟨.nil, .conv he₂ hty₂ (LevelTower.IsUniverse.sort _) (.symm _ _ (hbeta b₂))⟩⟩
  have h2_retyped := flatGrowth_retypesOn_bagSetFreeNormalizable v (.inl hnorm₁) h1 h2_seed hcomp
  exact ⟨h1, h2_retyped, ⟨fuel, hcomp⟩, hnotfree₁, hnotfree₂, hnorm₁, hnorm₂⟩

end FlatGrowthControls

/-! ## Section 6: Concrete compiled `Vec`-only controls (plain vs carrier unit algebra) -/

namespace VecControls

open JudgmentTelescopes (Section)

def ruleA : GrammarRule :=
  { label := "A", category := "T", params := [], syntaxPattern := [.terminal "a"] }

def ruleSeqPlain : GrammarRule :=
  { label := "Seq", category := "T",
    params := [.simple "xs" (.collection .vec (.base "T"))], syntaxPattern := [] }

def ruleSeqUnit : GrammarRule :=
  { label := "Seq", category := "T",
    params := [.simple "xs" (.collection .vec (.base "T"))], syntaxPattern := [],
    algebra? := some { flatten := false, unit := some "A" } }

inductive Mode where
  | plain | withUnit
  deriving DecidableEq

def parts : Mode → List Section
  | .plain =>
    [.objects (.types [.plain "T"]),
     .objects (.terms [ruleA, ruleSeqPlain] [])]
  | .withUnit =>
    [.objects (.types [.plain "T"]),
     .objects (.terms [ruleA, ruleSeqUnit] [])]

def dropVecSite : MovementTelescopes.Site :=
  ⟨⟨[], 0, "VecControls", 0, 0, 0⟩,
    .movement ⟨"DropV",
      [("x", .inl (.base "T")), ("xs", .inl (.collection .vec (.base "T")))],
      [], false,
      .apply "Seq" [.collection .vec [.fvar "x"] (some "xs")],
      .apply "Seq" [.collection .vec [] (some "xs")],[]⟩,
    2⟩

def selection (m : Mode) : MovementTelescopes.Selection where
  target := ["VecControls"]
  parts := parts m
  sites := [dropVecSite]
  distinct := by simp [dropVecSite]

set_option maxRecDepth 100000 in
theorem decoded (m : Mode) :
    (assemble (parts m) (Motion.collections (selection m))).toOption.isSome := by
  cases m <;> kernel_reflexivity

def entry (m : Mode) : Entry :=
  (assemble (parts m) (Motion.collections (selection m))).toOption.get (decoded m)

def tmT {n : Nat} : Term n := .const `T
def tmA {n : Nat} : Term n := .const `A
def tmSeq {n : Nat} (xs : Term n) : Term n := .app (.const `Seq) xs

def dropCtx : Context 2 := .snoc (.snoc .nil tmT) (collTy .vec tmT)

def dropScheme : Motion.Scheme [] :=
  ⟨2, dropCtx, Motion.together [],
    .step ⟨tmT, tmSeq (collCons .vec tmT (.var 1) (.var 0))⟩
          ⟨tmT, tmSeq (.var 0)⟩⟩

def constAdvice : Motion.Advice := fun _ _ {_} _ _ => some tmT

set_option maxRecDepth 100000 in
def theory (m : Mode) : Motion.Theory where
  source := selection m
  entry := entry m
  judgments := []
  sites := [dropScheme]
  advice := constAdvice
  objects := by cases m <;> kernel_reflexivity
  headers := by cases m <;> kernel_reflexivity
  installed := by cases m <;> kernel_reflexivity

def prog (m : Mode) : Program where
  source := selection m
  root := theory m
  selected := by cases m <;> kernel_reflexivity
  services := []

abbrev plainProgram : Program := prog .plain
abbrev unitAlgebraProgram : Program := prog .withUnit

theorem plainProgram_plain : plainTerms plainProgram.root := rfl

set_option maxRecDepth 100000 in
theorem plainProgram_has_vec :
    (rules plainProgram.root.entry).constantType (collNilName .vec) ≠ none ∧
    (rules plainProgram.root.entry).constantType (collConsName .vec) ≠ none := by
  have h1 : (rules plainProgram.root.entry).constantType (collNilName .vec) =
      some (.pi (.head (.sort Tower.zero)) (collTy .vec (.var 0))) := by kernel_reflexivity
  have h2 : (rules plainProgram.root.entry).constantType (collConsName .vec) =
      some (.pi (.head (.sort Tower.zero))
        (.pi (.var 0) (.pi (collTy .vec (.var 1)) (collTy .vec (.var 2))))) := by kernel_reflexivity
  simp [h1, h2]

set_option maxRecDepth 100000 in
theorem plainProgram_noBagSet :
    ∀ c, isBagSetHead c = true → (rules plainProgram.root.entry).constantType c = none := by
  have h1 : (rules plainProgram.root.entry).constantType (collNilName .hashBag) = none := by
    kernel_reflexivity
  have h2 : (rules plainProgram.root.entry).constantType (collConsName .hashBag) = none := by
    kernel_reflexivity
  have h3 : (rules plainProgram.root.entry).constantType (collNilName .hashSet) = none := by
    kernel_reflexivity
  have h4 : (rules plainProgram.root.entry).constantType (collConsName .hashSet) = none := by
    kernel_reflexivity
  intro c hc
  simp only [isBagSetHead, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with ((rfl | rfl) | rfl) | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- **Positive `Vec`-only control:** `plainProgram` declares `Vec` (so
`PathImages.retypes_of_plain` does not apply to it), yet it satisfies unrestricted
global `plainProgram.Retypes` via `retypes_of_plain_noBagSet`. -/
theorem plainProgram_retypes : plainProgram.Retypes :=
  retypes_of_plain_noBagSet plainProgram_plain plainProgram_noBagSet

set_option maxRecDepth 100000 in
theorem unitAlgebraProgram_reduceCarrier :
    Motion.Display.reduceCarrier unitAlgebraProgram.root (n := 0) ruleSeqUnit
      (tmSeq (collNil .vec tmT)) = some tmA := by
  kernel_reflexivity

private theorem unitAlgebra_typing_T :
    FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil tmT
      (.head (.sort Tower.zero)) := by
  have hc : (rules unitAlgebraProgram.root.entry).constantType `T =
      some (.head (.sort Tower.zero)) := by kernel_reflexivity
  exact .const hc (.headType (LevelTower.HeadTyping.sort _)) (LevelTower.IsUniverse.sort _)

private theorem unitAlgebra_typing_A :
    FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil tmA tmT := by
  have hc : (rules unitAlgebraProgram.root.entry).constantType `A = some tmT := by
    kernel_reflexivity
  exact .const hc unitAlgebra_typing_T (LevelTower.IsUniverse.sort _)

private theorem unitAlgebra_hasVec : HasStandardColl unitAlgebraProgram .vec := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_reflexivity

private theorem unitAlgebra_typing_Seq_nil :
    FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil
      (tmSeq (collNil .vec tmT)) tmT := by
  have hc : (rules unitAlgebraProgram.root.entry).constantType `Seq =
      some (.pi (collTy .vec tmT) tmT) := by kernel_reflexivity
  have hCollTy : FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil
      (collTy .vec tmT) (.head (.sort Tower.zero)) :=
    .appElim (typing_collTyName_of_standard unitAlgebra_hasVec) unitAlgebra_typing_T
  have hpi : FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil
      (.pi (collTy .vec tmT) tmT) (.head (.sort (.max Tower.zero Tower.zero))) :=
    .piForm hCollTy (LevelTower.IsUniverse.sort _)
      unitAlgebra_typing_T.weaken (LevelTower.IsUniverse.sort _)
      (LevelTower.Join.sorts _ _)
  have hNil : FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil
      (collNil .vec tmT) (collTy .vec tmT) :=
    .appElim (typing_collNilName_of_standard unitAlgebra_hasVec) unitAlgebra_typing_T
  exact .appElim (.const hc hpi (LevelTower.IsUniverse.sort _)) hNil

/-- **Negative carrier-algebra control:** `unitAlgebraProgram` has zero `HashBag`
and zero `HashSet` declarations, yet its carrier unit algebra (`Seq([]) ~> A`)
refutes both unrestricted `Retypes` and even `RetypesOn _ BagSetFreeNormalizable`
(showing that `plainTerms` is necessary even on `BagSetLitFree` types). -/
theorem unitAlgebraProgram_not_retypesOn_bagSetFreeNormalizable :
    ¬ RetypesOn unitAlgebraProgram BagSetFreeNormalizable := by
  intro hret
  let x : Term 0 := tmSeq (collNil .vec tmT)
  let y : Term 0 := tmA
  have hT := unitAlgebra_typing_T
  have hx := unitAlgebra_typing_Seq_nil
  have hy := unitAlgebra_typing_A
  have hIdX : FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil
      (.id tmT x x) (.head (.sort Tower.zero)) :=
    .idForm hT (LevelTower.IsUniverse.sort _) hx hx
  have hIdY : FormationSensitive.Typing (rules unitAlgebraProgram.root.entry) .nil
      (.id tmT y y) (.head (.sort Tower.zero)) :=
    .idForm hT (LevelTower.IsUniverse.sort _) hy hy
  have ha : AtPoint unitAlgebraProgram.root ⟨0, .nil, [], ⟨.id tmT x x, .refl x⟩⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hIdX (LevelTower.IsUniverse.sort _), ⟨.nil, .reflIntro hx⟩⟩
  have hb : AtPoint unitAlgebraProgram.root ⟨0, .nil, [], ⟨.id tmT y y, .refl y⟩⟩ :=
    IndCompiler.Contextual.formed_iff.mpr ⟨fun _ h => absurd h List.not_mem_nil,
      .snoc .nil hIdY (LevelTower.IsUniverse.sort _), ⟨.nil, .reflIntro hy⟩⟩
  have hmem : ruleSeqUnit ∈ Motion.Display.declared unitAlgebraProgram.root := by
    simp [Motion.Display.declared, unitAlgebraProgram, prog, theory, selection, parts]
  have hrelXY : Related unitAlgebraProgram.root x y :=
    .collapse hmem unitAlgebraProgram_reduceCarrier (.same y)
  obtain ⟨fuel, hcomp⟩ := Motion.Display.related_iff.mp (related_id_diag tmT hrelXY)
  have hfreeY : BagSetFreeNormalizable (n := 0) (.id tmT y y) :=
    bagSetFreeNormalizable_of_free (bagSetLitFree_id
      (bagSetLitFree_const (by decide))
      (bagSetLitFree_const (by decide))
      (bagSetLitFree_const (by decide)))
  have hbad := hret (.inr hfreeY) ha hb hcomp
  have htyped := (IndCompiler.Contextual.formed_iff.mp hbad).2.2.typing
  have hconv := (refl_id_conv_endpoints (R := rules unitAlgebraProgram.root.entry) rfl
    LevelTower.headEq_symmetric htyped).1
  have hnfX : NormalForm x :=
    normalForm_app (normalForm_const `Seq)
      (normalForm_collLit .vec (normalForm_const `T) (fun _ h => absurd h List.not_mem_nil))
      (fun _ h => nomatch h)
  have hnfY : NormalForm y := normalForm_const `A
  have heq := normalForm_conv_eq hnfX hnfY hconv
  simp [x, y, tmSeq, tmA, collNil] at heq

theorem unitAlgebraProgram_not_retypes : ¬ unitAlgebraProgram.Retypes := by
  intro hretypes
  exact unitAlgebraProgram_not_retypesOn_bagSetFreeNormalizable
    (fun _ one two comp => hretypes one two comp)

end VecControls

end Mettapedia.GSLT.Compilation.Correctness.Observations.CollectionRetypes
