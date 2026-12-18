module

public import Mettapedia.Logic.TierZero.Adequacy.LeanPresKernel
public import Mettapedia.Languages.Lean.TypedConversion
public import Mettapedia.Logic.TierZero.ScopedLeanEquality
public import Mettapedia.Logic.TierZero.LogicalFramework.Render
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.ByteArray.Basic
import all Init.Data.BitVec.Basic
import all Init.Data.UInt.Basic

/-!
# Controls of Lean's logic as a tier-0 presentation

Positive:
* `polyId_derivable`, `polyId_accepted`: the polymorphic identity `fun (α : Sort u) (x : α) => x`
  has the type `(α : Sort u) → α → α`, by adequacy and by an eight-node proof the kernel accepts;
* `beta_derivable`: `(fun (α : Type) => α) Prop ≡ Prop : Type`;
* `delta_derivable`: a definition unfolds, `idProp ≡ fun (p : Prop) => p : Prop → Prop`;
* `irrelevance_derivable`: two different proofs of `∀ (p : Prop), p → p → p` are equal
  (`TypedConversion.choose_irrelevant`);
* `rules_admitted`: the five-space kernel admits every core rule sent to it; `lam_source`: the
  lambda rule as the MeTTa admission sent to it.

Negative:
* `level_zero_succ_refused`: no derivation relates the levels `0` and `1`, so the sort rule cannot
  identify `Prop` and `Type`;
* `prop_type_iff`: any derivation of `Prop ≡ Type` is one of lean4lean's, and conversely;
* `undeclared_refused`: a name the context does not declare has no type;
* `app_ill_typed_refused`: the kernel refuses an application congruence whose argument is typed at
  another type than the function's domain (its twin `app_guarded_accepted` passes);
* `lam_reused_name_refused`: the kernel refuses a binder whose name the context already declares
  (its twin `lam_fresh_name_accepted` passes).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanCore.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Lean4Lean

/-! ## The empty environment -/

instance emptyDefeqs : DecidablePred VEnv.empty.defeqs := fun _ => inferInstanceAs (Decidable False)

theorem empty_closed : EnvClosed VEnv.empty :=
  ⟨fun _ _ h => by simp [VEnv.empty] at h, fun _ h => h.elim⟩

/-- The kernel's matcher of the empty environment at a universe count. -/
abbrev emptyMatcher (U : ℕ) (fr : Frame) := matcherOf (leanTable VEnv.empty U) fr (leanTable_determined _ U)

/-- `Prop`. -/
def propE : VExpr := .sort .zero
/-- `Type`. -/
def typeE : VExpr := .sort (.succ .zero)

/-! ## The polymorphic identity -/

/-- `Sort u`, for the universe parameter `u`. -/
def sortU : VExpr := .sort (.param 0)
/-- `fun (α : Sort u) (x : α) => x`. -/
def polyId : VExpr := .lam sortU (.lam (.bvar 0) (.bvar 0))
/-- `(α : Sort u) → α → α`. -/
def polyIdType : VExpr := .forallE sortU (.forallE (.bvar 0) (.bvar 1))

theorem polyId_typed : VEnv.empty.HasType 1 [] polyId polyIdType := by
  have hs : VEnv.empty.IsDefEq 1 [] sortU sortU (.sort (.succ (.param 0))) :=
    .sortDF (by decide) (by decide) rfl
  have hα : VEnv.empty.IsDefEq 1 [sortU] (.bvar 0) (.bvar 0) sortU := .bvar .zero
  have hx : VEnv.empty.IsDefEq 1 [.bvar 0, sortU] (.bvar 0) (.bvar 0) (.bvar 1) := .bvar .zero
  exact .lamDF hs (.lamDF hα hx)

/-- **Positive**: the polymorphic identity's typing is derivable. -/
theorem polyId_derivable (fr : Frame) :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (leanPres VEnv.empty 1 fr) gs (encJ [] polyId polyId polyIdType) :=
  (derivable_iff_isDefEq_levels empty_closed fr [] polyId polyId polyIdType).mpr polyId_typed

/-- The level `u`. -/
def uT : Tm := encL (.param 0)
/-- The context `α : Sort u`. -/
def ctxα : Tm := snocT nilT (fvar 0) (sortT uT)
/-- The context `α : Sort u, x : α`. -/
def ctxαx : Tm := snocT ctxα (fvar 1) (fvar 0)

/-- The kernel's proof of the typing: `Sort u : Sort (u+1)`; `α : Sort u` and `x : α` by lookup;
the inner and the outer abstraction. -/
def polyIdProof : List (ProofReconstruction.ImplicitNode (leanPres VEnv.empty 1 ⟨2, []⟩)) :=
  [ (.level (.param 0) (.param 0), []),                     -- 0: (lean.level u u)
    (.core "lean:sort", [.hyp 0, .node 0]),                  -- 1: Sort u : Sort (u+1)
    (.core "lean:lookup.here", [.hyp 1]),                    -- 2: α : Sort u
    (.core "lean:var", [.node 2]),                           -- 3
    (.core "lean:lookup.here", [.hyp 2]),                    -- 4: x : α
    (.core "lean:var", [.node 4]),                           -- 5
    (.core "lean:lam", [.node 3, .node 5]),                  -- 6: fun x => x : α → α
    (.core "lean:lam", [.node 1, .node 6]) ]                 -- 7

/-- **Positive**: the kernel accepts the proof, from the three contexts it cites. -/
theorem polyId_accepted :
    ProofReconstruction.checkImplicit (emptyMatcher 1 ⟨2, []⟩) [givenTm nilT, givenTm ctxα, givenTm ctxαx] polyIdProof
      (.node 7) (encJ [] polyId polyId polyIdType) = true := by
  decide +kernel

/-! ## Beta, delta, proof irrelevance -/

/-- `fun (α : Type) => α`. -/
def idType : VExpr := .lam typeE (.bvar 0)

theorem beta_defEq : VEnv.empty.IsDefEq 0 [] (.app idType propE) propE typeE :=
  .beta (.bvar .zero) (.sortDF (by decide) (by decide) rfl)

/-- **Positive**: a beta conversion, `(fun (α : Type) => α) Prop ≡ Prop : Type`. -/
theorem beta_derivable (fr : Frame) :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (leanPres VEnv.empty 0 fr) gs (encJ [] (.app idType propE) propE typeE) :=
  (derivable_iff_isDefEq_levels empty_closed fr [] _ _ _).mpr beta_defEq

/-- The name `idProp`. -/
def idPropName : Name := .str .anonymous "idProp"
/-- `fun (p : Prop) => p`. -/
def idPropVal : VExpr := .lam propE (.bvar 0)
/-- `Prop → Prop`. -/
def idPropType : VExpr := .forallE propE propE
/-- The definition's equation `idProp ≡ fun (p : Prop) => p : Prop → Prop`. -/
def idPropEq : VDefEq := ⟨0, .const idPropName [], idPropVal, idPropType⟩

/-- An environment with the definition `idProp`. -/
def deltaEnv : VEnv where
  constants n := if n = idPropName then some ⟨0, idPropType⟩ else none
  defeqs df := df = idPropEq

open scoped Mettapedia.Logic.TierZero.Scoped.LeanEquality in
instance deltaDefeqs : DecidablePred deltaEnv.defeqs := fun df =>
  decidable_of_iff ((df.uvars, df.lhs, df.rhs, df.type) =
      (idPropEq.uvars, idPropEq.lhs, idPropEq.rhs, idPropEq.type))
    (by cases df; simp [deltaEnv, idPropEq])

theorem delta_closed : EnvClosed deltaEnv := by
  refine ⟨fun c ci h => ?_, fun df h => ?_⟩
  · simp only [deltaEnv] at h
    split_ifs at h
    cases h
    simp [idPropType, propE, VExpr.ClosedN]
  · simp only [deltaEnv] at h
    subst h
    simp [idPropEq, idPropVal, idPropType, propE, VExpr.ClosedN]

theorem delta_defEq : deltaEnv.IsDefEq 0 [] (.const idPropName []) idPropVal idPropType :=
  .extra (df := idPropEq) (ls := []) rfl (by simp) rfl

/-- **Positive**: a delta conversion, `idProp ≡ fun (p : Prop) => p : Prop → Prop`. -/
theorem delta_derivable (fr : Frame) :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (leanPres deltaEnv 0 fr) gs (encJ [] (.const idPropName []) idPropVal idPropType) :=
  (derivable_iff_isDefEq_levels delta_closed fr [] _ _ _).mpr delta_defEq

/-- **Positive**: proof irrelevance between two different proofs, `fun p x y => x` and
`fun p x y => y`, of one proposition `∀ (p : Prop), p → p → p`. -/
theorem irrelevance_derivable (fr : Frame) :
    ∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧
      Derivable (leanPres VEnv.empty 0 fr) gs
        (encJ [] (Languages.Lean.TypedConversion.choose 1) (Languages.Lean.TypedConversion.choose 0)
          Languages.Lean.TypedConversion.scheme) :=
  (derivable_iff_isDefEq_levels empty_closed fr [] _ _ _).mpr
    (Languages.Lean.TypedConversion.choose_irrelevant VEnv.empty 0)

/-! ## Negative -/

/-- **Negative**: no derivation from cited terms relates the levels `0` and `1`, in any environment
with closed terms; so `lean:sort` never concludes `Prop ≡ Type`. -/
theorem level_zero_succ_refused {env : VEnv} [DecidablePred env.defeqs] {U : ℕ} (closed : EnvClosed env)
    {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) :
    ¬ Derivable (leanPres env U fr) hyps (levelT (encL .zero) (encL (.succ .zero))) := by
  intro d
  obtain ⟨l, l', e, e', -, -, eq⟩ := (good_of_derivable closed given d).level
  rw [← encL_inj e, ← encL_inj e'] at eq
  have := VLevel.equiv_def.mp eq []
  simp [VLevel.eval] at this

/-- **`Prop ≡ Type` in the presentation is `Prop ≡ Type` in lean4lean**: a derivation of the one
gives a derivation of the other. Its negation is an instance of lean4lean's universe injectivity
(`VEnv.IsDefEqU.sort_inv`), which lean4lean states without proof; proving it needs a model of
Lean's typing. -/
theorem prop_type_iff {env : VEnv} [DecidablePred env.defeqs] {U : ℕ} (closed : EnvClosed env)
    (fr : Frame) (A : VExpr) :
    (∃ gs : List Tm, (∀ g ∈ gs, IsGiven g) ∧ Derivable (leanPres env U fr) gs (encJ [] propE typeE A)) ↔
      env.IsDefEq U [] propE typeE A :=
  derivable_iff_isDefEq_levels closed fr [] propE typeE A

theorem encN_nil_ne_fvar (d n : ℕ) : ∀ e : VExpr, encN [] d e ≠ fvar n
  | .bvar i => by
      rcases encVar_cases [] d i with ⟨_, h⟩ | ⟨_, m, hm, _⟩ | ⟨_, _, h⟩
      · simp only [encN, h]; exact idx_ne_fvar i n
      · simp at hm
      · simp only [encN, h]; exact fun e => fvar_ne_ex n _ e.symm
  | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .forallE _ _ => fun e => fvar_ne_ex n _ e.symm

/-- **Negative**: a name the context does not declare has no type, at any type. -/
theorem undeclared_refused {env : VEnv} [DecidablePred env.defeqs] {U : ℕ} (closed : EnvClosed env)
    {fr : Frame} {hyps : List Tm} (given : ∀ h ∈ hyps, IsGiven h) (n : ℕ) (T : Tm) :
    ¬ Derivable (leanPres env U fr) hyps (eqT nilT (fvar n) (fvar n) T) := by
  intro d
  obtain ⟨e, -, -, h, -, -, -⟩ := (good_of_derivable closed given d).eq (ns := []) (Γ := [])
    ⟨rfl, List.nodup_nil, rfl⟩
  exact encN_nil_ne_fvar 0 n e h.symm

/-! ## The kernel guards congruence and binders -/

/-- `Prop` and `Type` as kernel terms. -/
def propT : Tm := sortT (encL .zero)
def typeT : Tm := sortT (encL (.succ .zero))
/-- The context `p : Prop`. -/
def ctxP : Tm := snocT nilT (fvar 0) propT
/-- `fun (q : Prop) => q`, in the context `p : Prop`. -/
def idPropT : Tm := lamT propT (.idx 0)

/-- The function's typing `idProp : Prop → Prop` and the argument's typing `p : Prop`. -/
def guardedHyps : List Tm := [eqT ctxP idPropT idPropT (piT propT propT), eqT ctxP (fvar 0) (fvar 0) propT]

/-- **Positive twin**: an application whose argument is typed at the function's domain. -/
theorem app_guarded_accepted :
    ProofReconstruction.checkImplicit (emptyMatcher 0 ⟨1, []⟩) guardedHyps [(.core "lean:app", [.hyp 0, .hyp 1])]
      (.node 0) (eqT ctxP (appT idPropT (fvar 0)) (appT idPropT (fvar 0)) propT) = true := by
  decide +kernel

/-- The function's typing, and the argument `Prop` typed at its own type `Type`. -/
def illTypedHyps : List Tm := [eqT ctxP idPropT idPropT (piT propT propT), eqT ctxP propT propT typeT]

/-- **Negative**: the congruence `idProp Prop ≡ idProp Prop` is refused, since its argument is typed
at `Type`, not at the domain `Prop`: the kernel finds no instance of `lean:app`, whatever the goal.
A formation-blind congruence would accept it (`TypedConversion.formation_blind_collapse`). -/
theorem app_ill_typed_refused :
    ProofReconstruction.replayImplicit (emptyMatcher 0 ⟨1, []⟩) illTypedHyps [] [(.core "lean:app", [.hyp 0, .hyp 1])] =
      none := by
  decide +kernel

/-- `Prop : Type` in the context `p : Prop`, and `q : Prop` in its extension by the fresh name `q`. -/
def freshHyps : List Tm :=
  [eqT ctxP propT propT typeT, eqT (snocT ctxP (fvar 1) propT) (fvar 1) (fvar 1) propT]

/-- **Positive twin**: abstracting the fresh name `q` gives `fun (q : Prop) => q : Prop → Prop`. -/
theorem lam_fresh_name_accepted :
    ProofReconstruction.checkImplicit (emptyMatcher 0 ⟨2, []⟩) freshHyps [(.core "lean:lam", [.hyp 0, .hyp 1])]
      (.node 0) (eqT ctxP idPropT idPropT (piT propT propT)) = true := by
  decide +kernel

/-- The extension reuses the name `p` of the context. -/
def reusedHyps : List Tm :=
  [eqT ctxP propT propT typeT, eqT (snocT ctxP (fvar 0) propT) (fvar 0) (fvar 0) propT]

/-- **Negative**: a binder whose name the context already declares is refused (`absent-from`), so
abstraction never captures the context's variable. -/
theorem lam_reused_name_refused :
    ProofReconstruction.replayImplicit (emptyMatcher 0 ⟨2, []⟩) reusedHyps [] [(.core "lean:lam", [.hyp 0, .hyp 1])] =
      none := by
  decide +kernel

/-! ## The core rules through the protocol -/

/-- **Positive**: the five-space kernel admits the judgments and every core rule sent to its
admissions mailbox: each rule is determined, of declared judgments, names no claim name, and keeps
its values opaque. -/
theorem rules_admitted :
    ((runWorld 100 ⟨⟨[], [], []⟩, [], admissions, [], []⟩ : World String).L.rules.map Prod.fst) =
      leanRules.map Prod.fst := by
  decide +kernel

/-- **The lambda rule as the MeTTa admission sent to the kernel.** -/
theorem lam_source : (Admission.rule "lean:lam" lamRule : Admission String).render =
    "(admit-rule lean:lam ($x0 $x1 $x2 $x3 $x4 $x5 $x6 $x7 $x8 $x9 $x10) " ++
    "(prem (lean.eq $x0 $x1 $x2 (lean:sort $x3)) (prem (lean.eq (lean:snoc $x0 $x4 $x1) $x5 $x6 $x7) " ++
    "(prem (atom-kind $x4 name) (prem (absent-from $x4 $x0) (prem (is $x8 (abstract $x4 $x5)) " ++
    "(prem (is $x9 (abstract $x4 $x6)) (prem (is $x10 (abstract $x4 $x7)) no-prem))))))) " ++
    "(lean.eq $x0 (lean:lam (bind $x1 $x8)) (lean:lam (bind $x2 $x9)) (lean:pi (bind $x1 $x10))))" := by
  decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.LeanCore.Controls
